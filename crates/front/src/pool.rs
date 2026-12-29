use crate::check::CheckScratch;
use crate::lower::LowerScratch;
use nanorust_ir::VerifyScratch;
use std::any::Any;
use std::cell::{Cell, RefCell};
use std::collections::VecDeque;
use std::panic::{AssertUnwindSafe, catch_unwind, resume_unwind};
use std::sync::atomic::{AtomicPtr, AtomicU64, AtomicUsize, Ordering};
use std::sync::{Arc, Condvar, Mutex, OnceLock};

pub const WORKERS_MAX: usize = 128;
pub const WORKER_STACK_BYTES_MAX: usize = 32 * 1024 * 1024;
pub const SPIN_ITERS_MAX: usize = 64;
pub const MIN_ITEMS_PER_WORKER_PARSE: usize = 2;
pub const MIN_ITEMS_PER_WORKER_CHECK: usize = 4;
pub const MIN_ITEMS_PER_WORKER_LOWER: usize = 4;
pub const MIN_ITEMS_PER_WORKER_MONO: usize = 2;
pub const MIN_ITEMS_PER_WORKER_VERIFY: usize = 16;
pub const MIN_ITEMS_PER_WORKER_GRAPH: usize = 1;
const DEFER_DROP_QUEUE_MAX: usize = 256;
const DEFER_DROP_WORKERS_MAX: usize = 2;

#[derive(Default)]
struct WorkerScratch {
    check: CheckScratch,
    lower: LowerScratch,
    verify: VerifyScratch,
}

thread_local! {
    static IN_POOL_WORKER: Cell<bool> = const { Cell::new(false) };
    static WORKER_SCRATCH: RefCell<WorkerScratch> = RefCell::new(WorkerScratch::default());
    static CALLER_JOB: RefCell<Option<Arc<CallerJob>>> = const { RefCell::new(None) };
}

struct InPoolGuard {
    prev: bool,
}

impl InPoolGuard {
    fn enter() -> Self {
        let prev = IN_POOL_WORKER.with(|c| {
            let old = c.get();
            c.set(true);
            old
        });
        Self { prev }
    }
}

impl Drop for InPoolGuard {
    fn drop(&mut self) {
        IN_POOL_WORKER.with(|c| c.set(self.prev));
    }
}

pub fn take_check_scratch() -> CheckScratch {
    WORKER_SCRATCH.with(|cell| std::mem::take(&mut cell.borrow_mut().check))
}

pub fn put_check_scratch(mut scratch: CheckScratch) {
    scratch.shrink_if_oversized();
    WORKER_SCRATCH.with(|cell| {
        cell.borrow_mut().check = scratch;
    });
}

pub fn take_lower_scratch() -> LowerScratch {
    WORKER_SCRATCH.with(|cell| std::mem::take(&mut cell.borrow_mut().lower))
}

pub fn put_lower_scratch(mut scratch: LowerScratch) {
    scratch.shrink_if_oversized();
    WORKER_SCRATCH.with(|cell| {
        cell.borrow_mut().lower = scratch;
    });
}

pub fn take_verify_scratch() -> VerifyScratch {
    WORKER_SCRATCH.with(|cell| std::mem::take(&mut cell.borrow_mut().verify))
}

pub fn put_verify_scratch(scratch: VerifyScratch) {
    WORKER_SCRATCH.with(|cell| {
        cell.borrow_mut().verify = scratch;
    });
}

pub fn max_workers() -> usize {
    static CAP: OnceLock<usize> = OnceLock::new();
    *CAP.get_or_init(|| {
        let raw = std::env::var("NANORUST_MAX_THREADS")
            .ok()
            .and_then(|s| s.parse::<usize>().ok())
            .filter(|&n| n > 0)
            .unwrap_or_else(|| std::thread::available_parallelism().map(usize::from).unwrap_or(1));
        raw.clamp(1, WORKERS_MAX)
    })
}

pub fn workers_for(items: usize, min_items_per_worker: usize) -> usize {
    workers_for_cap(items, min_items_per_worker, max_workers())
}

pub fn workers_for_cap(items: usize, min_items_per_worker: usize, cap: usize) -> usize {
    if IN_POOL_WORKER.with(Cell::get) {
        return 1;
    }
    let limit = cap.min(max_workers()).clamp(1, WORKERS_MAX);
    if items <= 1 || limit <= 1 {
        return 1;
    }
    let divisor = min_items_per_worker.max(1);
    (items / divisor).clamp(1, limit)
}

struct DropQueue {
    items: Mutex<VecDeque<Box<dyn Any + Send>>>,
    cvar: Condvar,
}

fn global_drop_queue() -> &'static Arc<DropQueue> {
    static QUEUE: OnceLock<Arc<DropQueue>> = OnceLock::new();
    QUEUE.get_or_init(|| {
        let queue = Arc::new(DropQueue {
            items: Mutex::new(VecDeque::with_capacity(64)),
            cvar: Condvar::new(),
        });
        let count = max_workers().clamp(1, DEFER_DROP_WORKERS_MAX);
        for idx in 0..count {
            let q = Arc::clone(&queue);
            let spawned = std::thread::Builder::new()
                .name(format!("front-drop-{idx}"))
                .stack_size(WORKER_STACK_BYTES_MAX)
                .spawn(move || {
                    loop {
                        let item = {
                            let mut guard = q.items.lock().unwrap_or_else(|e| e.into_inner());
                            loop {
                                if let Some(it) = guard.pop_front() {
                                    break it;
                                }
                                guard = q.cvar.wait(guard).unwrap_or_else(|e| e.into_inner());
                            }
                        };
                        drop(item);
                    }
                });
            assert!(spawned.is_ok(), "failed to spawn front drop worker");
        }
        queue
    })
}

pub fn defer_drop<T: Send + 'static>(value: T) {
    if max_workers() <= 1 {
        drop(value);
        return;
    }
    let queue = global_drop_queue();
    let boxed: Box<dyn Any + Send> = Box::new(value);
    let mut guard = queue.items.lock().unwrap_or_else(|e| e.into_inner());
    if guard.len() >= DEFER_DROP_QUEUE_MAX {
        drop(guard);
        drop(boxed);
        return;
    }
    guard.push_back(boxed);
    queue.cvar.notify_one();
}

struct FreeMask {
    lo: AtomicU64,
    hi: AtomicU64,
}

impl FreeMask {
    fn new(slot_count: usize) -> Self {
        assert!(slot_count <= WORKERS_MAX);
        let lo_bits = slot_count.min(64);
        let hi_bits = slot_count.saturating_sub(64);
        let lo = if lo_bits == 64 { u64::MAX } else { (1u64 << lo_bits) - 1 };
        let hi = if hi_bits == 64 { u64::MAX } else { (1u64 << hi_bits) - 1 };
        Self {
            lo: AtomicU64::new(lo),
            hi: AtomicU64::new(hi),
        }
    }

    fn claim_word(word: &AtomicU64, want: usize, base: usize, out: &mut [usize], count: &mut usize) {
        while *count < want {
            let avail = word.load(Ordering::Acquire);
            if avail == 0 {
                break;
            }
            let need = want - *count;
            let mut mask = 0u64;
            let mut tmp = avail;
            let mut taken = 0usize;
            while tmp != 0 && taken < need {
                let bit = tmp.trailing_zeros() as usize;
                mask |= 1u64 << bit;
                tmp &= tmp - 1;
                taken += 1;
            }
            if word
                .compare_exchange_weak(avail, avail & !mask, Ordering::AcqRel, Ordering::Acquire)
                .is_ok()
            {
                let mut m = mask;
                while m != 0 {
                    let bit = m.trailing_zeros() as usize;
                    out[*count] = base + bit;
                    *count += 1;
                    m &= m - 1;
                }
                break;
            }
        }
    }

    fn claim(&self, want: usize, out: &mut [usize; WORKERS_MAX]) -> usize {
        let mut count = 0usize;
        Self::claim_word(&self.lo, want, 0, out, &mut count);
        if count < want {
            Self::claim_word(&self.hi, want, 64, out, &mut count);
        }
        count
    }

    #[inline]
    fn release(&self, slot_idx: usize) {
        assert!(slot_idx < WORKERS_MAX);
        if slot_idx < 64 {
            self.lo.fetch_or(1u64 << slot_idx, Ordering::Release);
        } else {
            self.hi.fetch_or(1u64 << (slot_idx - 64), Ordering::Release);
        }
    }
}

struct CallerJob {
    thunk: AtomicPtr<()>,
    ctx: AtomicPtr<()>,
    active_workers: AtomicUsize,
    remaining: AtomicUsize,
    panicked: Mutex<Option<Box<dyn Any + Send>>>,
    done_lock: Mutex<()>,
    done_cvar: Condvar,
}

impl CallerJob {
    fn new() -> Self {
        Self {
            thunk: AtomicPtr::new(std::ptr::null_mut()),
            ctx: AtomicPtr::new(std::ptr::null_mut()),
            active_workers: AtomicUsize::new(1),
            remaining: AtomicUsize::new(0),
            panicked: Mutex::new(None),
            done_lock: Mutex::new(()),
            done_cvar: Condvar::new(),
        }
    }
}

fn take_caller_job() -> Arc<CallerJob> {
    CALLER_JOB.with(|cell| {
        if let Some(arc) = cell.borrow_mut().take()
            && Arc::strong_count(&arc) == 1
        {
            return arc;
        }
        Arc::new(CallerJob::new())
    })
}

fn put_caller_job(job: Arc<CallerJob>) {
    CALLER_JOB.with(|cell| {
        *cell.borrow_mut() = Some(job);
    });
}

struct SlotTask {
    job: Arc<CallerJob>,
    worker_idx: usize,
}

struct WorkerSlot {
    task: Mutex<Option<SlotTask>>,
    cvar: Condvar,
}

struct Pool {
    free: Arc<FreeMask>,
    slots: Vec<Arc<WorkerSlot>>,
}

impl Pool {
    fn new(max_total_workers: usize) -> Self {
        assert!((1..=WORKERS_MAX).contains(&max_total_workers));
        let helpers = max_total_workers.saturating_sub(1);
        let free = Arc::new(FreeMask::new(helpers));
        let mut slots = Vec::with_capacity(helpers);
        for idx in 0..helpers {
            let slot = Arc::new(WorkerSlot {
                task: Mutex::new(None),
                cvar: Condvar::new(),
            });
            let slot_c = Arc::clone(&slot);
            let free_c = Arc::clone(&free);
            let spawned = std::thread::Builder::new()
                .name(format!("front-pool-{}", idx + 1))
                .stack_size(WORKER_STACK_BYTES_MAX)
                .spawn(move || worker_loop(idx, slot_c, free_c));
            assert!(spawned.is_ok(), "failed to spawn front pool worker");
            slots.push(slot);
        }
        Self { free, slots }
    }

    fn run_workers<F>(&self, desired_workers: usize, f: &F)
    where
        F: Fn(usize, usize) + Sync,
    {
        assert!(desired_workers >= 1);
        let total = desired_workers.min(self.slots.len() + 1);
        if total <= 1 || IN_POOL_WORKER.with(Cell::get) {
            f(0, 1);
            return;
        }
        let mut claimed = [0usize; WORKERS_MAX];
        let helpers = self.free.claim(total - 1, &mut claimed);
        if helpers == 0 {
            f(0, 1);
            return;
        }
        let active = helpers + 1;
        assert!(helpers <= self.slots.len());

        fn trampoline<F: Fn(usize, usize) + Sync>(ctx: *const (), worker_idx: usize, active: usize) {
            let func = unsafe { &*(ctx as *const F) };
            func(worker_idx, active);
        }

        let job = take_caller_job();
        let thunk_fn: fn(*const (), usize, usize) = trampoline::<F>;
        job.thunk.store(thunk_fn as *mut (), Ordering::Release);
        job.ctx.store((f as *const F) as *mut (), Ordering::Release);
        job.active_workers.store(active, Ordering::Release);
        job.remaining.store(helpers, Ordering::Release);
        if let Ok(mut p) = job.panicked.lock() {
            *p = None;
        }

        for (i, &slot_idx) in claimed[..helpers].iter().enumerate() {
            let slot = &self.slots[slot_idx];
            let mut g = slot.task.lock().unwrap_or_else(|e| e.into_inner());
            assert!(g.is_none());
            *g = Some(SlotTask {
                job: Arc::clone(&job),
                worker_idx: i + 1,
            });
            slot.cvar.notify_one();
        }

        let self_res = {
            let _guard = InPoolGuard::enter();
            catch_unwind(AssertUnwindSafe(|| f(0, active)))
        };

        for _ in 0..SPIN_ITERS_MAX {
            if job.remaining.load(Ordering::Acquire) == 0 {
                break;
            }
            std::hint::spin_loop();
        }
        if job.remaining.load(Ordering::Acquire) > 0 {
            let mut dg = job.done_lock.lock().unwrap_or_else(|e| e.into_inner());
            while job.remaining.load(Ordering::Acquire) > 0 {
                dg = job.done_cvar.wait(dg).unwrap_or_else(|e| e.into_inner());
            }
        }
        job.thunk.store(std::ptr::null_mut(), Ordering::Release);
        job.ctx.store(std::ptr::null_mut(), Ordering::Release);

        let worker_panic = job.panicked.lock().unwrap_or_else(|e| e.into_inner()).take();
        put_caller_job(job);
        if let Err(payload) = self_res {
            resume_unwind(payload);
        }
        if let Some(payload) = worker_panic {
            resume_unwind(payload);
        }
    }
}

fn worker_loop(slot_idx: usize, slot: Arc<WorkerSlot>, free: Arc<FreeMask>) {
    IN_POOL_WORKER.with(|c| c.set(true));
    loop {
        let task = {
            let mut g = slot.task.lock().unwrap_or_else(|e| e.into_inner());
            loop {
                if let Some(t) = g.take() {
                    break t;
                }
                g = slot.cvar.wait(g).unwrap_or_else(|e| e.into_inner());
            }
        };
        let job = task.job;
        let worker_idx = task.worker_idx;
        let thunk_ptr = job.thunk.load(Ordering::Acquire);
        let ctx_ptr = job.ctx.load(Ordering::Acquire);
        let active = job.active_workers.load(Ordering::Acquire);
        assert!(!thunk_ptr.is_null());
        let res = catch_unwind(AssertUnwindSafe(|| {
            let thunk: fn(*const (), usize, usize) = unsafe { std::mem::transmute(thunk_ptr) };
            thunk(ctx_ptr, worker_idx, active);
        }));
        if let Err(payload) = res {
            let mut p = job.panicked.lock().unwrap_or_else(|e| e.into_inner());
            if p.is_none() {
                *p = Some(payload);
            }
        }
        free.release(slot_idx);
        if job.remaining.fetch_sub(1, Ordering::AcqRel) == 1 {
            let _dg = job.done_lock.lock().unwrap_or_else(|e| e.into_inner());
            job.done_cvar.notify_one();
        }
        drop(job);
    }
}

fn global_pool() -> &'static Pool {
    static POOL: OnceLock<Pool> = OnceLock::new();
    POOL.get_or_init(|| Pool::new(max_workers()))
}

pub fn run_workers<F>(desired_workers: usize, f: F)
where
    F: Fn(usize, usize) + Sync,
{
    let workers = desired_workers.clamp(1, max_workers());
    if workers <= 1 || IN_POOL_WORKER.with(Cell::get) {
        f(0, 1);
        return;
    }
    global_pool().run_workers(workers, &f);
}

pub fn run_workers_mut<T: Send, F>(slots: &mut [T], f: F)
where
    F: Fn(usize, &mut T) + Sync,
{
    let count = slots.len();
    if count == 0 {
        return;
    }
    if count == 1 || max_workers() <= 1 || IN_POOL_WORKER.with(Cell::get) {
        for (i, slot) in slots.iter_mut().enumerate() {
            f(i, slot);
        }
        return;
    }
    struct SyncPtr<T>(*mut T);
    unsafe impl<T: Send> Sync for SyncPtr<T> {}
    impl<T> SyncPtr<T> {
        #[inline]
        fn get(&self) -> *mut T {
            self.0
        }
    }
    let ptr = SyncPtr(slots.as_mut_ptr());
    run_workers(count, |wi, active| {
        if active == count {
            let item = unsafe { &mut *ptr.get().add(wi) };
            f(wi, item);
        } else {
            let mut idx = wi;
            while idx < count {
                let item = unsafe { &mut *ptr.get().add(idx) };
                f(idx, item);
                idx += active;
            }
        }
    });
}

pub fn par_for_lpt<F>(len: usize, min_items_per_worker: usize, f: F)
where
    F: Fn(usize) + Sync,
{
    par_for_lpt_cap(len, min_items_per_worker, max_workers(), f);
}

pub fn par_for_lpt_cap<F>(len: usize, min_items_per_worker: usize, cap: usize, f: F)
where
    F: Fn(usize) + Sync,
{
    if len == 0 {
        return;
    }
    let workers = workers_for_cap(len, min_items_per_worker, cap);
    if workers <= 1 {
        for i in 0..len {
            f(i);
        }
        return;
    }
    let next = AtomicUsize::new(0);
    run_workers(workers, |_, _| {
        loop {
            let idx = next.fetch_add(1, Ordering::Relaxed);
            if idx >= len {
                break;
            }
            f(idx);
        }
    });
}
