use crate::check::CheckScratch;
use crate::lower::LowerScratch;
use nanorust_ir::VerifyScratch;
use std::any::Any;
use std::cell::{Cell, RefCell};
use std::panic::{AssertUnwindSafe, catch_unwind, resume_unwind};
use std::sync::atomic::{AtomicPtr, AtomicU64, AtomicUsize, Ordering};
use std::sync::{Arc, Condvar, Mutex, OnceLock};

pub const WORKERS_MAX: usize = 128;
pub const WORKER_STACK_BYTES_MAX: usize = 16 * 1024 * 1024;
pub const SPIN_ITERS_MAX: usize = 64;
pub const MIN_ITEMS_PER_WORKER_PARSE: usize = 2;
pub const MIN_ITEMS_PER_WORKER_CHECK: usize = 8;
pub const MIN_ITEMS_PER_WORKER_LOWER: usize = 8;
pub const MIN_ITEMS_PER_WORKER_MONO: usize = 2;
pub const MIN_ITEMS_PER_WORKER_VERIFY: usize = 16;
pub const MIN_ITEMS_PER_WORKER_GRAPH: usize = 1;

#[derive(Default)]
struct WorkerScratch {
    check: CheckScratch,
    lower: LowerScratch,
    verify: VerifyScratch,
}

thread_local! {
    static IN_POOL_WORKER: Cell<bool> = const { Cell::new(false) };
    static WORKER_SCRATCH: RefCell<WorkerScratch> = RefCell::new(WorkerScratch::default());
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

struct WorkerSlot {
    gate: Mutex<u64>,
    cvar: Condvar,
}

struct SharedJob {
    thunk: AtomicPtr<()>,
    ctx: AtomicPtr<()>,
    active_workers: AtomicUsize,
    epoch: AtomicU64,
    remaining: AtomicUsize,
    panicked: Mutex<Option<Box<dyn Any + Send>>>,
    done_lock: Mutex<()>,
    done_cvar: Condvar,
}

struct Pool {
    dispatch_lock: Mutex<()>,
    shared: Arc<SharedJob>,
    slots: Vec<Arc<WorkerSlot>>,
}

impl Pool {
    fn new(max_total_workers: usize) -> Self {
        assert!((1..=WORKERS_MAX).contains(&max_total_workers));
        let helpers = max_total_workers.saturating_sub(1);
        let shared = Arc::new(SharedJob {
            thunk: AtomicPtr::new(std::ptr::null_mut()),
            ctx: AtomicPtr::new(std::ptr::null_mut()),
            active_workers: AtomicUsize::new(1),
            epoch: AtomicU64::new(0),
            remaining: AtomicUsize::new(0),
            panicked: Mutex::new(None),
            done_lock: Mutex::new(()),
            done_cvar: Condvar::new(),
        });
        let mut slots = Vec::with_capacity(helpers);
        for idx in 0..helpers {
            let slot = Arc::new(WorkerSlot {
                gate: Mutex::new(0),
                cvar: Condvar::new(),
            });
            let slot_c = Arc::clone(&slot);
            let shared_c = Arc::clone(&shared);
            let worker_idx = idx + 1;
            let spawned = std::thread::Builder::new()
                .name(format!("front-pool-{worker_idx}"))
                .stack_size(WORKER_STACK_BYTES_MAX)
                .spawn(move || worker_loop(worker_idx, slot_c, shared_c));
            assert!(spawned.is_ok(), "failed to spawn front pool worker");
            slots.push(slot);
        }
        Self {
            dispatch_lock: Mutex::new(()),
            shared,
            slots,
        }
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
        let Ok(_dispatch_guard) = self.dispatch_lock.try_lock() else {
            f(0, 1);
            return;
        };
        let helpers = total - 1;
        assert!(helpers <= self.slots.len());

        fn trampoline<F: Fn(usize, usize) + Sync>(ctx: *const (), worker_idx: usize, active: usize) {
            let func = unsafe { &*(ctx as *const F) };
            func(worker_idx, active);
        }

        let thunk_fn: fn(*const (), usize, usize) = trampoline::<F>;
        self.shared.thunk.store(thunk_fn as *mut (), Ordering::Release);
        self.shared.ctx.store((f as *const F) as *mut (), Ordering::Release);
        self.shared.active_workers.store(total, Ordering::Release);
        self.shared.remaining.store(helpers, Ordering::Release);
        if let Ok(mut p) = self.shared.panicked.lock() {
            *p = None;
        }
        let new_epoch = self.shared.epoch.fetch_add(1, Ordering::AcqRel) + 1;
        for slot in &self.slots[..helpers] {
            let mut g = slot.gate.lock().unwrap_or_else(|e| e.into_inner());
            *g = new_epoch;
            slot.cvar.notify_one();
        }

        let self_res = {
            let _guard = InPoolGuard::enter();
            catch_unwind(AssertUnwindSafe(|| f(0, total)))
        };

        for _ in 0..SPIN_ITERS_MAX {
            if self.shared.remaining.load(Ordering::Acquire) == 0 {
                break;
            }
            std::hint::spin_loop();
        }
        if self.shared.remaining.load(Ordering::Acquire) > 0 {
            let mut dg = self.shared.done_lock.lock().unwrap_or_else(|e| e.into_inner());
            while self.shared.remaining.load(Ordering::Acquire) > 0 {
                dg = self.shared.done_cvar.wait(dg).unwrap_or_else(|e| e.into_inner());
            }
        }
        self.shared.thunk.store(std::ptr::null_mut(), Ordering::Release);
        self.shared.ctx.store(std::ptr::null_mut(), Ordering::Release);

        let worker_panic = self.shared.panicked.lock().unwrap_or_else(|e| e.into_inner()).take();
        if let Err(payload) = self_res {
            resume_unwind(payload);
        }
        if let Some(payload) = worker_panic {
            resume_unwind(payload);
        }
    }
}

fn worker_loop(worker_idx: usize, slot: Arc<WorkerSlot>, shared: Arc<SharedJob>) {
    IN_POOL_WORKER.with(|c| c.set(true));
    let mut seen_epoch = 0u64;
    loop {
        {
            let mut g = slot.gate.lock().unwrap_or_else(|e| e.into_inner());
            while *g == seen_epoch {
                g = slot.cvar.wait(g).unwrap_or_else(|e| e.into_inner());
            }
            seen_epoch = *g;
        }
        let thunk_ptr = shared.thunk.load(Ordering::Acquire);
        let ctx_ptr = shared.ctx.load(Ordering::Acquire);
        let active = shared.active_workers.load(Ordering::Acquire);
        assert!(!thunk_ptr.is_null());
        let res = catch_unwind(AssertUnwindSafe(|| {
            let thunk: fn(*const (), usize, usize) = unsafe { std::mem::transmute(thunk_ptr) };
            thunk(ctx_ptr, worker_idx, active);
        }));
        if let Err(payload) = res {
            let mut p = shared.panicked.lock().unwrap_or_else(|e| e.into_inner());
            if p.is_none() {
                *p = Some(payload);
            }
        }
        if shared.remaining.fetch_sub(1, Ordering::AcqRel) == 1 {
            let _dg = shared.done_lock.lock().unwrap_or_else(|e| e.into_inner());
            shared.done_cvar.notify_one();
        }
        crate::program::gc_retired_lower_sessions_fast();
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
