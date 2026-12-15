use std::mem::MaybeUninit;
use std::panic::{AssertUnwindSafe, catch_unwind, resume_unwind};
use std::sync::atomic::{AtomicBool, AtomicPtr, AtomicUsize, Ordering};
use std::sync::{Condvar, Mutex, OnceLock};

const MAX_WORKERS: usize = 256;
const INPUT_BYTES_PER_THREAD: u64 = 512 << 10;
const WORKER_SPIN_ITERS: usize = 192;
const MAIN_SPIN_ITERS: usize = 192;

static REQUESTED: AtomicUsize = AtomicUsize::new(0);
static AVAIL: OnceLock<usize> = OnceLock::new();
static POOL: OnceLock<&'static Pool> = OnceLock::new();

fn env_max_threads() -> Option<usize> {
    std::env::var("NANORUST_MAX_THREADS")
        .ok()
        .and_then(|value| value.trim().parse::<usize>().ok())
        .filter(|&count| count > 0)
}

fn avail_threads() -> usize {
    *AVAIL.get_or_init(|| {
        let hw = std::thread::available_parallelism().map(usize::from).unwrap_or(1);
        let cap = env_max_threads().unwrap_or(MAX_WORKERS).min(MAX_WORKERS);
        hw.min(cap).clamp(1, MAX_WORKERS)
    })
}

pub fn set_threads(count: Option<usize>) {
    REQUESTED.store(count.unwrap_or(0), Ordering::Relaxed);
}

pub fn limit_to_work(input_bytes: u64) {
    let cap = (input_bytes / INPUT_BYTES_PER_THREAD).max(1) as usize;
    let current = REQUESTED.load(Ordering::Relaxed);
    if current == 0 && cap < avail_threads() {
        REQUESTED.store(cap, Ordering::Relaxed);
    }
}

pub fn threads() -> usize {
    let avail = avail_threads();
    match REQUESTED.load(Ordering::Relaxed) {
        0 => avail,
        requested => requested.min(avail).max(1),
    }
}

fn lpt_order(weights: &[u64]) -> Vec<usize> {
    let mut order: Vec<usize> = (0..weights.len()).collect();
    order.sort_unstable_by(|&a, &b| weights[b].cmp(&weights[a]).then_with(|| a.cmp(&b)));
    order
}

struct SendMutPtr<T>(*mut T);

unsafe impl<T: Send> Send for SendMutPtr<T> {}
unsafe impl<T: Send> Sync for SendMutPtr<T> {}

impl<T> Clone for SendMutPtr<T> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<T> Copy for SendMutPtr<T> {}

impl<T> SendMutPtr<T> {
    #[inline]
    unsafe fn at(self, index: usize) -> *mut T {
        unsafe { self.0.add(index) }
    }
}

#[repr(align(128))]
struct PaddedAtomicUsize(AtomicUsize);

#[repr(align(128))]
struct Job {
    func: fn(*const (), usize, usize),
    ctx: *const (),
    count: usize,
    chunk: usize,
    next: PaddedAtomicUsize,
    panic: Mutex<Option<Box<dyn std::any::Any + Send>>>,
}

unsafe impl Sync for Job {}

#[repr(align(128))]
struct WorkerSlot {
    job: AtomicPtr<Job>,
    generation: AtomicUsize,
    parked: AtomicBool,
    mutex: Mutex<()>,
    wake: Condvar,
}

struct Pool {
    run_lock: Mutex<()>,
    slots: Vec<WorkerSlot>,
    pending: PaddedAtomicUsize,
    main_parked: AtomicBool,
    done_mutex: Mutex<()>,
    done_cv: Condvar,
}

fn pool() -> &'static Pool {
    POOL.get_or_init(|| {
        let bg = avail_threads().saturating_sub(1);
        let mut slots = Vec::with_capacity(bg);
        for _ in 0..bg {
            slots.push(WorkerSlot {
                job: AtomicPtr::new(std::ptr::null_mut()),
                generation: AtomicUsize::new(0),
                parked: AtomicBool::new(false),
                mutex: Mutex::new(()),
                wake: Condvar::new(),
            });
        }
        let leaked: &'static Pool = Box::leak(Box::new(Pool {
            run_lock: Mutex::new(()),
            slots,
            pending: PaddedAtomicUsize(AtomicUsize::new(0)),
            main_parked: AtomicBool::new(false),
            done_mutex: Mutex::new(()),
            done_cv: Condvar::new(),
        }));
        for index in 0..bg {
            let _ = std::thread::Builder::new()
                .name(format!("link-w{index}"))
                .spawn(move || worker_loop(leaked, index));
        }
        leaked
    })
}

fn worker_loop(pool: &'static Pool, index: usize) {
    let slot = &pool.slots[index];
    let mut seen_gen = 0usize;
    loop {
        let mut cur = slot.generation.load(Ordering::Acquire);
        if cur == seen_gen {
            for _ in 0..WORKER_SPIN_ITERS {
                std::hint::spin_loop();
                cur = slot.generation.load(Ordering::Acquire);
                if cur != seen_gen {
                    break;
                }
            }
        }
        while cur == seen_gen {
            slot.parked.store(true, Ordering::SeqCst);
            cur = slot.generation.load(Ordering::SeqCst);
            if cur != seen_gen {
                slot.parked.store(false, Ordering::Relaxed);
                break;
            }
            let guard = slot.mutex.lock().expect("pool slot lock");
            cur = slot.generation.load(Ordering::Acquire);
            if cur == seen_gen {
                drop(slot.wake.wait(guard).expect("pool slot wait"));
            }
            slot.parked.store(false, Ordering::Relaxed);
            cur = slot.generation.load(Ordering::Acquire);
        }
        seen_gen = cur;
        let job_ptr = slot.job.load(Ordering::Acquire);
        if !job_ptr.is_null() {
            let job = unsafe { &*job_ptr };
            let res = catch_unwind(AssertUnwindSafe(|| drain(job)));
            if let Err(payload) = res {
                let mut lock = job.panic.lock().expect("job panic lock");
                if lock.is_none() {
                    *lock = Some(payload);
                }
            }
            if pool.pending.0.fetch_sub(1, Ordering::SeqCst) == 1 && pool.main_parked.load(Ordering::SeqCst) {
                let _guard = pool.done_mutex.lock().expect("pool done lock");
                pool.done_cv.notify_one();
            }
        }
    }
}

#[inline]
fn drain(job: &Job) {
    let func = job.func;
    let ctx = job.ctx;
    let count = job.count;
    let chunk = job.chunk;
    loop {
        let start = job.next.0.fetch_add(chunk, Ordering::Relaxed);
        if start >= count {
            break;
        }
        let end = (start + chunk).min(count);
        func(ctx, start, end);
    }
}

pub fn map<T: Send>(count: usize, f: impl Fn(usize) -> T + Sync) -> Vec<T> {
    map_limited(count, threads(), f)
}

pub fn map_unit<T: Send>(count: usize, f: impl Fn(usize) -> T + Sync) -> Vec<T> {
    map_work_steal(count, f)
}

pub fn map_work_steal<T: Send>(count: usize, f: impl Fn(usize) -> T + Sync) -> Vec<T> {
    let workers = threads().min(count);
    if count <= 1 || workers <= 1 {
        return (0..count).map(f).collect();
    }
    let mut out: Vec<MaybeUninit<T>> = Vec::with_capacity(count);
    unsafe {
        out.set_len(count);
    }
    let ptr = SendMutPtr(out.as_mut_ptr());
    run_indexed_chunked(workers, count, 1, |start, end| {
        for index in start..end {
            let value = f(index);
            unsafe {
                (*ptr.at(index)).write(value);
            }
        }
    });
    let raw = out.as_mut_ptr() as *mut T;
    let cap = out.capacity();
    std::mem::forget(out);
    unsafe { Vec::from_raw_parts(raw, count, cap) }
}

pub fn map_work_steal_lpt<T: Send>(weights: &[u64], f: impl Fn(usize) -> T + Sync) -> Vec<T> {
    let count = weights.len();
    let workers = threads().min(count);
    if count <= 1 || workers <= 1 {
        return (0..count).map(f).collect();
    }
    if count <= workers {
        return map_work_steal(count, f);
    }
    let order = lpt_order(weights);
    let mut out: Vec<MaybeUninit<T>> = Vec::with_capacity(count);
    unsafe {
        out.set_len(count);
    }
    let ptr = SendMutPtr(out.as_mut_ptr());
    run_indexed_chunked(workers, count, 1, |start, end| {
        for &index in &order[start..end] {
            let value = f(index);
            unsafe {
                (*ptr.at(index)).write(value);
            }
        }
    });
    let raw = out.as_mut_ptr() as *mut T;
    let cap = out.capacity();
    std::mem::forget(out);
    unsafe { Vec::from_raw_parts(raw, count, cap) }
}

pub fn map_limited<T: Send>(count: usize, max_threads: usize, f: impl Fn(usize) -> T + Sync) -> Vec<T> {
    let workers = threads().min(max_threads).min(count);
    if count <= 1 || workers <= 1 {
        return (0..count).map(f).collect();
    }
    let mut out: Vec<MaybeUninit<T>> = Vec::with_capacity(count);
    unsafe {
        out.set_len(count);
    }
    let ptr = SendMutPtr(out.as_mut_ptr());
    let chunk = (count / (workers * 4)).max(1);
    run_indexed_chunked(workers, count, chunk, |start, end| {
        for index in start..end {
            let value = f(index);
            unsafe {
                (*ptr.at(index)).write(value);
            }
        }
    });
    let raw = out.as_mut_ptr() as *mut T;
    let cap = out.capacity();
    std::mem::forget(out);
    unsafe { Vec::from_raw_parts(raw, count, cap) }
}

pub fn for_each(count: usize, f: impl Fn(usize) + Sync) {
    for_each_limited(count, threads(), f);
}

pub fn for_each_work_steal(count: usize, f: impl Fn(usize) + Sync) {
    let workers = threads().min(count);
    if count <= 1 || workers <= 1 {
        for index in 0..count {
            f(index);
        }
        return;
    }
    run_indexed_chunked(workers, count, 1, |start, end| {
        for index in start..end {
            f(index);
        }
    });
}

pub fn for_each_work_steal_lpt(weights: &[u64], f: impl Fn(usize) + Sync) {
    let count = weights.len();
    let workers = threads().min(count);
    if count <= 1 || workers <= 1 {
        for index in 0..count {
            f(index);
        }
        return;
    }
    if count <= workers {
        for_each_work_steal(count, f);
        return;
    }
    let order = lpt_order(weights);
    run_indexed_chunked(workers, count, 1, |start, end| {
        for &index in &order[start..end] {
            f(index);
        }
    });
}

pub fn for_each_limited(count: usize, max_threads: usize, f: impl Fn(usize) + Sync) {
    let workers = threads().min(max_threads).min(count);
    if count <= 1 || workers <= 1 {
        for index in 0..count {
            f(index);
        }
        return;
    }
    let chunk = (count / (workers * 4)).max(1);
    run_indexed_chunked(workers, count, chunk, |start, end| {
        for index in start..end {
            f(index);
        }
    });
}

pub fn for_each_mut<T: Send>(items: &mut [T], f: impl Fn(usize, &mut T) + Sync) {
    for_each_mut_limited(items, threads(), f);
}

pub fn for_each_mut_work_steal<T: Send>(items: &mut [T], f: impl Fn(usize, &mut T) + Sync) {
    let count = items.len();
    let workers = threads().min(count);
    if count <= 1 || workers <= 1 {
        for (index, item) in items.iter_mut().enumerate() {
            f(index, item);
        }
        return;
    }
    let ptr = SendMutPtr(items.as_mut_ptr());
    run_indexed_chunked(workers, count, 1, |start, end| {
        for index in start..end {
            unsafe {
                f(index, &mut *ptr.at(index));
            }
        }
    });
}

pub fn for_each_mut_work_steal_lpt<T: Send>(items: &mut [T], weights: &[u64], f: impl Fn(usize, &mut T) + Sync) {
    let count = items.len();
    assert_eq!(count, weights.len());
    let workers = threads().min(count);
    if count <= 1 || workers <= 1 {
        for (index, item) in items.iter_mut().enumerate() {
            f(index, item);
        }
        return;
    }
    if count <= workers {
        for_each_mut_work_steal(items, f);
        return;
    }
    let order = lpt_order(weights);
    let ptr = SendMutPtr(items.as_mut_ptr());
    run_indexed_chunked(workers, count, 1, |start, end| {
        for &index in &order[start..end] {
            unsafe {
                f(index, &mut *ptr.at(index));
            }
        }
    });
}

pub fn for_each_mut_limited<T: Send>(items: &mut [T], max_threads: usize, f: impl Fn(usize, &mut T) + Sync) {
    let count = items.len();
    let workers = threads().min(max_threads).min(count);
    if count <= 1 || workers <= 1 {
        for (index, item) in items.iter_mut().enumerate() {
            f(index, item);
        }
        return;
    }
    let ptr = SendMutPtr(items.as_mut_ptr());
    let chunk = (count / (workers * 4)).max(1);
    run_indexed_chunked(workers, count, chunk, |start, end| {
        for index in start..end {
            unsafe {
                f(index, &mut *ptr.at(index));
            }
        }
    });
}

fn run_indexed_chunked<F: Fn(usize, usize) + Sync>(workers: usize, count: usize, chunk: usize, f: F) {
    fn invoke<F: Fn(usize, usize) + Sync>(ctx: *const (), start: usize, end: usize) {
        let func = unsafe { &*(ctx as *const F) };
        func(start, end);
    }
    let pool = pool();
    let Ok(_run_guard) = pool.run_lock.try_lock() else {
        f(0, count);
        return;
    };
    let active_bg = workers.saturating_sub(1).min(pool.slots.len());
    if active_bg == 0 {
        f(0, count);
        return;
    }
    let job = Job {
        func: invoke::<F>,
        ctx: (&f as *const F) as *const (),
        count,
        chunk: chunk.max(1),
        next: PaddedAtomicUsize(AtomicUsize::new(0)),
        panic: Mutex::new(None),
    };
    pool.pending.0.store(active_bg, Ordering::Release);
    let job_ptr = &job as *const Job as *mut Job;
    for slot in &pool.slots[..active_bg] {
        slot.job.store(job_ptr, Ordering::Relaxed);
        slot.generation.fetch_add(1, Ordering::SeqCst);
        if slot.parked.load(Ordering::SeqCst) {
            let _lock = slot.mutex.lock().expect("pool wake lock");
            slot.wake.notify_one();
        }
    }
    let main_res = catch_unwind(AssertUnwindSafe(|| drain(&job)));
    for _ in 0..MAIN_SPIN_ITERS {
        if pool.pending.0.load(Ordering::Acquire) == 0 {
            break;
        }
        std::hint::spin_loop();
    }
    while pool.pending.0.load(Ordering::Acquire) != 0 {
        pool.main_parked.store(true, Ordering::SeqCst);
        if pool.pending.0.load(Ordering::SeqCst) == 0 {
            pool.main_parked.store(false, Ordering::Relaxed);
            break;
        }
        let guard = pool.done_mutex.lock().expect("pool done lock");
        if pool.pending.0.load(Ordering::Acquire) != 0 {
            drop(pool.done_cv.wait(guard).expect("pool done wait"));
        }
        pool.main_parked.store(false, Ordering::Relaxed);
    }
    for slot in &pool.slots[..active_bg] {
        slot.job.store(std::ptr::null_mut(), Ordering::Relaxed);
    }
    if let Err(payload) = main_res {
        resume_unwind(payload);
    }
    if let Some(payload) = job.panic.into_inner().expect("job panic") {
        resume_unwind(payload);
    }
}
