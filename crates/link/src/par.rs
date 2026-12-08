use std::any::Any;
use std::mem::MaybeUninit;
use std::panic::{AssertUnwindSafe, catch_unwind, resume_unwind};
use std::ptr;
use std::sync::atomic::{AtomicBool, AtomicPtr, AtomicUsize, Ordering};
use std::sync::{Condvar, Mutex, OnceLock};

pub const THREADS_MAX: usize = 128;

pub const INPUT_BYTES_PER_THREAD: u64 = 512 << 10;

const SPIN_ITERS: usize = 1024;

static LIMIT: AtomicUsize = AtomicUsize::new(THREADS_MAX);
static USER_LIMIT: AtomicUsize = AtomicUsize::new(THREADS_MAX);
static AVAIL: OnceLock<usize> = OnceLock::new();

pub fn set_threads(limit: Option<usize>) {
    let value = limit.map_or(THREADS_MAX, |count| count.clamp(1, THREADS_MAX));
    USER_LIMIT.store(value, Ordering::Relaxed);
    LIMIT.store(THREADS_MAX, Ordering::Relaxed);
}

pub fn limit_to_work(input_bytes: u64) {
    let wanted = (input_bytes / INPUT_BYTES_PER_THREAD).clamp(1, THREADS_MAX as u64) as usize;
    LIMIT.store(wanted, Ordering::Relaxed);
}

pub fn threads() -> usize {
    let avail = *AVAIL.get_or_init(|| std::thread::available_parallelism().map_or(1, |count| count.get()));
    avail
        .min(THREADS_MAX)
        .min(LIMIT.load(Ordering::Relaxed))
        .min(USER_LIMIT.load(Ordering::Relaxed))
}

struct SyncPtr<T>(*mut T);

impl<T> SyncPtr<T> {
    fn at(&self, index: usize) -> *mut T {
        unsafe { self.0.add(index) }
    }
}

unsafe impl<T: Send> Sync for SyncPtr<T> {}
unsafe impl<T: Send> Send for SyncPtr<T> {}

struct Job {
    run: unsafe fn(*const (), usize),
    ctx: *const (),
    count: usize,
    chunk: usize,
    next: AtomicUsize,
    pending: AtomicUsize,
    panic: Mutex<Option<Box<dyn Any + Send>>>,
}

unsafe impl Sync for Job {}

#[repr(align(64))]
struct WorkerSlot {
    generation: AtomicUsize,
    job: AtomicPtr<Job>,
    parked: AtomicBool,
    mutex: Mutex<()>,
    wake: Condvar,
}

impl WorkerSlot {
    fn new() -> WorkerSlot {
        WorkerSlot {
            generation: AtomicUsize::new(0),
            job: AtomicPtr::new(ptr::null_mut()),
            parked: AtomicBool::new(false),
            mutex: Mutex::new(()),
            wake: Condvar::new(),
        }
    }
}

struct Pool {
    busy: Mutex<()>,
    spawned: AtomicUsize,
    slots: &'static [WorkerSlot],
}

static POOL: OnceLock<Pool> = OnceLock::new();

fn worker_loop(slot: &'static WorkerSlot) {
    let mut seen = 0usize;
    loop {
        let mut current = slot.generation.load(Ordering::Acquire);
        if current == seen {
            for _ in 0..SPIN_ITERS {
                std::hint::spin_loop();
                current = slot.generation.load(Ordering::Acquire);
                if current != seen {
                    break;
                }
            }
        }
        if current == seen {
            let mut guard = slot.mutex.lock().expect("pool worker lock");
            slot.parked.store(true, Ordering::SeqCst);
            loop {
                current = slot.generation.load(Ordering::SeqCst);
                if current != seen {
                    break;
                }
                guard = slot.wake.wait(guard).expect("pool worker wait");
            }
            slot.parked.store(false, Ordering::Relaxed);
        }
        seen = current;
        let job = unsafe { &*slot.job.load(Ordering::Relaxed) };
        let outcome = catch_unwind(AssertUnwindSafe(|| {
            let chunk = job.chunk;
            loop {
                let start = job.next.fetch_add(chunk, Ordering::Relaxed);
                if start >= job.count {
                    break;
                }
                let end = (start + chunk).min(job.count);
                for index in start..end {
                    unsafe { (job.run)(job.ctx, index) };
                }
            }
        }));
        if let Err(payload) = outcome {
            let mut slot = job.panic.lock().expect("pool panic lock");
            if slot.is_none() {
                *slot = Some(payload);
            }
        }
        job.pending.fetch_sub(1, Ordering::Release);
    }
}

fn pool() -> &'static Pool {
    POOL.get_or_init(|| {
        let max_workers = std::thread::available_parallelism()
            .map_or(1, |count| count.get())
            .min(THREADS_MAX)
            .saturating_sub(1);
        let slots: Box<[WorkerSlot]> = (0..max_workers).map(|_| WorkerSlot::new()).collect();
        Pool {
            busy: Mutex::new(()),
            spawned: AtomicUsize::new(0),
            slots: Box::leak(slots),
        }
    })
}

fn ensure_spawned(pool: &'static Pool, count: usize) {
    let mut have = pool.spawned.load(Ordering::Relaxed);
    while have < count {
        let slot = &pool.slots[have];
        if std::thread::Builder::new()
            .name("nanorust-ld-w".to_string())
            .spawn(move || worker_loop(slot))
            .is_err()
        {
            break;
        }
        have += 1;
    }
    pool.spawned.store(have, Ordering::Relaxed);
}

fn run_scoped<F: Fn(usize) + Sync>(workers: usize, count: usize, work: &F) {
    let next = AtomicUsize::new(0);
    std::thread::scope(|scope| {
        for _ in 0..workers {
            scope.spawn(|| {
                loop {
                    let index = next.fetch_add(1, Ordering::Relaxed);
                    if index >= count {
                        break;
                    }
                    work(index);
                }
            });
        }
    });
}

fn run_indexed<F: Fn(usize) + Sync>(workers: usize, count: usize, work: F) {
    let chunk = (count / (workers.max(1) * 8)).clamp(1, 1024);
    run_indexed_chunked(workers, count, chunk, work);
}

fn run_indexed_chunked<F: Fn(usize) + Sync>(workers: usize, count: usize, chunk: usize, work: F) {
    if count == 0 {
        return;
    }
    let workers = workers.min(count);
    if workers <= 1 {
        for index in 0..count {
            work(index);
        }
        return;
    }
    let pool = pool();
    let Ok(_guard) = pool.busy.try_lock() else {
        run_scoped(workers, count, &work);
        return;
    };
    let wanted_bg = (workers - 1).min(pool.slots.len());
    ensure_spawned(pool, wanted_bg);
    let bg = wanted_bg.min(pool.spawned.load(Ordering::Relaxed));
    if bg == 0 {
        for index in 0..count {
            work(index);
        }
        return;
    }
    unsafe fn trampoline<F: Fn(usize) + Sync>(ctx: *const (), index: usize) {
        let work = unsafe { &*(ctx as *const F) };
        work(index);
    }
    let chunk = chunk.max(1);
    let active_bg = count.div_ceil(chunk).saturating_sub(1).min(bg);
    let job = Job {
        run: trampoline::<F>,
        ctx: (&work as *const F) as *const (),
        count,
        chunk,
        next: AtomicUsize::new(0),
        pending: AtomicUsize::new(active_bg),
        panic: Mutex::new(None),
    };
    let job_ptr = (&job as *const Job) as *mut Job;
    for slot in &pool.slots[..active_bg] {
        slot.job.store(job_ptr, Ordering::Relaxed);
        slot.generation.fetch_add(1, Ordering::SeqCst);
        if slot.parked.load(Ordering::SeqCst) {
            let _lock = slot.mutex.lock().expect("pool wake lock");
            slot.wake.notify_one();
        }
    }
    let local = catch_unwind(AssertUnwindSafe(|| {
        let chunk = job.chunk;
        loop {
            let start = job.next.fetch_add(chunk, Ordering::Relaxed);
            if start >= count {
                break;
            }
            let end = (start + chunk).min(count);
            for index in start..end {
                work(index);
            }
        }
    }));
    let mut spins = 0usize;
    while job.pending.load(Ordering::Acquire) != 0 {
        if spins < SPIN_ITERS {
            std::hint::spin_loop();
            spins += 1;
        } else {
            std::thread::yield_now();
        }
    }
    for slot in &pool.slots[..active_bg] {
        slot.job.store(ptr::null_mut(), Ordering::Relaxed);
    }
    drop(_guard);
    if let Err(payload) = local {
        resume_unwind(payload);
    }
    if let Some(payload) = job.panic.into_inner().expect("pool panic lock") {
        resume_unwind(payload);
    }
}

pub fn map_limited<T: Send, F: Fn(usize) -> T + Sync>(count: usize, max_workers: usize, work: F) -> Vec<T> {
    if count == 0 {
        return Vec::new();
    }
    let workers = threads().min(max_workers).min(count);
    if workers <= 1 {
        return (0..count).map(work).collect();
    }
    let mut out: Vec<MaybeUninit<T>> = Vec::with_capacity(count);
    out.resize_with(count, MaybeUninit::uninit);
    let ptr = SyncPtr(out.as_mut_ptr());
    run_indexed(workers, count, |index| {
        let value = work(index);
        unsafe {
            ptr.at(index).write(MaybeUninit::new(value));
        }
    });
    let raw = out.as_mut_ptr() as *mut T;
    let capacity = out.capacity();
    std::mem::forget(out);
    unsafe { Vec::from_raw_parts(raw, count, capacity) }
}

pub fn map<T: Send + Sync, F: Fn(usize) -> T + Sync>(count: usize, work: F) -> Vec<T> {
    map_limited(count, THREADS_MAX, work)
}

pub fn map_unit<T: Send, F: Fn(usize) -> T + Sync>(count: usize, work: F) -> Vec<T> {
    if count == 0 {
        return Vec::new();
    }
    let workers = threads().min(count);
    if workers <= 1 {
        return (0..count).map(work).collect();
    }
    let mut out: Vec<MaybeUninit<T>> = Vec::with_capacity(count);
    out.resize_with(count, MaybeUninit::uninit);
    let ptr = SyncPtr(out.as_mut_ptr());
    run_indexed_chunked(workers, count, 1, |index| {
        let value = work(index);
        unsafe {
            ptr.at(index).write(MaybeUninit::new(value));
        }
    });
    let raw = out.as_mut_ptr() as *mut T;
    let capacity = out.capacity();
    std::mem::forget(out);
    unsafe { Vec::from_raw_parts(raw, count, capacity) }
}

pub fn for_each_mut<T: Send, F: Fn(usize, &mut T) + Sync>(items: &mut [T], work: F) {
    let count = items.len();
    if count == 0 {
        return;
    }
    let workers = threads().min(count);
    if workers <= 1 {
        for (index, item) in items.iter_mut().enumerate() {
            work(index, item);
        }
        return;
    }
    let ptr = SyncPtr(items.as_mut_ptr());
    run_indexed(workers, count, |index| {
        let item = unsafe { &mut *ptr.at(index) };
        work(index, item);
    });
}

pub fn for_each_mut_unit<T: Send, F: Fn(usize, &mut T) + Sync>(items: &mut [T], work: F) {
    let count = items.len();
    if count == 0 {
        return;
    }
    let workers = threads().min(count);
    if workers <= 1 {
        for (index, item) in items.iter_mut().enumerate() {
            work(index, item);
        }
        return;
    }
    let ptr = SyncPtr(items.as_mut_ptr());
    run_indexed_chunked(workers, count, 1, |index| {
        let item = unsafe { &mut *ptr.at(index) };
        work(index, item);
    });
}

pub fn for_each<F: Fn(usize) + Sync>(count: usize, work: F) {
    if count == 0 {
        return;
    }
    let workers = threads().min(count);
    if workers <= 1 {
        for index in 0..count {
            work(index);
        }
        return;
    }
    run_indexed(workers, count, work);
}
