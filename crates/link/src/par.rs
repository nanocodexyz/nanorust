use std::mem::MaybeUninit;
use std::sync::atomic::{AtomicBool, AtomicPtr, AtomicU64, AtomicUsize, Ordering};
use std::sync::{Arc, Condvar, Mutex, OnceLock};

const MAX_WORKERS: usize = 128;
const WORKER_SPIN_ITERS: usize = 96;
const MAIN_SPIN_ITERS: usize = 96;
const INPUT_BYTES_PER_THREAD: u64 = 512 << 10;

static REQUESTED: AtomicUsize = AtomicUsize::new(0);
static LIMIT: AtomicUsize = AtomicUsize::new(0);
static AVAIL: OnceLock<usize> = OnceLock::new();

fn avail_threads() -> usize {
    *AVAIL.get_or_init(|| {
        std::thread::available_parallelism()
            .map(usize::from)
            .unwrap_or(1)
            .clamp(1, MAX_WORKERS)
    })
}

pub fn set_threads(count: Option<usize>) {
    REQUESTED.store(count.unwrap_or(0), Ordering::Relaxed);
}

pub fn limit_to_work(input_bytes: u64) {
    let cap = (input_bytes / INPUT_BYTES_PER_THREAD).max(1) as usize;
    LIMIT.store(cap.min(MAX_WORKERS), Ordering::Relaxed);
}

pub fn threads() -> usize {
    let avail = avail_threads();
    let requested = REQUESTED.load(Ordering::Relaxed);
    if requested > 0 {
        return requested.min(avail).max(1);
    }
    let limit = LIMIT.load(Ordering::Relaxed);
    if limit > 0 {
        return avail.min(limit).max(1);
    }
    avail
}

#[repr(align(64))]
struct PaddedAtomicUsize(AtomicUsize);

#[repr(align(64))]
struct Job {
    func: fn(*const (), usize, usize),
    ctx: *const (),
    count: usize,
    chunk: usize,
    next: PaddedAtomicUsize,
    panic: Mutex<Option<Box<dyn std::any::Any + Send>>>,
}

unsafe impl Sync for Job {}

#[repr(align(64))]
struct WorkerSlot {
    generation: AtomicU64,
    job: AtomicPtr<Job>,
    parked: AtomicBool,
    mutex: Mutex<()>,
    wake: Condvar,
}

struct Pool {
    slots: Vec<Arc<WorkerSlot>>,
    run_lock: Mutex<()>,
    pending: PaddedAtomicUsize,
    main_parked: AtomicBool,
    done_mutex: Mutex<()>,
    done_cv: Condvar,
}

static POOL: OnceLock<Pool> = OnceLock::new();

fn pool() -> &'static Pool {
    POOL.get_or_init(|| {
        let total = avail_threads();
        let bg = total.saturating_sub(1);
        let mut slots = Vec::with_capacity(bg);
        for _ in 0..bg {
            let slot = Arc::new(WorkerSlot {
                generation: AtomicU64::new(0),
                job: AtomicPtr::new(std::ptr::null_mut()),
                parked: AtomicBool::new(false),
                mutex: Mutex::new(()),
                wake: Condvar::new(),
            });
            let worker_slot = Arc::clone(&slot);
            std::thread::Builder::new()
                .name("nanorust-ld".to_string())
                .spawn(move || worker_loop(worker_slot))
                .expect("spawn link worker");
            slots.push(slot);
        }
        Pool {
            slots,
            run_lock: Mutex::new(()),
            pending: PaddedAtomicUsize(AtomicUsize::new(0)),
            main_parked: AtomicBool::new(false),
            done_mutex: Mutex::new(()),
            done_cv: Condvar::new(),
        }
    })
}

fn worker_loop(slot: Arc<WorkerSlot>) {
    let mut seen = 0u64;
    loop {
        let mut current = slot.generation.load(Ordering::Acquire);
        if current == seen {
            for _ in 0..WORKER_SPIN_ITERS {
                std::hint::spin_loop();
                current = slot.generation.load(Ordering::Acquire);
                if current != seen {
                    break;
                }
            }
        }
        while current == seen {
            slot.parked.store(true, Ordering::SeqCst);
            current = slot.generation.load(Ordering::SeqCst);
            if current != seen {
                slot.parked.store(false, Ordering::Relaxed);
                break;
            }
            let guard = slot.mutex.lock().expect("pool slot lock");
            current = slot.generation.load(Ordering::Acquire);
            if current == seen {
                let _guard = slot.wake.wait(guard).expect("pool slot wait");
            }
            slot.parked.store(false, Ordering::Relaxed);
            current = slot.generation.load(Ordering::Acquire);
        }
        seen = current;
        let ptr = slot.job.load(Ordering::Acquire);
        if !ptr.is_null() {
            let job = unsafe { &*ptr };
            if let Err(payload) = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| drain(job))) {
                let mut guard = job.panic.lock().unwrap_or_else(|e| e.into_inner());
                if guard.is_none() {
                    *guard = Some(payload);
                }
            }
            let pool = POOL.get().expect("pool initialized");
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

struct SendSlice<T>(*mut T);
unsafe impl<T: Send> Send for SendSlice<T> {}
unsafe impl<T: Send> Sync for SendSlice<T> {}

impl<T> SendSlice<T> {
    #[inline]
    unsafe fn at(&self, index: usize) -> *mut T {
        unsafe { self.0.add(index) }
    }
}

pub fn map_limited<T: Send>(count: usize, max_workers: usize, f: impl Fn(usize) -> T + Sync) -> Vec<T> {
    if count == 0 {
        return Vec::new();
    }
    let workers = threads().min(max_workers).min(count);
    if workers <= 1 {
        return (0..count).map(f).collect();
    }
    let mut out: Vec<MaybeUninit<T>> = Vec::with_capacity(count);
    unsafe {
        out.set_len(count);
    }
    let ptr = SendSlice(out.as_mut_ptr());
    let chunk = (count / (workers * 4)).max(1);
    run_indexed_chunked(workers, count, chunk, |start, end| {
        for index in start..end {
            unsafe {
                ptr.at(index).write(MaybeUninit::new(f(index)));
            }
        }
    });
    let raw = out.as_mut_ptr() as *mut T;
    let cap = out.capacity();
    std::mem::forget(out);
    unsafe { Vec::from_raw_parts(raw, count, cap) }
}

pub fn map<T: Send>(count: usize, f: impl Fn(usize) -> T + Sync) -> Vec<T> {
    map_limited(count, MAX_WORKERS, f)
}

pub fn map_unit<T: Send>(count: usize, f: impl Fn(usize) -> T + Sync) -> Vec<T> {
    if count == 0 {
        return Vec::new();
    }
    let workers = threads().min(count);
    if workers <= 1 {
        return (0..count).map(f).collect();
    }
    let mut out: Vec<MaybeUninit<T>> = Vec::with_capacity(count);
    unsafe {
        out.set_len(count);
    }
    let ptr = SendSlice(out.as_mut_ptr());
    run_indexed_chunked(workers, count, 1, |start, end| {
        for index in start..end {
            unsafe {
                ptr.at(index).write(MaybeUninit::new(f(index)));
            }
        }
    });
    let raw = out.as_mut_ptr() as *mut T;
    let cap = out.capacity();
    std::mem::forget(out);
    unsafe { Vec::from_raw_parts(raw, count, cap) }
}

pub fn for_each(count: usize, f: impl Fn(usize) + Sync) {
    if count == 0 {
        return;
    }
    let workers = threads().min(count);
    if workers <= 1 {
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

pub fn for_each_unit(count: usize, f: impl Fn(usize) + Sync) {
    if count == 0 {
        return;
    }
    let workers = threads().min(count);
    if workers <= 1 {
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

pub fn for_each_mut<T: Send>(items: &mut [T], f: impl Fn(usize, &mut T) + Sync) {
    let count = items.len();
    if count == 0 {
        return;
    }
    let workers = threads().min(count);
    if workers <= 1 {
        for (index, item) in items.iter_mut().enumerate() {
            f(index, item);
        }
        return;
    }
    let ptr = SendSlice(items.as_mut_ptr());
    let chunk = (count / (workers * 4)).max(1);
    run_indexed_chunked(workers, count, chunk, |start, end| {
        for index in start..end {
            unsafe {
                f(index, &mut *ptr.at(index));
            }
        }
    });
}

pub fn for_each_mut_unit<T: Send>(items: &mut [T], f: impl Fn(usize, &mut T) + Sync) {
    let count = items.len();
    if count == 0 {
        return;
    }
    let workers = threads().min(count);
    if workers <= 1 {
        for (index, item) in items.iter_mut().enumerate() {
            f(index, item);
        }
        return;
    }
    let ptr = SendSlice(items.as_mut_ptr());
    run_indexed_chunked(workers, count, 1, |start, end| {
        for index in start..end {
            unsafe {
                f(index, &mut *ptr.at(index));
            }
        }
    });
}

fn run_indexed_chunked<F: Fn(usize, usize) + Sync>(workers: usize, count: usize, chunk: usize, f: F) {
    if workers <= 1 {
        f(0, count);
        return;
    }
    let pool = pool();
    let max_units = count.div_ceil(chunk);
    let active_bg = (workers - 1).min(pool.slots.len()).min(max_units.saturating_sub(1));
    if active_bg == 0 {
        f(0, count);
        return;
    }
    let Ok(_guard) = pool.run_lock.try_lock() else {
        f(0, count);
        return;
    };
    fn trampoline<F: Fn(usize, usize) + Sync>(ctx: *const (), start: usize, end: usize) {
        let f = unsafe { &*(ctx as *const F) };
        f(start, end);
    }
    let job = Job {
        func: trampoline::<F>,
        ctx: &f as *const F as *const (),
        count,
        chunk,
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
    let main_panic = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| drain(&job))).err();
    let mut spins = 0usize;
    while pool.pending.0.load(Ordering::Acquire) != 0 {
        if spins < MAIN_SPIN_ITERS {
            std::hint::spin_loop();
            spins += 1;
        } else {
            let mut guard = pool.done_mutex.lock().expect("pool done wait lock");
            pool.main_parked.store(true, Ordering::SeqCst);
            while pool.pending.0.load(Ordering::SeqCst) != 0 {
                guard = pool.done_cv.wait(guard).expect("pool done wait");
            }
            pool.main_parked.store(false, Ordering::Relaxed);
            break;
        }
    }
    for slot in &pool.slots[..active_bg] {
        slot.job.store(std::ptr::null_mut(), Ordering::Relaxed);
    }
    if let Some(payload) = main_panic.or_else(|| job.panic.into_inner().unwrap_or_else(|e| e.into_inner())) {
        std::panic::resume_unwind(payload);
    }
}
