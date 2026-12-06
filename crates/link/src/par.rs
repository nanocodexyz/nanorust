use std::sync::OnceLock;
use std::sync::atomic::{AtomicUsize, Ordering};

pub const THREADS_MAX: usize = 64;

pub const INPUT_BYTES_PER_THREAD: u64 = 8 << 20;

static LIMIT: AtomicUsize = AtomicUsize::new(THREADS_MAX);

pub fn limit_to_work(input_bytes: u64) {
    let wanted = (input_bytes / INPUT_BYTES_PER_THREAD).clamp(1, THREADS_MAX as u64) as usize;
    LIMIT.store(wanted, Ordering::Relaxed);
}

pub fn threads() -> usize {
    std::thread::available_parallelism()
        .map_or(1, |count| count.get())
        .min(THREADS_MAX)
        .min(LIMIT.load(Ordering::Relaxed))
}

pub fn map<T: Send + Sync, F: Fn(usize) -> T + Sync>(count: usize, work: F) -> Vec<T> {
    let slots: Vec<OnceLock<T>> = (0..count).map(|_| OnceLock::new()).collect();
    let next = AtomicUsize::new(0);
    let workers = threads().min(count);
    if workers <= 1 {
        return (0..count).map(work).collect();
    }
    std::thread::scope(|scope| {
        for _ in 0..workers {
            scope.spawn(|| {
                loop {
                    let index = next.fetch_add(1, Ordering::Relaxed);
                    if index >= count {
                        break;
                    }
                    let value = work(index);
                    assert!(slots[index].set(value).is_ok(), "each slot is filled once");
                }
            });
        }
    });
    slots
        .into_iter()
        .map(|slot| slot.into_inner().expect("every slot was filled"))
        .collect()
}

pub fn for_each_mut<T: Send, F: Fn(usize, &mut T) + Sync>(items: &mut [T], work: F) {
    let count = items.len();
    let workers = threads().min(count);
    if workers <= 1 {
        for (index, item) in items.iter_mut().enumerate() {
            work(index, item);
        }
        return;
    }
    let cells: Vec<std::sync::Mutex<Option<&mut T>>> = items.iter_mut().map(|item| std::sync::Mutex::new(Some(item))).collect();
    let next = AtomicUsize::new(0);
    std::thread::scope(|scope| {
        for _ in 0..workers {
            scope.spawn(|| {
                loop {
                    let index = next.fetch_add(1, Ordering::Relaxed);
                    if index >= count {
                        break;
                    }
                    let item = cells[index].lock().expect("item lock").take().expect("each item is taken once");
                    work(index, item);
                }
            });
        }
    });
}
