// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src"
// RUN: printf '[package]\nname="wake_thread_capture"\nversion="0.1.0"\nedition="2024"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: timeout 10 "%t.dir/target/debug/wake_thread_capture"

use std::sync::Arc;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::task::{Wake, Waker};
use std::thread;

struct Count(AtomicUsize);

impl Wake for Count {
    fn wake(self: Arc<Self>) {
        self.0.fetch_add(1, Ordering::SeqCst);
    }
}

fn main() {
    let count = Arc::new(Count(AtomicUsize::new(0)));
    let waker = Waker::from(count.clone());
    let signal = waker.clone();
    thread::spawn(move || signal.wake()).join().unwrap();
    assert!(Arc::strong_count(&count) == 2);
    assert!(count.0.load(Ordering::SeqCst) == 1);
    let cancel = waker.clone();
    thread::spawn(move || drop(cancel)).join().unwrap();
    assert!(Arc::strong_count(&count) == 2);
    let extra = count.clone();
    thread::spawn(move || drop(extra)).join().unwrap();
    assert!(Arc::strong_count(&count) == 2);
    drop(waker);
    assert!(Arc::strong_count(&count) == 1);
}
