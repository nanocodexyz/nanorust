// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src"
// RUN: printf '[package]\nname="arc_wake"\nversion="0.1.0"\nedition="2024"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: "%t.dir/target/debug/arc_wake"

use std::sync::Arc;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::task::{Wake, Waker};
struct Counter(AtomicUsize);
impl Wake for Counter {
    fn wake(self: Arc<Self>) {
        self.0.fetch_add(1, Ordering::SeqCst);
    }
    fn wake_by_ref(self: &Arc<Self>) {
        self.0.fetch_add(10, Ordering::SeqCst);
    }
}

static CALLS: AtomicUsize = AtomicUsize::new(0);

struct Signal;

impl Wake for Signal {
    fn wake(self: Arc<Self>) {
        CALLS.fetch_add(1, Ordering::SeqCst);
    }
}

fn main() {
    let source = Arc::new(Signal);
    let signal = Waker::from(source.clone());
    signal.wake_by_ref();
    assert!(Arc::strong_count(&source) == 2);
    signal.wake();
    assert!(Arc::strong_count(&source) == 1);
    assert!(CALLS.load(Ordering::SeqCst) == 2);

    let counter = Arc::new(Counter(AtomicUsize::new(0)));
    let waker = Waker::from(counter.clone());
    let other = waker.clone();
    assert!(waker.will_wake(&other));
    let distinct = Waker::from(Arc::new(Counter(AtomicUsize::new(0))));
    assert!(!waker.will_wake(&distinct));
    assert!(Arc::strong_count(&counter) == 3);
    other.wake_by_ref();
    assert!(Arc::strong_count(&counter) == 3);
    other.wake();
    assert!(Arc::strong_count(&counter) == 2);
    assert!(counter.0.load(Ordering::SeqCst) == 11);
    drop(waker);
    assert!(Arc::strong_count(&counter) == 1);
}
