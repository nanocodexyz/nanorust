// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src" "%t.dir/empty"
// RUN: printf '[package]\nname="generic_dyn_drop"\nversion="0.1.0"\nedition="2024"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && env PATH="%t.dir/empty" NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: timeout 10 "%t.dir/target/debug/generic_dyn_drop"

use std::sync::Arc;
use std::sync::atomic::{AtomicUsize, Ordering};

static DROPS: AtomicUsize = AtomicUsize::new(0);

trait Job<T> {
    fn value(&self) -> T;
}

struct Count(u32);

impl Job<u32> for Count {
    fn value(&self) -> u32 {
        self.0
    }
}

impl Drop for Count {
    fn drop(&mut self) {
        DROPS.fetch_add(1, Ordering::SeqCst);
    }
}

struct Ticket<T>(Arc<dyn Job<T>>);

enum State<T> {
    Direct(Arc<dyn Job<T>>),
    Wrapped(Ticket<T>),
}

fn wrap<T>(owner: Arc<dyn Job<T>>) -> State<T> {
    State::Wrapped(Ticket(owner))
}

fn direct<T>(owner: Arc<dyn Job<T>>) -> State<T> {
    State::Direct(owner)
}

fn release<T>(owner: Arc<dyn Job<T>>) {
    drop(wrap(owner));
}

fn main() {
    let owner: Arc<dyn Job<u32>> = Arc::new(Count(42));
    let state = direct(owner.clone());
    release(owner.clone());
    drop(owner);
    assert_eq!(DROPS.load(Ordering::SeqCst), 0);
    drop(state);
    assert_eq!(DROPS.load(Ordering::SeqCst), 1);
}
