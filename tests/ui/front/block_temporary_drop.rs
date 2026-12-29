// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src" "%t.dir/empty"
// RUN: printf '[package]\nname="block_temporary_drop"\nversion="0.1.0"\nedition="2024"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && env PATH="%t.dir/empty" NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: "%t.dir/target/debug/block_temporary_drop"

use std::sync::atomic::{AtomicU32, Ordering};

static TRACE: AtomicU32 = AtomicU32::new(0);

struct Guard(u32);

impl Drop for Guard {
    fn drop(&mut self) {
        let trace = TRACE.load(Ordering::SeqCst);
        TRACE.store(trace * 10 + self.0, Ordering::SeqCst);
    }
}

fn observe(left: &Guard, right: &Guard) {
    assert_eq!(TRACE.load(Ordering::SeqCst), 4);
    assert_eq!(left.0, 1);
    assert_eq!(right.0, 2);
}

fn early_return(exit: bool) {
    observe(&Guard(1), &{
        let _inner = Guard(4);
        if exit {
            return;
        }
        Guard(2)
    });
}

fn main() {
    observe(&Guard(1), &{
        let _inner = Guard(4);
        Guard(2)
    });
    assert_eq!(TRACE.load(Ordering::SeqCst), 421);
    TRACE.store(0, Ordering::SeqCst);
    observe(&Guard(1), &loop {
        let _inner = Guard(4);
        break Guard(2);
    });
    assert_eq!(TRACE.load(Ordering::SeqCst), 421);
    TRACE.store(0, Ordering::SeqCst);
    early_return(true);
    assert_eq!(TRACE.load(Ordering::SeqCst), 41);
}
