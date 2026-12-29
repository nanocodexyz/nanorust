// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src" "%t.dir/empty"
// RUN: printf '[package]\nname="atomic_try_update"\nversion="0.1.0"\nedition="2024"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && env PATH="%t.dir/empty" NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: timeout 10 "%t.dir/target/debug/atomic_try_update"

use std::sync::atomic::{AtomicUsize, Ordering};

fn main() {
    let count = AtomicUsize::new(4);
    let mut calls = 0;
    let previous = count.try_update(Ordering::SeqCst, Ordering::SeqCst, |n| {
        calls += 1;
        if calls == 1 {
            count.store(11, Ordering::SeqCst);
        }
        Some(n + 1)
    });
    assert!(previous == Ok(11));
    assert!(calls == 2);
    assert!(count.load(Ordering::SeqCst) == 12);
    let limit = 12;
    let failed = count.try_update(Ordering::AcqRel, Ordering::Acquire, |n| (n < limit).then_some(n + 1));
    assert!(failed == Err(12));
    assert!(count.load(Ordering::Relaxed) == 12);

    let mut turns = 0;
    let mut update = |n: usize| {
        turns += 1;
        if turns == 1 {
            count.store(35, Ordering::SeqCst);
            Some(n + 1)
        } else {
            None
        }
    };
    let stopped = count.try_update(Ordering::Release, Ordering::Relaxed, &mut update);
    assert!(stopped == Err(35));
    assert!(turns == 2);
    assert!(count.load(Ordering::SeqCst) == 35);
}
