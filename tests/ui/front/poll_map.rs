// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src" "%t.dir/empty"
// RUN: printf '[package]\nname="poll_map"\nversion="0.1.0"\nedition="2024"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && env PATH="%t.dir/empty" NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: timeout 10 "%t.dir/target/debug/poll_map"

use std::sync::atomic::{AtomicUsize, Ordering};
use std::task::Poll;

static DROPS: AtomicUsize = AtomicUsize::new(0);

struct Token(u32);

impl Drop for Token {
    fn drop(&mut self) {
        DROPS.fetch_add(1, Ordering::SeqCst);
    }
}

fn timeout<T>(poll: Poll<()>) -> Poll<Result<T, u32>> {
    poll.map(|()| Err(19))
}

fn main() {
    assert!(timeout::<usize>(Poll::Pending).is_pending());
    assert!(matches!(timeout::<Vec<u8>>(Poll::Ready(())), Poll::Ready(Err(19))));
    let token = Token(41);
    let mapped = Poll::Ready(1u32).map(move |n| {
        let _ = &token;
        n + token.0
    });
    assert!(matches!(mapped, Poll::Ready(42)));
    assert!(DROPS.load(Ordering::SeqCst) == 1);
    let token = Token(7);
    let pending: Poll<u32> = Poll::Pending;
    let value = pending.map(move |n| {
        drop(token);
        n + 3
    });
    assert!(value.is_pending());
    assert!(DROPS.load(Ordering::SeqCst) == 2);

    let token = Token(11);
    let value = Poll::Ready(3u32).map(move |n| {
        drop(token);
        n * 2
    });
    assert!(matches!(value, Poll::Ready(6)));
    assert!(DROPS.load(Ordering::SeqCst) == 3);
}
