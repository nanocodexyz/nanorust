// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src" "%t.dir/empty"
// RUN: printf '[package]\nname="async_frame_borrows"\nversion="0.1.0"\nedition="2024"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && env PATH="%t.dir/empty" NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: timeout 10 "%t.dir/target/debug/async_frame_borrows"

use std::future::{Future, poll_fn};
use std::pin::Pin;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::task::{Context, Poll, Waker};

static DROPS: AtomicUsize = AtomicUsize::new(0);

struct Guard(u32);

impl Drop for Guard {
    fn drop(&mut self) {
        DROPS.fetch_add(1, Ordering::SeqCst);
    }
}

async fn step(input: &Guard, output: &mut Guard) -> Result<Vec<u32>, u8> {
    let mut pending = true;
    poll_fn(|_| {
        if pending {
            pending = false;
            output.0 += 1;
            Poll::Pending
        } else {
            Poll::Ready(())
        }
    })
    .await;
    Ok(vec![input.0 + output.0])
}

async fn choose(which: bool, cached: Option<Vec<u32>>) -> Result<Vec<u32>, u8> {
    let data = if which {
        step(&Guard(12), &mut Guard(29)).await?
    } else {
        match cached {
            Some(data) => data,
            None => step(&Guard(30), &mut Guard(11)).await?,
        }
    };
    Ok(data)
}

fn make(which: bool, cached: Option<Vec<u32>>) -> Pin<Box<dyn Future<Output = Result<Vec<u32>, u8>>>> {
    Box::pin(choose(which, cached))
}

fn main() {
    let mut cx = Context::from_waker(Waker::noop());
    let mut first = make(true, None);
    assert!(first.as_mut().poll(&mut cx).is_pending());
    assert_eq!(DROPS.load(Ordering::SeqCst), 0);
    let mut second = make(false, None);
    assert!(second.as_mut().poll(&mut cx).is_pending());
    drop(second);
    assert_eq!(DROPS.load(Ordering::SeqCst), 2);
    let Poll::Ready(Ok(values)) = first.as_mut().poll(&mut cx) else { panic!() };
    assert_eq!(values[0], 42);
    drop(first);
    assert_eq!(DROPS.load(Ordering::SeqCst), 4);
    let mut last = make(false, Some(vec![7]));
    let Poll::Ready(Ok(values)) = last.as_mut().poll(&mut cx) else { panic!() };
    assert_eq!(values[0], 7);
    assert_eq!(DROPS.load(Ordering::SeqCst), 4);
}
