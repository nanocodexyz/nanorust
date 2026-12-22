// RUN: rm -rf "%t" && mkdir -p "%t/ws/rt_helper/src" "%t/ws/app/src" "%t/home" "%t/target"
// RUN: printf '[workspace]\nmembers = ["rt_helper", "app"]\nresolver = "2"\n\n[profile.dev.package.rt_helper]\nopt-level = 2\n' > "%t/ws/Cargo.toml"
// RUN: printf '[package]\nname = "rt_helper"\nversion = "0.1.0"\nedition = "2024"\n' > "%t/ws/rt_helper/Cargo.toml"
// RUN: printf '[package]\nname = "app"\nversion = "0.1.0"\nedition = "2024"\n\n[dependencies]\nrt_helper = { path = "../rt_helper" }\n' > "%t/ws/app/Cargo.toml"
// RUN: printf 'use core::future::Future;\nuse core::pin::Pin;\nuse core::task::{Context, Poll, Waker};\npub fn block_on_boxed(mut fut: Pin<Box<dyn Future<Output = u64> + Send>>) -> u64 {\n    let mut cx = Context::from_waker(Waker::noop());\n    loop {\n        if let Poll::Ready(v) = fut.as_mut().poll(&mut cx) {\n            return v;\n        }\n    }\n}\n' > "%t/ws/rt_helper/src/lib.rs"
// RUN: grep -v '^//' "%s" > "%t/ws/app/src/main.rs"
// RUN: sh -c 'set -eu; bd=$(dirname "$1"); log="$2/build.log"; env NANORUST_HOME="$2/home" NANORUST_BACKEND="$bd/librustc_codegen_nanorust.so" NANORUST_BACKEND_BY_PATH=1 CARGO_TARGET_DIR="$2/target" "$1" build --manifest-path "$2/ws/Cargo.toml" --cold-front --trace-rustc --no-store -j 1 >"$log" 2>&1 || { cat "$log" >&2; exit 1; }; grep -q "crate=rt_helper.*reason=ineligible: opt-level=2" "$log"; ! grep -q "crate=app" "$log"; "$2/target/debug/app"' _ "%nanorust" "%t" | FileCheck "%s"
// CHECK: 147 99 30 42 77 1 55

use core::future::{Future, poll_fn};
use core::pin::{Pin, pin};
use core::sync::atomic::{AtomicUsize, Ordering};
use core::task::{Context, Poll, ready};

static DROPS: AtomicUsize = AtomicUsize::new(0);

struct DropGuard(u64);
impl Drop for DropGuard {
    fn drop(&mut self) {
        DROPS.fetch_add(1, Ordering::SeqCst);
    }
}

struct YieldThen {
    remaining: u32,
    value: u64,
}

impl Future for YieldThen {
    type Output = u64;

    fn poll(self: Pin<&mut Self>, _cx: &mut Context<'_>) -> Poll<u64> {
        let this = self.get_mut();
        if this.remaining == 0 {
            Poll::Ready(this.value)
        } else {
            this.remaining -= 1;
            Poll::Pending
        }
    }
}

async fn step_add(a: u64, b: u64) -> u64 {
    let x = YieldThen { remaining: 2, value: a }.await;
    let y = core::future::ready(b).await;
    x + y
}

async fn multi_await_with_drops(seed: u64) -> Result<u64, u64> {
    let guard = DropGuard(seed);
    let mut text = String::from("abc");
    let first = step_add(guard.0, 10).await;
    text.push_str("def");
    let mut total = first + text.len() as u64;
    let mut i = 0u64;
    while i < 3 {
        let inc = YieldThen { remaining: 1, value: i + 1 }.await;
        total += inc;
        i += 1;
    }
    if total == 0 {
        return Err(1);
    }
    let ok_val: Result<u64, u64> = Ok(total + 100);
    let v = ok_val?;
    Ok(v)
}

type BoxFuture<T> = Pin<Box<dyn Future<Output = T> + Send>>;

fn make_boxed_future(base: u64) -> BoxFuture<u64> {
    Box::pin(async move {
        let a = YieldThen { remaining: 2, value: base }.await;
        let b = core::future::ready(9).await;
        a + b
    })
}

trait PollAdd {
    fn poll_add(self: Pin<&mut Self>, cx: &mut Context<'_>) -> Poll<Result<u64, u32>>;
}

struct Adder {
    ticks: u32,
    val: u64,
}

impl PollAdd for Adder {
    fn poll_add(self: Pin<&mut Self>, _cx: &mut Context<'_>) -> Poll<Result<u64, u32>> {
        let this = self.get_mut();
        if this.ticks > 0 {
            this.ticks -= 1;
            return Poll::Pending;
        }
        Poll::Ready(Ok(this.val))
    }
}

fn poll_twice(a: &mut Adder, b: &mut Adder, cx: &mut Context<'_>) -> Poll<Result<u64, u32>> {
    let x = ready!(Pin::new(&mut *a).poll_add(cx))?;
    let y = ready!(Pin::new(&mut *b).poll_add(cx))?;
    Poll::Ready(Ok(x + y))
}

fn poll_dyn_box(r: Pin<&mut Box<dyn PollAdd + Send + Unpin>>, cx: &mut Context<'_>) -> Poll<Result<u64, u32>> {
    Pin::new(&mut **r.get_mut()).poll_add(cx)
}

fn main() {
    let r1 = rt_helper::block_on_boxed(Box::pin(async { multi_await_with_drops(25).await.unwrap() }));
    let r2 = rt_helper::block_on_boxed(make_boxed_future(90));
    let r3 = rt_helper::block_on_boxed(Box::pin(async {
        let local = 12u64;
        let inner = async move {
            let v = YieldThen { remaining: 1, value: local + 8 }.await;
            v + 10
        };
        inner.await
    }));
    let r4 = rt_helper::block_on_boxed(Box::pin(async {
        let mut a = Adder { ticks: 1, val: 20 };
        let mut b = Adder { ticks: 1, val: 22 };
        poll_fn(|cx| poll_twice(&mut a, &mut b, cx)).await.unwrap()
    }));
    let r5 = rt_helper::block_on_boxed(Box::pin(async {
        let mut boxed: Box<dyn PollAdd + Send + Unpin> = Box::new(Adder { ticks: 1, val: 77 });
        poll_fn(|cx| poll_dyn_box(Pin::new(&mut boxed), cx)).await.unwrap()
    }));
    let drops = DROPS.load(Ordering::SeqCst);
    let r6 = rt_helper::block_on_boxed(Box::pin(async {
        let mut p = pin!(YieldThen { remaining: 2, value: 55 });
        p.as_mut().await
    }));
    println!("{} {} {} {} {} {} {}", r1, r2, r3, r4, r5, drops, r6);
}
