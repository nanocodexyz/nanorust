// RUN: rm -rf "%t" && mkdir -p "%t/ws/seed/src" "%t/ws/app/src" "%t/home" "%t/target"
// RUN: printf '[workspace]\nmembers = ["seed", "app"]\nresolver = "2"\n\n[profile.dev.package.seed]\nopt-level = 2\n' > "%t/ws/Cargo.toml"
// RUN: printf '[package]\nname = "seed"\nversion = "0.1.0"\nedition = "2024"\n' > "%t/ws/seed/Cargo.toml"
// RUN: printf '[package]\nname = "app"\nversion = "0.1.0"\nedition = "2024"\n\n[dependencies]\nseed = { path = "../seed" }\n' > "%t/ws/app/Cargo.toml"
// RUN: printf 'pub fn seeded() -> u64 { 1 }\n' > "%t/ws/seed/src/lib.rs"
// RUN: grep -v '^//' "%s" > "%t/ws/app/src/main.rs"
// RUN: sh -c 'set -eu; bd=$(dirname "$1"); log="$2/build.log"; env NANORUST_HOME="$2/home" NANORUST_BACKEND="$bd/librustc_codegen_nanorust.so" NANORUST_BACKEND_BY_PATH=1 CARGO_TARGET_DIR="$2/target" "$1" build --manifest-path "$2/ws/Cargo.toml" --cold-front --trace-rustc --no-store -j 1 >"$log" 2>&1 || { cat "$log" >&2; exit 1; }; grep -q "crate=seed.*reason=ineligible: opt-level=2" "$log"; ! grep -q "crate=app" "$log"; "$2/target/debug/app"' _ "%nanorust" "%t" | FileCheck "%s"
// CHECK: 14 7 cXYf

use std::future::Future;
use std::marker::PhantomData;
use std::pin::Pin;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::task::{Context, Poll, RawWaker, RawWakerVTable, Waker};

static DROPS: AtomicUsize = AtomicUsize::new(0);

struct Guard(usize);
impl Drop for Guard {
    fn drop(&mut self) {
        DROPS.fetch_add(self.0, Ordering::SeqCst);
    }
}

struct YieldOnce(bool);
impl Future for YieldOnce {
    type Output = usize;
    fn poll(mut self: Pin<&mut Self>, _cx: &mut Context<'_>) -> Poll<usize> {
        if self.0 {
            Poll::Ready(3)
        } else {
            self.0 = true;
            Poll::Pending
        }
    }
}

fn block_on<F: Future>(fut: F) -> F::Output {
    fn noop(_: *const ()) {}
    fn clone_w(p: *const ()) -> RawWaker {
        RawWaker::new(p, &VTABLE)
    }
    static VTABLE: RawWakerVTable = RawWakerVTable::new(clone_w, noop, noop, noop);
    let waker = unsafe { Waker::from_raw(RawWaker::new(core::ptr::null(), &VTABLE)) };
    let mut cx = Context::from_waker(&waker);
    let mut fut = Box::pin(fut);
    loop {
        if let Poll::Ready(v) = fut.as_mut().poll(&mut cx) {
            return v;
        }
    }
}

async fn async_with_zst_and_wild(_: (), _marker: PhantomData<u8>, label: String, g: Guard) -> usize {
    let a = YieldOnce(false).await;
    let extra = label.len() + g.0;
    let b = YieldOnce(false).await;
    a + b + extra
}

fn check_cond_drops() -> usize {
    let mut items = vec![
        String::from("stop"),
        String::from("go2"),
        String::from("go1"),
    ];
    let mut total = 0usize;
    while let Some(s) = items.pop()
        && s != "stop"
    {
        total += s.len();
    }
    let maybe = if total > 0 {
        Some((String::from("ok"), 1usize))
    } else {
        None
    };
    if let Some((tag, n)) = maybe
        && tag.len() == 2
    {
        total += n;
    }
    total
}

fn main() {
    let _ = seed::seeded();
    let async_res = block_on(async_with_zst_and_wild(
        (),
        PhantomData,
        String::from("hello"),
        Guard(3),
    ));
    let drop_sum = DROPS.load(Ordering::SeqCst);
    let cond_res = check_cond_drops();
    let mut text = String::from("abcdef");
    let _ = text.drain(..2);
    text.replace_range(1..3, "XY");
    println!("{} {} {}", async_res + drop_sum - 3, cond_res, text);
}
