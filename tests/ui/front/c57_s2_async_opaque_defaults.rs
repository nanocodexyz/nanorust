// RUN: rm -rf "%t" && mkdir -p "%t/dep/src" "%t/top/src"
// RUN: printf '[package]\nname = "c57_s2_dep"\nversion = "0.1.0"\nedition = "2024"\n' > "%t/dep/Cargo.toml"
// RUN: printf '[package]\nname = "c57_s2_top"\nversion = "0.1.0"\nedition = "2024"\n\n[dependencies]\nc57_s2_dep = { path = "../dep" }\n' > "%t/top/Cargo.toml"
// RUN: sed -n '/^\/\/ LIB-BEGIN/,/^\/\/ LIB-END/p' "%s" | grep -v '^//' > "%t/dep/src/lib.rs"
// RUN: sed '/^\/\/ LIB-BEGIN/,/^\/\/ LIB-END/d' "%s" | grep -v '^//' > "%t/top/src/main.rs"
// RUN: sh -c 'set -eu; env -i HOME="$HOME" NANORUST_SYSROOT_EXPORT="${NANORUST_SYSROOT_EXPORT:-}" PATH=/usr/bin:/bin NANORUST_COLD_FRONT=1 NANORUST_NO_RUSTC=1 NANORUST_LD_STRICT=1 NANORUST_MAX_THREADS=1 CARGO_TARGET_DIR="$2/target1" NANORUST_STORE="$2/store1" "$1" build --manifest-path "$2/top/Cargo.toml"' _ "%nanorust" "%t"
// RUN: "%t/target1/debug/c57_s2_top" | %FileCheck "%s"
// CHECK: async_ok=125
// CHECK: defaults_ok=15,115,115,130,15,115
// CHECK: alias_ok=52,47

// LIB-BEGIN
use std::future::Future;
use std::pin::Pin;
use std::task::{Context, Poll};

pub trait Codec {
    type Output;
    fn decode(&self, x: u32) -> Self::Output;
}

pub struct Double;

impl Codec for Double {
    type Output = u64;
    fn decode(&self, x: u32) -> u64 {
        (x as u64) * 2
    }
}

pub type Wrapped<T> = (T, u32);

pub struct Packet<C: Codec> {
    pub payload: Wrapped<C::Output>,
    pub tag: u32,
}

pub fn make_packet<C: Codec>(c: &C, v: u32, tag: u32) -> Packet<C> {
    Packet {
        payload: (c.decode(v), tag),
        tag,
    }
}

pub fn sum_double_packet(p: Packet<Double>) -> u64 {
    p.payload.0 + p.payload.1 as u64 + p.tag as u64
}

pub struct Receiver<T>(pub T);

impl<T: Copy> Receiver<T> {
    pub async fn recv(&self) -> T {
        self.0
    }
}

pub async fn add_async(a: u32, b: u32) -> u32 {
    a + b
}

pub fn triple_future(x: u32) -> impl Future<Output = u32> {
    async move { x * 3 }
}

pub struct Tagged<F, M> {
    inner: F,
    _meta: M,
}

pub type TaggedFuture<F> = Tagged<F, u32>;

pub fn tag_future<F>(inner: F, meta: u32) -> TaggedFuture<F> {
    Tagged { inner, _meta: meta }
}

impl<F: Future> Future for Tagged<F, u32> {
    type Output = F::Output;
    fn poll(self: Pin<&mut Self>, cx: &mut Context<'_>) -> Poll<Self::Output> {
        let this = unsafe { self.get_unchecked_mut() };
        unsafe { Pin::new_unchecked(&mut this.inner) }.poll(cx)
    }
}

pub trait Tool {
    fn run(&self, x: u32) -> u32;
    fn end_turn(&self, x: u32) -> u32 {
        self.run(x) + 10
    }
    fn recover(&self, x: u32) -> u32 {
        self.end_turn(x) + 100
    }
}

pub fn invoke_generic<T: Tool>(t: &T, x: u32) -> u32 {
    t.recover(x)
}

pub fn invoke_dyn(t: &dyn Tool, x: u32) -> u32 {
    t.end_turn(x) + t.recover(x)
}
// LIB-END

use std::future::{Future, IntoFuture};
use std::pin::Pin;
use std::task::{Context, Poll, Waker};

fn block_on<F: Future>(fut: F) -> F::Output {
    let mut cx = Context::from_waker(Waker::noop());
    let mut pinned = Box::pin(fut);
    loop {
        if let Poll::Ready(v) = Pin::as_mut(&mut pinned).poll(&mut cx) {
            return v;
        }
    }
}

async fn run_cross_crate_async() -> u32 {
    let a = c57_s2_dep::add_async(10, 20).await;
    let rx = c57_s2_dep::Receiver(35u32);
    let b = rx.recv().await;
    let c = IntoFuture::into_future(c57_s2_dep::Receiver(7u32).recv()).await;
    let d = c57_s2_dep::triple_future(14).await;
    let e = c57_s2_dep::tag_future(c57_s2_dep::add_async(5, 6), 99).await;
    a + b + c + d + e
}

struct MyTool(u32);

impl c57_s2_dep::Tool for MyTool {
    fn run(&self, x: u32) -> u32 {
        self.0 + x
    }
}

struct LocalHolder {
    inner: c57_s2_dep::Wrapped<<c57_s2_dep::Double as c57_s2_dep::Codec>::Output>,
}

fn holder_sum(h: LocalHolder) -> u64 {
    h.inner.0 + h.inner.1 as u64
}

fn main() {
    let async_total = block_on(run_cross_crate_async());
    println!("async_ok={async_total}");

    let tool = MyTool(2);
    let d1 = c57_s2_dep::Tool::end_turn(&tool, 3);
    let d2 = c57_s2_dep::Tool::recover(&tool, 3);
    let d3 = c57_s2_dep::invoke_generic(&tool, 3);
    let d4 = c57_s2_dep::invoke_dyn(&tool, 3);
    let boxed: Box<dyn c57_s2_dep::Tool> = Box::new(MyTool(2));
    let d5 = boxed.end_turn(3);
    let d6 = boxed.recover(3);
    println!("defaults_ok={d1},{d2},{d3},{d4},{d5},{d6}");

    let pkt = c57_s2_dep::make_packet(&c57_s2_dep::Double, 21, 5);
    let s1 = c57_s2_dep::sum_double_packet(pkt);
    let h = LocalHolder {
        inner: (<c57_s2_dep::Double as c57_s2_dep::Codec>::decode(&c57_s2_dep::Double, 21), 5),
    };
    let s2 = holder_sum(h);
    println!("alias_ok={s1},{s2}");
}
