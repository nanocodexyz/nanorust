// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src" "%t.dir/empty"
// RUN: printf '[package]\nname="opaque_blanket_method"\nversion="0.1.0"\nedition="2024"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && env PATH="%t.dir/empty" NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: timeout 10 "%t.dir/target/debug/opaque_blanket_method"
// RUN: sed 's/impl Future<Output = ()> + Send/impl Future<Output = ()>/' "%s" | grep -v '^//' > "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && not env PATH="%t.dir/empty" NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1 2>&1 | %FileCheck "%s"
// CHECK: crate::erase: Unsupported("method not found"

use std::future::Future;
use std::pin::Pin;
use std::task::{Context, Poll, Waker};

trait Wrap: Future + Send + Sized + 'static {
    fn wrapped(self) -> Pin<Box<dyn Future<Output = Self::Output> + Send>> {
        Box::pin(self)
    }
}

impl<F: Future + Send + 'static> Wrap for F {}

fn erase(job: impl Future<Output = ()> + Send + 'static) {
    let task: Pin<Box<dyn Future<Output = ()> + Send>> = job.wrapped();
    drop(task);
}

fn generic<T: Send + 'static>(job: impl Future<Output = T> + Send + 'static) -> T {
    let mut task = job.wrapped();
    let mut cx = Context::from_waker(Waker::noop());
    match task.as_mut().poll(&mut cx) {
        Poll::Ready(value) => value,
        Poll::Pending => panic!(),
    }
}

fn main() {
    erase(async {});
    assert_eq!(generic(async { 37u32 }), 37);
}
