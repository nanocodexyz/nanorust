// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src" "%t.dir/clock_lib/src"
// RUN: printf '[package]\nname="async_opaque_timer"\nversion="0.1.0"\nedition="2021"\n[dependencies]\nclock_lib={path="clock_lib"}\n' > "%t.dir/Cargo.toml"
// RUN: printf '[package]\nname="clock_lib"\nversion="0.1.0"\nedition="2021"\n' > "%t.dir/clock_lib/Cargo.toml"
// RUN: sed '/^\/\/ client/,$d' "%s" | grep -v '^//' > "%t.dir/clock_lib/src/lib.rs"
// RUN: sed '1,/^\/\/ client/d' "%s" > "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: sed -i 's/clock_lib::timer(quiet())/clock_lib::timer(false)/' "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && not env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off %nanorust build -j 1 2>&1 | %FileCheck "%s"
// CHECK: mismatched types
use std::future::Future;

pub fn timer(n: u64) -> impl Future<Output = ()> + Send + 'static {
    async move {
        std::future::ready(n).await;
    }
}

// client
use std::future::Future;
use std::pin::{pin, Pin};
use std::task::{Context, Poll};

enum Side<A, B> {
    First(A),
    Second(B),
}

struct Race<A, B>(A, B);

impl<A: Future, B: Future> Future for Race<A, B> {
    type Output = Side<(A::Output, B), (B::Output, A)>;

    fn poll(self: Pin<&mut Self>, _: &mut Context<'_>) -> Poll<Self::Output> {
        Poll::Pending
    }
}

struct Both<A: Future, B: Future>(Task<A>, Task<B>);

enum Task<F: Future> {
    Waiting(Pin<Box<F>>),
    Done(F::Output),
}

fn join<A: Future, B: Future>(a: A, b: B) -> Both<A, B> {
    Both(Task::Waiting(Box::pin(a)), Task::Waiting(Box::pin(b)))
}

impl<A: Future, B: Future> Future for Both<A, B> {
    type Output = (A::Output, B::Output);

    fn poll(self: Pin<&mut Self>, _: &mut Context<'_>) -> Poll<Self::Output> {
        Poll::Pending
    }
}

async fn half(_from: &mut (impl Send + Unpin), _to: &mut (impl Send + Unpin)) {}

pub async fn pipe(a: impl Send + Unpin, b: impl Send + Unpin, delay: u64) {
    let quiet = || delay + 1;
    let (mut a, mut b, mut c, mut d) = (a, b, 0u32, 1u32);
    let mut tasks = pin!(join(half(&mut a, &mut b), half(&mut c, &mut d)));
    loop {
        match Race(tasks.as_mut(), pin!(clock_lib::timer(quiet()))).await {
            Side::First(_) => return,
            Side::Second(_) if quiet() > 0 => return,
            Side::Second(_) => {}
        }
    }
}

pub async fn forward(a: u32, b: u32) {
    pipe(a, b, 0).await
}
