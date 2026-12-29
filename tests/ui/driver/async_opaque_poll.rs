// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src" "%t.dir/clock_lib/src"
// RUN: printf '[package]\nname="async_opaque_poll"\nversion="0.1.0"\nedition="2021"\n[dependencies]\nclock_lib={path="clock_lib"}\n' > "%t.dir/Cargo.toml"
// RUN: printf '[package]\nname="clock_lib"\nversion="0.1.0"\nedition="2021"\n' > "%t.dir/clock_lib/Cargo.toml"
// RUN: sed '/^\/\/ client/,$d' "%s" | grep -v '^//' > "%t.dir/clock_lib/src/lib.rs"
// RUN: sed '1,/^\/\/ client/d' "%s" > "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: sed -i 's/clock_lib::timer(n)/clock_lib::timer(false)/' "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && not env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off %nanorust build -j 1 2>&1 | %FileCheck "%s"
// CHECK: mismatched types
use std::future::Future;

pub fn timer(n: u64) -> impl Future<Output = u64> + Send + 'static {
    async move { std::future::ready(n).await }
}

// client
use std::future::Future;
use std::pin::{pin, Pin};
use std::task::{Context, Poll};

struct Relay<F>(F);

impl<F: Future + Unpin> Future for Relay<F> {
    type Output = F::Output;

    fn poll(self: Pin<&mut Self>, cx: &mut Context<'_>) -> Poll<Self::Output> {
        Pin::new(&mut self.get_mut().0).poll(cx)
    }
}

pub async fn pipe(n: u64) -> u64 {
    Relay(pin!(clock_lib::timer(n))).await
}

pub async fn direct(n: u64) -> u64 {
    clock_lib::timer(n).await
}
