// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src"
// RUN: printf '[package]\nname="async_prelude_poll"\nversion="0.1.0"\nedition="2024"\n' > "%t.dir/Cargo.toml"
// RUN: sed '1,/^$/d' "%s" > "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: sed -i 's/^    f.as_mut().poll(cx)$/    f.as_mut().poll(false)/' "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && not env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1 2>&1 | %FileCheck "%s"
// CHECK: mismatched types
// RUN: printf 'pub fn once(f: std::pin::Pin<&mut std::future::Ready<u32>>, cx: &mut std::task::Context) -> std::task::Poll<u32> { f.poll(cx) }\n' > "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: sed -i 's/edition="2024"/edition="2021"/' "%t.dir/Cargo.toml"
// RUN: cd "%t.dir" && not env PATH=/nonexistent NANORUST_HOME="%t.dir/old-home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1 --target-dir old 2>&1 | %FileCheck "%s" --check-prefix=OLD
// OLD: method not found
// RUN: sed -i '1i use std::future::Future;' "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && env PATH=/nonexistent NANORUST_HOME="%t.dir/old-home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1 --target-dir old

use std::task::{Context, Poll};

pub fn boxed(mut f: std::pin::Pin<Box<dyn std::future::Future<Output = u32>>>, cx: &mut Context<'_>) -> Poll<u32> {
    f.as_mut().poll(cx)
}

pub async fn forward<F: std::future::Future>(f: F) -> F::Output {
    let mut f = std::pin::pin!(f);
    std::future::poll_fn(|cx| f.as_mut().poll(cx)).await
}

pub async fn run(n: u32) -> u32 {
    forward(std::future::ready(n)).await
}
