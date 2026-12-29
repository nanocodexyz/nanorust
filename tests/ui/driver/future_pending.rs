// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src"
// RUN: printf '[package]\nname="future_pending"\nversion="0.1.0"\nedition="2021"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: sed -i 's/pending::<String>()/pending::<bool>()/' "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && not env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off %nanorust build -j 1 2>&1 | %FileCheck "%s"
// CHECK: mismatched types
use std::future::{Future, Pending, pending};
use std::pin::Pin;
use std::task::{Context, Poll};

pub async fn suspend() {
    std::future::pending::<()>().await;
}

pub async fn owned() -> String {
    pending::<String>().await
}

pub fn direct(f: Pin<&mut Pending<u64>>, cx: &mut Context<'_>) -> Poll<u64> {
    f.poll(cx)
}

pub fn qualified(cx: &mut Context<'_>) -> Poll<bool> {
    let mut f = core::future::pending::<bool>();
    Future::poll(Pin::new(&mut f), cx)
}

pub fn erase(f: &mut Pending<u32>) -> &mut dyn Future<Output = u32> {
    f
}
