// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src"
// RUN: printf '[package]\nname="async_poll"\nversion="0.1.0"\nedition="2024"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 NANORUST_MAX_THREADS=1 %nanorust build -j 1 --target-dir one
// RUN: cd "%t.dir" && env PATH=/nonexistent NANORUST_HOME="%t.dir/parallel" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 NANORUST_MAX_THREADS=4 %nanorust build -j 4 --target-dir four
// RUN: cd "%t.dir" && cmp one/native/debug/cache/async_poll-*.o four/native/debug/cache/async_poll-*.o
// RUN: printf 'pub async fn invalid() -> u32 { poll_fn(|_| { let v = fetch()?; Poll::Ready(v) }).await }\n' >> "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && not env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1 2>&1 | %FileCheck "%s"
// CHECK: crate::invalid: Unsupported("? in a fn that does not return Option or Result"

use std::future::{Future, poll_fn};
use std::task::{Context, Poll};

fn proceed(_: &mut Context<'_>) -> Poll<()> {
    Poll::Ready(())
}

fn number(_: &mut Context<'_>) -> Poll<u32> {
    Poll::Ready(41)
}

pub async fn direct() -> u32 {
    poll_fn(proceed).await;
    poll_fn(number).await + 1
}

fn fetch() -> Result<u32, u8> {
    Ok(3)
}

pub async fn wait() -> Result<u32, u8> {
    let mut slot = None;
    poll_fn(|_| {
        if slot.is_none() {
            slot = Some(fetch()?);
        }
        if slot.is_some() {
            Poll::Ready(Ok::<(), u8>(()))
        } else {
            Poll::Pending
        }
    })
    .await?;
    Ok(slot.unwrap())
}

pub fn make() -> impl Future<Output = Result<u32, u8>> {
    async { wait().await }
}

pub async fn optional() -> Option<Result<u32, u8>> {
    poll_fn(|_| {
        let v = fetch()?;
        Poll::Ready(Some(Ok::<u32, u8>(v)))
    })
    .await
}

fn generic<T: Default>(_: &mut Context<'_>) -> Poll<T> {
    Poll::Ready(T::default())
}

pub async fn typed() -> u32 {
    poll_fn(generic::<u32>).await
}
