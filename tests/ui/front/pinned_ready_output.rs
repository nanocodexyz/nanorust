// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src"
// RUN: printf '[package]\nname="pinned_ready_output"\nversion="0.1.0"\nedition="2021"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/good.rs" && cp "%t.dir/good.rs" "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: sed 's/Err(7u8)/Err(false)/' "%t.dir/good.rs" > "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && not env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1 2>&1 | %FileCheck "%s"
// CHECK: mismatched types

use std::future::{ready, Future};
use std::pin::Pin;

type Task<T> = Pin<Box<dyn Future<Output = Result<T, u8>>>>;

pub fn implicit() -> Task<usize> {
    Box::pin(ready(Ok(0)))
}

pub fn explicit() -> Task<u32> {
    Box::pin(ready(Err(7u8))) as Task<u32>
}

pub fn generic<T: 'static>() -> Task<T> {
    Box::pin(ready(Err(1u8)))
}

pub fn specialized() -> Task<bool> {
    generic::<bool>()
}
