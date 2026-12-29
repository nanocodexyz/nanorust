// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src"
// RUN: printf '[package]\nname="deferred_scalar_cast"\nversion="0.1.0"\nedition="2021"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/good.rs" && cp "%t.dir/good.rs" "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: sed 's/value: u32/value: (u32, u32)/' "%t.dir/good.rs" > "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && not env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1 2>&1 | %FileCheck "%s"
// CHECK: cast kind

use std::future::Future;
use std::pin::Pin;

async fn previous(value: u32) -> usize {
    let mut end = None;
    let mut total = 0usize;
    for _ in 0..2 {
        if let Some(e) = end {
            total += e as usize;
        }
        end = Some(value);
    }
    total
}

pub fn boxed(value: u32) -> Pin<Box<dyn Future<Output = usize>>> {
    Box::pin(previous(value))
}
