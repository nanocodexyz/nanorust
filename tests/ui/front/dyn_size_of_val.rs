// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src"
// RUN: printf '[package]\nname="dyn_size_of_val"\nversion="0.1.0"\nedition="2021"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/good.rs" && cp "%t.dir/good.rs" "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: sed 's/-> usize/-> bool/' "%t.dir/good.rs" > "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && not env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1 2>&1 | %FileCheck "%s"
// CHECK: mismatched types

use std::mem::size_of_val;
use std::future::Future;

pub fn bytes(value: &dyn std::fmt::Debug) -> usize {
    size_of_val(value)
}

pub fn frame(fut: &dyn Future<Output = ()>) -> usize {
    size_of_val(fut)
}
