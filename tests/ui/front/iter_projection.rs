// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src"
// RUN: printf '[package]\nname="iter_projection"\nversion="0.1.0"\nedition="2021"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off %nanorust build -j 1
// RUN: sed -i 's/Some(value)/Some(false)/' "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && not env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off %nanorust build -j 1 2>&1 | %FileCheck "%s"
// CHECK: mismatched types

use std::future::Future;

pub fn fill<T>(value: T, n: usize) -> Vec<Option<T>> {
    let mut out = std::iter::repeat_with(|| None).take(n).collect::<Vec<_>>();
    out[0] = Some(value);
    out
}

pub fn projected<F: Future>(value: F::Output, n: usize) -> Vec<Option<F::Output>> {
    let mut out = std::iter::repeat_with(|| None).take(n).collect::<Vec<_>>();
    out[0] = Some(value);
    out
}
