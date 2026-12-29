// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src"
// RUN: printf '[package]\nname="generic_let_else_drop"\nversion="0.1.0"\nedition="2021"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: sed -i 's/Some(value)$/Some(false)/' "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && not env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off %nanorust build -j 1 2>&1 | %FileCheck "%s"
// CHECK: mismatched types
use std::task::Poll;

pub fn take<T>(next: Poll<Option<T>>) -> Option<T> {
    let Poll::Ready(value) = next else { return None };
    let Some(value) = value else { return None };
    Some(value)
}

pub fn owned(next: Poll<Option<String>>) -> Option<String> {
    take(next)
}

pub fn plain(next: Poll<Option<u32>>) -> Option<u32> {
    take(next)
}
