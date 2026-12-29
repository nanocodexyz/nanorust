// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src"
// RUN: printf '[package]\nname="needs_drop_fn_ptr"\nversion="0.1.0"\nedition="2021"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: echo 'pub fn bad() -> fn() -> u8 { std::mem::needs_drop::<String> }' > "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && not env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1 2>&1 | %FileCheck "%s"
// CHECK: mismatched types

use std::mem::needs_drop;

pub fn query() -> fn() -> bool {
    needs_drop::<String>
}

pub fn typed() -> bool {
    let check: fn() -> bool = needs_drop::<u64>;
    check()
}

fn generic<T: ?Sized>() -> fn() -> bool {
    needs_drop::<T>
}

pub fn slice() -> fn() -> bool {
    generic::<[String]>()
}

pub fn direct() -> bool {
    needs_drop::<[String]>()
}

pub fn local_item() -> bool {
    let check = needs_drop::<String>;
    check()
}
