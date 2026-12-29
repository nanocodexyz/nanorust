// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src"
// RUN: printf '[package]\nname="static_nested_callback"\nversion="0.1.0"\nedition="2024"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/good.rs"
// RUN: python3 -c 'for i in range(256): print(f"pub struct Padding{i};")' >> "%t.dir/good.rs"
// RUN: cp "%t.dir/good.rs" "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: sed '/fn apply/s/Vec<u8>/Vec<u16>/' "%t.dir/good.rs" > "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && not env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1 2>&1 | %FileCheck "%s"
// CHECK: static initializer

use std::future::Future;
use std::pin::Pin;

pub struct Scope<'v>(&'v mut u8);
type Task<'a, T> = Pin<Box<dyn Future<Output = T> + 'a>>;
type Callback = for<'a> fn(&'a mut Scope<'_>, &'a [Vec<u8>]) -> Task<'a, i32>;

pub enum State {
    Active,
    Inactive,
}

pub struct Record {
    pub labels: &'static [&'static str],
    pub state: State,
    pub shared: bool,
    pub apply: Callback,
}

mod table {
    use super::{Record, Scope, State, Task};

    pub static ITEM: Record = Record {
        labels: &["left", "right"],
        state: State::Active,
        shared: false,
        apply,
    };

    fn apply<'a>(_ctx: &'a mut Scope<'_>, _args: &'a [Vec<u8>]) -> Task<'a, i32> {
        Box::pin(async { 3 })
    }
}

pub fn labels() -> &'static [&'static str] {
    table::ITEM.labels
}

pub fn record() -> &'static Record {
    &table::ITEM
}

pub fn same(r: &Record) -> bool {
    std::ptr::eq(r, &table::ITEM)
}

pub async fn lookup() -> Option<&'static Record> {
    Some(&table::ITEM)
}
