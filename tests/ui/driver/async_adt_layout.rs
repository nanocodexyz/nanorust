// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src"
// RUN: printf '[package]\nname="async_adt_layout"\nversion="0.1.0"\nedition="2021"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/good.rs" && cp "%t.dir/good.rs" "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: sed 's/|item| item.read()/|item: bool| item/' "%t.dir/good.rs" > "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && not env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1 2>&1 | %FileCheck "%s"
// CHECK: mismatched types

use std::future::Future;
use std::pin::Pin;

pub struct Item(bool);

impl Item {
    fn read(&mut self) -> bool {
        self.0
    }
}

fn infer<T, F: FnMut(&mut Item) -> T>(f: F) -> F {
    f
}

macro_rules! callback {
    ($f:expr) => {
        infer($f)
    };
}

async fn read(item: &mut Item) -> bool {
    let mut f = callback!(|item| item.read());
    f(item)
}

pub async fn relay(item: &mut Item) -> bool {
    read(item).await
}

pub fn boxed(item: &mut Item) -> Pin<Box<dyn Future<Output = bool> + '_>> {
    Box::pin(read(item))
}
