// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src" "%t.dir/stub/src"
// RUN: printf '[package]\nname="dyn_debug_ref"\nversion="0.1.0"\nedition="2024"\n[dependencies]\nrenamed={package="inert_stub",path="stub"}\n' > "%t.dir/Cargo.toml"
// RUN: printf '[package]\nname="inert_stub"\nversion="0.1.0"\nedition="2024"\n' > "%t.dir/stub/Cargo.toml"
// RUN: printf 'pub fn empty() {}\n' > "%t.dir/stub/src/lib.rs"
// RUN: grep -v '^//' "%s" > "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: timeout 10 "%t.dir/target/debug/dyn_debug_ref" | %FileCheck "%s"
// CHECK: Field { value: item=17 } 17
// CHECK-NEXT: item=17 alt
// CHECK-NEXT: true 1
// CHECK-NEXT: true 0
// RUN: printf 'trait Hidden {} fn show(x: &dyn Hidden, f: &mut std::fmt::Formatter) -> std::fmt::Result { std::fmt::Debug::fmt(&x,f) } fn main() {}\n' > "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && not env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1 2>&1 | %FileCheck "%s" --check-prefix=INVALID
// INVALID: cold-front refused

use std::fmt::{self, Debug, Formatter, Write};

trait Tag: Debug {
    fn tag(&self) -> u32;
}

struct Item(u32);

impl Tag for Item {
    fn tag(&self) -> u32 {
        self.0
    }
}

impl Debug for Item {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        if self.0 == 0 {
            return Err(fmt::Error);
        }
        if f.alternate() {
            return f.write_str("alt");
        }
        write!(f, "item={}", self.0)
    }
}

struct Field<'a>(&'a dyn Tag);

impl Debug for Field<'_> {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        f.debug_struct("Field").field("value", &self.0).finish()
    }
}

struct Forward<'a>(&'a dyn Tag);

impl Debug for Forward<'_> {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        Debug::fmt(&self.0, f)
    }
}

struct Sink(u32);

impl Write for Sink {
    fn write_str(&mut self, _: &str) -> fmt::Result {
        self.0 += 1;
        Err(fmt::Error)
    }
}

fn check(value: &dyn Tag) {
    let mut sink = Sink(0);
    let result = write!(&mut sink, "{:?}", Forward(value));
    println!("{} {}", result.is_err(), sink.0);
}

fn main() {
    let item = Item(17);
    let value: &dyn Tag = &item;
    println!("{:?} {}", Field(value), value.tag());
    println!("{:?} {:#?}", Forward(value), Forward(value));
    check(value);
    check(&Item(0));
}
