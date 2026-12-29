// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src" "%t.dir/stub/src"
// RUN: printf '[package]\nname="debug_shared_ref"\nversion="0.1.0"\nedition="2024"\n[dependencies]\nrenamed={package="inert_stub",path="stub"}\n' > "%t.dir/Cargo.toml"
// RUN: printf '[package]\nname="inert_stub"\nversion="0.1.0"\nedition="2024"\n' > "%t.dir/stub/Cargo.toml"
// RUN: printf 'pub fn empty() {}\n' > "%t.dir/stub/src/lib.rs"
// RUN: grep -v '^//' "%s" > "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: timeout 10 "%t.dir/target/debug/debug_shared_ref" | %FileCheck "%s"
// CHECK: Envelope { item: value=42 }
// CHECK-NEXT: value=42 alt
// CHECK-NEXT: true 1
// CHECK-NEXT: true 0
// CHECK-NEXT: 2a 2A
// RUN: printf 'struct Hidden; fn show(_: &dyn std::fmt::Debug) {} fn main(){let x=Hidden;show(&&&x);}\n' > "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && not env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1 2>&1 | %FileCheck "%s" --check-prefix=INVALID
// INVALID: cold-front refused

use std::fmt::{self, Debug, Formatter, Write};

struct Item(u32);

impl Debug for Item {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        if self.0 == 0 {
            return Err(fmt::Error);
        }
        if f.alternate() {
            return f.write_str("alt");
        }
        write!(f, "value={}", self.0)
    }
}

struct Envelope<'a>(&'a Item);

impl Debug for Envelope<'_> {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        f.debug_struct("Envelope").field("item", &self.0).finish()
    }
}

struct Sink(u32);

impl Write for Sink {
    fn write_str(&mut self, _: &str) -> fmt::Result {
        self.0 += 1;
        Err(fmt::Error)
    }
}

fn check_error(value: &dyn Debug) {
    let mut sink = Sink(0);
    let result = write!(&mut sink, "{:?}", value);
    println!("{} {}", result.is_err(), sink.0);
}

fn main() {
    let item = Item(42);
    println!("{:?}", Envelope(&item));
    let nested: &dyn Debug = &&&item;
    println!("{:?} {:#?}", nested, nested);
    check_error(&&&item);
    check_error(&&Item(0));
    let number: &dyn Debug = &&item.0;
    println!("{:x?} {:X?}", number, number);
}
