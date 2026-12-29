// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src"
// RUN: printf '[package]\nname="arc_dyn_display"\nversion="0.1.0"\nedition="2024"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: timeout 10 "%t.dir/target/debug/arc_dyn_display" | %FileCheck "%s"
// CHECK: show=37 debug=37 2
// CHECK-NEXT: show=37|show=37|show=37
// CHECK-NEXT: true 1
// CHECK-NEXT: true 0
// CHECK-NEXT: 1 show=37
// RUN: printf 'use std::sync::Arc; fn main() {let v: Arc<dyn std::fmt::Debug>=Arc::new(1u32); println!("{}",v);}\n' > "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && not env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1 2>&1 | %FileCheck "%s" --check-prefix=INVALID
// INVALID: cold-front refused

use std::error::Error;
use std::fmt::{self, Debug, Display, Formatter, Write};
use std::sync::Arc;

#[repr(align(64))]
struct Item(u32);

impl Error for Item {}

impl Debug for Item {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        write!(f, "debug={}", self.0)
    }
}

impl Display for Item {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        if f.alternate() {
            return Err(fmt::Error);
        }
        write!(f, "show={}", self.0)
    }
}

struct Forward<'a>(&'a Arc<dyn Error + Send + Sync>);

impl Display for Forward<'_> {
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        Display::fmt(self.0, f)?;
        f.write_str("|")?;
        Display::fmt(&self.0, f)?;
        f.write_str("|")?;
        <Arc<dyn Error + Send + Sync> as Display>::fmt(self.0, f)
    }
}

struct Sink(u32);

impl Write for Sink {
    fn write_str(&mut self, _: &str) -> fmt::Result {
        self.0 += 1;
        Err(fmt::Error)
    }
}

fn main() {
    let a: Arc<dyn Error + Send + Sync> = Arc::new(Item(37));
    let b = Arc::clone(&a);
    println!("{} {:?} {}", a, b, Arc::strong_count(&a));
    println!("{}", Forward(&a));
    let mut sink = Sink(0);
    let result = write!(&mut sink, "{}", Forward(&a));
    println!("{} {}", result.is_err(), sink.0);
    let mut other = Sink(0);
    let result = write!(&mut other, "{:#}", Forward(&b));
    println!("{} {}", result.is_err(), other.0);
    drop(b);
    println!("{} {}", Arc::strong_count(&a), a);
}
