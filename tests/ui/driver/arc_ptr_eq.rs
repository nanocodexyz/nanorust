// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src" "%t.dir/stub/src"
// RUN: printf '[package]\nname="arc_ptr_eq"\nversion="0.1.0"\nedition="2024"\n[dependencies]\nrenamed={package="inert_stub",path="stub"}\n' > "%t.dir/Cargo.toml"
// RUN: printf '[package]\nname="inert_stub"\nversion="0.1.0"\nedition="2024"\n' > "%t.dir/stub/Cargo.toml"
// RUN: printf 'pub fn empty() {}\n' > "%t.dir/stub/src/lib.rs"
// RUN: grep -v '^//' "%s" > "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: timeout 10 "%t.dir/target/debug/arc_ptr_eq" | %FileCheck "%s"
// CHECK: strong true false
// CHECK-NEXT: weak true true false
// CHECK-NEXT: expired true false
// CHECK-NEXT: sized true false
// RUN: printf 'use std::sync::Weak; fn same(a: &Weak<u32>, b: &Weak<i32>) -> bool { Weak::ptr_eq(a,b) } fn main() {}\n' > "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && not env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 NANORUST_FULL_DIAGNOSTICS=1 %nanorust build -j 1 2>&1 | %FileCheck "%s" --check-prefix=INVALID
// INVALID: mismatched types

use std::sync::{Arc, Weak};

trait Label {}

struct Item(u32);

impl Label for Item {}

fn same<T: ?Sized>(a: &Weak<T>, b: &Weak<T>) -> bool {
    Weak::ptr_eq(a, b)
}

fn main() {
    let a: Arc<dyn Label> = Arc::new(Item(7));
    let b = a.clone();
    let c: Arc<dyn Label> = Arc::new(Item(7));
    println!("strong {} {}", Arc::ptr_eq(&a, &b), Arc::ptr_eq(&a, &c));
    let x = Arc::downgrade(&a);
    let y = Arc::downgrade(&b);
    let z = Arc::downgrade(&c);
    let copied = x.clone();
    println!("weak {} {} {}", Weak::ptr_eq(&x, &y), same(&x, &copied), same(&x, &z));
    drop(a);
    drop(b);
    drop(c);
    println!("expired {} {}", same(&x, &y), same(&x, &z));
    let left = Arc::new(Item(7));
    let right = Arc::new(Item(left.0));
    let weak = Arc::downgrade(&left);
    println!("sized {} {}", same(&weak, &weak.clone()), same(&weak, &Arc::downgrade(&right)));
}
