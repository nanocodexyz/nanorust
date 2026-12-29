// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src" "%t.dir/guard/src"
// RUN: printf '[package]\nname="consumer"\nversion="0.1.0"\nedition="2024"\n[dependencies]\nguard={path="guard"}\n' > "%t.dir/Cargo.toml"
// RUN: printf '[package]\nname="guard"\nversion="0.1.0"\nedition="2024"\n' > "%t.dir/guard/Cargo.toml"
// RUN: sed '/^\/\/ client/,$d' "%s" | grep -v '^//' > "%t.dir/guard/src/lib.rs"
// RUN: sed '1,/^\/\/ client/d' "%s" > "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: "%t.dir/target/debug/consumer"
// RUN: sed 's/let first: &u32/let first: \&u64/' "%t.dir/src/main.rs" > "%t.dir/wrong.rs" && mv "%t.dir/wrong.rs" "%t.dir/src/main.rs"
// RUN: cd "%t.dir" && not env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1 2>&1 | %FileCheck "%s"
// CHECK: mismatched types: expected &u64, found &u32

use std::pin::Pin;

pub struct Guard<'a, T>(&'a mut T);

impl<'a, T> Guard<'a, T> {
    pub fn new(value: &'a mut T) -> Self {
        Self(value)
    }
}

impl<T> Guard<'_, T> {
    pub fn get(&self) -> &T {
        self.0
    }

    pub fn as_pin_mut(&mut self) -> Pin<&mut T>
    where
        T: Unpin,
    {
        Pin::new(&mut *self.0)
    }
}

// client
use guard::Guard;
use std::pin::Pin;

fn replace<T: Unpin>(mut guard: Guard<'_, T>, next: T) {
    let pin: Pin<&mut T> = guard.as_pin_mut();
    *pin.get_mut() = next;
}

fn main() {
    let mut value = 17u32;
    let guard = Guard::new(&mut value);
    let first: &u32 = guard.get();
    assert_eq!(*first, 17);
    replace(guard, 42);
    assert_eq!(value, 42);
}
