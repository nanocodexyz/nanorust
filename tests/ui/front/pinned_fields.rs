// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src"
// RUN: printf '[package]\nname="pinned_fields"\nversion="0.1.0"\nedition="2024"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: sed 's/pair\.1/pair.missing/' "%t.dir/src/lib.rs" > "%t.dir/wrong.rs" && mv "%t.dir/wrong.rs" "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && not env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1 2>&1 | %FileCheck "%s"
// CHECK: crate::tuple: Type("no such field on a tuple"

use std::pin::Pin;

pub struct Inner {
    count: u64,
}

pub trait Increment {
    fn increment(self: Pin<&mut Self>);
}

impl Increment for Inner {
    fn increment(mut self: Pin<&mut Self>) {
        self.count += 1;
    }
}

pub struct Outer<T> {
    guard: u64,
    inner: T,
}

impl<T: Copy> Outer<T> {
    fn read(self: Pin<&mut Self>) -> T {
        self.inner
    }
}

pub fn generic(pair: Pin<&mut Outer<u32>>) -> u32 {
    Outer::read(pair)
}

impl Outer<Inner> {
    pub fn increment(mut self: Pin<&mut Self>) {
        Pin::new(&mut self.inner).increment();
    }

    pub fn count(self: Pin<&mut Self>) -> u64 {
        self.inner.count
    }
}

pub fn shared(p: Pin<&Outer<Inner>>) -> u64 {
    p.inner.count
}

pub fn boxed(p: Pin<Box<Outer<Inner>>>) -> u64 {
    p.inner.count
}

pub fn tuple(pair: Pin<&(u32, u64)>) -> u64 {
    pair.1
}
