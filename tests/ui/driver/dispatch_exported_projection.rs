// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src" "%t.dir/provider/src"
// RUN: printf '[package]\nname="reader"\nversion="0.1.0"\nedition="2021"\n[dependencies]\nprovider={path="provider"}\n' > "%t.dir/Cargo.toml"
// RUN: printf '[package]\nname="provider"\nversion="0.1.0"\nedition="2021"\n' > "%t.dir/provider/Cargo.toml"
// RUN: sed '/^\/\/ reader/,$d' "%s" | grep -v '^//' > "%t.dir/provider/src/lib.rs"
// RUN: sed '1,/^\/\/ reader/d' "%s" > "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: sed -i 's/Guard<Owned<u32>>/Guard<Owned<u16>>/' "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && not env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1 2>&1 | %FileCheck "%s"
// CHECK: cold-front refused

pub trait Raw {
    type Base;
    fn raw(&self) -> *const Self::Base;
}

pub trait Pointer: Raw {}

pub struct Owned<T>(T);

impl<T> Pointer for Owned<T> {}

impl<T> Raw for Owned<T> {
    type Base = T;
    fn raw(&self) -> *const T {
        &self.0
    }
}

pub struct Guard<P>(P);

pub trait AsRaw<T> {
    fn as_raw(&self) -> *const T;
}

impl<P: Pointer> AsRaw<P::Base> for &Guard<P> {
    fn as_raw(&self) -> *const P::Base {
        self.0.raw()
    }
}

pub struct Slot<P>(P);

impl<P: Pointer> Slot<P> {
    pub fn compare<C: AsRaw<P::Base>>(&self, current: C) -> bool {
        self.0.raw() == current.as_raw()
    }
}

// reader
use provider::{Guard, Owned, Slot};

pub fn same(slot: &Slot<Owned<u32>>, guard: &Guard<Owned<u32>>) -> bool {
    slot.compare(guard)
}
