// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src"
// RUN: printf '[package]\nname="dispatch_instance"\nversion="0.1.0"\nedition="2021"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: sed -i 's/AsRaw<P::Base>>(owner/AsRaw<u16>>(owner/' "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && not env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1 2>&1 | %FileCheck "%s"
// CHECK: cold-front refused

pub trait Pointer {
    type Base;
    fn raw(&self) -> *const Self::Base;
}

pub struct Owned<T>(T);

impl<T> Pointer for Owned<T> {
    type Base = T;
    fn raw(&self) -> *const T {
        &self.0
    }
}

pub struct Guard<P>(P);

trait AsRaw<T> {
    fn as_raw(&self) -> *const T;
}

impl<P: Pointer> AsRaw<P::Base> for &Guard<P> {
    fn as_raw(&self) -> *const P::Base {
        self.0.raw()
    }
}

fn compare<P: Pointer, C: AsRaw<P::Base>>(owner: &P, current: C) -> bool {
    owner.raw() == current.as_raw()
}

fn forward<P: Pointer>(owner: &P, guard: &Guard<P>) -> bool {
    compare(owner, guard)
}

pub fn same(owner: &Owned<u32>, guard: &Guard<Owned<u32>>) -> bool {
    forward(owner, guard)
}
