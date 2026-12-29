// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src" "%t.dir/provider/src"
// RUN: printf '[package]\nname="consumer"\nversion="0.1.0"\nedition="2021"\n[dependencies]\nprovider={path="provider"}\n' > "%t.dir/Cargo.toml"
// RUN: printf '[package]\nname="provider"\nversion="0.1.0"\nedition="2021"\n' > "%t.dir/provider/Cargo.toml"
// RUN: sed '/^\/\/ client/,$d' "%s" | grep -v '^//' > "%t.dir/provider/src/lib.rs"
// RUN: sed '1,/^\/\/ client/d' "%s" > "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: sed 's/type Done = S::Done;/type Done = u8;/' "%t.dir/src/lib.rs" > "%t.dir/wrong.rs" && mv "%t.dir/wrong.rs" "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && not env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1 2>&1 | %FileCheck "%s"
// CHECK: crate::send: Type("mismatched types:
// CHECK-SAME: found core::result::Result<u8,

pub trait Sink {
    type Done;
    type Error;
    fn forward<T: Emit>(self, value: &T) -> Result<Self::Done, Self::Error>;
}

pub trait Emit {
    fn emit<S: Sink>(&self, sink: S) -> Result<S::Done, S::Error>;
}

// client
use provider::{Emit, Sink};

pub struct Wrapped<S> {
    inner: S,
}

impl<S: Sink> Sink for Wrapped<S> {
    type Done = S::Done;
    type Error = S::Error;

    fn forward<T: Emit>(self, value: &T) -> Result<Self::Done, Self::Error> {
        value.emit(self)
    }
}

pub fn send<S: Sink, T: Emit>(sink: S, value: &T) -> Result<S::Done, S::Error> {
    value.emit(Wrapped { inner: sink })
}
