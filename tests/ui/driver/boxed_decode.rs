// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src" "%t.dir/codec/src" "%t.dir/api/src"
// RUN: printf '[package]\nname="reader"\nversion="0.1.0"\nedition="2021"\n[dependencies]\ncodec={path="codec"}\napi={path="api"}\n' > "%t.dir/Cargo.toml"
// RUN: printf '[package]\nname="codec"\nversion="0.1.0"\nedition="2021"\n[dependencies]\napi={path="../api"}\n' > "%t.dir/codec/Cargo.toml"
// RUN: printf '[package]\nname="api"\nversion="0.1.0"\nedition="2021"\n' > "%t.dir/api/Cargo.toml"
// RUN: sed '/^\/\/ codec/,$d' "%s" | grep -v '^//' > "%t.dir/api/src/lib.rs"
// RUN: sed '1,/^\/\/ codec/d; /^\/\/ reader/,$d' "%s" > "%t.dir/codec/src/lib.rs"
// RUN: sed '1,/^\/\/ reader/d' "%s" > "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: echo 'pub fn ambiguous() -> Result<Payload, bool> { Err(false).map(Payload::from) }' >> "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && not env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 NANORUST_FULL_DIAGNOSTICS=1 %nanorust build -j 1 2>&1 | %FileCheck "%s"
// CHECK: type annotations needed

pub trait Source {
    type Error;
}

pub trait Decode<'a>: Sized {
    fn decode<D: Source>(input: D) -> Result<Self, D::Error>;
}

impl<'a, T: Decode<'a>> Decode<'a> for Box<T> {
    fn decode<D: Source>(input: D) -> Result<Self, D::Error> {
        T::decode(input).map(Box::new)
    }
}

// codec
use api::{Source, Decode};

#[repr(transparent)]
pub struct Raw(str);

impl<'a> Decode<'a> for Box<Raw> {
    fn decode<D: Source>(_: D) -> Result<Self, D::Error> {
        loop {}
    }
}

// reader
use api::{Source, Decode};
use codec::Raw;
use std::sync::Arc;

pub struct Payload;

impl From<Box<Raw>> for Payload {
    fn from(_: Box<Raw>) -> Self {
        Self
    }
}

impl From<&Raw> for Payload {
    fn from(_: &Raw) -> Self {
        Self
    }
}

impl From<Arc<Raw>> for Payload {
    fn from(_: Arc<Raw>) -> Self {
        Self
    }
}

impl<'a> Decode<'a> for Payload {
    fn decode<D: Source>(input: D) -> Result<Self, D::Error> {
        Box::<Raw>::decode(input).map(Self::from)
    }
}
