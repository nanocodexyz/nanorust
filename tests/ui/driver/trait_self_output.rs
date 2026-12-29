// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src" "%t.dir/provider/src"
// RUN: printf '[package]\nname="consumer"\nversion="0.1.0"\nedition="2021"\n[dependencies]\nprovider={path="provider"}\n' > "%t.dir/Cargo.toml"
// RUN: printf '[package]\nname="provider"\nversion="0.1.0"\nedition="2021"\n' > "%t.dir/provider/Cargo.toml"
// RUN: sed '/^\/\/ client/,$d' "%s" | grep -v '^//' > "%t.dir/provider/src/lib.rs"
// RUN: sed '1,/^\/\/ client/d' "%s" > "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: sed 's/self.into_decoder()/(self as u32).into_decoder()/' "%t.dir/src/lib.rs" > "%t.dir/wrong.rs" && mv "%t.dir/wrong.rs" "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && not env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1 2>&1 | %FileCheck "%s"
// CHECK: ::from: Unsupported("method not found"

use std::marker::PhantomData;

pub trait Fail {}

pub struct Decoder<E>(pub u64, pub PhantomData<E>);

pub trait IntoDecoder<'de, E: Fail> {
    type Output;
    fn into_decoder(self) -> Self::Output;
}

impl<'de, E: Fail> IntoDecoder<'de, E> for u64 {
    type Output = Decoder<E>;

    fn into_decoder(self) -> Self::Output {
        Decoder(self, PhantomData)
    }
}

pub trait Convert<E> {
    type Output;
    fn convert(self) -> Self::Output;
}

impl<E> Convert<E> for u64 {
    type Output = Decoder<E>;

    fn convert(self) -> Self::Output {
        Decoder(self, PhantomData)
    }
}

// client
use provider::{Convert, Decoder, Fail, IntoDecoder};

pub trait Identifier<'de, E: Fail> {
    type Output;
    fn from(self) -> Self::Output;
}

impl<'de, E: Fail> Identifier<'de, E> for u64 {
    type Output = <u64 as IntoDecoder<'de, E>>::Output;

    fn from(self) -> Self::Output {
        self.into_decoder()
    }
}

pub fn convert<E>(value: u64) -> Decoder<E> {
    value.convert()
}
