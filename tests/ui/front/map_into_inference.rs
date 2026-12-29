// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src" "%t.dir/empty"
// RUN: printf '[package]\nname="map_into_inference"\nversion="0.1.0"\nedition="2021"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && env PATH="%t.dir/empty" NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: sed 's/read::<u8>()/read()/' "%t.dir/src/lib.rs" > "%t.dir/src/bad.rs" && mv "%t.dir/src/bad.rs" "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && not env PATH="%t.dir/empty" NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1 2>&1 | %FileCheck "%s"
// CHECK: crate::ambiguous: Unsupported("type annotations needed"

use std::rc::Rc;
use std::sync::Arc;

trait Source<'de> {
    type Error;
}

trait Decode<'de>: Sized {
    fn decode<D: Source<'de>>(d: D) -> Result<Self, D::Error>;
}

impl<'de, T: Decode<'de>> Decode<'de> for Box<T> {
    fn decode<D: Source<'de>>(d: D) -> Result<Self, D::Error> {
        Decode::decode(d).map(Box::new)
    }
}

impl<'de, T: ?Sized> Decode<'de> for Rc<T>
where
    Box<T>: Decode<'de>,
{
    fn decode<D: Source<'de>>(d: D) -> Result<Self, D::Error> {
        Box::decode(d).map(Into::into)
    }
}

impl<'de, T: ?Sized> Decode<'de> for Arc<T>
where
    Box<T>: Decode<'de>,
{
    fn decode<D: Source<'de>>(d: D) -> Result<Self, D::Error> {
        Box::decode(d).map(Into::into)
    }
}

impl<'de> Decode<'de> for Box<str> {
    fn decode<D: Source<'de>>(_d: D) -> Result<Self, D::Error> {
        panic!()
    }
}

struct Input<T>(T);
struct Dest;

impl From<Input<u8>> for Dest {
    fn from(_: Input<u8>) -> Self {
        Dest
    }
}

impl From<Input<u16>> for Dest {
    fn from(_: Input<u16>) -> Self {
        Dest
    }
}

fn read<T>() -> Result<Input<T>, u8> {
    Err(5)
}

fn ambiguous() -> Result<Dest, u8> {
    read::<u8>().map(Into::into)
}
