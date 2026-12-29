// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src" "%t.dir/codec/src" "%t.dir/api/src"
// RUN: printf '[package]\nname="reader"\nversion="0.1.0"\nedition="2021"\n[dependencies]\ncodec={path="codec"}\napi={path="api"}\n' > "%t.dir/Cargo.toml"
// RUN: printf '[package]\nname="codec"\nversion="0.1.0"\nedition="2021"\n[dependencies]\napi={path="../api"}\n' > "%t.dir/codec/Cargo.toml"
// RUN: printf '[package]\nname="api"\nversion="0.1.0"\nedition="2021"\n' > "%t.dir/api/Cargo.toml"
// RUN: sed '/^\/\/ codec/,$d' "%s" | grep -v '^//' > "%t.dir/api/src/lib.rs"
// RUN: sed '1,/^\/\/ codec/d; /^\/\/ reader/,$d' "%s" > "%t.dir/codec/src/lib.rs"
// RUN: sed '1,/^\/\/ reader/d' "%s" > "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: sed -i 's/decode_key(7u8)/decode_key(false)/' "%t.dir/src/lib.rs"
// RUN: cd "%t.dir" && not env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1 2>&1 | %FileCheck "%s"
// CHECK: cold-front refused

pub trait Decode {
    fn decode_key<T>(self, visitor: T) -> T;
}

#[macro_export]
macro_rules! forward {
    ($name:ident) => {
        fn $name<T>(self, visitor: T) -> T {
            visitor
        }
    };
}

// codec
extern crate api as wire;

pub mod de {
    use wire::forward;

    pub struct Key;

    impl wire::Decode for Key {
        forward! { decode_key }
    }
}

pub struct Compact;
pub struct Writer<W, F = Compact>(pub W, pub F);

impl<W> Writer<W> {
    pub fn new(value: W) -> Self {
        Writer(value, Compact)
    }
}

// reader
use api::Decode;

pub fn read() -> u8 {
    codec::de::Key.decode_key(7u8)
}

pub fn write(value: u32) -> codec::Writer<u32, codec::Compact> {
    codec::Writer::new(value)
}
