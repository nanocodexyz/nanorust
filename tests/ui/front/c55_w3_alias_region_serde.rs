// RUN: rm -rf "%t" && mkdir -p "%t/dep/src" "%t/app/src"
// RUN: printf '[package]\nname = "serde_like_core"\nversion = "0.1.0"\nedition = "2024"\n' > "%t/dep/Cargo.toml"
// RUN: sed -n 's|^//DEP: ||p; s|^//DEP:$||p' "%s" > "%t/dep/src/lib.rs"
// RUN: printf '[package]\nname = "c55_w3_alias_region_serde_bin"\nversion = "0.1.0"\nedition = "2024"\n\n[dependencies]\nserde_like_core = { path = "../dep" }\n' > "%t/app/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t/app/src/main.rs"
// RUN: sh -c 'set -eu; front="$(dirname "$1")/nanorust-front"; env -i HOME="$HOME" NANORUST_SYSROOT_EXPORT="${NANORUST_SYSROOT_EXPORT:-}" PATH=/usr/bin:/bin NANORUST_REMOTE=off NANORUST_MAX_THREADS=1 "$front" compile-crate "$2/dep/src/lib.rs" --crate serde_like_core --edition 2024 --emit-nrx "$2/dep.nrx" --strict && env -i HOME="$HOME" NANORUST_SYSROOT_EXPORT="${NANORUST_SYSROOT_EXPORT:-}" PATH=/usr/bin:/bin NANORUST_REMOTE=off NANORUST_MAX_THREADS=1 "$front" compile-crate "$2/app/src/main.rs" --crate c55_w3_app --edition 2024 --extern "serde_like_core=$2/dep.nrx" --strict' _ "%nanorust" "%t"
// RUN: sh -c 'set -eu; env -i HOME="$HOME" NANORUST_SYSROOT_EXPORT="${NANORUST_SYSROOT_EXPORT:-}" PATH=/usr/bin:/bin NANORUST_REMOTE=off NANORUST_MAX_THREADS=1 CARGO_TARGET_DIR="$2/btarget" NANORUST_STORE="$2/bstore" "$1" build --manifest-path "$2/app/Cargo.toml"' _ "%nanorust" "%t"
// RUN: "%t/btarget/debug/c55_w3_alias_region_serde_bin" | FileCheck "%s"
// CHECK: c55-w3-alias-region-serde-ok
//DEP: pub trait Error: Sized {
//DEP:     fn custom(msg: &'static str) -> Self;
//DEP: }
//DEP:
//DEP: #[derive(Debug, PartialEq, Eq)]
//DEP: pub struct SimpleError(pub &'static str);
//DEP:
//DEP: impl Error for SimpleError {
//DEP:     fn custom(msg: &'static str) -> Self {
//DEP:         SimpleError(msg)
//DEP:     }
//DEP: }
//DEP:
//DEP: pub trait Visitor<'de>: Sized {
//DEP:     type Value;
//DEP:
//DEP:     fn visit_u64<E: Error>(self, _v: u64) -> Result<Self::Value, E> {
//DEP:         Err(E::custom("unexpected u64"))
//DEP:     }
//DEP:
//DEP:     fn visit_borrowed_str<E: Error>(self, _v: &'de str) -> Result<Self::Value, E> {
//DEP:         Err(E::custom("unexpected str"))
//DEP:     }
//DEP: }
//DEP:
//DEP: pub trait Deserializer<'de>: Sized {
//DEP:     type Error: Error;
//DEP:
//DEP:     fn deserialize_any<V>(self, visitor: V) -> Result<V::Value, Self::Error>
//DEP:     where
//DEP:         V: Visitor<'de>;
//DEP:
//DEP:     fn deserialize_u64<V>(self, visitor: V) -> Result<V::Value, Self::Error>
//DEP:     where
//DEP:         V: Visitor<'de>,
//DEP:     {
//DEP:         self.deserialize_any(visitor)
//DEP:     }
//DEP: }
//DEP:
//DEP: pub trait Deserialize<'de>: Sized {
//DEP:     fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
//DEP:     where
//DEP:         D: Deserializer<'de>;
//DEP: }
//DEP:
//DEP: pub struct U64De<E> {
//DEP:     val: u64,
//DEP:     _m: core::marker::PhantomData<E>,
//DEP: }
//DEP:
//DEP: impl<E> U64De<E> {
//DEP:     pub fn new(val: u64) -> Self {
//DEP:         Self {
//DEP:             val,
//DEP:             _m: core::marker::PhantomData,
//DEP:         }
//DEP:     }
//DEP: }
//DEP:
//DEP: impl<'de, E: Error> Deserializer<'de> for U64De<E> {
//DEP:     type Error = E;
//DEP:
//DEP:     fn deserialize_any<V>(self, visitor: V) -> Result<V::Value, Self::Error>
//DEP:     where
//DEP:         V: Visitor<'de>,
//DEP:     {
//DEP:         visitor.visit_u64(self.val)
//DEP:     }
//DEP: }
//DEP:
//DEP: impl<'de> Deserialize<'de> for u64 {
//DEP:     fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
//DEP:     where
//DEP:         D: Deserializer<'de>,
//DEP:     {
//DEP:         struct U64Vis;
//DEP:         impl<'de> Visitor<'de> for U64Vis {
//DEP:             type Value = u64;
//DEP:             fn visit_u64<E: Error>(self, v: u64) -> Result<u64, E> {
//DEP:                 Ok(v)
//DEP:             }
//DEP:         }
//DEP:         deserializer.deserialize_u64(U64Vis)
//DEP:     }
//DEP: }

use serde_like_core::{Deserialize, Deserializer, Error, SimpleError, U64De, Visitor};

struct StrDe<'de>(&'de str);

impl<'de> Deserializer<'de> for StrDe<'de> {
    type Error = SimpleError;

    fn deserialize_any<V>(self, visitor: V) -> Result<V::Value, Self::Error>
    where
        V: Visitor<'de>,
    {
        visitor.visit_borrowed_str(self.0)
    }
}

struct BorrowedLabel<'de>(&'de str);

impl<'de> Deserialize<'de> for BorrowedLabel<'de> {
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: Deserializer<'de>,
    {
        struct Vis;
        impl<'de> Visitor<'de> for Vis {
            type Value = BorrowedLabel<'de>;
            fn visit_borrowed_str<E: Error>(self, v: &'de str) -> Result<Self::Value, E> {
                Ok(BorrowedLabel(v))
            }
        }
        deserializer.deserialize_any(Vis)
    }
}

fn fmt_ref_dyn_debug(d: &dyn core::fmt::Debug) -> String {
    format!("{d:?}")
}

fn main() {
    let de = U64De::<SimpleError>::new(42);
    let n = u64::deserialize(de).expect("u64 deserialize");
    assert_eq!(n, 42);

    let s = BorrowedLabel::deserialize(StrDe("serde-region")).expect("str deserialize");
    assert_eq!(s.0, "serde-region");

    assert_eq!(0xffff_ffffu32.cast_signed(), -1i32);
    assert_eq!((-1i32).cast_unsigned(), 0xffff_ffffu32);
    assert_eq!(i32::MIN.wrapping_abs(), i32::MIN);
    assert_eq!((-7i32).unsigned_abs(), 7u32);

    let tag: &str = "ok";
    let rtag: &&str = &tag;
    assert_eq!(format!("{rtag}"), "ok");
    assert_eq!(fmt_ref_dyn_debug(&n), "42");

    println!("c55-w3-alias-region-serde-ok");
}
