// RUN: rm -rf "%t" && mkdir -p "%t/app/src"
// RUN: printf '[package]\nname = "c54_front_dunce_serde_core_bin"\nversion = "0.1.0"\nedition = "2024"\n' > "%t/app/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t/app/src/main.rs"
// RUN: sh -c 'set -eu; env -i HOME="$HOME" PATH=/usr/bin:/bin NANORUST_COLD_FRONT=1 NANORUST_NO_RUSTC=1 NANORUST_MAX_THREADS=1 CARGO_TARGET_DIR="$2/btarget" NANORUST_STORE="$2/bstore" "$1" build --manifest-path "$2/app/Cargo.toml"' _ "%nanorust" "%t"
// RUN: "%t/btarget/debug/c54_front_dunce_serde_core_bin" | FileCheck "%s"
// CHECK: c54-dunce-serde-core-ok

use std::num::NonZeroI8;

#[cfg(any(windows, test))]
fn windows_or_test_only(x: u32) -> u32 {
    x + 1
}

#[test]
fn bare_test_fn_stripped_in_build() {
    assert_eq!(windows_or_test_only(41), 42);
}

trait MiniVisitor {
    type Value;
    fn visit_i64(self, v: i64) -> Result<Self::Value, &'static str>;
}

struct I8Visitor;

impl MiniVisitor for I8Visitor {
    type Value = i8;
    fn visit_i64(self, v: i64) -> Result<Self::Value, &'static str> {
        Self::Value::try_from(v).map_err(|_| "overflow")
    }
}

struct NzI8Visitor;

impl MiniVisitor for NzI8Visitor {
    type Value = NonZeroI8;
    fn visit_i64(self, v: i64) -> Result<Self::Value, &'static str> {
        let n = i8::try_from(v).map_err(|_| "overflow")?;
        Self::Value::new(n).ok_or("zero")
    }
}

fn main() {
    assert_eq!(I8Visitor.visit_i64(12), Ok(12i8));
    assert_eq!(I8Visitor.visit_i64(999), Err("overflow"));
    assert_eq!(NzI8Visitor.visit_i64(7).unwrap().get(), 7);
    assert_eq!(NzI8Visitor.visit_i64(0), Err("zero"));
    println!("c54-dunce-serde-core-ok");
}
