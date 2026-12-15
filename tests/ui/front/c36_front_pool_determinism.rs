// RUN: rm -rf "%t" && mkdir -p "%t/src" "%t/seed/src" "%t/home"
// RUN: printf '[package]\nname = "seed"\nversion = "0.1.0"\nedition = "2024"\n' > "%t/seed/Cargo.toml"
// RUN: printf 'fn main() { println!("seed"); }\n' > "%t/seed/src/main.rs"
// RUN: sh -c 'set -eu; bd=$(dirname "$1"); env NANORUST_HOME="$2/home" NANORUST_BACKEND="$bd/librustc_codegen_nanorust.so" NANORUST_BACKEND_BY_PATH=1 NANORUST_COLD_FRONT=0 CARGO_TARGET_DIR="$2/seed/target" NANORUST_STORE="$2/seed/store" "$1" build --manifest-path "$2/seed/Cargo.toml"' _ "%nanorust" "%t"
// RUN: printf '[package]\nname = "det_pool"\nversion = "0.1.0"\nedition = "2024"\n' > "%t/Cargo.toml"
// RUN: cp "%s" "%t/src/lib.rs"
// RUN: sh -c 'set -eu; bd=$(dirname "$1"); for n in 1 4 16; do env NANORUST_HOME="$2/home" NANORUST_BACKEND="$bd/librustc_codegen_nanorust.so" NANORUST_BACKEND_BY_PATH=1 NANORUST_COLD_FRONT=1 NANORUST_NO_RUSTC=1 NANORUST_MAX_THREADS="$n" CARGO_TARGET_DIR="$2/t$n" NANORUST_STORE="$2/s$n" "$1" build --lib --manifest-path "$2/Cargo.toml"; done; r1=$(find "$2/t1/debug" -name "libdet_pool*.rlib" | head -n 1); r4=$(find "$2/t4/debug" -name "libdet_pool*.rlib" | head -n 1); r16=$(find "$2/t16/debug" -name "libdet_pool*.rlib" | head -n 1); test -n "$r1" && test -n "$r4" && test -n "$r16"; cmp "$r1" "$r4"; cmp "$r1" "$r16"' _ "%nanorust" "%t"

pub fn f0(x: u64) -> u64 { x.wrapping_mul(3).wrapping_add(1) }
pub fn f1(x: u64) -> u64 { f0(x) ^ x.rotate_left(7) }
pub fn f2(x: u64) -> u64 { f1(x).wrapping_add(f0(x >> 3)) }
pub fn f3(x: u64) -> u64 { f2(x).rotate_right(5) ^ f1(x + 1) }
pub fn f4(x: u64) -> u64 { let mut s = 0u64; for i in 0..8 { s = s.wrapping_add(f3(x ^ i)); } s }
pub fn f5(v: &[u64]) -> u64 { let mut a = 1u64; for &x in v { a = f4(a ^ x); } a }
pub fn f6(n: usize) -> Vec<u64> { let mut out = Vec::with_capacity(n); for i in 0..n { out.push(f4(i as u64)); } out }
pub fn f7(n: usize) -> u64 { let v = f6(n); f5(&v) }
pub fn f8(a: u64, b: u64) -> u64 { f3(a).wrapping_add(f3(b)) }
pub fn f9(a: u64, b: u64) -> u64 { f8(a, b) ^ f4(a ^ b) }
pub fn f10(a: u64, b: u64) -> u64 { f9(a, b).wrapping_mul(17) }
pub fn f11(a: u64, b: u64) -> u64 { f10(a, b).rotate_left(13) }
pub fn f12(a: u64, b: u64) -> u64 { f11(a, b).wrapping_add(f8(b, a)) }
pub fn f13(a: u64, b: u64) -> u64 { f12(a, b) ^ f9(b, a) }
pub fn f14(a: u64, b: u64) -> u64 { f13(a, b).wrapping_sub(f10(b, a)) }
pub fn f15(a: u64, b: u64) -> u64 { f14(a, b).wrapping_add(f7(4)) }
