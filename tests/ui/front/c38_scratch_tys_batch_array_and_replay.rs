// RUN: rm -rf "%t" && mkdir -p "%t/seed/src" "%t/libcrate/src" "%t/bincrate/src" "%t/verdict" "%t/home"
// RUN: printf '[package]\nname = "seed_c38"\nversion = "0.1.0"\nedition = "2024"\n' > "%t/seed/Cargo.toml"
// RUN: printf 'fn main() { println!("seed"); }\n' > "%t/seed/src/main.rs"
// RUN: sh -c 'set -eu; bd=$(dirname "$1"); env NANORUST_HOME="$2/home" NANORUST_BACKEND="$bd/librustc_codegen_nanorust.so" NANORUST_BACKEND_BY_PATH=1 NANORUST_COLD_FRONT=0 CARGO_TARGET_DIR="$2/seed/target" NANORUST_STORE="$2/seed/store" "$1" build --manifest-path "$2/seed/Cargo.toml"' _ "%nanorust" "%t"
// RUN: python3 -c 'import pathlib, sys; p = pathlib.Path(sys.argv[1]); body = "\n".join(l for l in p.read_text().splitlines() if not l.startswith("//")); u8_elems = ", ".join(str((i * 37 + 11) & 0xff) for i in range(4096)); u32_elems = ", ".join(str(i * 1009 + 7) for i in range(1024)); i32_elems = ", ".join(str(-64 + i * 3) for i in range(128)); f64_elems = ", ".join(f"{(-32.5 + i * 0.5):.1f}" for i in range(128)); u16_elems = ", ".join(str(i * 13 + 5) for i in range(128)); extra = f"\npub fn make_u8_4096() -> [u8; 4096] {{ [{u8_elems}] }}\npub fn make_u32_1024() -> [u32; 1024] {{ [{u32_elems}] }}\npub fn make_i32_128() -> [i32; 128] {{ [{i32_elems}] }}\npub fn make_f64_128() -> [f64; 128] {{ [{f64_elems}] }}\npub fn make_u16_128_inferred() -> [u16; 128] {{ let a = [{u16_elems}]; a }}\n"; pathlib.Path(sys.argv[2]).write_text(body + extra)' "%s" "%t/libcrate/src/lib.rs"
// RUN: printf '[package]\nname = "c38_det_lib"\nversion = "0.1.0"\nedition = "2024"\n' > "%t/libcrate/Cargo.toml"
// RUN: sh -c 'set -eu; bd=$(dirname "$1"); for n in 1 2 4 16; do env NANORUST_HOME="$2/home" NANORUST_BACKEND="$bd/librustc_codegen_nanorust.so" NANORUST_BACKEND_BY_PATH=1 NANORUST_COLD_FRONT=1 NANORUST_NO_RUSTC=1 NANORUST_MAX_THREADS="$n" CARGO_TARGET_DIR="$2/t$n" NANORUST_STORE="$2/s$n" "$1" build --lib --manifest-path "$2/libcrate/Cargo.toml"; done; r1=$(find "$2/t1/debug" -name "libc38_det_lib*.rlib" | head -n 1); r2=$(find "$2/t2/debug" -name "libc38_det_lib*.rlib" | head -n 1); r4=$(find "$2/t4/debug" -name "libc38_det_lib*.rlib" | head -n 1); r16=$(find "$2/t16/debug" -name "libc38_det_lib*.rlib" | head -n 1); test -n "$r1" && test -n "$r2" && test -n "$r4" && test -n "$r16"; cmp "$r1" "$r2"; cmp "$r1" "$r4"; cmp "$r1" "$r16"' _ "%nanorust" "%t"
// RUN: printf '[package]\nname = "c38_run_bin"\nversion = "0.1.0"\nedition = "2024"\n' > "%t/bincrate/Cargo.toml"
// RUN: cp "%t/libcrate/src/lib.rs" "%t/bincrate/src/main.rs"
// RUN: printf '\nfn main() { verify_all(); }\n' >> "%t/bincrate/src/main.rs"
// RUN: sh -c 'set -eu; bd=$(dirname "$1"); env NANORUST_HOME="$2/home" NANORUST_BACKEND="$bd/librustc_codegen_nanorust.so" NANORUST_BACKEND_BY_PATH=1 NANORUST_COLD_FRONT=1 NANORUST_NO_RUSTC=1 NANORUST_MAX_THREADS=4 CARGO_TARGET_DIR="$2/btarget" NANORUST_STORE="$2/bstore" "$1" build --manifest-path "$2/bincrate/Cargo.toml"' _ "%nanorust" "%t"
// RUN: "%t/btarget/debug/c38_run_bin"
// RUN: sh -c 'set -eu; bd=$(dirname "$1"); td=$(dirname "$bd"); root=$(dirname "$td"); nf="$bd/nanorust-front"; if [ ! -x "$nf" ]; then CARGO_BUILD_JOBS=2 cargo build --release --locked -p nanorust-front-bin --manifest-path "$root/Cargo.toml" --target-dir "$td"; fi; sysroot=$(find "$2/home" -name "*.nrx" -printf "%h\n" | head -n 1); vc="$2/verdict/cache.bin"; src="$2/verdict/lib.rs"; printf "pub struct Pair { pub a: u32, pub b: u32 }\npub const K: u32 = 5;\npub fn unrelated(x: u32) -> u32 { x + 1 }\npub fn helper(p: Pair) -> u32 { p.a * K + p.b }\npub fn caller(x: u32, y: u32) -> u32 { helper(Pair { a: x, b: y }) }\npub fn closure_fn(xs: &[u32]) -> u32 { let mut acc = 0u32; let mut add = |v: u32| { acc += v; }; for &x in xs { add(x); } acc }\n" > "$src"; out1=$("$nf" compile-crate "$src" --crate vtest --deps "$sysroot" --emit-rlib "$2/verdict/r1.rlib" --verdict-cache "$vc"); echo "$out1" | grep -q "verdict_hits=0 verdict_misses=4"; out2=$(env NANORUST_VERDICT_CACHE="$vc" "$nf" compile-crate "$src" --crate vtest --deps "$sysroot" --emit-rlib "$2/verdict/r2.rlib"); echo "$out2" | grep -q "verdict_hits=4 verdict_misses=0"; cmp "$2/verdict/r1.rlib" "$2/verdict/r2.rlib"; printf "pub struct Pair { pub a: u32, pub b: u32 }\npub const K: u32 = 5;\npub fn unrelated(x: u32) -> u32 {\n    let t = x + 10;\n    let u = t * 3;\n    u + 2\n}\npub fn helper(p: Pair) -> u32 { p.a * K + p.b }\npub fn caller(x: u32, y: u32) -> u32 { helper(Pair { a: x, b: y }) }\npub fn closure_fn(xs: &[u32]) -> u32 { let mut acc = 0u32; let mut add = |v: u32| { acc += v; }; for &x in xs { add(x); } acc }\n" > "$src"; out3=$("$nf" compile-crate "$src" --crate vtest --deps "$sysroot" --emit-rlib "$2/verdict/r3_cached.rlib" --verdict-cache "$vc"); echo "$out3" | grep -q "verdict_hits=3 verdict_misses=1"; "$nf" compile-crate "$src" --crate vtest --deps "$sysroot" --emit-rlib "$2/verdict/r3_fresh.rlib" >/dev/null; cmp "$2/verdict/r3_cached.rlib" "$2/verdict/r3_fresh.rlib"; printf "pub struct Pair { pub a: u32, pub b: u32 }\npub const K: u32 = 5;\npub fn unrelated(x: u32) -> u32 {\n    let t = x + 10;\n    let u = t * 3;\n    u + 2\n}\npub fn helper(p: Pair) -> u64 { (p.a * K + p.b) as u64 }\npub fn caller(x: u32, y: u32) -> u32 { helper(Pair { a: x, b: y }) }\npub fn closure_fn(xs: &[u32]) -> u32 { let mut acc = 0u32; let mut add = |v: u32| { acc += v; }; for &x in xs { add(x); } acc }\n" > "$src"; out4=$("$nf" compile-crate "$src" --crate vtest --deps "$sysroot" --verdict-cache "$vc" -v); echo "$out4" | grep -q "verdict_hits=2 verdict_misses=2"; echo "$out4" | grep -q "refused=1"; echo "$out4" | grep -q "mismatched types: expected u32, found u64"' _ "%nanorust" "%t"

use std::collections::BTreeMap;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BoxedPair<A, B> {
    pub first: A,
    pub second: B,
}

pub fn map_pair<A, B, C, F: FnOnce(A) -> C>(p: BoxedPair<A, B>, f: F) -> BoxedPair<C, B> {
    BoxedPair {
        first: f(p.first),
        second: p.second,
    }
}

pub fn fold_infer<T: Copy, Acc, F: FnMut(Acc, T) -> Acc>(xs: &[T], init: Acc, mut f: F) -> Acc {
    let mut acc = init;
    for &x in xs {
        acc = f(acc, x);
    }
    acc
}

pub fn infer_chain_0(n: u64) -> u64 {
    let v: Vec<_> = (0..n).map(|i| i * 3 + 1).filter(|x| x % 2 == 1).collect();
    fold_infer(&v, 0u64, |a, b| a.wrapping_add(b))
}

pub fn infer_chain_1(n: u64) -> Option<u64> {
    let p = map_pair(BoxedPair { first: n, second: 7u64 }, |x| x.wrapping_mul(5));
    let mut m = BTreeMap::new();
    m.insert(p.first, p.second);
    m.get(&p.first).copied().map(|v| v + p.first)
}

pub fn infer_chain_2(xs: &[u32]) -> Vec<u64> {
    xs.iter().copied().map(|x| (x as u64) * 11 + 3).collect()
}

pub fn infer_chain_3(a: u64, b: u64) -> Result<u64, u64> {
    let r: Result<_, _> = if a >= b { Ok(a - b) } else { Err(b - a) };
    r.map(|v| v.wrapping_mul(9))
}

pub fn infer_dyn_sum(xs: &[u64], f: &dyn Fn(u64) -> u64) -> u64 {
    let mut s = 0u64;
    for &x in xs {
        s = s.wrapping_add(f(x));
    }
    s
}

pub fn w0(x: u64) -> u64 { infer_chain_0(x & 15) ^ x }
pub fn w1(x: u64) -> u64 { w0(x).wrapping_add(infer_chain_1(x).unwrap_or(0)) }
pub fn w2(x: u64) -> u64 { w1(x) ^ infer_chain_3(x + 3, x).unwrap_or(0) }
pub fn w3(x: u64) -> u64 { w2(x).rotate_left(5).wrapping_add(17) }
pub fn w4(x: u64) -> u64 { w3(x) ^ w0(x + 1) }
pub fn w5(x: u64) -> u64 { w4(x).wrapping_mul(7).wrapping_add(w1(x + 2)) }
pub fn w6(x: u64) -> u64 { w5(x) ^ w2(x + 3) }
pub fn w7(x: u64) -> u64 { w6(x).wrapping_add(w3(x + 4)) }
pub fn w8(x: u64) -> u64 { w7(x) ^ w4(x + 5) }
pub fn w9(x: u64) -> u64 { w8(x).wrapping_add(w5(x + 6)) }

pub fn verify_all() {
    let a8 = make_u8_4096();
    assert_eq!(a8[0], 11);
    assert_eq!(a8[1], 48);
    assert_eq!(a8[2047], ((2047usize * 37 + 11) & 0xff) as u8);
    assert_eq!(a8[4095], ((4095usize * 37 + 11) & 0xff) as u8);
    let mut sum8 = 0u64;
    for &b in &a8 {
        sum8 += b as u64;
    }
    let mut exp8 = 0u64;
    for i in 0..4096usize {
        exp8 += ((i * 37 + 11) & 0xff) as u64;
    }
    assert_eq!(sum8, exp8);

    let a32 = make_u32_1024();
    assert_eq!(a32[0], 7);
    assert_eq!(a32[512], 512 * 1009 + 7);
    assert_eq!(a32[1023], 1023 * 1009 + 7);
    let mut sum32 = 0u64;
    for &v in &a32 {
        sum32 += v as u64;
    }
    let mut exp32 = 0u64;
    for i in 0..1024u64 {
        exp32 += i * 1009 + 7;
    }
    assert_eq!(sum32, exp32);

    let ai32 = make_i32_128();
    assert_eq!(ai32[0], -64);
    assert_eq!(ai32[21], -1);
    assert_eq!(ai32[127], -64 + 127 * 3);

    let af64 = make_f64_128();
    assert_eq!(af64[0], -32.5);
    assert_eq!(af64[65], 0.0);
    assert_eq!(af64[127], 31.0);

    let au16 = make_u16_128_inferred();
    assert_eq!(au16[0], 5);
    assert_eq!(au16[64], 64 * 13 + 5);
    assert_eq!(au16[127], 127 * 13 + 5);

    assert_eq!(infer_chain_0(6), 1 + 7 + 13);
    assert_eq!(infer_chain_1(10).unwrap(), 57);
    let v2 = infer_chain_2(&[1, 2, 3]); assert_eq!(v2.len(), 3); assert_eq!(v2[0], 14); assert_eq!(v2[1], 25); assert_eq!(v2[2], 36);
    assert_eq!(infer_chain_3(10, 4).unwrap(), 54);
    assert_eq!(infer_dyn_sum(&[2, 4, 6], &|v| v * 3), 36);
    assert_eq!(w9(7), w9(7));
}
