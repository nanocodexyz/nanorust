// RUN: rm -rf "%t" && mkdir -p "%t/seed/src" "%t/libcrate/src" "%t/bincrate/src" "%t/home"
// RUN: printf '[package]\nname = "seed_c37"\nversion = "0.1.0"\nedition = "2024"\n' > "%t/seed/Cargo.toml"
// RUN: printf 'fn main() { println!("seed"); }\n' > "%t/seed/src/main.rs"
// RUN: sh -c 'set -eu; bd=$(dirname "$1"); env NANORUST_HOME="$2/home" NANORUST_BACKEND="$bd/librustc_codegen_nanorust.so" NANORUST_BACKEND_BY_PATH=1 NANORUST_COLD_FRONT=0 CARGO_TARGET_DIR="$2/seed/target" NANORUST_STORE="$2/seed/store" "$1" build --manifest-path "$2/seed/Cargo.toml"' _ "%nanorust" "%t"
// RUN: printf '[package]\nname = "c37_det_lib"\nversion = "0.1.0"\nedition = "2024"\n' > "%t/libcrate/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t/libcrate/src/lib.rs"
// RUN: sh -c 'set -eu; bd=$(dirname "$1"); for n in 1 2 4 16; do env NANORUST_HOME="$2/home" NANORUST_BACKEND="$bd/librustc_codegen_nanorust.so" NANORUST_BACKEND_BY_PATH=1 NANORUST_COLD_FRONT=1 NANORUST_NO_RUSTC=1 NANORUST_MAX_THREADS="$n" CARGO_TARGET_DIR="$2/t$n" NANORUST_STORE="$2/s$n" "$1" build --lib --manifest-path "$2/libcrate/Cargo.toml"; done; r1=$(find "$2/t1/debug" -name "libc37_det_lib*.rlib" | head -n 1); r2=$(find "$2/t2/debug" -name "libc37_det_lib*.rlib" | head -n 1); r4=$(find "$2/t4/debug" -name "libc37_det_lib*.rlib" | head -n 1); r16=$(find "$2/t16/debug" -name "libc37_det_lib*.rlib" | head -n 1); test -n "$r1" && test -n "$r2" && test -n "$r4" && test -n "$r16"; cmp "$r1" "$r2"; cmp "$r1" "$r4"; cmp "$r1" "$r16"' _ "%nanorust" "%t"
// RUN: printf '[package]\nname = "c37_run_bin"\nversion = "0.1.0"\nedition = "2024"\n' > "%t/bincrate/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t/bincrate/src/main.rs"
// RUN: printf '\nfn main() { verify_all(); }\n' >> "%t/bincrate/src/main.rs"
// RUN: sh -c 'set -eu; bd=$(dirname "$1"); env NANORUST_HOME="$2/home" NANORUST_BACKEND="$bd/librustc_codegen_nanorust.so" NANORUST_BACKEND_BY_PATH=1 NANORUST_COLD_FRONT=1 NANORUST_NO_RUSTC=1 NANORUST_MAX_THREADS=4 CARGO_TARGET_DIR="$2/btarget" NANORUST_STORE="$2/bstore" "$1" build --manifest-path "$2/bincrate/Cargo.toml"' _ "%nanorust" "%t"
// RUN: "%t/btarget/debug/c37_run_bin"

use std::cell::Cell;
use std::io::Write;

thread_local! {
    static TLS_COUNTER: Cell<u64> = const { Cell::new(0) };
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum OutcomeVal {
    Ack,
    Stored { bytes: u64 },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum RefusalKind {
    Full,
    TooLarge { bytes: u64, max_bytes: u64 },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Envelope {
    pub id: u64,
    pub value: Result<OutcomeVal, RefusalKind>,
}

pub fn tls_bump_a(delta: u64) -> u64 {
    TLS_COUNTER.with(|c| {
        let next = c.get().wrapping_add(delta);
        c.set(next);
        next
    })
}

pub fn tls_bump_b(delta: u64) -> u64 {
    TLS_COUNTER.with(|c| {
        let next = c.get().wrapping_add(delta);
        c.set(next);
        next
    })
}

pub fn generic_apply<T: Copy, F: FnMut(T) -> T>(items: &[T], mut f: F) -> Vec<T> {
    let mut out = Vec::with_capacity(items.len());
    for &item in items {
        out.push(f(item));
    }
    out
}

pub fn run_dyn_sink(xs: &[u8], sink: &mut dyn FnMut(u8)) {
    for &x in xs {
        sink(x);
    }
}

pub fn fmt_envelope(env: &Envelope) -> String {
    let mut buf: Vec<u8> = Vec::new();
    write!(&mut buf, "{:?}", env).unwrap();
    String::from_utf8(buf).unwrap()
}

pub fn fmt_direct_result(r: &Result<OutcomeVal, RefusalKind>) -> String {
    let mut buf: Vec<u8> = Vec::new();
    write!(&mut buf, "{:?}", r).unwrap();
    String::from_utf8(buf).unwrap()
}

pub fn fmt_nested_result(r: &Result<Option<i32>, Result<u32, &'static str>>) -> String {
    let mut buf: Vec<u8> = Vec::new();
    write!(&mut buf, "{:?}", r).unwrap();
    String::from_utf8(buf).unwrap()
}

pub fn w0(x: u64) -> u64 { x.wrapping_mul(5).wrapping_add(3) }
pub fn w1(x: u64) -> u64 { w0(x) ^ x.rotate_left(9) }
pub fn w2(x: u64) -> u64 { w1(x).wrapping_add(w0(x >> 2)) }
pub fn w3(x: u64) -> u64 { w2(x).rotate_right(7) ^ w1(x + 1) }
pub fn w4(x: u64) -> u64 { w3(x).wrapping_mul(11) }
pub fn w5(x: u64) -> u64 { w4(x) ^ w2(x) }
pub fn w6(x: u64) -> u64 { w5(x).wrapping_add(w3(x)) }
pub fn w7(x: u64) -> u64 { w6(x).rotate_left(3) }
pub fn w8(x: u64) -> u64 { w7(x) ^ w4(x) }
pub fn w9(x: u64) -> u64 { w8(x).wrapping_add(w5(x)) }
pub fn w10(x: u64) -> u64 { w9(x).wrapping_mul(13) }
pub fn w11(x: u64) -> u64 { w10(x) ^ w6(x) }

pub fn verify_all() {
    let ok_env = Envelope {
        id: 7,
        value: Ok(OutcomeVal::Stored { bytes: 64 }),
    };
    let err_env = Envelope {
        id: 9,
        value: Err(RefusalKind::TooLarge { bytes: 200, max_bytes: 128 }),
    };
    let ok_s = fmt_envelope(&ok_env);
    assert!(ok_s.contains("Ok(Stored"), "unexpected ok envelope: {ok_s}");
    let err_s = fmt_envelope(&err_env);
    assert!(err_s.contains("Err(TooLarge"), "unexpected err envelope: {err_s}");

    assert_eq!(fmt_direct_result(&Ok(OutcomeVal::Ack)), "Ok(Ack)");
    assert_eq!(fmt_direct_result(&Err(RefusalKind::Full)), "Err(Full)");
    assert_eq!(fmt_nested_result(&Ok(Some(42))), "Ok(Some(42))");
    assert_eq!(fmt_nested_result(&Ok(None)), "Ok(None)");
    assert_eq!(fmt_nested_result(&Err(Ok(7))), "Err(Ok(7))");
    assert_eq!(fmt_nested_result(&Err(Err("bad"))), "Err(Err(\"bad\"))");

    assert_eq!(tls_bump_a(10), 10);
    assert_eq!(tls_bump_b(5), 15);
    assert_eq!(tls_bump_a(3), 18);

    let mapped = generic_apply(&[1u64, 2, 3, 4], |v| w11(v));
    assert_eq!(mapped.len(), 4);
    assert_eq!(mapped[0], w11(1));

    let mut sum = 0u64;
    let mut acc = |b: u8| {
        sum += b as u64;
    };
    run_dyn_sink(&[3, 5, 7, 11], &mut acc);
    assert_eq!(sum, 26);
}
