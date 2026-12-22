// RUN: rm -rf "%t" && mkdir -p "%t/seed/src" "%t/app/src" "%t/home"
// RUN: printf '[package]\nname = "seed_c51_err"\nversion = "0.1.0"\nedition = "2024"\n' > "%t/seed/Cargo.toml"
// RUN: printf 'fn main() { println!("seed"); }\n' > "%t/seed/src/main.rs"
// RUN: sh -c 'set -eu; bd=$(dirname "$1"); env NANORUST_HOME="$2/home" NANORUST_BACKEND="$bd/librustc_codegen_nanorust.so" NANORUST_BACKEND_BY_PATH=1 NANORUST_COLD_FRONT=0 CARGO_TARGET_DIR="$2/seed/target" NANORUST_STORE="$2/seed/store" "$1" build --manifest-path "$2/seed/Cargo.toml"' _ "%nanorust" "%t"
// RUN: printf '[package]\nname = "c51_derive_error_bin"\nversion = "0.1.0"\nedition = "2024"\n' > "%t/app/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t/app/src/main.rs"
// RUN: sh -c 'set -eu; bd=$(dirname "$1"); env NANORUST_HOME="$2/home" NANORUST_BACKEND="$bd/librustc_codegen_nanorust.so" NANORUST_BACKEND_BY_PATH=1 NANORUST_COLD_FRONT=1 NANORUST_NO_RUSTC=1 NANORUST_MAX_THREADS=2 CARGO_TARGET_DIR="$2/btarget" NANORUST_STORE="$2/bstore" "$1" build --manifest-path "$2/app/Cargo.toml"' _ "%nanorust" "%t"
// RUN: "%t/btarget/debug/c51_derive_error_bin" | FileCheck "%s"
// CHECK: c51-derive-error-ok

use std::error::Error;

#[derive(Debug, Error)]
#[error("inner code {code}: {msg}")]
struct InnerErr {
    code: u32,
    msg: String,
}

#[derive(Debug, Error)]
#[error(transparent)]
struct WrapErr(#[from] InnerErr);

#[derive(Debug, Error)]
enum AppErr {
    #[error("missing key")]
    Missing,
    #[error("bad value {0:?} at {1}")]
    BadTuple(String, usize),
    #[error("field {name} failed: {source}")]
    FieldFail {
        name: String,
        #[source]
        source: InnerErr,
    },
    #[error("converted: {0}")]
    Wrapped(#[from] InnerErr),
    #[error(transparent)]
    Transparent(WrapErr),
}

#[derive(Debug, Error)]
enum OuterErr {
    #[error("outer: {0}")]
    Nested(#[from] AppErr),
}

fn make_via_question_mark() -> Result<(), AppErr> {
    let inner = InnerErr { code: 404, msg: String::from("not found") };
    Err(inner)?
}

fn main() {
    let e0 = AppErr::Missing;
    assert_eq!(e0.to_string(), "missing key");
    assert!(e0.source().is_none());

    let e1 = AppErr::BadTuple(String::from("xyz"), 7);
    assert_eq!(e1.to_string(), "bad value \"xyz\" at 7");
    assert!(e1.source().is_none());

    let e2 = AppErr::FieldFail {
        name: String::from("port"),
        source: InnerErr { code: 22, msg: String::from("invalid") },
    };
    assert_eq!(e2.to_string(), "field port failed: inner code 22: invalid");
    let s2 = e2.source().unwrap();
    assert!(s2.source().is_none());

    let e3 = make_via_question_mark().unwrap_err();
    assert_eq!(e3.to_string(), "converted: inner code 404: not found");
    let s3 = e3.source().unwrap();
    assert!(s3.source().is_none());

    let outer = OuterErr::Nested(e3);
    assert_eq!(outer.to_string(), "outer: converted: inner code 404: not found");
    assert!(outer.source().unwrap().source().is_some());

    let w: WrapErr = InnerErr { code: 500, msg: String::from("boom") }.into();
    assert_eq!(w.to_string(), "inner code 500: boom");
    assert!(w.source().is_none());

    let e4 = AppErr::Transparent(w);
    assert_eq!(e4.to_string(), "inner code 500: boom");

    println!("c51-derive-error-ok");
}
