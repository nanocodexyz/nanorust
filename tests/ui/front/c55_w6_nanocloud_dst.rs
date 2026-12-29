// RUN: rm -rf "%t" && mkdir -p "%t/src"
// RUN: printf '[package]\nname = "c55_w6_nanocloud_dst_bin"\nversion = "0.1.0"\nedition = "2024"\n' > "%t/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t/src/main.rs"
// RUN: sh -c 'set -eu; env -i HOME="$HOME" NANORUST_SYSROOT_EXPORT="${NANORUST_SYSROOT_EXPORT:-}" PATH=/usr/bin:/bin NANORUST_REMOTE=off NANORUST_MAX_THREADS=4 CARGO_TARGET_DIR="$2/btarget" NANORUST_STORE="$2/bstore" "$1" build --manifest-path "$2/Cargo.toml"' _ "%nanorust" "%t"
// RUN: "%t/btarget/debug/c55_w6_nanocloud_dst_bin" | FileCheck "%s"
// CHECK: closure-capture-ok
// CHECK: addr-of-var-ok
// CHECK: scalar-pair-ok
fn closure_captures() -> String {
    let owned = String::from("hello");
    let f = || owned.len();
    let n = f();
    if n == 5 { String::from("closure-capture-ok") } else { String::from("FAIL") }
}

fn addr_of_local() -> &'static str {
    let x: u64 = 42;
    let r = &x;
    if *r == 42 { "addr-of-var-ok" } else { "FAIL" }
}

fn scalar_pair_roundtrip() -> &'static str {
    let v: Option<u32> = Some(99);
    match v {
        Some(n) if n == 99 => "scalar-pair-ok",
        _ => "FAIL",
    }
}

fn main() {
    println!("{}", closure_captures());
    println!("{}", addr_of_local());
    println!("{}", scalar_pair_roundtrip());
}
