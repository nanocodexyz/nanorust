// RUN: rm -rf "%t" && mkdir -p "%t/seed/src" "%t/app/src" "%t/home" "%t/out"
// RUN: printf '[package]\nname = "seed_c51_inc"\nversion = "0.1.0"\nedition = "2024"\n' > "%t/seed/Cargo.toml"
// RUN: printf 'fn main() { println!("seed"); }\n' > "%t/seed/src/main.rs"
// RUN: sh -c 'set -eu; bd=$(dirname "$1"); env NANORUST_HOME="$2/home" NANORUST_BACKEND="$bd/librustc_codegen_nanorust.so" NANORUST_BACKEND_BY_PATH=1 NANORUST_COLD_FRONT=0 CARGO_TARGET_DIR="$2/seed/target" NANORUST_STORE="$2/seed/store" "$1" build --manifest-path "$2/seed/Cargo.toml"' _ "%nanorust" "%t"
// RUN: printf '#[derive(Debug, Clone, PartialEq, Eq)]\npub struct GenItem { pub id: u32, pub tag: u32 }\npub fn gen_answer() -> u32 { 42 }\n' > "%t/out/gen.rs"
// RUN: printf '100u32 + 23u32\n' > "%t/out/expr.rs"
// RUN: printf 'hello-from-out-dir' > "%t/out/msg.txt"
// RUN: printf 'ABCD' > "%t/out/raw.bin"
// RUN: printf '[package]\nname = "c51_derive_inc_bin"\nversion = "0.1.0"\nedition = "2024"\n' > "%t/app/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t/app/src/main.rs"
// RUN: sh -c 'set -eu; bd=$(dirname "$1"); env OUT_DIR="$2/out" C51_OPT_ENV="present" NANORUST_HOME="$2/home" NANORUST_BACKEND="$bd/librustc_codegen_nanorust.so" NANORUST_BACKEND_BY_PATH=1 NANORUST_COLD_FRONT=1 NANORUST_NO_RUSTC=1 NANORUST_MAX_THREADS=2 CARGO_TARGET_DIR="$2/btarget" NANORUST_STORE="$2/bstore" "$1" build --manifest-path "$2/app/Cargo.toml"' _ "%nanorust" "%t"
// RUN: "%t/btarget/debug/c51_derive_inc_bin" | FileCheck "%s"
// CHECK: c51-derive-include-macros-ok

include!(concat!(env!("OUT_DIR"), "/gen.rs"));

bitflags! {
    #[derive(Debug, Clone, Copy, PartialEq, Eq)]
    pub struct Perms: u32 {
        const READ = 0b001;
        const WRITE = 0b010;
        const EXEC = 0b100;
    }
}

fn main() {
    let item = GenItem { id: 1, tag: gen_answer() };
    assert_eq!(item, item.clone());
    assert_eq!(item.tag, 42);

    let expr_val: u32 = include!(concat!(env!("OUT_DIR"), "/expr.rs"));
    assert_eq!(expr_val, 123);

    let msg: &str = include_str!(concat!(env!("OUT_DIR"), "/msg.txt"));
    assert_eq!(msg, "hello-from-out-dir");

    let raw: &[u8] = include_bytes!(concat!(env!("OUT_DIR"), "/raw.bin"));
    assert_eq!(raw, b"ABCD");

    assert_eq!(option_env!("C51_OPT_ENV"), Some("present"));
    assert_eq!(option_env!("C51_UNSET_ENV_XYZ"), None);

    let mut p = Perms::READ | Perms::WRITE;
    assert!(p.contains(Perms::READ));
    assert!(!p.contains(Perms::EXEC));
    p.insert(Perms::EXEC);
    assert!(p.is_all());
    assert_eq!(p.bits(), 0b111);

    println!("c51-derive-include-macros-ok");
}
