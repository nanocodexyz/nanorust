// RUN: rm -rf "%t" && mkdir -p "%t/app/src"
// RUN: printf '[package]\nname = "c55_w6_app"\nversion = "0.1.0"\nedition = "2024"\n' > "%t/app/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t/app/src/main.rs"
// RUN: sh -c 'set -eu; env -i HOME="$HOME" PATH=/usr/bin:/bin NANORUST_COLD_FRONT=1 NANORUST_NO_RUSTC=1 NANORUST_MAX_THREADS=1 CARGO_TARGET_DIR="$2/t" NANORUST_STORE="$2/s" "$1" build --manifest-path "$2/app/Cargo.toml"' _ "%nanorust" "%t"
// RUN: env CARGO_FEATURE_LONG_TEST_FEATURE=1 SHORT_ENV=ok "%t/t/debug/c55_w6_app" "%t" | FileCheck "%s"
// CHECK: c55-w6-ok

fn main() {
    let feats: Vec<String> = std::env::vars()
        .filter_map(|(k, v)| {
            if v == "1" {
                k.strip_prefix("CARGO_FEATURE_").map(|s| s.to_lowercase())
            } else {
                None
            }
        })
        .collect();
    assert!(feats.iter().any(|f| f == "long_test_feature"));
    let os_hits: usize = std::env::vars_os()
        .filter(|(k, v)| k == "SHORT_ENV" && v == "ok")
        .count();
    assert_eq!(os_hits, 1);
    let tmp = std::env::args().nth(1).unwrap();

    let pie = "x".parse::<i32>().unwrap_err();
    assert!(!format!("{:?}", pie).is_empty());
    assert!(!format!("{}", pie).is_empty());

    let ue = std::str::from_utf8(&[0xFF]).unwrap_err();
    assert!(!format!("{:?}", ue).is_empty());
    assert!(!format!("{}", ue).is_empty());

    let ve = std::env::var("__C55W6__").unwrap_err();
    assert!(!format!("{:?}", ve).is_empty());
    assert!(!format!("{}", ve).is_empty());

    let p = std::path::Path::new(&tmp).join("perm.txt");
    std::fs::write(&p, b"ok").unwrap();
    assert!(!std::fs::metadata(&p).unwrap().permissions().readonly());

    println!("c55-w6-ok");
}
