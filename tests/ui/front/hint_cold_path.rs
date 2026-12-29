// UNSUPPORTED: darwin
// RUN: rm -rf "%t.dir" && mkdir -p "%t.dir/src"
// RUN: printf '[package]\nname="hint_cold_path"\nversion="0.1.0"\nedition="2024"\n' > "%t.dir/Cargo.toml"
// RUN: grep -v '^//' "%s" > "%t.dir/src/main.rs"
// RUN: sh -c 'exec "$(dirname "$1")/nanorust-front" compile-crate "$2/src/main.rs" --crate hint_cold_path --edition 2024 --strict --emit-ir "$2/out.ir"' _ "%nanorust" "%t.dir"
// RUN: %FileCheck "%s" < "%t.dir/out.ir"
// RUN: cd "%t.dir" && env PATH=/nonexistent NANORUST_HOME="%t.dir/home" NANORUST_REMOTE=off NANORUST_LD_STRICT=1 %nanorust build -j 1
// RUN: "%t.dir/target/debug/hint_cold_path"
// CHECK-LABEL: "hint_cold_path::classify"
// CHECK: brif {{v[0-9]+}}, [[COLD:block[0-9]+]], [[HOT:block[0-9]+]]
// CHECK-DAG: [[COLD]] cold:
// CHECK-DAG: [[HOT]]:

fn classify(value: i32) -> i32 {
    if value < 0 {
        core::hint::cold_path();
        return -7;
    }
    value
}

fn cold_path() -> i32 {
    23
}

fn main() {
    assert_eq!(classify(-1), -7);
    assert_eq!(classify(0), 0);
    assert_eq!(classify(9), 9);
    let () = std::hint::cold_path();
    assert_eq!(cold_path(), 23);
}
