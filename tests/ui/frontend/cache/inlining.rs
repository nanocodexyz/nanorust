// RUN: mkdir -p "%t.mono"
// RUN: cp "%s" "%t.rs"
// RUN: env NANORUST_MONO_DIR="%t.mono" %rustc %backend -O --crate-name inlining "%t.rs" -o "%t.bin"
// RUN: sed 's/x \* 2/x * 3/' "%s" > "%t.rs"
// RUN: env NANORUST_MONO_DIR="%t.mono" %rustc %backend -O --crate-name inlining "%t.rs" -o "%t.bin"
// RUN: not "%t.bin" 2>&1 | %FileCheck "%s"
// CHECK: assertion `left == right` failed
// CHECK: left: 3
// CHECK: right: 2

fn doubled(x: u32) -> u32 {
    x * 2
}

fn main() {
    assert_eq!(doubled(1), 2);
    println!("ok");
}
