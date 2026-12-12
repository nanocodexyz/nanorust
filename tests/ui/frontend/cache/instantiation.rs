// RUN: mkdir -p "%t.mono"
// RUN: sed '/^    println!/d' "%s" > "%t.rs"
// RUN: env NANORUST_MONO_DIR="%t.mono" %rustc %backend -O --crate-name ml --crate-type rlib "%t.rs" -o "%t.mono/libml.rlib"
// RUN: cp "%s" "%t.rs"
// RUN: env NANORUST_MONO_DIR="%t.mono" %rustc %backend -O --crate-name ml --crate-type rlib "%t.rs" -o "%t.mono/libml.rlib"
// RUN: echo 'extern crate ml; fn main() { println!("{}", ml::calc(std::env::args().count() as u64)); }' > "%t.rs"
// RUN: %rustc %backend -O --crate-name caller --extern ml="%t.mono/libml.rlib" "%t.rs" -o "%t.bin"
// RUN: "%t.bin" | %FileCheck "%s"
// CHECK: calc(1)
// CHECK-NEXT: 2

pub fn calc(x: u64) -> u64 {
    println!("calc({x})");
    x + 1
}
