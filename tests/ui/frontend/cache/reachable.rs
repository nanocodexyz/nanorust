// RUN: mkdir -p "%t.mono"
// RUN: cp "%s" "%t.rs"
// RUN: env NANORUST_MONO_DIR="%t.mono" %rustc %backend -O --crate-name ml --crate-type rlib "%t.rs" -o "%t.mono/libml.rlib"
// RUN: sed 's/into() + 1/into() + helper()/' "%s" > "%t.rs"
// RUN: env NANORUST_MONO_DIR="%t.mono" %rustc %backend -O --crate-name ml --crate-type rlib "%t.rs" -o "%t.mono/libml.rlib"
// RUN: echo 'extern crate ml; fn main() { println!("{}", ml::generic::<u32>()); }' > "%t.rs"
// RUN: %rustc %backend -O --crate-name caller --extern ml="%t.mono/libml.rlib" "%t.rs" -o "%t.bin"
// RUN: "%t.bin" | %FileCheck "%s"
// CHECK: 7

#[allow(dead_code)]
#[inline(never)]
fn helper() -> u64 {
    7
}

pub fn generic<T: Default + Into<u64>>() -> u64 {
    T::default().into() + 1
}
