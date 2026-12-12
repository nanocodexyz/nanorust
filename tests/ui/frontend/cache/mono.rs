// RUN: mkdir -p "%t.mono"
// RUN: cp "%s" "%t.rs"
// RUN: env NANORUST_MONO_DIR="%t.mono" %rustc %backend -O --crate-name opaque "%t.rs" -o "%t.bin"
// RUN: sed 's/1u32/"text"/' "%s" > "%t.rs"
// RUN: env NANORUST_MONO_DIR="%t.mono" %rustc %backend -O --crate-name opaque "%t.rs" -o "%t.bin"
// RUN: "%t.bin" | %FileCheck "%s"
// CHECK: <text>

use std::fmt::Display;

fn make() -> impl Display {
    1u32
}

#[inline(never)]
fn show<T: Display>(value: T) -> String {
    format!("<{value}>")
}

fn main() {
    println!("{}", show(make()));
}
