// RUN: not %rustc --edition=2024 --crate-type=lib --color=never --emit=mir="%t.mir" "%s" --crate-name type_error 2>&1 | %FileCheck "%s"

// CHECK: error[E0308]: mismatched types
// CHECK: expected `u32`, found `bool`
pub fn wrong_return_type() -> u32 {
    true
}
