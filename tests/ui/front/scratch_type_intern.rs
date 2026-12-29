// RUN: mkdir -p "%t.dir/typed" "%t.dir/inferred"
// RUN: grep -v '^//' "%s" > "%t.dir/typed/lib.rs"
// RUN: sed -E 's/let ([a-z]+): [^=]+ =/let \1 =/' "%t.dir/typed/lib.rs" > "%t.dir/inferred/lib.rs"
// RUN: not cmp -s "%t.dir/typed/lib.rs" "%t.dir/inferred/lib.rs"
// RUN: sh -ec 'for mode in typed inferred; do dir="$2/$mode"; "$(dirname "$1")/nanorust-front" compile-crate "$dir/lib.rs" --crate scratch_type_intern --edition 2024 --no-sysroot --lazy-root pair --strict --emit-ir "$dir/out.ir" --emit-obj "$dir/out.o"; done' _ "%nanorust" "%t.dir"
// RUN: %FileCheck "%s" < "%t.dir/inferred/out.ir"
// RUN: cmp "%t.dir/typed/out.ir" "%t.dir/inferred/out.ir"
// RUN: cmp "%t.dir/typed/out.o" "%t.dir/inferred/out.o"
// CHECK-LABEL: "scratch_type_intern::float"
// CHECK: [[HALF:v[0-9]+]] = fconst.f64 0x3fe0000000000000
// CHECK: [[PRODUCT:v[0-9]+]] = fmul.f64 {{v[0-9]+}}, [[HALF]]
// CHECK: return [[PRODUCT]]
// CHECK-LABEL: "scratch_type_intern::integer"
// CHECK: [[ONE:v[0-9]+]] = iconst.i32 1
// CHECK: [[BITS:v[0-9]+]] = bxor.i32 {{v[0-9]+}}, [[ONE]]
// CHECK: return [[BITS]]
// CHECK-LABEL: "scratch_type_intern::pair"
// CHECK: return {{v[0-9]+}}, {{v[0-9]+}}

pub fn integer(n: u32) -> u32 {
    let one: u32 = 1;
    let value: u32 = n ^ one;
    value
}

pub fn float(n: f64) -> f64 {
    let half: f64 = 0.5;
    let value: f64 = n * half;
    value
}

pub fn pair(n: u32, x: f64) -> (u32, f64) {
    let a: u32 = integer(n);
    let b: f64 = float(x);
    let value: (u32, f64) = (a, b);
    value
}
