// UNSUPPORTED: darwin
// RUN: mkdir -p "%t.dir/src" && grep -v '^//' "%s" > "%t.dir/src/lib.rs"
// RUN: sh -c 'exec "$(dirname "$1")/nanorust-front" compile-crate "$2/src/lib.rs" --crate boxed_slice_default --edition 2024 --strict --emit-ir "$2/out.ir" --emit-obj "$2/out.o"' _ "%nanorust" "%t.dir"
// RUN: %FileCheck "%s" < "%t.dir/out.ir"
// CHECK-LABEL: "boxed_slice_default::aligned"
// CHECK-NOT: {{call|invoke}}
// CHECK: [[PTR:v[0-9]+]] = iconst.ptr 64{{$}}
// CHECK-NEXT: [[LEN:v[0-9]+]] = iconst.i64 0{{$}}
// CHECK-NEXT: {{return|store}} [[PTR]],
// CHECK: [[LEN]]
// CHECK-LABEL: "boxed_slice_default::bytes"
// CHECK-NOT: {{call|invoke}}
// CHECK: iconst.ptr 1{{$}}
// CHECK-NEXT: iconst.i64 0{{$}}
// CHECK-LABEL: "boxed_slice_default::text"
// CHECK-NOT: {{call|invoke}}
// CHECK: iconst.ptr 1{{$}}
// CHECK-NEXT: iconst.i64 0{{$}}
// CHECK-LABEL: "boxed_slice_default::zero_sized"
// CHECK-NOT: {{call|invoke}}
// CHECK: [[ZPTR:v[0-9]+]] = iconst.ptr 32{{$}}
// CHECK-NEXT: [[ZLEN:v[0-9]+]] = iconst.i64 0{{$}}
// CHECK-NEXT: {{return|store}} [[ZPTR]],
// CHECK: [[ZLEN]]

#[repr(align(64))]
pub struct Item<T>(pub T);

#[repr(align(32))]
pub struct Marker;

pub fn aligned() -> Box<[Item<u8>]> {
    Box::default()
}

pub fn bytes() -> Box<[u8]> {
    Box::default()
}

pub fn text() -> Box<str> {
    Box::default()
}

pub fn zero_sized() -> Box<[Marker]> {
    Default::default()
}
