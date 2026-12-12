// RUN: env NANORUST_NO_FALLBACK=1 %rustc %backend --edition=2024 -Copt-level=3 "%s" -o "%t"
// RUN: "%t" | %FileCheck "%s"

#![feature(core_intrinsics, repr_simd)]
#![allow(internal_features)]

use std::hint::black_box;
use std::intrinsics::simd::simd_funnel_shl;
use std::mem::transmute;

#[repr(simd)]
#[derive(Clone, Copy)]
struct V([u32; 4]);

#[inline(never)]
fn uniform(first: V, second: V) -> V {
    let mut x = first;
    let a = x;
    x = second;
    let b = x;
    unsafe { simd_funnel_shl(a, b, V([8; 4])) }
}

#[inline(never)]
fn per_lane(mut x: V, second: V, counts: V) -> V {
    let a = x;
    x = second;
    let b = x;
    unsafe { simd_funnel_shl(a, b, counts) }
}

fn main() {
    let a = black_box(V([0x11223344; 4]));
    let b = black_box(V([0xaabbccdd; 4]));
    unsafe {
        println!("{:x?}", transmute::<V, [u32; 4]>(uniform(a, b)));
        println!("{:x?}", transmute::<V, [u32; 4]>(per_lane(a, b, black_box(V([0, 8, 16, 24])))));
    }
}

// CHECK: [223344aa, 223344aa, 223344aa, 223344aa]
// CHECK-NEXT: [11223344, 223344aa, 3344aabb, 44aabbcc]
