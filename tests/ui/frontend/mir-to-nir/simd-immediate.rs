// RUN: env NANORUST_NO_FALLBACK=1 %rustc %backend --edition=2024 -Copt-level=3 "%s" -o "%t"
// RUN: "%t" | %FileCheck "%s"

#![feature(core_intrinsics, repr_simd)]
#![allow(internal_features)]

use std::hint::black_box;
use std::intrinsics::simd::simd_shl;
use std::mem::transmute;

#[repr(simd)]
#[derive(Clone, Copy)]
struct V([u32; 4]);

#[inline(never)]
fn amount() -> u32 {
    black_box(5)
}

#[inline(never)]
fn shift(a: V, change: bool) -> V {
    let mut k = 3;
    if change {
        k = amount();
    }
    unsafe { simd_shl(a, transmute([k; 4])) }
}

fn main() {
    let a = black_box(V([1; 4]));
    unsafe {
        println!("{:?}", transmute::<V, [u32; 4]>(shift(a, black_box(false))));
        println!("{:?}", transmute::<V, [u32; 4]>(shift(a, black_box(true))));
    }
}

// CHECK: [8, 8, 8, 8]
// CHECK-NEXT: [32, 32, 32, 32]
