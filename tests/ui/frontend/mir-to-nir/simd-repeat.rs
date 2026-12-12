// RUN: env NANORUST_NO_FALLBACK=1 %rustc %backend --edition=2024 -Copt-level=3 "%s" -o "%t"
// RUN: "%t" | %FileCheck "%s"

#![feature(core_intrinsics, repr_simd)]
#![allow(internal_features)]

use std::hint::black_box;
use std::intrinsics::simd::{simd_shl, simd_shr, simd_splat};
use std::mem::transmute;

#[repr(simd)]
#[derive(Clone, Copy)]
struct V([u32; 4]);

#[repr(simd)]
struct Pairs([u64; 2]);

#[inline(never)]
fn pairs(a: V, x: u64) -> V {
    unsafe { simd_shl(a, transmute([x; 2])) }
}

#[inline(never)]
fn set(a: &mut [u32; 4]) {
    a[1] = 8;
}

#[inline(never)]
fn changed(a: V, x: u32) -> V {
    let mut counts = [x; 4];
    set(&mut counts);
    unsafe { simd_shr(a, transmute(counts)) }
}

#[inline(never)]
fn set_raw(p: *mut u32) {
    unsafe { *p = 8 }
}

#[inline(never)]
fn changed_raw(a: V, x: u32) -> V {
    let mut counts = [x; 4];
    set_raw(&raw mut counts[2]);
    unsafe { simd_shr(a, transmute(counts)) }
}

fn main() {
    let a = black_box(V([256; 4]));
    let k = 0x0000_0001_0000_0002u64;
    unsafe {
        println!("{:?}", transmute::<V, [u32; 4]>(pairs(a, black_box(k))));
        println!("{:?}", transmute::<V, [u32; 4]>(simd_shl(a, transmute([k; 2]))));
        let counts: Pairs = simd_splat(black_box(k));
        println!("{:?}", transmute::<V, [u32; 4]>(simd_shl(a, transmute(counts))));
        println!("{:?}", transmute::<V, [u32; 4]>(changed(a, black_box(4))));
        println!("{:?}", transmute::<V, [u32; 4]>(changed_raw(a, black_box(4))));
    }
}

// CHECK: [1024, 512, 1024, 512]
// CHECK-NEXT: [1024, 512, 1024, 512]
// CHECK-NEXT: [1024, 512, 1024, 512]
// CHECK-NEXT: [16, 1, 16, 16]
// CHECK-NEXT: [16, 16, 1, 16]
