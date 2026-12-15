// RUN: env NANORUST_NO_FALLBACK=1 %rustc --target x86_64-unknown-linux-gnu --edition=2024 -O %backend --emit=obj -o "%t.x86.o" "%s"
// RUN: %llvm-objdump --triple=x86_64-unknown-linux-gnu -d --no-show-raw-insn "%t.x86.o" | %FileCheck "%s"
// RUN: env NANORUST_NO_FALLBACK=1 %rustc --edition=2024 -C opt-level=0 %backend -o "%t.o0" "%s"
// RUN: "%t.o0"
// RUN: env NANORUST_NO_FALLBACK=1 %rustc --edition=2024 -C opt-level=3 %backend -o "%t.o3" "%s"
// RUN: "%t.o3"

#![feature(core_intrinsics, repr_simd)]

use std::hint::black_box;
use std::intrinsics::simd::*;

#[repr(simd)]
#[derive(Copy, Clone)]
pub struct I64x2([i64; 2]);

#[repr(simd)]
#[derive(Copy, Clone)]
pub struct I8x16([u8; 16]);

#[repr(simd)]
#[derive(Copy, Clone)]
pub struct I16x8([u16; 8]);

// CHECK-LABEL: <c38_01_i64x2_mul_simd>:
// CHECK: pmuludq
// CHECK-NOT: imulq
// CHECK: retq
#[unsafe(no_mangle)]
#[inline(never)]
pub fn c38_01_i64x2_mul_simd(a: I64x2, b: I64x2) -> I64x2 {
    unsafe { simd_mul(a, b) }
}

// CHECK-LABEL: <c38_02_i64x2_gt_simd>:
// CHECK: {{pcmpgtq|pcmpgtd}}
// CHECK-NOT: cmov
// CHECK: retq
#[unsafe(no_mangle)]
#[inline(never)]
pub fn c38_02_i64x2_gt_simd(a: I64x2, b: I64x2) -> I64x2 {
    unsafe { simd_gt(a, b) }
}

// CHECK-LABEL: <c38_03_i8x16_insert_no_spill>:
// CHECK: {{pinsrb|pinsrw}}
// CHECK-NOT: subq
// CHECK: retq
#[unsafe(no_mangle)]
#[inline(never)]
pub fn c38_03_i8x16_insert_no_spill(v: I8x16, x: u8) -> I8x16 {
    const LANE: u32 = 5;
    unsafe { simd_insert(v, LANE, x) }
}

// CHECK-LABEL: <c38_04_i8x16_byte_splat>:
// CHECK-NOT: subq
// CHECK: retq
#[unsafe(no_mangle)]
#[inline(never)]
pub fn c38_04_i8x16_byte_splat(v: I8x16) -> I8x16 {
    const IDX: [u32; 16] = [7; 16];
    unsafe { simd_shuffle(v, v, IDX) }
}

// CHECK-LABEL: <c38_05_i16x8_word_splat>:
// CHECK-NOT: subq
// CHECK: retq
#[unsafe(no_mangle)]
#[inline(never)]
pub fn c38_05_i16x8_word_splat(v: I16x8) -> I16x8 {
    const IDX: [u32; 8] = [5; 8];
    unsafe { simd_shuffle(v, v, IDX) }
}

#[unsafe(no_mangle)]
#[inline(never)]
pub fn c38_06_heavy_simd_200(mut a: I64x2, mut b: I64x2, mut bytes: I8x16) -> (I64x2, I8x16) {
    unsafe {
        macro_rules! step {
            ($k:expr) => {{
                const LANE: u32 = ($k % 16) as u32;
                let p = simd_mul(a, b);
                let g: I64x2 = simd_gt(p, a);
                let m = simd_xor(p, g);
                a = simd_add(m, I64x2([$k as i64, ($k as i64).wrapping_mul(3)]));
                b = simd_sub(b, I64x2([($k as i64) ^ 0x55, 1]));
                bytes = simd_insert(bytes, LANE, ($k as u8).wrapping_mul(17));
            }};
        }
        macro_rules! step10 {
            ($base:expr) => {
                step!($base + 0); step!($base + 1); step!($base + 2); step!($base + 3); step!($base + 4);
                step!($base + 5); step!($base + 6); step!($base + 7); step!($base + 8); step!($base + 9);
            };
        }
        step10!(0);
        step10!(10);
        step10!(20);
        step10!(30);
        step10!(40);
        (a, bytes)
    }
}

fn scalar_heavy_200(mut a: [i64; 2], mut b: [i64; 2], mut bytes: [u8; 16]) -> ([i64; 2], [u8; 16]) {
    for k in 0u64..50 {
        let p = [a[0].wrapping_mul(b[0]), a[1].wrapping_mul(b[1])];
        let g = [if p[0] > a[0] { -1i64 } else { 0 }, if p[1] > a[1] { -1i64 } else { 0 }];
        let m = [p[0] ^ g[0], p[1] ^ g[1]];
        a = [
            m[0].wrapping_add(k as i64),
            m[1].wrapping_add((k as i64).wrapping_mul(3)),
        ];
        b = [b[0].wrapping_sub((k as i64) ^ 0x55), b[1].wrapping_sub(1)];
        bytes[(k % 16) as usize] = (k as u8).wrapping_mul(17);
    }
    (a, bytes)
}

fn main() {
    let pairs = [
        ([0i64, 0], [0i64, 0]),
        ([1, -1], [i64::MAX, i64::MIN]),
        ([i64::MIN, i64::MAX], [i64::MAX, i64::MIN]),
        ([0x1234_5678_9abc_def0u64 as i64, -999_999_999_999], [0x0fed_cba9_8765_4321, 777_777_777]),
        ([1i64 << 32, (1i64 << 32) - 1], [1i64 << 32, (1i64 << 32) + 1]),
    ];
    for (pa, pb) in pairs {
        let got_mul: [i64; 2] = unsafe { std::mem::transmute(c38_01_i64x2_mul_simd(black_box(I64x2(pa)), black_box(I64x2(pb)))) };
        assert_eq!(got_mul, [pa[0].wrapping_mul(pb[0]), pa[1].wrapping_mul(pb[1])]);

        let got_gt: [i64; 2] = unsafe { std::mem::transmute(c38_02_i64x2_gt_simd(black_box(I64x2(pa)), black_box(I64x2(pb)))) };
        let exp_gt = [if pa[0] > pb[0] { -1 } else { 0 }, if pa[1] > pb[1] { -1 } else { 0 }];
        assert_eq!(got_gt, exp_gt);
    }

    let mut b_in = [0u8; 16];
    for i in 0..16 {
        b_in[i] = (i as u8).wrapping_mul(13).wrapping_add(5);
    }
    let got_ins: [u8; 16] = unsafe { std::mem::transmute(c38_03_i8x16_insert_no_spill(black_box(I8x16(b_in)), black_box(0xab))) };
    let mut exp_ins = b_in;
    exp_ins[5] = 0xab;
    assert_eq!(got_ins, exp_ins);

    let got_bsplat: [u8; 16] = unsafe { std::mem::transmute(c38_04_i8x16_byte_splat(black_box(I8x16(b_in)))) };
    assert_eq!(got_bsplat, [b_in[7]; 16]);

    let w_in = [11u16, 22, 33, 44, 55, 6666, 77, 88];
    let got_wsplat: [u16; 8] = unsafe { std::mem::transmute(c38_05_i16x8_word_splat(black_box(I16x8(w_in)))) };
    assert_eq!(got_wsplat, [w_in[5]; 8]);

    let (ha, hb) = c38_06_heavy_simd_200(black_box(I64x2([1234567, -7654321])), black_box(I64x2([98765, 43210])), black_box(I8x16(b_in)));
    let ha_arr: [i64; 2] = unsafe { std::mem::transmute(ha) };
    let hb_arr: [u8; 16] = unsafe { std::mem::transmute(hb) };
    let (ea, eb) = scalar_heavy_200([1234567, -7654321], [98765, 43210], b_in);
    assert_eq!(ha_arr, ea);
    assert_eq!(hb_arr, eb);
}
