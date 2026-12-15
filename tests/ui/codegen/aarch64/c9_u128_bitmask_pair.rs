// RUN: %rustc --target aarch64-apple-darwin --edition=2024 --crate-type=lib -O %backend --emit=obj -o %t.o %s
// RUN: %llvm-objdump -d --no-show-raw-insn %t.o | %FileCheck %s

#![no_std]
#![allow(unused)]

use core::arch::aarch64::*;

// CHECK-LABEL: <_neon_ld2q_u8>:
// CHECK: ldp q{{[0-9]+}}, q{{[0-9]+}}, [x0]
// CHECK-NEXT: uzp1.16b v{{[0-9]+}}, v{{[0-9]+}}, v{{[0-9]+}}
// CHECK-NEXT: uzp2.16b v{{[0-9]+}}, v{{[0-9]+}}, v{{[0-9]+}}
// CHECK-NEXT: stp q{{[0-9]+}}, q{{[0-9]+}}, [x8]
// CHECK-NEXT: ret
#[unsafe(no_mangle)]
pub unsafe fn neon_ld2q_u8(p: *const u8) -> uint8x16x2_t {
    unsafe { vld2q_u8(p) }
}

// CHECK-LABEL: <_neon_maxnmvq_f32>:
// CHECK: fmaxnmv.4s s0, v0
// CHECK-NEXT: ret
#[unsafe(no_mangle)]
pub unsafe fn neon_maxnmvq_f32(a: float32x4_t) -> f32 {
    unsafe { vmaxnmvq_f32(a) }
}

// CHECK-LABEL: <_neon_paddlq_u8>:
// CHECK: uaddlp.8h v0, v0
// CHECK-NEXT: ret
#[unsafe(no_mangle)]
pub unsafe fn neon_paddlq_u8(a: uint8x16_t) -> uint16x8_t {
    unsafe { vpaddlq_u8(a) }
}

// CHECK-LABEL: <_neon_qmovn_u16>:
// CHECK: uqxtn.8b v{{[0-9]+}}, v0
// CHECK: ret
#[unsafe(no_mangle)]
pub unsafe fn neon_qmovn_u16(a: uint16x8_t) -> uint8x8_t {
    unsafe { vqmovn_u16(a) }
}

// CHECK-LABEL: <_neon_st2q_u8>:
// CHECK: ldp q{{[0-9]+}}, q{{[0-9]+}}, [x1]
// CHECK-NEXT: zip1.16b v{{[0-9]+}}, v{{[0-9]+}}, v{{[0-9]+}}
// CHECK-NEXT: zip2.16b v{{[0-9]+}}, v{{[0-9]+}}, v{{[0-9]+}}
// CHECK-NEXT: stp q{{[0-9]+}}, q{{[0-9]+}}, [x0]
// CHECK-NEXT: ret
#[unsafe(no_mangle)]
pub unsafe fn neon_st2q_u8(p: *mut u8, v: uint8x16x2_t) {
    unsafe { vst2q_u8(p, v) }
}

// CHECK-LABEL: <_neon_tbl4_x4>:
// CHECK: ldp q16, q17, [x0]
// CHECK-NEXT: ldp q18, q19, [x0, #0x20]
// CHECK-NEXT: tbl.16b v0, { v16, v17, v18, v19 }, v0
// CHECK-NEXT: ret
#[unsafe(no_mangle)]
pub unsafe fn neon_tbl4_x4(p: *const u8, idx: uint8x16_t) -> uint8x16_t {
    unsafe { vqtbl4q_u8(vld1q_u8_x4(p), idx) }
}

// CHECK-LABEL: <_neon_tbx4_x4>:
// CHECK: ldp q16, q17, [x0]
// CHECK-NEXT: ldp q18, q19, [x0, #0x20]
// CHECK-NEXT: tbx.16b v0, { v16, v17, v18, v19 }, v1
// CHECK-NEXT: ret
#[unsafe(no_mangle)]
pub unsafe fn neon_tbx4_x4(def: uint8x16_t, p: *const u8, idx: uint8x16_t) -> uint8x16_t {
    unsafe { vqtbx4q_u8(def, vld1q_u8_x4(p), idx) }
}

// CHECK-LABEL: <_swap_u8_32>:
// CHECK: ldp q{{[0-9]+}}, q{{[0-9]+}}, [x0]
// CHECK-NEXT: ldp q{{[0-9]+}}, q{{[0-9]+}}, [x1]
// CHECK-NEXT: stp q{{[0-9]+}}, q{{[0-9]+}}, [x0]
// CHECK-NEXT: stp q{{[0-9]+}}, q{{[0-9]+}}, [x1]
// CHECK-NEXT: ret
#[unsafe(no_mangle)]
pub fn swap_u8_32(a: &mut [u8; 32], b: &mut [u8; 32]) {
    core::mem::swap(a, b);
}

// CHECK-LABEL: <_u128_add_u64>:
// CHECK-NOT: mov {{x[0-9]+}}, #0x0
// CHECK: adds x0, x0, x2
// CHECK-NEXT: adc x1, x1, xzr
// CHECK-NEXT: ret
#[unsafe(no_mangle)]
pub fn u128_add_u64(a: u128, b: u64) -> u128 {
    a.wrapping_add(b as u128)
}

// CHECK-LABEL: <_u128_mask_52>:
// CHECK-NOT: movk
// CHECK: and x0, x0, #0xfffffffffffff
// CHECK-NEXT: mov x1, #0x0
// CHECK-NEXT: ret
#[unsafe(no_mangle)]
pub fn u128_mask_52(x: u128) -> u128 {
    x & 0x000f_ffff_ffff_ffffu128
}

// CHECK-LABEL: <_u128_mask_52_trunc>:
// CHECK-NOT: mov {{x[0-9]+}}, #0x0
// CHECK: and x0, x0, #0xfffffffffffff
// CHECK-NEXT: ret
#[unsafe(no_mangle)]
pub fn u128_mask_52_trunc(x: u128) -> u64 {
    (x & 0x000f_ffff_ffff_ffffu128) as u64
}

// CHECK-LABEL: <_u128_sub_u64>:
// CHECK-NOT: mov {{x[0-9]+}}, #0x0
// CHECK: subs x0, x0, x2
// CHECK-NEXT: sbc x1, x1, xzr
// CHECK-NEXT: ret
#[unsafe(no_mangle)]
pub fn u128_sub_u64(a: u128, b: u64) -> u128 {
    a.wrapping_sub(b as u128)
}

// CHECK-LABEL: <_u32_bitmask_rotated>:
// CHECK-NOT: movk
// CHECK: and w0, w0, #0xfff00fff
// CHECK-NEXT: ret
#[unsafe(no_mangle)]
pub fn u32_bitmask_rotated(x: u32) -> u32 {
    x & 0xfff0_0fff
}

// CHECK-LABEL: <_u64_bitmask_repeating>:
// CHECK-NOT: movk
// CHECK: and [[T:x[0-9]+]], x0, #0x5555555555555555
// CHECK-NEXT: orr [[T]], [[T]], #0x3333333333333333
// CHECK-NEXT: eor x0, [[T]], #0xf0f0f0f0f0f0f0f
// CHECK-NEXT: ret
#[unsafe(no_mangle)]
pub fn u64_bitmask_repeating(x: u64) -> u64 {
    ((x & 0x5555_5555_5555_5555) | 0x3333_3333_3333_3333) ^ 0x0f0f_0f0f_0f0f_0f0f
}
