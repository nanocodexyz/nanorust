// RUN: env NANORUST_NO_FALLBACK=1 %rustc --target aarch64-apple-darwin --edition=2024 --crate-type=lib -C opt-level=3 %backend --emit=obj -o %t.o %s
// RUN: %llvm-objdump --disassemble --no-show-raw-insn %t.o | %FileCheck %s

#![no_std]

use core::arch::aarch64::*;

// CHECK-LABEL: <_smax_s16>:
// CHECK-NEXT: smax.8h v0, v1, v0
// CHECK-NEXT: ret
#[unsafe(no_mangle)]
pub fn smax_s16(a: int16x8_t, b: int16x8_t) -> int16x8_t {
    unsafe { vmaxq_s16(a, b) }
}

// CHECK-LABEL: <_smin_s8>:
// CHECK-NEXT: smin.16b v0, v1, v0
// CHECK-NEXT: ret
#[unsafe(no_mangle)]
pub fn smin_s8(a: int8x16_t, b: int8x16_t) -> int8x16_t {
    unsafe { vminq_s8(a, b) }
}

// CHECK-LABEL: <_umax_u32>:
// CHECK-NEXT: umax.4s v0, v1, v0
// CHECK-NEXT: ret
#[unsafe(no_mangle)]
pub fn umax_u32(a: uint32x4_t, b: uint32x4_t) -> uint32x4_t {
    unsafe { vmaxq_u32(a, b) }
}

// CHECK-LABEL: <_umin_u8>:
// CHECK-NEXT: umin.16b v0, v1, v0
// CHECK-NEXT: ret
#[unsafe(no_mangle)]
pub fn umin_u8(a: uint8x16_t, b: uint8x16_t) -> uint8x16_t {
    unsafe { vminq_u8(a, b) }
}
