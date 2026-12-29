// RUN: env NANORUST_NO_FALLBACK=1 %rustc --target aarch64-apple-darwin --edition=2024 --crate-type=lib -C opt-level=3 %backend --emit=obj -o %t.o %s
// RUN: %llvm-objdump --disassemble --no-show-raw-insn %t.o | %FileCheck %s

#![no_std]

use core::arch::aarch64::*;

// CHECK-LABEL: <_add_u32>:
// CHECK-NEXT: addv.4s [[S:s[0-9]+]], v0
// CHECK-NEXT: mov.s w0, v{{[0-9]+}}[0]
// CHECK-NEXT: ret
#[unsafe(no_mangle)]
pub fn add_u32(a: uint32x4_t) -> u32 {
    unsafe { vaddvq_u32(a) }
}

// CHECK-LABEL: <_add_u64>:
// CHECK-NEXT: addp.2d d{{[0-9]+}}, v0
// CHECK-NEXT: mov.d x0, v{{[0-9]+}}[0]
// CHECK-NEXT: ret
#[unsafe(no_mangle)]
pub fn add_u64(a: uint64x2_t) -> u64 {
    unsafe { vaddvq_u64(a) }
}

// CHECK-LABEL: <_max_s16>:
// CHECK-NEXT: smaxv.8h h{{[0-9]+}}, v0
// CHECK-NEXT: umov.h w0, v{{[0-9]+}}[0]
// CHECK-NEXT: ret
#[unsafe(no_mangle)]
pub fn max_s16(a: int16x8_t) -> i16 {
    unsafe { vmaxvq_s16(a) }
}

// CHECK-LABEL: <_max_u8>:
// CHECK-NEXT: umaxv.16b b{{[0-9]+}}, v0
// CHECK-NEXT: umov.b w0, v{{[0-9]+}}[0]
// CHECK-NEXT: ret
#[unsafe(no_mangle)]
pub fn max_u8(a: uint8x16_t) -> u8 {
    unsafe { vmaxvq_u8(a) }
}

// CHECK-LABEL: <_min_u8>:
// CHECK-NEXT: uminv.16b b{{[0-9]+}}, v0
// CHECK-NEXT: umov.b w0, v{{[0-9]+}}[0]
// CHECK-NEXT: ret
#[unsafe(no_mangle)]
pub fn min_u8(a: uint8x16_t) -> u8 {
    unsafe { vminvq_u8(a) }
}
