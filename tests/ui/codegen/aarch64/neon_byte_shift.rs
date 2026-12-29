// RUN: env NANORUST_NO_FALLBACK=1 %rustc --target aarch64-apple-darwin --edition=2024 --crate-type=lib -C opt-level=3 %backend --emit=obj -o %t.o %s
// RUN: %llvm-objdump --disassemble --no-show-raw-insn %t.o | %FileCheck %s

#![no_std]

use core::arch::aarch64::*;

// CHECK-LABEL: <_shl4>:
// CHECK-NEXT: shl.16b v0, v0, #0x4
// CHECK-NEXT: ret
#[unsafe(no_mangle)]
pub fn shl4(a: uint8x16_t) -> uint8x16_t {
    unsafe { vshlq_n_u8::<4>(a) }
}

// CHECK-LABEL: <_sshr2>:
// CHECK-NEXT: sshr.16b v0, v0, #0x2
// CHECK-NEXT: ret
#[unsafe(no_mangle)]
pub fn sshr2(a: int8x16_t) -> int8x16_t {
    unsafe { vshrq_n_s8::<2>(a) }
}

// CHECK-LABEL: <_ushr3>:
// CHECK-NEXT: ushr.16b v0, v0, #0x3
// CHECK-NEXT: ret
#[unsafe(no_mangle)]
pub fn ushr3(a: uint8x16_t) -> uint8x16_t {
    unsafe { vshrq_n_u8::<3>(a) }
}

// CHECK-LABEL: <_ushr8>:
// CHECK-NEXT: movi
// CHECK-NEXT: ret
#[unsafe(no_mangle)]
pub fn ushr8(a: uint8x16_t) -> uint8x16_t {
    unsafe { vshrq_n_u8::<8>(a) }
}
