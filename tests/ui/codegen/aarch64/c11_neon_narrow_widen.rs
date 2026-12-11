// RUN: env NANORUST_NO_FALLBACK=1 %rustc --target aarch64-apple-darwin --edition=2024 --crate-type=lib -O %backend --emit=obj -o "%t.darwin.o" "%s"
// RUN: %llvm-objdump --disassemble --no-show-raw-insn "%t.darwin.o" | %FileCheck "%s" --check-prefix=DARWIN
// RUN: env NANORUST_NO_FALLBACK=1 %rustc --target aarch64-unknown-linux-gnu --edition=2024 --crate-type=lib -O %backend --emit=obj -o "%t.linux.o" "%s"
// RUN: %llvm-objdump --disassemble --no-show-raw-insn "%t.linux.o" | %FileCheck "%s" --check-prefix=LINUX

#![no_std]

use core::arch::aarch64::*;

// LINUX-LABEL: <shuffle_128_to_128>:
// LINUX: tbl
// LINUX: ret
// DARWIN-LABEL: <_shuffle_128_to_128>:
// DARWIN: tbl
// DARWIN: ret
#[unsafe(no_mangle)]
#[target_feature(enable = "neon")]
pub unsafe fn shuffle_128_to_128(a: uint8x16_t, b: uint8x16_t) -> uint8x16_t {
    vqtbl1q_u8(a, b)
}

// LINUX-LABEL: <vcombine_u8_native>:
// LINUX-NOT: ldrb
// LINUX-NOT: strb
// LINUX: ret
// DARWIN-LABEL: <_vcombine_u8_native>:
// DARWIN-NOT: ldrb
// DARWIN-NOT: strb
// DARWIN: ret
#[unsafe(no_mangle)]
#[target_feature(enable = "neon")]
pub unsafe fn vcombine_u8_native(a: uint8x8_t, b: uint8x8_t) -> uint8x16_t {
    vcombine_u8(a, b)
}

// LINUX-LABEL: <vget_high_u8_native>:
// LINUX-NOT: ldrb
// LINUX-NOT: strb
// LINUX: ret
// DARWIN-LABEL: <_vget_high_u8_native>:
// DARWIN-NOT: ldrb
// DARWIN-NOT: strb
// DARWIN: ret
#[unsafe(no_mangle)]
#[target_feature(enable = "neon")]
pub unsafe fn vget_high_u8_native(a: uint8x16_t) -> uint8x8_t {
    vget_high_u8(a)
}

// LINUX-LABEL: <vmovl_u16_native>:
// LINUX-NOT: ldr{{[^b]}}
// LINUX-NOT: str w
// LINUX: ret
// DARWIN-LABEL: <_vmovl_u16_native>:
// DARWIN-NOT: ldr{{[^b]}}
// DARWIN-NOT: str w
// DARWIN: ret
#[unsafe(no_mangle)]
#[target_feature(enable = "neon")]
pub unsafe fn vmovl_u16_native(a: uint16x4_t) -> uint32x4_t {
    vmovl_u16(a)
}

// LINUX-LABEL: <vmovl_u8_native>:
// LINUX-NOT: ldr{{[^b]}}
// LINUX-NOT: strh
// LINUX: ret
// DARWIN-LABEL: <_vmovl_u8_native>:
// DARWIN-NOT: ldr{{[^b]}}
// DARWIN-NOT: strh
// DARWIN: ret
#[unsafe(no_mangle)]
#[target_feature(enable = "neon")]
pub unsafe fn vmovl_u8_native(a: uint8x8_t) -> uint16x8_t {
    vmovl_u8(a)
}

// LINUX-LABEL: <vmovn_u16_native>:
// LINUX: uzp1
// LINUX-NOT: ldr
// LINUX-NOT: strb
// LINUX: ret
// DARWIN-LABEL: <_vmovn_u16_native>:
// DARWIN: uzp1
// DARWIN-NOT: ldr
// DARWIN-NOT: strb
// DARWIN: ret
#[unsafe(no_mangle)]
#[target_feature(enable = "neon")]
pub unsafe fn vmovn_u16_native(a: uint16x8_t) -> uint8x8_t {
    vmovn_u16(a)
}

// LINUX-LABEL: <vmovn_u32_native>:
// LINUX: uzp1
// LINUX-NOT: ldr
// LINUX-NOT: strh
// LINUX: ret
// DARWIN-LABEL: <_vmovn_u32_native>:
// DARWIN: uzp1
// DARWIN-NOT: ldr
// DARWIN-NOT: strh
// DARWIN: ret
#[unsafe(no_mangle)]
#[target_feature(enable = "neon")]
pub unsafe fn vmovn_u32_native(a: uint32x4_t) -> uint16x4_t {
    vmovn_u32(a)
}
