// RUN: env NANORUST_NO_FALLBACK=1 %rustc --target aarch64-apple-darwin --edition=2024 --crate-type=lib -O %backend --emit=obj -o "%t.darwin.o" "%s"
// RUN: %llvm-objdump --disassemble --no-show-raw-insn "%t.darwin.o" | %FileCheck "%s" --check-prefix=DARWIN
// RUN: env NANORUST_NO_FALLBACK=1 %rustc --target aarch64-unknown-linux-gnu --edition=2024 --crate-type=lib -O %backend --emit=obj -o "%t.linux.o" "%s"
// RUN: %llvm-objdump --disassemble --no-show-raw-insn "%t.linux.o" | %FileCheck "%s" --check-prefix=LINUX

// DARWIN-LABEL: <_bcax_s64>:
// DARWIN: bcax.16b v0, v0, v1, v2
// DARWIN-NEXT: ret
// DARWIN-LABEL: <_bcax_u16>:
// DARWIN: bcax.16b v0, v0, v1, v2
// DARWIN-NEXT: ret
// DARWIN-LABEL: <_bcax_u32>:
// DARWIN: bcax.16b v0, v0, v1, v2
// DARWIN-NEXT: ret
// DARWIN-LABEL: <_bcax_u64>:
// DARWIN: bcax.16b v0, v0, v1, v2
// DARWIN-NEXT: ret
// DARWIN-LABEL: <_bcax_u8>:
// DARWIN: bcax.16b v0, v0, v1, v2
// DARWIN-NEXT: ret
// DARWIN-LABEL: <_pmull_p8>:
// DARWIN: pmull.8h v0,
// DARWIN-NEXT: ret

// LINUX-LABEL: <bcax_s64>:
// LINUX: bcax v0.16b, v0.16b, v1.16b, v2.16b
// LINUX-NEXT: ret
// LINUX-LABEL: <bcax_u16>:
// LINUX: bcax v0.16b, v0.16b, v1.16b, v2.16b
// LINUX-NEXT: ret
// LINUX-LABEL: <bcax_u32>:
// LINUX: bcax v0.16b, v0.16b, v1.16b, v2.16b
// LINUX-NEXT: ret
// LINUX-LABEL: <bcax_u64>:
// LINUX: bcax v0.16b, v0.16b, v1.16b, v2.16b
// LINUX-NEXT: ret
// LINUX-LABEL: <bcax_u8>:
// LINUX: bcax v0.16b, v0.16b, v1.16b, v2.16b
// LINUX-NEXT: ret
// LINUX-LABEL: <pmull_p8>:
// LINUX: pmull v0.8h,
// LINUX-NEXT: ret

use core::arch::aarch64::*;

#[unsafe(no_mangle)]
#[target_feature(enable = "sha3")]
pub unsafe fn bcax_u64(a: uint64x2_t, b: uint64x2_t, c: uint64x2_t) -> uint64x2_t {
    vbcaxq_u64(a, b, c)
}

#[unsafe(no_mangle)]
#[target_feature(enable = "sha3")]
pub unsafe fn bcax_s64(a: int64x2_t, b: int64x2_t, c: int64x2_t) -> int64x2_t {
    vbcaxq_s64(a, b, c)
}

#[unsafe(no_mangle)]
#[target_feature(enable = "sha3")]
pub unsafe fn bcax_u32(a: uint32x4_t, b: uint32x4_t, c: uint32x4_t) -> uint32x4_t {
    vbcaxq_u32(a, b, c)
}

#[unsafe(no_mangle)]
#[target_feature(enable = "sha3")]
pub unsafe fn bcax_u16(a: uint16x8_t, b: uint16x8_t, c: uint16x8_t) -> uint16x8_t {
    vbcaxq_u16(a, b, c)
}

#[unsafe(no_mangle)]
#[target_feature(enable = "sha3")]
pub unsafe fn bcax_u8(a: uint8x16_t, b: uint8x16_t, c: uint8x16_t) -> uint8x16_t {
    vbcaxq_u8(a, b, c)
}

#[unsafe(no_mangle)]
#[target_feature(enable = "neon")]
pub unsafe fn pmull_p8(a: poly8x8_t, b: poly8x8_t) -> poly16x8_t {
    vmull_p8(a, b)
}
