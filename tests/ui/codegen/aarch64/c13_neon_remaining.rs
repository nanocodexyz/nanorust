// RUN: env NANORUST_NO_FALLBACK=1 %rustc --target aarch64-apple-darwin --edition=2024 --crate-type=lib -O %backend --emit=obj -o "%t.darwin.o" "%s"
// RUN: %llvm-objdump --disassemble --no-show-raw-insn "%t.darwin.o" | %FileCheck "%s" --check-prefix=DARWIN
// RUN: env NANORUST_NO_FALLBACK=1 %rustc --target aarch64-unknown-linux-gnu --edition=2024 --crate-type=lib -O %backend --emit=obj -o "%t.linux.o" "%s"
// RUN: %llvm-objdump --disassemble --no-show-raw-insn "%t.linux.o" | %FileCheck "%s" --check-prefix=LINUX

#![no_std]

use core::arch::aarch64::*;

// LINUX-LABEL: <bic_fold>:
// LINUX: bic x{{[0-9]+}}, x{{[0-9]+}}, x{{[0-9]+}}
// LINUX: ret
// DARWIN-LABEL: <_bic_fold>:
// DARWIN: bic x{{[0-9]+}}, x{{[0-9]+}}, x{{[0-9]+}}
// DARWIN: ret
#[unsafe(no_mangle)]
pub fn bic_fold(a: u64, b: u64) -> u64 {
    a & !b
}

// LINUX-LABEL: <neon_ld2_u8>:
// LINUX: uzp1
// LINUX: uzp2
// LINUX: ret
// DARWIN-LABEL: <_neon_ld2_u8>:
// DARWIN: uzp1
// DARWIN: uzp2
// DARWIN: ret
#[unsafe(no_mangle)]
#[target_feature(enable = "neon")]
pub unsafe fn neon_ld2_u8(ptr: *const u8) -> uint8x16x2_t {
    unsafe { vld2q_u8(ptr) }
}

// LINUX-LABEL: <neon_sabd_s16>:
// LINUX: sabd v{{[0-9]+}}.8h, v{{[0-9]+}}.8h, v{{[0-9]+}}.8h
// LINUX: ret
// DARWIN-LABEL: <_neon_sabd_s16>:
// DARWIN: sabd.8h
// DARWIN: ret
#[unsafe(no_mangle)]
#[target_feature(enable = "neon")]
pub unsafe fn neon_sabd_s16(a: int16x8_t, b: int16x8_t) -> int16x8_t {
    unsafe { vabdq_s16(a, b) }
}

// LINUX-LABEL: <neon_sabd_s32>:
// LINUX: sabd v{{[0-9]+}}.4s, v{{[0-9]+}}.4s, v{{[0-9]+}}.4s
// LINUX: ret
// DARWIN-LABEL: <_neon_sabd_s32>:
// DARWIN: sabd.4s
// DARWIN: ret
#[unsafe(no_mangle)]
#[target_feature(enable = "neon")]
pub unsafe fn neon_sabd_s32(a: int32x4_t, b: int32x4_t) -> int32x4_t {
    unsafe { vabdq_s32(a, b) }
}

// LINUX-LABEL: <neon_sabd_s8>:
// LINUX: sabd v{{[0-9]+}}.16b, v{{[0-9]+}}.16b, v{{[0-9]+}}.16b
// LINUX: ret
// DARWIN-LABEL: <_neon_sabd_s8>:
// DARWIN: sabd.16b
// DARWIN: ret
#[unsafe(no_mangle)]
#[target_feature(enable = "neon")]
pub unsafe fn neon_sabd_s8(a: int8x16_t, b: int8x16_t) -> int8x16_t {
    unsafe { vabdq_s8(a, b) }
}

// LINUX-LABEL: <neon_smaxp_s16>:
// LINUX: smaxp v{{[0-9]+}}.8h, v{{[0-9]+}}.8h, v{{[0-9]+}}.8h
// LINUX: ret
// DARWIN-LABEL: <_neon_smaxp_s16>:
// DARWIN: smaxp.8h
// DARWIN: ret
#[unsafe(no_mangle)]
#[target_feature(enable = "neon")]
pub unsafe fn neon_smaxp_s16(a: int16x8_t, b: int16x8_t) -> int16x8_t {
    unsafe { vpmaxq_s16(a, b) }
}

// LINUX-LABEL: <neon_smaxp_s32>:
// LINUX: smaxp v{{[0-9]+}}.4s, v{{[0-9]+}}.4s, v{{[0-9]+}}.4s
// LINUX: ret
// DARWIN-LABEL: <_neon_smaxp_s32>:
// DARWIN: smaxp.4s
// DARWIN: ret
#[unsafe(no_mangle)]
#[target_feature(enable = "neon")]
pub unsafe fn neon_smaxp_s32(a: int32x4_t, b: int32x4_t) -> int32x4_t {
    unsafe { vpmaxq_s32(a, b) }
}

// LINUX-LABEL: <neon_sminp_s16>:
// LINUX: sminp v{{[0-9]+}}.8h, v{{[0-9]+}}.8h, v{{[0-9]+}}.8h
// LINUX: ret
// DARWIN-LABEL: <_neon_sminp_s16>:
// DARWIN: sminp.8h
// DARWIN: ret
#[unsafe(no_mangle)]
#[target_feature(enable = "neon")]
pub unsafe fn neon_sminp_s16(a: int16x8_t, b: int16x8_t) -> int16x8_t {
    unsafe { vpminq_s16(a, b) }
}

// LINUX-LABEL: <neon_sminp_s32>:
// LINUX: sminp v{{[0-9]+}}.4s, v{{[0-9]+}}.4s, v{{[0-9]+}}.4s
// LINUX: ret
// DARWIN-LABEL: <_neon_sminp_s32>:
// DARWIN: sminp.4s
// DARWIN: ret
#[unsafe(no_mangle)]
#[target_feature(enable = "neon")]
pub unsafe fn neon_sminp_s32(a: int32x4_t, b: int32x4_t) -> int32x4_t {
    unsafe { vpminq_s32(a, b) }
}

// LINUX-LABEL: <neon_sqdmulh_s16>:
// LINUX: sqdmulh v{{[0-9]+}}.8h, v{{[0-9]+}}.8h, v{{[0-9]+}}.8h
// LINUX: ret
// DARWIN-LABEL: <_neon_sqdmulh_s16>:
// DARWIN: sqdmulh.8h
// DARWIN: ret
#[unsafe(no_mangle)]
#[target_feature(enable = "neon")]
pub unsafe fn neon_sqdmulh_s16(a: int16x8_t, b: int16x8_t) -> int16x8_t {
    unsafe { vqdmulhq_s16(a, b) }
}

// LINUX-LABEL: <neon_sqdmulh_s32>:
// LINUX: sqdmulh v{{[0-9]+}}.4s, v{{[0-9]+}}.4s, v{{[0-9]+}}.4s
// LINUX: ret
// DARWIN-LABEL: <_neon_sqdmulh_s32>:
// DARWIN: sqdmulh.4s
// DARWIN: ret
#[unsafe(no_mangle)]
#[target_feature(enable = "neon")]
pub unsafe fn neon_sqdmulh_s32(a: int32x4_t, b: int32x4_t) -> int32x4_t {
    unsafe { vqdmulhq_s32(a, b) }
}

// LINUX-LABEL: <neon_sqxtn_s16>:
// LINUX: sqxtn v{{[0-9]+}}.8b, v{{[0-9]+}}.8h
// LINUX: ret
// DARWIN-LABEL: <_neon_sqxtn_s16>:
// DARWIN: sqxtn.8b
// DARWIN: ret
#[unsafe(no_mangle)]
#[target_feature(enable = "neon")]
pub unsafe fn neon_sqxtn_s16(a: int16x8_t) -> int8x8_t {
    unsafe { vqmovn_s16(a) }
}

// LINUX-LABEL: <neon_sqxtn_s32>:
// LINUX: sqxtn v{{[0-9]+}}.4h, v{{[0-9]+}}.4s
// LINUX: ret
// DARWIN-LABEL: <_neon_sqxtn_s32>:
// DARWIN: sqxtn.4h
// DARWIN: ret
#[unsafe(no_mangle)]
#[target_feature(enable = "neon")]
pub unsafe fn neon_sqxtn_s32(a: int32x4_t) -> int16x4_t {
    unsafe { vqmovn_s32(a) }
}

// LINUX-LABEL: <neon_tbl1_u8>:
// LINUX: tbl v{{[0-9]+}}.16b, { v{{[0-9]+}}.16b }, v{{[0-9]+}}.16b
// LINUX: ret
// DARWIN-LABEL: <_neon_tbl1_u8>:
// DARWIN: tbl.16b
// DARWIN: ret
#[unsafe(no_mangle)]
#[target_feature(enable = "neon")]
pub unsafe fn neon_tbl1_u8(table: uint8x16_t, indices: uint8x16_t) -> uint8x16_t {
    unsafe { vqtbl1q_u8(table, indices) }
}

// LINUX-LABEL: <neon_tbx1_u8>:
// LINUX: tbx v{{[0-9]+}}.16b, { v{{[0-9]+}}.16b }, v{{[0-9]+}}.16b
// LINUX: ret
// DARWIN-LABEL: <_neon_tbx1_u8>:
// DARWIN: tbx.16b
// DARWIN: ret
#[unsafe(no_mangle)]
#[target_feature(enable = "neon")]
pub unsafe fn neon_tbx1_u8(fallback: uint8x16_t, table: uint8x16_t, indices: uint8x16_t) -> uint8x16_t {
    unsafe { vqtbx1q_u8(fallback, table, indices) }
}

// LINUX-LABEL: <neon_uabd_u16>:
// LINUX: uabd v{{[0-9]+}}.8h, v{{[0-9]+}}.8h, v{{[0-9]+}}.8h
// LINUX: ret
// DARWIN-LABEL: <_neon_uabd_u16>:
// DARWIN: uabd.8h
// DARWIN: ret
#[unsafe(no_mangle)]
#[target_feature(enable = "neon")]
pub unsafe fn neon_uabd_u16(a: uint16x8_t, b: uint16x8_t) -> uint16x8_t {
    unsafe { vabdq_u16(a, b) }
}

// LINUX-LABEL: <neon_uabd_u32>:
// LINUX: uabd v{{[0-9]+}}.4s, v{{[0-9]+}}.4s, v{{[0-9]+}}.4s
// LINUX: ret
// DARWIN-LABEL: <_neon_uabd_u32>:
// DARWIN: uabd.4s
// DARWIN: ret
#[unsafe(no_mangle)]
#[target_feature(enable = "neon")]
pub unsafe fn neon_uabd_u32(a: uint32x4_t, b: uint32x4_t) -> uint32x4_t {
    unsafe { vabdq_u32(a, b) }
}

// LINUX-LABEL: <neon_uabd_u8>:
// LINUX: uabd v{{[0-9]+}}.16b, v{{[0-9]+}}.16b, v{{[0-9]+}}.16b
// LINUX: ret
// DARWIN-LABEL: <_neon_uabd_u8>:
// DARWIN: uabd.16b
// DARWIN: ret
#[unsafe(no_mangle)]
#[target_feature(enable = "neon")]
pub unsafe fn neon_uabd_u8(a: uint8x16_t, b: uint8x16_t) -> uint8x16_t {
    unsafe { vabdq_u8(a, b) }
}

// LINUX-LABEL: <neon_umaxp_u8>:
// LINUX: umaxp v{{[0-9]+}}.16b, v{{[0-9]+}}.16b, v{{[0-9]+}}.16b
// LINUX: ret
// DARWIN-LABEL: <_neon_umaxp_u8>:
// DARWIN: umaxp.16b
// DARWIN: ret
#[unsafe(no_mangle)]
#[target_feature(enable = "neon")]
pub unsafe fn neon_umaxp_u8(a: uint8x16_t, b: uint8x16_t) -> uint8x16_t {
    unsafe { vpmaxq_u8(a, b) }
}

// LINUX-LABEL: <neon_uminp_s8>:
// LINUX: sminp v{{[0-9]+}}.16b, v{{[0-9]+}}.16b, v{{[0-9]+}}.16b
// LINUX: ret
// DARWIN-LABEL: <_neon_uminp_s8>:
// DARWIN: sminp.16b
// DARWIN: ret
#[unsafe(no_mangle)]
#[target_feature(enable = "neon")]
pub unsafe fn neon_uminp_s8(a: int8x16_t, b: int8x16_t) -> int8x16_t {
    unsafe { vpminq_s8(a, b) }
}

// LINUX-LABEL: <neon_uminp_u8>:
// LINUX: uminp v{{[0-9]+}}.16b, v{{[0-9]+}}.16b, v{{[0-9]+}}.16b
// LINUX: ret
// DARWIN-LABEL: <_neon_uminp_u8>:
// DARWIN: uminp.16b
// DARWIN: ret
#[unsafe(no_mangle)]
#[target_feature(enable = "neon")]
pub unsafe fn neon_uminp_u8(a: uint8x16_t, b: uint8x16_t) -> uint8x16_t {
    unsafe { vpminq_u8(a, b) }
}

// LINUX-LABEL: <neon_uqxtn_u16>:
// LINUX: uqxtn v{{[0-9]+}}.8b, v{{[0-9]+}}.8h
// LINUX: ret
// DARWIN-LABEL: <_neon_uqxtn_u16>:
// DARWIN: uqxtn.8b
// DARWIN: ret
#[unsafe(no_mangle)]
#[target_feature(enable = "neon")]
pub unsafe fn neon_uqxtn_u16(a: uint16x8_t) -> uint8x8_t {
    unsafe { vqmovn_u16(a) }
}

// LINUX-LABEL: <neon_uqxtn_u32>:
// LINUX: uqxtn v{{[0-9]+}}.4h, v{{[0-9]+}}.4s
// LINUX: ret
// DARWIN-LABEL: <_neon_uqxtn_u32>:
// DARWIN: uqxtn.4h
// DARWIN: ret
#[unsafe(no_mangle)]
#[target_feature(enable = "neon")]
pub unsafe fn neon_uqxtn_u32(a: uint32x4_t) -> uint16x4_t {
    unsafe { vqmovn_u32(a) }
}

// LINUX-LABEL: <neon_vmovl_u16>:
// LINUX-NOT: ldr{{[^b]}}
// LINUX-NOT: str w
// LINUX: ret
// DARWIN-LABEL: <_neon_vmovl_u16>:
// DARWIN-NOT: ldr{{[^b]}}
// DARWIN-NOT: str w
// DARWIN: ret
#[unsafe(no_mangle)]
#[target_feature(enable = "neon")]
pub unsafe fn neon_vmovl_u16(a: uint16x4_t) -> uint32x4_t {
    unsafe { vmovl_u16(a) }
}

// LINUX-LABEL: <neon_vmovl_u8>:
// LINUX-NOT: ldr{{[^b]}}
// LINUX-NOT: strh
// LINUX: ret
// DARWIN-LABEL: <_neon_vmovl_u8>:
// DARWIN-NOT: ldr{{[^b]}}
// DARWIN-NOT: strh
// DARWIN: ret
#[unsafe(no_mangle)]
#[target_feature(enable = "neon")]
pub unsafe fn neon_vmovl_u8(a: uint8x8_t) -> uint16x8_t {
    unsafe { vmovl_u8(a) }
}

// LINUX-LABEL: <neon_vmovn_u16>:
// LINUX: uzp1
// LINUX-NOT: ldr
// LINUX-NOT: strb
// LINUX: ret
// DARWIN-LABEL: <_neon_vmovn_u16>:
// DARWIN: uzp1
// DARWIN-NOT: ldr
// DARWIN-NOT: strb
// DARWIN: ret
#[unsafe(no_mangle)]
#[target_feature(enable = "neon")]
pub unsafe fn neon_vmovn_u16(a: uint16x8_t) -> uint8x8_t {
    unsafe { vmovn_u16(a) }
}

// LINUX-LABEL: <neon_vmovn_u32>:
// LINUX: uzp1
// LINUX-NOT: ldr
// LINUX-NOT: strh
// LINUX: ret
// DARWIN-LABEL: <_neon_vmovn_u32>:
// DARWIN: uzp1
// DARWIN-NOT: ldr
// DARWIN-NOT: strh
// DARWIN: ret
#[unsafe(no_mangle)]
#[target_feature(enable = "neon")]
pub unsafe fn neon_vmovn_u32(a: uint32x4_t) -> uint16x4_t {
    unsafe { vmovn_u32(a) }
}

// LINUX-LABEL: <shifted_add>:
// LINUX: add x{{[0-9]+}}, x{{[0-9]+}}, x{{[0-9]+}}, lsl #5
// LINUX: ret
// DARWIN-LABEL: <_shifted_add>:
// DARWIN: add x{{[0-9]+}}, x{{[0-9]+}}, x{{[0-9]+}}, lsl #5
// DARWIN: ret
#[unsafe(no_mangle)]
pub fn shifted_add(a: u64, b: u64) -> u64 {
    a.wrapping_add(b << 5)
}

// LINUX-LABEL: <shifted_and>:
// LINUX: and x{{[0-9]+}}, x{{[0-9]+}}, x{{[0-9]+}}, lsl #4
// LINUX: ret
// DARWIN-LABEL: <_shifted_and>:
// DARWIN: and x{{[0-9]+}}, x{{[0-9]+}}, x{{[0-9]+}}, lsl #4
// DARWIN: ret
#[unsafe(no_mangle)]
pub fn shifted_and(a: u64, b: u64) -> u64 {
    a & (b << 4)
}

// LINUX-LABEL: <shifted_eor>:
// LINUX: eor x{{[0-9]+}}, x{{[0-9]+}}, x{{[0-9]+}}, lsl #3
// LINUX: ret
// DARWIN-LABEL: <_shifted_eor>:
// DARWIN: eor x{{[0-9]+}}, x{{[0-9]+}}, x{{[0-9]+}}, lsl #3
// DARWIN: ret
#[unsafe(no_mangle)]
pub fn shifted_eor(a: u64, b: u64) -> u64 {
    a ^ (b << 3)
}

// LINUX-LABEL: <shifted_orr>:
// LINUX: orr x{{[0-9]+}}, x{{[0-9]+}}, x{{[0-9]+}}, lsl #7
// LINUX: ret
// DARWIN-LABEL: <_shifted_orr>:
// DARWIN: orr x{{[0-9]+}}, x{{[0-9]+}}, x{{[0-9]+}}, lsl #7
// DARWIN: ret
#[unsafe(no_mangle)]
pub fn shifted_orr(a: u64, b: u64) -> u64 {
    a | (b << 7)
}

// LINUX-LABEL: <shifted_sub_lsr>:
// LINUX: sub x{{[0-9]+}}, x{{[0-9]+}}, x{{[0-9]+}}, lsr #2
// LINUX: ret
// DARWIN-LABEL: <_shifted_sub_lsr>:
// DARWIN: sub x{{[0-9]+}}, x{{[0-9]+}}, x{{[0-9]+}}, lsr #2
// DARWIN: ret
#[unsafe(no_mangle)]
pub fn shifted_sub_lsr(a: u64, b: u64) -> u64 {
    a.wrapping_sub(b >> 2)
}
