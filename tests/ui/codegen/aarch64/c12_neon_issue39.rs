// RUN: env NANORUST_NO_FALLBACK=1 %rustc --target aarch64-apple-darwin --edition=2024 --crate-type=lib -O %backend --emit=obj -o "%t.darwin.o" "%s"
// RUN: %llvm-objdump --disassemble --no-show-raw-insn "%t.darwin.o" | %FileCheck "%s" --check-prefix=DARWIN
// RUN: env NANORUST_NO_FALLBACK=1 %rustc --target aarch64-unknown-linux-gnu --edition=2024 --crate-type=lib -O %backend --emit=obj -o "%t.linux.o" "%s"
// RUN: %llvm-objdump --disassemble --no-show-raw-insn "%t.linux.o" | %FileCheck "%s" --check-prefix=LINUX

#![no_std]

use core::arch::aarch64::*;

// LINUX-LABEL: <neon_addv_u16>:
// LINUX: addv h{{[0-9]+}}, v{{[0-9]+}}.8h
// LINUX: ret
// DARWIN-LABEL: <_neon_addv_u16>:
// DARWIN: addv.8h
// DARWIN: ret
#[unsafe(no_mangle)]
#[target_feature(enable = "neon")]
pub unsafe fn neon_addv_u16(a: uint16x8_t) -> u16 {
    vaddvq_u16(a)
}

// LINUX-LABEL: <neon_addv_u32>:
// LINUX: addv s{{[0-9]+}}, v{{[0-9]+}}.4s
// LINUX: ret
// DARWIN-LABEL: <_neon_addv_u32>:
// DARWIN: addv.4s
// DARWIN: ret
#[unsafe(no_mangle)]
#[target_feature(enable = "neon")]
pub unsafe fn neon_addv_u32(a: uint32x4_t) -> u32 {
    vaddvq_u32(a)
}

// LINUX-LABEL: <neon_addv_u8>:
// LINUX: addv b{{[0-9]+}}, v{{[0-9]+}}.16b
// LINUX: ret
// DARWIN-LABEL: <_neon_addv_u8>:
// DARWIN: addv.16b
// DARWIN: ret
#[unsafe(no_mangle)]
#[target_feature(enable = "neon")]
pub unsafe fn neon_addv_u8(a: uint8x16_t) -> u8 {
    vaddvq_u8(a)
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
    vld2q_u8(ptr)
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
    vabdq_s16(a, b)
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
    vabdq_s32(a, b)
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
    vabdq_s8(a, b)
}

// LINUX-LABEL: <neon_shadd_s8>:
// LINUX: shadd v{{[0-9]+}}.16b, v{{[0-9]+}}.16b, v{{[0-9]+}}.16b
// LINUX: ret
// DARWIN-LABEL: <_neon_shadd_s8>:
// DARWIN: shadd.16b
// DARWIN: ret
#[unsafe(no_mangle)]
#[target_feature(enable = "neon")]
pub unsafe fn neon_shadd_s8(a: int8x16_t, b: int8x16_t) -> int8x16_t {
    vhaddq_s8(a, b)
}

// LINUX-LABEL: <neon_sli_u8>:
// LINUX: sli v{{[0-9]+}}.16b, v{{[0-9]+}}.16b, #{{(3|0x3)}}
// LINUX: ret
// DARWIN-LABEL: <_neon_sli_u8>:
// DARWIN: sli.16b
// DARWIN: ret
#[unsafe(no_mangle)]
#[target_feature(enable = "neon")]
pub unsafe fn neon_sli_u8(a: uint8x16_t, b: uint8x16_t) -> uint8x16_t {
    vsliq_n_u8::<3>(a, b)
}

// LINUX-LABEL: <neon_smaxp_s8>:
// LINUX: smaxp v{{[0-9]+}}.16b, v{{[0-9]+}}.16b, v{{[0-9]+}}.16b
// LINUX: ret
// DARWIN-LABEL: <_neon_smaxp_s8>:
// DARWIN: smaxp.16b
// DARWIN: ret
#[unsafe(no_mangle)]
#[target_feature(enable = "neon")]
pub unsafe fn neon_smaxp_s8(a: int8x16_t, b: int8x16_t) -> int8x16_t {
    vpmaxq_s8(a, b)
}

// LINUX-LABEL: <neon_smaxv_s16>:
// LINUX: smaxv h{{[0-9]+}}, v{{[0-9]+}}.8h
// LINUX: ret
// DARWIN-LABEL: <_neon_smaxv_s16>:
// DARWIN: smaxv.8h
// DARWIN: ret
#[unsafe(no_mangle)]
#[target_feature(enable = "neon")]
pub unsafe fn neon_smaxv_s16(a: int16x8_t) -> i16 {
    vmaxvq_s16(a)
}

// LINUX-LABEL: <neon_smaxv_s32>:
// LINUX: smaxv s{{[0-9]+}}, v{{[0-9]+}}.4s
// LINUX: ret
// DARWIN-LABEL: <_neon_smaxv_s32>:
// DARWIN: smaxv.4s
// DARWIN: ret
#[unsafe(no_mangle)]
#[target_feature(enable = "neon")]
pub unsafe fn neon_smaxv_s32(a: int32x4_t) -> i32 {
    vmaxvq_s32(a)
}

// LINUX-LABEL: <neon_smaxv_s8>:
// LINUX: smaxv b{{[0-9]+}}, v{{[0-9]+}}.16b
// LINUX: ret
// DARWIN-LABEL: <_neon_smaxv_s8>:
// DARWIN: smaxv.16b
// DARWIN: ret
#[unsafe(no_mangle)]
#[target_feature(enable = "neon")]
pub unsafe fn neon_smaxv_s8(a: int8x16_t) -> i8 {
    vmaxvq_s8(a)
}

// LINUX-LABEL: <neon_sminp_s8>:
// LINUX: sminp v{{[0-9]+}}.16b, v{{[0-9]+}}.16b, v{{[0-9]+}}.16b
// LINUX: ret
// DARWIN-LABEL: <_neon_sminp_s8>:
// DARWIN: sminp.16b
// DARWIN: ret
#[unsafe(no_mangle)]
#[target_feature(enable = "neon")]
pub unsafe fn neon_sminp_s8(a: int8x16_t, b: int8x16_t) -> int8x16_t {
    vpminq_s8(a, b)
}

// LINUX-LABEL: <neon_sminv_s16>:
// LINUX: sminv h{{[0-9]+}}, v{{[0-9]+}}.8h
// LINUX: ret
// DARWIN-LABEL: <_neon_sminv_s16>:
// DARWIN: sminv.8h
// DARWIN: ret
#[unsafe(no_mangle)]
#[target_feature(enable = "neon")]
pub unsafe fn neon_sminv_s16(a: int16x8_t) -> i16 {
    vminvq_s16(a)
}

// LINUX-LABEL: <neon_sminv_s32>:
// LINUX: sminv s{{[0-9]+}}, v{{[0-9]+}}.4s
// LINUX: ret
// DARWIN-LABEL: <_neon_sminv_s32>:
// DARWIN: sminv.4s
// DARWIN: ret
#[unsafe(no_mangle)]
#[target_feature(enable = "neon")]
pub unsafe fn neon_sminv_s32(a: int32x4_t) -> i32 {
    vminvq_s32(a)
}

// LINUX-LABEL: <neon_sminv_s8>:
// LINUX: sminv b{{[0-9]+}}, v{{[0-9]+}}.16b
// LINUX: ret
// DARWIN-LABEL: <_neon_sminv_s8>:
// DARWIN: sminv.16b
// DARWIN: ret
#[unsafe(no_mangle)]
#[target_feature(enable = "neon")]
pub unsafe fn neon_sminv_s8(a: int8x16_t) -> i8 {
    vminvq_s8(a)
}

// LINUX-LABEL: <neon_sqdmulh_s16>:
// LINUX: sqdmulh v{{[0-9]+}}.8h, v{{[0-9]+}}.8h, v{{[0-9]+}}.8h
// LINUX-NOT: smull
// LINUX: ret
// DARWIN-LABEL: <_neon_sqdmulh_s16>:
// DARWIN: sqdmulh.8h
// DARWIN: ret
#[unsafe(no_mangle)]
#[target_feature(enable = "neon")]
pub unsafe fn neon_sqdmulh_s16(a: int16x8_t, b: int16x8_t) -> int16x8_t {
    vqdmulhq_s16(a, b)
}

// LINUX-LABEL: <neon_sqdmulh_s32>:
// LINUX: sqdmulh v{{[0-9]+}}.4s, v{{[0-9]+}}.4s, v{{[0-9]+}}.4s
// LINUX-NOT: smull
// LINUX: ret
// DARWIN-LABEL: <_neon_sqdmulh_s32>:
// DARWIN: sqdmulh.4s
// DARWIN: ret
#[unsafe(no_mangle)]
#[target_feature(enable = "neon")]
pub unsafe fn neon_sqdmulh_s32(a: int32x4_t, b: int32x4_t) -> int32x4_t {
    vqdmulhq_s32(a, b)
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
    vqmovn_s16(a)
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
    vqmovn_s32(a)
}

// LINUX-LABEL: <neon_sqxtun_s16>:
// LINUX: sqxtun v{{[0-9]+}}.8b, v{{[0-9]+}}.8h
// LINUX: ret
// DARWIN-LABEL: <_neon_sqxtun_s16>:
// DARWIN: sqxtun.8b
// DARWIN: ret
#[unsafe(no_mangle)]
#[target_feature(enable = "neon")]
pub unsafe fn neon_sqxtun_s16(a: int16x8_t) -> uint8x8_t {
    vqmovun_s16(a)
}

// LINUX-LABEL: <neon_sqxtun_s32>:
// LINUX: sqxtun v{{[0-9]+}}.4h, v{{[0-9]+}}.4s
// LINUX: ret
// DARWIN-LABEL: <_neon_sqxtun_s32>:
// DARWIN: sqxtun.4h
// DARWIN: ret
#[unsafe(no_mangle)]
#[target_feature(enable = "neon")]
pub unsafe fn neon_sqxtun_s32(a: int32x4_t) -> uint16x4_t {
    vqmovun_s32(a)
}

// LINUX-LABEL: <neon_tbl1_spill_check>:
// LINUX: tbl v{{[0-9]+}}.16b, { v{{[0-9]+}}.16b }, v{{[0-9]+}}.16b
// LINUX: ret
// DARWIN-LABEL: <_neon_tbl1_spill_check>:
// DARWIN: tbl.16b
// DARWIN: ret
#[unsafe(no_mangle)]
#[target_feature(enable = "neon")]
pub unsafe fn neon_tbl1_spill_check(table: uint8x16_t, indices: uint8x16_t) -> uint8x16_t {
    vqtbl1q_u8(table, indices)
}

// LINUX-LABEL: <neon_tbx1>:
// LINUX: tbx v{{[0-9]+}}.16b, { v{{[0-9]+}}.16b }, v{{[0-9]+}}.16b
// LINUX: ret
// DARWIN-LABEL: <_neon_tbx1>:
// DARWIN: tbx.16b
// DARWIN: ret
#[unsafe(no_mangle)]
#[target_feature(enable = "neon")]
pub unsafe fn neon_tbx1(fallback: uint8x16_t, table: uint8x16_t, indices: uint8x16_t) -> uint8x16_t {
    vqtbx1q_u8(fallback, table, indices)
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
    vabdq_u16(a, b)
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
    vabdq_u32(a, b)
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
    vabdq_u8(a, b)
}

// LINUX-LABEL: <neon_uhadd_u8>:
// LINUX: uhadd v{{[0-9]+}}.16b, v{{[0-9]+}}.16b, v{{[0-9]+}}.16b
// LINUX: ret
// DARWIN-LABEL: <_neon_uhadd_u8>:
// DARWIN: uhadd.16b
// DARWIN: ret
#[unsafe(no_mangle)]
#[target_feature(enable = "neon")]
pub unsafe fn neon_uhadd_u8(a: uint8x16_t, b: uint8x16_t) -> uint8x16_t {
    vhaddq_u8(a, b)
}

// LINUX-LABEL: <neon_umaxp_u16>:
// LINUX: umaxp v{{[0-9]+}}.8h, v{{[0-9]+}}.8h, v{{[0-9]+}}.8h
// LINUX: ret
// DARWIN-LABEL: <_neon_umaxp_u16>:
// DARWIN: umaxp.8h
// DARWIN: ret
#[unsafe(no_mangle)]
#[target_feature(enable = "neon")]
pub unsafe fn neon_umaxp_u16(a: uint16x8_t, b: uint16x8_t) -> uint16x8_t {
    vpmaxq_u16(a, b)
}

// LINUX-LABEL: <neon_umaxp_u32>:
// LINUX: umaxp v{{[0-9]+}}.4s, v{{[0-9]+}}.4s, v{{[0-9]+}}.4s
// LINUX: ret
// DARWIN-LABEL: <_neon_umaxp_u32>:
// DARWIN: umaxp.4s
// DARWIN: ret
#[unsafe(no_mangle)]
#[target_feature(enable = "neon")]
pub unsafe fn neon_umaxp_u32(a: uint32x4_t, b: uint32x4_t) -> uint32x4_t {
    vpmaxq_u32(a, b)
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
    vpmaxq_u8(a, b)
}

// LINUX-LABEL: <neon_umaxv_u16>:
// LINUX: umaxv h{{[0-9]+}}, v{{[0-9]+}}.8h
// LINUX: ret
// DARWIN-LABEL: <_neon_umaxv_u16>:
// DARWIN: umaxv.8h
// DARWIN: ret
#[unsafe(no_mangle)]
#[target_feature(enable = "neon")]
pub unsafe fn neon_umaxv_u16(a: uint16x8_t) -> u16 {
    vmaxvq_u16(a)
}

// LINUX-LABEL: <neon_umaxv_u32>:
// LINUX: umaxv s{{[0-9]+}}, v{{[0-9]+}}.4s
// LINUX: ret
// DARWIN-LABEL: <_neon_umaxv_u32>:
// DARWIN: umaxv.4s
// DARWIN: ret
#[unsafe(no_mangle)]
#[target_feature(enable = "neon")]
pub unsafe fn neon_umaxv_u32(a: uint32x4_t) -> u32 {
    vmaxvq_u32(a)
}

// LINUX-LABEL: <neon_umaxv_u8>:
// LINUX: umaxv b{{[0-9]+}}, v{{[0-9]+}}.16b
// LINUX: ret
// DARWIN-LABEL: <_neon_umaxv_u8>:
// DARWIN: umaxv.16b
// DARWIN: ret
#[unsafe(no_mangle)]
#[target_feature(enable = "neon")]
pub unsafe fn neon_umaxv_u8(a: uint8x16_t) -> u8 {
    vmaxvq_u8(a)
}

// LINUX-LABEL: <neon_uminp_u16>:
// LINUX: uminp v{{[0-9]+}}.8h, v{{[0-9]+}}.8h, v{{[0-9]+}}.8h
// LINUX: ret
// DARWIN-LABEL: <_neon_uminp_u16>:
// DARWIN: uminp.8h
// DARWIN: ret
#[unsafe(no_mangle)]
#[target_feature(enable = "neon")]
pub unsafe fn neon_uminp_u16(a: uint16x8_t, b: uint16x8_t) -> uint16x8_t {
    vpminq_u16(a, b)
}

// LINUX-LABEL: <neon_uminp_u32>:
// LINUX: uminp v{{[0-9]+}}.4s, v{{[0-9]+}}.4s, v{{[0-9]+}}.4s
// LINUX: ret
// DARWIN-LABEL: <_neon_uminp_u32>:
// DARWIN: uminp.4s
// DARWIN: ret
#[unsafe(no_mangle)]
#[target_feature(enable = "neon")]
pub unsafe fn neon_uminp_u32(a: uint32x4_t, b: uint32x4_t) -> uint32x4_t {
    vpminq_u32(a, b)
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
    vpminq_u8(a, b)
}

// LINUX-LABEL: <neon_uminv_u16>:
// LINUX: uminv h{{[0-9]+}}, v{{[0-9]+}}.8h
// LINUX: ret
// DARWIN-LABEL: <_neon_uminv_u16>:
// DARWIN: uminv.8h
// DARWIN: ret
#[unsafe(no_mangle)]
#[target_feature(enable = "neon")]
pub unsafe fn neon_uminv_u16(a: uint16x8_t) -> u16 {
    vminvq_u16(a)
}

// LINUX-LABEL: <neon_uminv_u32>:
// LINUX: uminv s{{[0-9]+}}, v{{[0-9]+}}.4s
// LINUX: ret
// DARWIN-LABEL: <_neon_uminv_u32>:
// DARWIN: uminv.4s
// DARWIN: ret
#[unsafe(no_mangle)]
#[target_feature(enable = "neon")]
pub unsafe fn neon_uminv_u32(a: uint32x4_t) -> u32 {
    vminvq_u32(a)
}

// LINUX-LABEL: <neon_uminv_u8>:
// LINUX: uminv b{{[0-9]+}}, v{{[0-9]+}}.16b
// LINUX: ret
// DARWIN-LABEL: <_neon_uminv_u8>:
// DARWIN: uminv.16b
// DARWIN: ret
#[unsafe(no_mangle)]
#[target_feature(enable = "neon")]
pub unsafe fn neon_uminv_u8(a: uint8x16_t) -> u8 {
    vminvq_u8(a)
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
    vqmovn_u16(a)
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
    vqmovn_u32(a)
}
