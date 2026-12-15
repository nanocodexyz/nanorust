// RUN: env NANORUST_NO_FALLBACK=1 %rustc --target aarch64-apple-darwin --edition=2024 --crate-type=lib -C opt-level=0 -C panic=abort %backend --emit=obj -o "%t.o0.o" "%s"
// RUN: %llvm-objdump --disassemble --no-show-raw-insn "%t.o0.o" | %FileCheck --check-prefix=CHECK-O0 "%s"
// RUN: env NANORUST_NO_FALLBACK=1 %rustc --target aarch64-apple-darwin --edition=2024 --crate-type=lib -C opt-level=3 -C panic=abort %backend --emit=obj -o "%t.o3.o" "%s"
// RUN: %llvm-objdump --disassemble --no-show-raw-insn "%t.o3.o" | %FileCheck "%s"

#![no_std]

use core::arch::aarch64::*;

// CHECK-LABEL: <_i67_cls_s8q>:
// CHECK: cls.16b v0, v0
// CHECK-NEXT: ret
#[unsafe(no_mangle)]
pub unsafe fn i67_cls_s8q(a: int8x16_t) -> int8x16_t {
    unsafe { vclsq_s8(a) }
}

// CHECK-LABEL: <_i67_fabd_f32q>:
// CHECK: fabd.4s v0, v0, v1
// CHECK-NEXT: ret
#[unsafe(no_mangle)]
pub unsafe fn i67_fabd_f32q(a: float32x4_t, b: float32x4_t) -> float32x4_t {
    unsafe { vabdq_f32(a, b) }
}

// CHECK-LABEL: <_i67_facge_f64q>:
// CHECK: facge.2d v0, v0, v1
// CHECK-NEXT: ret
#[unsafe(no_mangle)]
pub unsafe fn i67_facge_f64q(a: float64x2_t, b: float64x2_t) -> uint64x2_t {
    unsafe { vcageq_f64(a, b) }
}

// CHECK-LABEL: <_i67_facgt_f32q>:
// CHECK: facgt.4s v0, v0, v1
// CHECK-NEXT: ret
#[unsafe(no_mangle)]
pub unsafe fn i67_facgt_f32q(a: float32x4_t, b: float32x4_t) -> uint32x4_t {
    unsafe { vcagtq_f32(a, b) }
}

// CHECK-LABEL: <_i67_fcvtxn>:
// CHECK: fcvtxn v0.2s, v0.2d
// CHECK-NEXT: ret
#[unsafe(no_mangle)]
pub unsafe fn i67_fcvtxn(a: float64x2_t) -> float32x2_t {
    unsafe { vcvtx_f32_f64(a) }
}

// CHECK-LABEL: <_i67_fmulx_f32q>:
// CHECK: fmulx.4s v0, v0, v1
// CHECK-NEXT: ret
#[unsafe(no_mangle)]
pub unsafe fn i67_fmulx_f32q(a: float32x4_t, b: float32x4_t) -> float32x4_t {
    unsafe { vmulxq_f32(a, b) }
}

// CHECK-LABEL: <_i67_fmulx_f32s>:
// CHECK: fmulx s0, s0, s1
// CHECK-NEXT: ret
#[unsafe(no_mangle)]
pub unsafe fn i67_fmulx_f32s(a: f32, b: f32) -> f32 {
    unsafe { vmulxs_f32(a, b) }
}

// CHECK-LABEL: <_i67_fp2fxs_f32q>:
// CHECK: fcvtzs.4s v0, v0, #0x5
// CHECK-NEXT: ret
#[unsafe(no_mangle)]
pub unsafe fn i67_fp2fxs_f32q(a: float32x4_t) -> int32x4_t {
    unsafe { vcvtq_n_s32_f32::<5>(a) }
}

// CHECK-LABEL: <_i67_fp2fxs_f32s>:
// CHECK: fcvtzs s{{[0-9]+}}, s0, #0x5
// CHECK: fmov w0, s{{[0-9]+}}
// CHECK-NEXT: ret
#[unsafe(no_mangle)]
pub unsafe fn i67_fp2fxs_f32s(a: f32) -> i32 {
    unsafe { vcvts_n_s32_f32::<5>(a) }
}

// CHECK-LABEL: <_i67_fp2fxu_f64q>:
// CHECK: fcvtzu.2d v0, v0, #0x7
// CHECK-NEXT: ret
#[unsafe(no_mangle)]
pub unsafe fn i67_fp2fxu_f64q(a: float64x2_t) -> uint64x2_t {
    unsafe { vcvtq_n_u64_f64::<7>(a) }
}

// CHECK-LABEL: <_i67_frecps_f32q>:
// CHECK: frecps.4s v0, v0, v1
// CHECK-NEXT: ret
#[unsafe(no_mangle)]
pub unsafe fn i67_frecps_f32q(a: float32x4_t, b: float32x4_t) -> float32x4_t {
    unsafe { vrecpsq_f32(a, b) }
}

// CHECK-LABEL: <_i67_frecps_f64s>:
// CHECK: frecps d0, d0, d1
// CHECK-NEXT: ret
#[unsafe(no_mangle)]
pub unsafe fn i67_frecps_f64s(a: f64, b: f64) -> f64 {
    unsafe { vrecpsd_f64(a, b) }
}

// CHECK-LABEL: <_i67_frsqrts_f32q>:
// CHECK: frsqrts.4s v0, v0, v1
// CHECK-NEXT: ret
#[unsafe(no_mangle)]
pub unsafe fn i67_frsqrts_f32q(a: float32x4_t, b: float32x4_t) -> float32x4_t {
    unsafe { vrsqrtsq_f32(a, b) }
}

// CHECK-LABEL: <_i67_frsqrts_f32s>:
// CHECK: frsqrts s0, s0, s1
// CHECK-NEXT: ret
#[unsafe(no_mangle)]
pub unsafe fn i67_frsqrts_f32s(a: f32, b: f32) -> f32 {
    unsafe { vrsqrtss_f32(a, b) }
}

// CHECK-LABEL: <_i67_fxs2fp_s32q>:
// CHECK: scvtf.4s v0, v0, #0x5
// CHECK-NEXT: ret
#[unsafe(no_mangle)]
pub unsafe fn i67_fxs2fp_s32q(a: int32x4_t) -> float32x4_t {
    unsafe { vcvtq_n_f32_s32::<5>(a) }
}

// CHECK-LABEL: <_i67_fxs2fp_s32s>:
// CHECK: fmov s{{[0-9]+}}, w0
// CHECK: scvtf s0, s{{[0-9]+}}, #0x5
// CHECK-NEXT: ret
#[unsafe(no_mangle)]
pub unsafe fn i67_fxs2fp_s32s(a: i32) -> f32 {
    unsafe { vcvts_n_f32_s32::<5>(a) }
}

// CHECK-LABEL: <_i67_fxu2fp_u64q>:
// CHECK: ucvtf.2d v0, v0, #0x7
// CHECK-NEXT: ret
#[unsafe(no_mangle)]
pub unsafe fn i67_fxu2fp_u64q(a: uint64x2_t) -> float64x2_t {
    unsafe { vcvtq_n_f64_u64::<7>(a) }
}

// CHECK-LABEL: <_i67_nearbyint_v1f64>:
// CHECK: frinti.2d v0,
// CHECK-NEXT: ret
#[unsafe(no_mangle)]
pub unsafe fn i67_nearbyint_v1f64(a: float64x1_t) -> float64x1_t {
    unsafe { vrndi_f64(a) }
}

// CHECK-LABEL: <_i67_nearbyint_v2f32>:
// CHECK: frinti.4s v0,
// CHECK-NEXT: ret
#[unsafe(no_mangle)]
pub unsafe fn i67_nearbyint_v2f32(a: float32x2_t) -> float32x2_t {
    unsafe { vrndi_f32(a) }
}

// CHECK-LABEL: <_i67_nearbyint_v2f64>:
// CHECK: frinti.2d v0, v0
// CHECK-NEXT: ret
#[unsafe(no_mangle)]
pub unsafe fn i67_nearbyint_v2f64(a: float64x2_t) -> float64x2_t {
    unsafe { vrndiq_f64(a) }
}

// CHECK-LABEL: <_i67_nearbyint_v4f32>:
// CHECK: frinti.4s v0, v0
// CHECK-NEXT: ret
#[unsafe(no_mangle)]
pub unsafe fn i67_nearbyint_v4f32(a: float32x4_t) -> float32x4_t {
    unsafe { vrndiq_f32(a) }
}

// CHECK-LABEL: <_i67_raddhn_s16>:
// CHECK: raddhn.8b v0, v0, v1
// CHECK-NEXT: ret
#[unsafe(no_mangle)]
pub unsafe fn i67_raddhn_s16(a: int16x8_t, b: int16x8_t) -> int8x8_t {
    unsafe { vraddhn_s16(a, b) }
}

// CHECK-LABEL: <_i67_rshrn_s16>:
// CHECK: rshrn.8b v0, v0, #0x3
// CHECK-NEXT: ret
#[unsafe(no_mangle)]
pub unsafe fn i67_rshrn_s16(a: int16x8_t) -> int8x8_t {
    unsafe { vrshrn_n_s16::<3>(a) }
}

// CHECK-LABEL: <_i67_rsubhn_s32>:
// CHECK: rsubhn.4h v0, v0, v1
// CHECK-NEXT: ret
#[unsafe(no_mangle)]
pub unsafe fn i67_rsubhn_s32(a: int32x4_t, b: int32x4_t) -> int16x4_t {
    unsafe { vrsubhn_s32(a, b) }
}

// CHECK-LABEL: <_i67_shsub_s16q>:
// CHECK: shsub.8h v0, v0, v1
// CHECK-NEXT: ret
#[unsafe(no_mangle)]
pub unsafe fn i67_shsub_s16q(a: int16x8_t, b: int16x8_t) -> int16x8_t {
    unsafe { vhsubq_s16(a, b) }
}

// CHECK-LABEL: <_i67_sqabs_s32q>:
// CHECK: sqabs.4s v0, v0
// CHECK-NEXT: ret
#[unsafe(no_mangle)]
pub unsafe fn i67_sqabs_s32q(a: int32x4_t) -> int32x4_t {
    unsafe { vqabsq_s32(a) }
}

#[unsafe(no_mangle)]
pub unsafe fn i67_sqadd_i32(a: i32, b: i32) -> i32 {
    unsafe { vqadds_s32(a, b) }
}

#[unsafe(no_mangle)]
pub unsafe fn i67_sqadd_i64(a: i64, b: i64) -> i64 {
    unsafe { vqaddd_s64(a, b) }
}

// CHECK-LABEL: <_i67_sqdmull_s16>:
// CHECK: sqdmull.4s v0,
// CHECK-NEXT: ret
#[unsafe(no_mangle)]
pub unsafe fn i67_sqdmull_s16(a: int16x4_t, b: int16x4_t) -> int32x4_t {
    unsafe { vqdmull_s16(a, b) }
}

// CHECK-LABEL: <_i67_sqdmull_s32>:
// CHECK: sqdmull.2d v0,
// CHECK-NEXT: ret
#[unsafe(no_mangle)]
pub unsafe fn i67_sqdmull_s32(a: int32x2_t, b: int32x2_t) -> int64x2_t {
    unsafe { vqdmull_s32(a, b) }
}

#[unsafe(no_mangle)]
pub unsafe fn i67_sqdmulls_s32(a: i32, b: i32) -> i64 {
    unsafe { vqdmulls_s32(a, b) }
}

// CHECK-LABEL: <_i67_sqneg_s64q>:
// CHECK: sqneg.2d v0, v0
// CHECK-NEXT: ret
#[unsafe(no_mangle)]
pub unsafe fn i67_sqneg_s64q(a: int64x2_t) -> int64x2_t {
    unsafe { vqnegq_s64(a) }
}

// CHECK-LABEL: <_i67_sqrshl_s32q>:
// CHECK: sqrshl.4s v0, v0, v1
// CHECK-NEXT: ret
#[unsafe(no_mangle)]
pub unsafe fn i67_sqrshl_s32q(a: int32x4_t, b: int32x4_t) -> int32x4_t {
    unsafe { vqrshlq_s32(a, b) }
}

#[unsafe(no_mangle)]
pub unsafe fn i67_sqshl_s64s(a: i64, b: i64) -> i64 {
    unsafe { vqshld_s64(a, b) }
}

// CHECK-LABEL: <_i67_sqshl_s8q>:
// CHECK: sqshl.16b v0, v0, v1
// CHECK-NEXT: ret
#[unsafe(no_mangle)]
pub unsafe fn i67_sqshl_s8q(a: int8x16_t, b: int8x16_t) -> int8x16_t {
    unsafe { vqshlq_s8(a, b) }
}

#[unsafe(no_mangle)]
pub unsafe fn i67_sqshlu_s8q(a: int8x16_t) -> uint8x16_t {
    unsafe { vqshluq_n_s8::<3>(a) }
}

#[unsafe(no_mangle)]
pub unsafe fn i67_sqsub_i32(a: i32, b: i32) -> i32 {
    unsafe { vqsubs_s32(a, b) }
}

#[unsafe(no_mangle)]
pub unsafe fn i67_sqsub_i64(a: i64, b: i64) -> i64 {
    unsafe { vqsubd_s64(a, b) }
}

// CHECK-LABEL: <_i67_srshl_s16q>:
// CHECK: srshl.8h v0, v0, v1
// CHECK-NEXT: ret
#[unsafe(no_mangle)]
pub unsafe fn i67_srshl_s16q(a: int16x8_t, b: int16x8_t) -> int16x8_t {
    unsafe { vrshlq_s16(a, b) }
}

// CHECK-LABEL: <_i67_uhsub_u8>:
// CHECK: uhsub.16b v0,
// CHECK-NEXT: ret
#[unsafe(no_mangle)]
pub unsafe fn i67_uhsub_u8(a: uint8x8_t, b: uint8x8_t) -> uint8x8_t {
    unsafe { vhsub_u8(a, b) }
}

#[unsafe(no_mangle)]
pub unsafe fn i67_uqadd_u32(a: u32, b: u32) -> u32 {
    unsafe { vqadds_u32(a, b) }
}

#[unsafe(no_mangle)]
pub unsafe fn i67_uqadd_u64(a: u64, b: u64) -> u64 {
    unsafe { vqaddd_u64(a, b) }
}

// CHECK-LABEL: <_i67_uqrshl_u8q>:
// CHECK: uqrshl.16b v0, v0, v1
// CHECK-NEXT: ret
#[unsafe(no_mangle)]
pub unsafe fn i67_uqrshl_u8q(a: uint8x16_t, b: int8x16_t) -> uint8x16_t {
    unsafe { vqrshlq_u8(a, b) }
}

// CHECK-LABEL: <_i67_uqshl_u32>:
// CHECK: uqshl.4s v0,
// CHECK-NEXT: ret
#[unsafe(no_mangle)]
pub unsafe fn i67_uqshl_u32(a: uint32x2_t, b: int32x2_t) -> uint32x2_t {
    unsafe { vqshl_u32(a, b) }
}

#[unsafe(no_mangle)]
pub unsafe fn i67_uqshl_u64s(a: u64, b: i64) -> u64 {
    unsafe { vqshld_u64(a, b) }
}

#[unsafe(no_mangle)]
pub unsafe fn i67_uqsub_u32(a: u32, b: u32) -> u32 {
    unsafe { vqsubs_u32(a, b) }
}

#[unsafe(no_mangle)]
pub unsafe fn i67_uqsub_u64(a: u64, b: u64) -> u64 {
    unsafe { vqsubd_u64(a, b) }
}

// CHECK-LABEL: <_i67_urshl_u64q>:
// CHECK: urshl.2d v0, v0, v1
// CHECK-NEXT: ret
#[unsafe(no_mangle)]
pub unsafe fn i67_urshl_u64q(a: uint64x2_t, b: int64x2_t) -> uint64x2_t {
    unsafe { vrshlq_u64(a, b) }
}

// CHECK-LABEL: <_i67_vaddv_f32>:
// CHECK: faddp.2s s0,
// CHECK-NEXT: ret
#[unsafe(no_mangle)]
pub unsafe fn i67_vaddv_f32(v: float32x2_t) -> f32 {
    unsafe { vaddv_f32(v) }
}

// CHECK-O0: vaddvq_f32{{.*}}:
// CHECK-O0: faddp.4s
// CHECK-O0: faddp.2s
// CHECK-LABEL: <_i67_vaddvq_f32>:
// CHECK: faddp.4s v{{[0-9]+}}, v0, v0
// CHECK-NEXT: faddp.2s s0, v{{[0-9]+}}
// CHECK-NEXT: ret
#[unsafe(no_mangle)]
pub unsafe fn i67_vaddvq_f32(v: float32x4_t) -> f32 {
    unsafe { vaddvq_f32(v) }
}

// CHECK-LABEL: <_i67_vaddvq_f64>:
// CHECK: faddp.2d d0, v0
// CHECK-NEXT: ret
#[unsafe(no_mangle)]
pub unsafe fn i67_vaddvq_f64(v: float64x2_t) -> f64 {
    unsafe { vaddvq_f64(v) }
}
