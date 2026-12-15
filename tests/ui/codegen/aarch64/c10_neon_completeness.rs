// RUN: env NANORUST_NO_FALLBACK=1 %rustc --target aarch64-apple-darwin --edition=2024 --crate-type=lib -O %backend --emit=obj -o "%t.darwin.o" "%s"
// RUN: %llvm-objdump --disassemble --no-show-raw-insn "%t.darwin.o" | %FileCheck "%s" --check-prefix=DARWIN
// RUN: env NANORUST_NO_FALLBACK=1 %rustc --target aarch64-unknown-linux-gnu --edition=2024 --crate-type=lib -O %backend --emit=obj -o "%t.linux.o" "%s"
// RUN: %llvm-objdump --disassemble --no-show-raw-insn "%t.linux.o" | %FileCheck "%s" --check-prefix=LINUX

#![no_std]

use core::arch::aarch64::*;

// LINUX-LABEL: <neon_clz_u32>:
// LINUX: clz v{{[0-9]+}}.4s, v{{[0-9]+}}.4s
// LINUX: ret
// DARWIN: clz.4s
// DARWIN: ret
#[unsafe(no_mangle)]
#[target_feature(enable = "neon")]
pub unsafe fn neon_clz_u32(a: uint32x4_t) -> uint32x4_t {
    vclzq_u32(a)
}

// LINUX-LABEL: <neon_fma_f32>:
// LINUX: fmla v{{[0-9]+}}.4s, v{{[0-9]+}}.4s, v{{[0-9]+}}.4s
// LINUX: ret
// DARWIN-LABEL: <_neon_fma_f32>:
// DARWIN: fmla.4s
// DARWIN: ret
#[unsafe(no_mangle)]
#[target_feature(enable = "neon")]
pub unsafe fn neon_fma_f32(a: float32x4_t, b: float32x4_t, c: float32x4_t) -> float32x4_t {
    vfmaq_f32(a, b, c)
}

// LINUX-LABEL: <neon_fma_f64>:
// LINUX: fmla v{{[0-9]+}}.2d, v{{[0-9]+}}.2d, v{{[0-9]+}}.2d
// LINUX: ret
// DARWIN-LABEL: <_neon_fma_f64>:
// DARWIN: fmla.2d
// DARWIN: ret
#[unsafe(no_mangle)]
#[target_feature(enable = "neon")]
pub unsafe fn neon_fma_f64(a: float64x2_t, b: float64x2_t, c: float64x2_t) -> float64x2_t {
    vfmaq_f64(a, b, c)
}

// LINUX-LABEL: <neon_fmaxnmv>:
// LINUX: fmaxnmv s{{[0-9]+}}, v{{[0-9]+}}.4s
// LINUX: ret
// DARWIN-LABEL: <_neon_fmaxnmv>:
// DARWIN: fmaxnmv
// DARWIN: ret
#[unsafe(no_mangle)]
#[target_feature(enable = "neon")]
pub unsafe fn neon_fmaxnmv(a: float32x4_t) -> f32 {
    vmaxnmvq_f32(a)
}

// LINUX-LABEL: <neon_fminnmv>:
// LINUX: fminnmv s{{[0-9]+}}, v{{[0-9]+}}.4s
// LINUX: ret
// DARWIN-LABEL: <_neon_fminnmv>:
// DARWIN: fminnmv
// DARWIN: ret
#[unsafe(no_mangle)]
#[target_feature(enable = "neon")]
pub unsafe fn neon_fminnmv(a: float32x4_t) -> f32 {
    vminnmvq_f32(a)
}

// LINUX-LABEL: <neon_sqrt_f32>:
// LINUX: fsqrt v{{[0-9]+}}.4s, v{{[0-9]+}}.4s
// LINUX: ret
// DARWIN-LABEL: <_neon_sqrt_f32>:
// DARWIN: fsqrt.4s
// DARWIN: ret
#[unsafe(no_mangle)]
#[target_feature(enable = "neon")]
pub unsafe fn neon_sqrt_f32(a: float32x4_t) -> float32x4_t {
    vsqrtq_f32(a)
}

// LINUX-LABEL: <neon_sqrt_f64>:
// LINUX: fsqrt v{{[0-9]+}}.2d, v{{[0-9]+}}.2d
// LINUX: ret
// DARWIN-LABEL: <_neon_sqrt_f64>:
// DARWIN: fsqrt.2d
// DARWIN: ret
#[unsafe(no_mangle)]
#[target_feature(enable = "neon")]
pub unsafe fn neon_sqrt_f64(a: float64x2_t) -> float64x2_t {
    vsqrtq_f64(a)
}

// LINUX-LABEL: <neon_tbl1>:
// LINUX: tbl v{{[0-9]+}}.16b, { v{{[0-9]+}}.16b }, v{{[0-9]+}}.16b
// LINUX-NOT: umov
// LINUX-NOT: str
// LINUX: ret
// DARWIN-LABEL: <_neon_tbl1>:
// DARWIN: tbl.16b v{{[0-9]+}}, { v{{[0-9]+}} }, v{{[0-9]+}}
// DARWIN-NOT: umov
// DARWIN-NOT: str
// DARWIN: ret
#[unsafe(no_mangle)]
#[target_feature(enable = "neon")]
pub unsafe fn neon_tbl1(table: uint8x16_t, indices: uint8x16_t) -> uint8x16_t {
    vqtbl1q_u8(table, indices)
}
