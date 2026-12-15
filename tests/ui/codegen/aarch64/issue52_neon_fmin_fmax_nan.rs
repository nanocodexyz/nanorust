// RUN: env NANORUST_NO_FALLBACK=1 %rustc --target aarch64-unknown-linux-gnu --edition=2024 --crate-type=lib -O %backend --emit=obj -o "%t.o" "%s"
// RUN: %llvm-objdump --disassemble --no-show-raw-insn "%t.o" | %FileCheck "%s"

use core::arch::aarch64::*;

// CHECK-LABEL: <t_vmaxnmq_f32>:
// CHECK: fmaxnm v0.4s, v0.4s, v1.4s
// CHECK-NEXT: ret
#[unsafe(no_mangle)]
pub unsafe fn t_vmaxnmq_f32(a: float32x4_t, b: float32x4_t) -> float32x4_t {
    unsafe { vmaxnmq_f32(a, b) }
}

// CHECK-LABEL: <t_vmaxnmq_f64>:
// CHECK: fmaxnm v0.2d, v0.2d, v1.2d
// CHECK-NEXT: ret
#[unsafe(no_mangle)]
pub unsafe fn t_vmaxnmq_f64(a: float64x2_t, b: float64x2_t) -> float64x2_t {
    unsafe { vmaxnmq_f64(a, b) }
}

// CHECK-LABEL: <t_vmaxq_f32>:
// CHECK: fmax v0.4s, v0.4s, v1.4s
// CHECK-NEXT: ret
#[unsafe(no_mangle)]
pub unsafe fn t_vmaxq_f32(a: float32x4_t, b: float32x4_t) -> float32x4_t {
    unsafe { vmaxq_f32(a, b) }
}

// CHECK-LABEL: <t_vmaxq_f64>:
// CHECK: fmax v0.2d, v0.2d, v1.2d
// CHECK-NEXT: ret
#[unsafe(no_mangle)]
pub unsafe fn t_vmaxq_f64(a: float64x2_t, b: float64x2_t) -> float64x2_t {
    unsafe { vmaxq_f64(a, b) }
}

// CHECK-LABEL: <t_vminnmq_f32>:
// CHECK: fminnm v0.4s, v0.4s, v1.4s
// CHECK-NEXT: ret
#[unsafe(no_mangle)]
pub unsafe fn t_vminnmq_f32(a: float32x4_t, b: float32x4_t) -> float32x4_t {
    unsafe { vminnmq_f32(a, b) }
}

// CHECK-LABEL: <t_vminnmq_f64>:
// CHECK: fminnm v0.2d, v0.2d, v1.2d
// CHECK-NEXT: ret
#[unsafe(no_mangle)]
pub unsafe fn t_vminnmq_f64(a: float64x2_t, b: float64x2_t) -> float64x2_t {
    unsafe { vminnmq_f64(a, b) }
}

// CHECK-LABEL: <t_vminq_f32>:
// CHECK: fmin v0.4s, v0.4s, v1.4s
// CHECK-NEXT: ret
#[unsafe(no_mangle)]
pub unsafe fn t_vminq_f32(a: float32x4_t, b: float32x4_t) -> float32x4_t {
    unsafe { vminq_f32(a, b) }
}

// CHECK-LABEL: <t_vminq_f64>:
// CHECK: fmin v0.2d, v0.2d, v1.2d
// CHECK-NEXT: ret
#[unsafe(no_mangle)]
pub unsafe fn t_vminq_f64(a: float64x2_t, b: float64x2_t) -> float64x2_t {
    unsafe { vminq_f64(a, b) }
}

// CHECK-LABEL: <t_vpmaxnmq_f32>:
// CHECK: fmaxnmp v0.4s, v0.4s, v1.4s
// CHECK-NEXT: ret
#[unsafe(no_mangle)]
pub unsafe fn t_vpmaxnmq_f32(a: float32x4_t, b: float32x4_t) -> float32x4_t {
    unsafe { vpmaxnmq_f32(a, b) }
}

// CHECK-LABEL: <t_vpmaxq_f32>:
// CHECK: fmaxp v0.4s, v0.4s, v1.4s
// CHECK-NEXT: ret
#[unsafe(no_mangle)]
pub unsafe fn t_vpmaxq_f32(a: float32x4_t, b: float32x4_t) -> float32x4_t {
    unsafe { vpmaxq_f32(a, b) }
}

// CHECK-LABEL: <t_vpmaxq_f64>:
// CHECK: fmaxp v0.2d, v0.2d, v1.2d
// CHECK-NEXT: ret
#[unsafe(no_mangle)]
pub unsafe fn t_vpmaxq_f64(a: float64x2_t, b: float64x2_t) -> float64x2_t {
    unsafe { vpmaxq_f64(a, b) }
}

// CHECK-LABEL: <t_vpminnmq_f32>:
// CHECK: fminnmp v0.4s, v0.4s, v1.4s
// CHECK-NEXT: ret
#[unsafe(no_mangle)]
pub unsafe fn t_vpminnmq_f32(a: float32x4_t, b: float32x4_t) -> float32x4_t {
    unsafe { vpminnmq_f32(a, b) }
}

// CHECK-LABEL: <t_vpminq_f32>:
// CHECK: fminp v0.4s, v0.4s, v1.4s
// CHECK-NEXT: ret
#[unsafe(no_mangle)]
pub unsafe fn t_vpminq_f32(a: float32x4_t, b: float32x4_t) -> float32x4_t {
    unsafe { vpminq_f32(a, b) }
}

// CHECK-LABEL: <t_vpminq_f64>:
// CHECK: fminp v0.2d, v0.2d, v1.2d
// CHECK-NEXT: ret
#[unsafe(no_mangle)]
pub unsafe fn t_vpminq_f64(a: float64x2_t, b: float64x2_t) -> float64x2_t {
    unsafe { vpminq_f64(a, b) }
}
