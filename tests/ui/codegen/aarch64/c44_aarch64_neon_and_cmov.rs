// RUN: env NANORUST_NO_FALLBACK=1 %rustc --target aarch64-apple-darwin --edition=2024 --crate-type=lib -C opt-level=3 %backend --emit=obj -o "%t.darwin.o" "%s"
// RUN: %llvm-objdump --disassemble --no-show-raw-insn "%t.darwin.o" | %FileCheck "%s" --check-prefix=DARWIN
// RUN: env NANORUST_NO_FALLBACK=1 %rustc --target aarch64-unknown-linux-gnu --edition=2024 --crate-type=lib -C opt-level=3 %backend --emit=obj -o "%t.linux.o" "%s"
// RUN: %llvm-objdump --disassemble --no-show-raw-insn "%t.linux.o" | %FileCheck "%s" --check-prefix=LINUX

#![no_std]

use core::arch::aarch64::*;

// DARWIN-LABEL: <_c44_arm_binsearch_cmov>:
// DARWIN: ret
// DARWIN: cmp
// DARWIN-NOT: cset
// DARWIN-NOT: tst
// DARWIN: csinc
// DARWIN: csel
// LINUX-LABEL: <c44_arm_binsearch_cmov>:
// LINUX: ret
// LINUX: cmp
// LINUX-NOT: cset
// LINUX-NOT: tst
// LINUX: csinc
// LINUX: csel
#[unsafe(no_mangle)]
#[inline(never)]
pub fn c44_arm_binsearch_cmov(arr: &[u64], key: u64) -> usize {
    let mut lo = 0usize;
    let mut hi = arr.len();
    while lo < hi {
        let mid = lo + ((hi - lo) >> 1);
        if arr[mid] < key {
            lo = mid + 1;
        } else {
            hi = mid;
        }
    }
    lo
}

// DARWIN-LABEL: <_c44_arm_dot_4acc_mul_add>:
// DARWIN: ret
// DARWIN: ldr q
// DARWIN: fmul.4s
// DARWIN: fadd.4s
// LINUX-LABEL: <c44_arm_dot_4acc_mul_add>:
// LINUX: ret
// LINUX: ldr q
// LINUX: fmul v{{[0-9]+}}.4s, v{{[0-9]+}}.4s, v{{[0-9]+}}.4s
// LINUX: fadd v{{[0-9]+}}.4s, v{{[0-9]+}}.4s, v{{[0-9]+}}.4s
#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe fn c44_arm_dot_4acc_mul_add(a: *const f32, b: *const f32, n: usize) -> f32 {
    let end = n & !3;
    let mut s0 = 0.0f32;
    let mut s1 = 0.0f32;
    let mut s2 = 0.0f32;
    let mut s3 = 0.0f32;
    let mut i = 0usize;
    unsafe {
        while i < end {
            s0 += *a.add(i) * *b.add(i);
            s1 += *a.add(i + 1) * *b.add(i + 1);
            s2 += *a.add(i + 2) * *b.add(i + 2);
            s3 += *a.add(i + 3) * *b.add(i + 3);
            i += 4;
        }
    }
    (s0 + s1) + (s2 + s3)
}

// DARWIN-LABEL: <_c44_arm_neon_fmla_ld1_st1>:
// DARWIN: fmla.4s
// DARWIN: ret
// LINUX-LABEL: <c44_arm_neon_fmla_ld1_st1>:
// LINUX: fmla v{{[0-9]+}}.4s, v{{[0-9]+}}.4s, v{{[0-9]+}}.4s
// LINUX: ret
#[unsafe(no_mangle)]
#[target_feature(enable = "neon")]
pub unsafe fn c44_arm_neon_fmla_ld1_st1(a: *const f32, b: *const f32, acc: *mut f32) {
    unsafe {
        let va = vld1q_f32(a);
        let vb = vld1q_f32(b);
        let vc = vld1q_f32(acc);
        let r = vfmaq_f32(vc, va, vb);
        vst1q_f32(acc, r);
    }
}

// DARWIN-LABEL: <_c44_arm_slice_add_f32>:
// DARWIN: ret
// DARWIN: ldp q{{[0-9]+}}, q{{[0-9]+}},
// DARWIN: fadd.4s
// DARWIN: stp q{{[0-9]+}}, q{{[0-9]+}},
// LINUX-LABEL: <c44_arm_slice_add_f32>:
// LINUX: ret
// LINUX: ldp q{{[0-9]+}}, q{{[0-9]+}},
// LINUX: fadd v{{[0-9]+}}.4s, v{{[0-9]+}}.4s, v{{[0-9]+}}.4s
// LINUX: stp q{{[0-9]+}}, q{{[0-9]+}},
#[unsafe(no_mangle)]
#[inline(never)]
pub fn c44_arm_slice_add_f32(a: &[f32], b: &[f32], out: &mut [f32]) {
    let n = a.len().min(b.len()).min(out.len());
    for i in 0..n {
        out[i] = a[i] + b[i];
    }
}

// DARWIN-LABEL: <_c44_arm_slice_add_u32>:
// DARWIN: ret
// DARWIN: ldp q{{[0-9]+}}, q{{[0-9]+}},
// DARWIN: add.4s
// DARWIN: stp q{{[0-9]+}}, q{{[0-9]+}},
// LINUX-LABEL: <c44_arm_slice_add_u32>:
// LINUX: ret
// LINUX: ldp q{{[0-9]+}}, q{{[0-9]+}},
// LINUX: add v{{[0-9]+}}.4s, v{{[0-9]+}}.4s, v{{[0-9]+}}.4s
// LINUX: stp q{{[0-9]+}}, q{{[0-9]+}},
#[unsafe(no_mangle)]
#[inline(never)]
pub fn c44_arm_slice_add_u32(a: &[u32], b: &[u32], out: &mut [u32]) {
    let n = a.len().min(b.len()).min(out.len());
    for i in 0..n {
        out[i] = a[i].wrapping_add(b[i]);
    }
}
