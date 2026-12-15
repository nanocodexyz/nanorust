// RUN: env NANORUST_NO_FALLBACK=1 %rustc --edition=2024 -C opt-level=3 -C panic=abort %backend --emit=obj -o "%t.o" "%s"
// RUN: %llvm-objdump --disassemble --no-show-raw-insn "%t.o" | %FileCheck "%s"
// RUN: env NANORUST_NO_FALLBACK=1 %rustc --edition=2024 -C opt-level=0 %backend -o "%t.o0" "%s"
// RUN: "%t.o0"
// RUN: env NANORUST_NO_FALLBACK=1 %rustc --edition=2024 -C opt-level=3 %backend -o "%t.o3" "%s"
// RUN: "%t.o3"

use std::hint::black_box;

#[repr(C)]
#[derive(Clone, Copy)]
pub struct Rec3 {
    pub k0: u64,
    pub k1: u64,
    pub k2: u64,
}

// CHECK-LABEL: <c38_01_chain_cmp3_noalias>:
// CHECK-NOT: {{[[:space:]](j[a-z]+|b\.[a-z]+|cbz|cbnz)[[:space:]]}}
// CHECK: {{cmov|csel}}
// CHECK-NOT: {{[[:space:]](j[a-z]+|b\.[a-z]+|cbz|cbnz)[[:space:]]}}
// CHECK: {{cmov|csel}}
// CHECK-NOT: {{[[:space:]](j[a-z]+|b\.[a-z]+|cbz|cbnz)[[:space:]]}}
// CHECK: ret
#[unsafe(no_mangle)]
#[inline(never)]
pub fn c38_01_chain_cmp3_noalias(a: &Rec3, b: &Rec3) -> bool {
    if a.k0 != b.k0 {
        a.k0 < b.k0
    } else if a.k1 != b.k1 {
        a.k1 < b.k1
    } else {
        a.k2 < b.k2
    }
}

// CHECK-LABEL: <c38_02_chain_select_u64>:
// CHECK: {{cmov|csel}}
// CHECK: ret
#[unsafe(no_mangle)]
#[inline(never)]
pub fn c38_02_chain_select_u64(a: &Rec3, b: &Rec3, fallback: u64) -> u64 {
    if a.k0 < b.k0 {
        a.k1
    } else if a.k0 > b.k0 {
        b.k1
    } else {
        fallback
    }
}

// CHECK-LABEL: <c38_03_hull_speculate_chain>:
// CHECK-NOT: {{[[:space:]](j[a-z]+|b\.[a-z]+|cbz|cbnz)[[:space:]]}}
// CHECK: {{cmov|csel}}
// CHECK-NOT: {{[[:space:]](j[a-z]+|b\.[a-z]+|cbz|cbnz)[[:space:]]}}
// CHECK: ret
#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe fn c38_03_hull_speculate_chain(p: *const u64) -> u64 {
    let lo = unsafe { *p };
    let hi = unsafe { *p.add(3) };
    let mid = if lo < hi {
        unsafe { *p.add(1) }
    } else if lo > hi {
        unsafe { *p.add(2) }
    } else {
        lo
    };
    lo.wrapping_add(mid).wrapping_add(hi)
}

#[inline(never)]
fn ref_cmp3(a: &Rec3, b: &Rec3) -> bool {
    (a.k0, a.k1, a.k2) < (b.k0, b.k1, b.k2)
}

#[inline(never)]
fn ref_select(a: &Rec3, b: &Rec3, fallback: u64) -> u64 {
    if a.k0 < b.k0 {
        a.k1
    } else if a.k0 > b.k0 {
        b.k1
    } else {
        fallback
    }
}

fn main() {
    let vals = [0u64, 1, 2, 7, u64::MAX];
    for &k0a in &vals[..3] {
        for &k1a in &vals[..3] {
            for &k2a in &[10u64, 20] {
                let a = Rec3 { k0: k0a, k1: k1a, k2: k2a };
                for &k0b in &vals[..3] {
                    for &k1b in &vals[..3] {
                        let b = Rec3 { k0: k0b, k1: k1b, k2: 15 };
                        assert_eq!(
                            c38_01_chain_cmp3_noalias(black_box(&a), black_box(&b)),
                            ref_cmp3(&a, &b)
                        );
                        assert_eq!(
                            c38_02_chain_select_u64(black_box(&a), black_box(&b), black_box(99)),
                            ref_select(&a, &b, 99)
                        );
                    }
                }
            }
        }
    }
    let arr_lt = [10u64, 20, 30, 40];
    let arr_gt = [50u64, 20, 30, 40];
    let arr_eq = [40u64, 20, 30, 40];
    unsafe {
        assert_eq!(c38_03_hull_speculate_chain(black_box(arr_lt.as_ptr())), 70);
        assert_eq!(c38_03_hull_speculate_chain(black_box(arr_gt.as_ptr())), 120);
        assert_eq!(c38_03_hull_speculate_chain(black_box(arr_eq.as_ptr())), 120);
    }
}
