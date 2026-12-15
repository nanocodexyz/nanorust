// RUN: env NANORUST_NO_FALLBACK=1 %rustc --target x86_64-unknown-linux-gnu --edition=2024 -O %backend --emit=obj -o "%t.o" "%s"
// RUN: %llvm-objdump --triple=x86_64-unknown-linux-gnu -d --no-show-raw-insn "%t.o" | %FileCheck "%s"
// RUN: env NANORUST_NO_FALLBACK=1 %rustc --edition=2024 %backend -o "%t.o0" "%s"
// RUN: "%t.o0"
// RUN: env NANORUST_NO_FALLBACK=1 %rustc --edition=2024 -O %backend -o "%t.o2" "%s"
// RUN: "%t.o2"

use std::arch::x86_64::*;

// CHECK-LABEL: <avx2_scan_pair_fastpath>:
// CHECK: {{[0-9a-f]*[02468ace]0}}: vpcmpeqb
// CHECK: vpcmpeqb
// CHECK: vpand
// CHECK: vpmovmskb
// CHECK: testl
// CHECK-NEXT: jne
// CHECK-NEXT: leaq 0x20(
// CHECK-NEXT: cmpq
// CHECK-NEXT: j{{ae|be|b|a}}
#[unsafe(no_mangle)]
#[target_feature(enable = "avx2")]
pub unsafe extern "C" fn avx2_scan_pair_fastpath(
    ptr: *const u8,
    len: usize,
    b0: u8,
    b1: u8,
    needle: *const u8,
    nlen: usize,
) -> usize {
    if len < 33 || nlen < 2 {
        return usize::MAX;
    }
    unsafe {
        let v0 = _mm256_set1_epi8(b0 as i8);
        let v1 = _mm256_set1_epi8(b1 as i8);
        let mut p = ptr;
        let end = ptr.add(len - 33);
        while p <= end {
            let c0 = _mm256_cmpeq_epi8(_mm256_loadu_si256(p as *const __m256i), v0);
            let c1 = _mm256_cmpeq_epi8(_mm256_loadu_si256(p.add(1) as *const __m256i), v1);
            let mut mask = _mm256_movemask_epi8(_mm256_and_si256(c0, c1)) as u32;
            if mask != 0 {
                while mask != 0 {
                    let bit = mask.trailing_zeros() as usize;
                    let cand = p.add(bit);
                    let mut ok = true;
                    let mut k = 0usize;
                    while k < nlen {
                        if *cand.add(k) != *needle.add(k) {
                            ok = false;
                            break;
                        }
                        k += 1;
                    }
                    if ok {
                        return cand.offset_from(ptr) as usize;
                    }
                    mask &= mask - 1;
                }
            }
            p = p.add(32);
        }
        usize::MAX
    }
}

#[repr(C)]
pub struct TableCtx {
    pub data: *const u8,
    pub table: *const u32,
    pub limit: u32,
}

// CHECK-LABEL: <readonly_loop_hoist_and_fuse>:
// CHECK: {{[0-9a-f]*[02468ace]0}}: movzbl
// CHECK: cmpl
// CHECK-NEXT: j{{ae|be|a|b}}
#[unsafe(no_mangle)]
pub unsafe extern "C" fn readonly_loop_hoist_and_fuse(ctx: &TableCtx, len: usize) -> u64 {
    let mut state = 0u32;
    let mut i = 0usize;
    unsafe {
        while i < len {
            let b = *ctx.data.add(i) as usize;
            state = *ctx.table.add((state as usize & 0xff) + b);
            if state <= ctx.limit {
                return i as u64;
            }
            i += 1;
        }
    }
    u64::MAX
}

fn main() {
    let mut buf = vec![b'a'; 256];
    buf[100] = b'X';
    buf[101] = b'Y';
    buf[102] = b'!';
    buf[180] = b'X';
    buf[181] = b'Y';
    buf[182] = b'Z';
    let needle = b"XYZ";
    if std::is_x86_feature_detected!("avx2") {
        let pos = unsafe {
            avx2_scan_pair_fastpath(buf.as_ptr(), buf.len(), b'X', b'Y', needle.as_ptr(), needle.len())
        };
        assert_eq!(pos, 180);
        let miss = unsafe {
            avx2_scan_pair_fastpath(buf.as_ptr(), buf.len(), b'Q', b'W', needle.as_ptr(), needle.len())
        };
        assert_eq!(miss, usize::MAX);
    }

    let mut tbl = vec![10u32; 512];
    tbl[10 + b'Z' as usize] = 1;
    let ctx = TableCtx {
        data: buf.as_ptr(),
        table: tbl.as_ptr(),
        limit: 5,
    };
    let hit = unsafe { readonly_loop_hoist_and_fuse(&ctx, buf.len()) };
    assert_eq!(hit, 182);
}
