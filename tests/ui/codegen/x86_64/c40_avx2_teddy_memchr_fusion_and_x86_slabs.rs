// RUN: env NANORUST_NO_FALLBACK=1 NANORUST_BACKEND_THREADS=1 %rustc --target x86_64-unknown-linux-gnu --edition=2024 -C opt-level=3 %backend --emit=obj -o "%t.t1.o" "%s"
// RUN: env NANORUST_NO_FALLBACK=1 NANORUST_BACKEND_THREADS=4 %rustc --target x86_64-unknown-linux-gnu --edition=2024 -C opt-level=3 %backend --emit=obj -o "%t.t4.o" "%s"
// RUN: cmp "%t.t1.o" "%t.t4.o"
// RUN: %llvm-objdump --triple=x86_64-unknown-linux-gnu -d --no-show-raw-insn --disassemble-symbols=memchr_4x_folded "%t.t1.o" | %FileCheck --check-prefix=MEMCHR4X "%s"
// RUN: %llvm-objdump --triple=x86_64-unknown-linux-gnu -d --no-show-raw-insn --disassemble-symbols=packedpair_folded "%t.t1.o" | %FileCheck --check-prefix=PACKEDPAIR "%s"
// RUN: %llvm-objdump --triple=x86_64-unknown-linux-gnu -d --no-show-raw-insn --disassemble-symbols=teddy_3byte_fused "%t.t1.o" | %FileCheck --check-prefix=TEDDY3 "%s"
// RUN: %llvm-objdump --triple=x86_64-unknown-linux-gnu -d --no-show-raw-insn --disassemble-symbols=fat_teddy_2byte_fused "%t.t1.o" | %FileCheck --check-prefix=FATTEDDY2 "%s"
// RUN: %llvm-objdump --triple=x86_64-unknown-linux-gnu -d --no-show-raw-insn --disassemble-symbols=blake3_g_folded "%t.t1.o" | %FileCheck --check-prefix=BLAKE3 "%s"
// RUN: %llvm-objdump --triple=x86_64-unknown-linux-gnu -d --no-show-raw-insn --disassemble-symbols=vpermq_unpack_shifts "%t.t1.o" | %FileCheck --check-prefix=VPERMQ "%s"
// RUN: %llvm-objdump --triple=x86_64-unknown-linux-gnu -d --no-show-raw-insn --disassemble-symbols=clean_upper_paths "%t.t1.o" | %FileCheck --check-prefix=VZU "%s"
// RUN: env NANORUST_NO_FALLBACK=1 %rustc --edition=2024 -C opt-level=0 %backend -o "%t.o0" "%s"
// RUN: "%t.o0"
// RUN: env NANORUST_NO_FALLBACK=1 %rustc --edition=2024 -C opt-level=3 %backend -o "%t.o3" "%s"
// RUN: "%t.o3"

use std::arch::x86_64::*;

// MEMCHR4X-LABEL: <memchr_4x_folded>:
// MEMCHR4X-NOT: %rsp
// MEMCHR4X: vpbroadcastb
// MEMCHR4X: vpcmpeqb {{.*}}(%{{.*}}), %ymm
// MEMCHR4X: vpcmpeqb {{.*}}(%{{.*}}), %ymm
// MEMCHR4X: vpcmpeqb {{.*}}(%{{.*}}), %ymm
// MEMCHR4X: vpcmpeqb {{.*}}(%{{.*}}), %ymm
// MEMCHR4X: vpor
// MEMCHR4X: vpor
// MEMCHR4X: vpor
// MEMCHR4X: vpmovmskb
// MEMCHR4X-NOT: %rsp
// MEMCHR4X: vzeroupper
// MEMCHR4X: retq
#[unsafe(no_mangle)]
#[inline(never)]
#[target_feature(enable = "avx2")]
pub unsafe fn memchr_4x_folded(needle: u8, hay: *const u8, len: usize) -> usize {
    unsafe {
        if len >= 128 {
            let vn = _mm256_set1_epi8(needle as i8);
            let mut i = 0usize;
            while i + 128 <= len {
                let c0 = _mm256_cmpeq_epi8(_mm256_loadu_si256(hay.add(i) as *const __m256i), vn);
                let c1 = _mm256_cmpeq_epi8(_mm256_loadu_si256(hay.add(i + 32) as *const __m256i), vn);
                let c2 = _mm256_cmpeq_epi8(_mm256_loadu_si256(hay.add(i + 64) as *const __m256i), vn);
                let c3 = _mm256_cmpeq_epi8(_mm256_loadu_si256(hay.add(i + 96) as *const __m256i), vn);
                let any = _mm256_or_si256(_mm256_or_si256(c0, c1), _mm256_or_si256(c2, c3));
                if _mm256_movemask_epi8(any) != 0 {
                    let m0 = _mm256_movemask_epi8(c0) as u32;
                    if m0 != 0 {
                        return i + m0.trailing_zeros() as usize;
                    }
                    let m1 = _mm256_movemask_epi8(c1) as u32;
                    if m1 != 0 {
                        return i + 32 + m1.trailing_zeros() as usize;
                    }
                    let m2 = _mm256_movemask_epi8(c2) as u32;
                    if m2 != 0 {
                        return i + 64 + m2.trailing_zeros() as usize;
                    }
                    let m3 = _mm256_movemask_epi8(c3) as u32;
                    return i + 96 + m3.trailing_zeros() as usize;
                }
                i += 128;
            }
            while i < len {
                if *hay.add(i) == needle {
                    return i;
                }
                i += 1;
            }
            return len;
        }
        let mut i = 0usize;
        while i < len {
            if *hay.add(i) == needle {
                return i;
            }
            i += 1;
        }
        len
    }
}

// PACKEDPAIR-LABEL: <packedpair_folded>:
// PACKEDPAIR-NOT: %rsp
// PACKEDPAIR: vpbroadcastb
// PACKEDPAIR: vpbroadcastb
// PACKEDPAIR: vpcmpeqb {{.*}}(%{{.*}}), %ymm
// PACKEDPAIR: vpcmpeqb {{.*}}(%{{.*}}), %ymm
// PACKEDPAIR: vpand
// PACKEDPAIR: vpmovmskb
// PACKEDPAIR-NOT: %rsp
// PACKEDPAIR: vzeroupper
// PACKEDPAIR: retq
#[unsafe(no_mangle)]
#[inline(never)]
#[target_feature(enable = "avx2")]
pub unsafe fn packedpair_folded(b1: u8, b2: u8, gap: usize, hay: *const u8, len: usize) -> usize {
    unsafe {
        let v1 = _mm256_set1_epi8(b1 as i8);
        let v2 = _mm256_set1_epi8(b2 as i8);
        let mut i = 0usize;
        while i + gap + 32 <= len {
            let e1 = _mm256_cmpeq_epi8(_mm256_loadu_si256(hay.add(i) as *const __m256i), v1);
            let e2 = _mm256_cmpeq_epi8(_mm256_loadu_si256(hay.add(i + gap) as *const __m256i), v2);
            let m = _mm256_movemask_epi8(_mm256_and_si256(e1, e2)) as u32;
            if m != 0 {
                return i + m.trailing_zeros() as usize;
            }
            i += 32;
        }
        len
    }
}

// TEDDY3-LABEL: <teddy_3byte_fused>:
// TEDDY3-NOT: subq
// TEDDY3-NOT: vextracti128
// TEDDY3-NOT: pextrq
// TEDDY3: vpshufb
// TEDDY3: vperm2i128 $0x21
// TEDDY3: vpalignr
// TEDDY3: vpmovmskb
// TEDDY3-NOT: vextracti128
// TEDDY3-NOT: pextrq
// TEDDY3-NOT: %rsp
// TEDDY3: vzeroupper
// TEDDY3: retq
#[unsafe(no_mangle)]
#[inline(never)]
#[target_feature(enable = "avx2")]
pub unsafe fn teddy_3byte_fused(
    hay: *const u8,
    len: usize,
    lo0_p: *const __m256i,
    hi0_p: *const __m256i,
    lo1_p: *const __m256i,
    hi1_p: *const __m256i,
    lo2_p: *const __m256i,
    hi2_p: *const __m256i,
) -> usize {
    unsafe {
        let lo0 = _mm256_loadu_si256(lo0_p);
        let hi0 = _mm256_loadu_si256(hi0_p);
        let lo1 = _mm256_loadu_si256(lo1_p);
        let hi1 = _mm256_loadu_si256(hi1_p);
        let lo2 = _mm256_loadu_si256(lo2_p);
        let hi2 = _mm256_loadu_si256(hi2_p);
        let nib = _mm256_set1_epi8(0x0f);
        let mut prev0 = _mm256_set1_epi8(-1);
        let mut prev1 = _mm256_set1_epi8(-1);
        let mut i = 0usize;
        while i + 32 <= len {
            let chunk = _mm256_loadu_si256(hay.add(i) as *const __m256i);
            let lo = _mm256_and_si256(chunk, nib);
            let hi = _mm256_and_si256(_mm256_srli_epi16::<4>(chunk), nib);
            let r0 = _mm256_and_si256(_mm256_shuffle_epi8(lo0, lo), _mm256_shuffle_epi8(hi0, hi));
            let r1 = _mm256_and_si256(_mm256_shuffle_epi8(lo1, lo), _mm256_shuffle_epi8(hi1, hi));
            let r2 = _mm256_and_si256(_mm256_shuffle_epi8(lo2, lo), _mm256_shuffle_epi8(hi2, hi));
            let p0_cross = _mm256_permute2x128_si256::<0x21>(prev0, r0);
            let r0_s2 = _mm256_alignr_epi8::<14>(r0, p0_cross);
            let p1_cross = _mm256_permute2x128_si256::<0x21>(prev1, r1);
            let r1_s1 = _mm256_alignr_epi8::<15>(r1, p1_cross);
            let res = _mm256_and_si256(_mm256_and_si256(r0_s2, r1_s1), r2);
            prev0 = r0;
            prev1 = r1;
            let mask = _mm256_movemask_epi8(_mm256_cmpeq_epi8(res, _mm256_setzero_si256())) as u32;
            if mask != u32::MAX {
                return i + (!mask).trailing_zeros() as usize;
            }
            i += 32;
        }
        len
    }
}

// FATTEDDY2-LABEL: <fat_teddy_2byte_fused>:
// FATTEDDY2-NOT: vextracti128
// FATTEDDY2-NOT: vinserti128
// FATTEDDY2-NOT: %rsp
// FATTEDDY2: vbroadcasti128 (%{{.*}}), %ymm
// FATTEDDY2: vpshufb
// FATTEDDY2: vpalignr $0xf
// FATTEDDY2: vpmovmskb
// FATTEDDY2-NOT: vextracti128
// FATTEDDY2-NOT: vinserti128
// FATTEDDY2-NOT: %rsp
// FATTEDDY2: vzeroupper
// FATTEDDY2: retq
#[unsafe(no_mangle)]
#[inline(never)]
#[target_feature(enable = "avx2")]
pub unsafe fn fat_teddy_2byte_fused(
    hay: *const u8,
    len: usize,
    lo0_p: *const __m256i,
    hi0_p: *const __m256i,
    lo1_p: *const __m256i,
    hi1_p: *const __m256i,
) -> usize {
    unsafe {
        let lo0 = _mm256_loadu_si256(lo0_p);
        let hi0 = _mm256_loadu_si256(hi0_p);
        let lo1 = _mm256_loadu_si256(lo1_p);
        let hi1 = _mm256_loadu_si256(hi1_p);
        let nib = _mm256_set1_epi8(0x0f);
        let mut prev0 = _mm256_set1_epi8(-1);
        let mut i = 0usize;
        while i + 16 <= len {
            let chunk128 = _mm_loadu_si128(hay.add(i) as *const __m128i);
            let chunk = _mm256_broadcastsi128_si256(chunk128);
            let lo = _mm256_and_si256(chunk, nib);
            let hi = _mm256_and_si256(_mm256_srli_epi16::<4>(chunk), nib);
            let r0 = _mm256_and_si256(_mm256_shuffle_epi8(lo0, lo), _mm256_shuffle_epi8(hi0, hi));
            let r1 = _mm256_and_si256(_mm256_shuffle_epi8(lo1, lo), _mm256_shuffle_epi8(hi1, hi));
            let r0_s1 = _mm256_alignr_epi8::<15>(r0, prev0);
            let res = _mm256_and_si256(r0_s1, r1);
            prev0 = r0;
            let mask = _mm256_movemask_epi8(_mm256_cmpeq_epi8(res, _mm256_setzero_si256())) as u32;
            if mask != u32::MAX {
                return i + (!mask).trailing_zeros() as usize;
            }
            i += 16;
        }
        len
    }
}

// BLAKE3-LABEL: <blake3_g_folded>:
// BLAKE3-NOT: pinsrq
// BLAKE3: vpaddd (%{{.*}}), %ymm
// BLAKE3: vpxor (%{{.*}}), %ymm
// BLAKE3: vbroadcasti128 {{.*}}(%rip), %ymm
// BLAKE3: vpshufb
// BLAKE3: vbroadcasti128 {{.*}}(%rip), %ymm
// BLAKE3: vpshufb
// BLAKE3-NOT: pinsrq
// BLAKE3: vzeroupper
// BLAKE3: retq
#[unsafe(no_mangle)]
#[inline(never)]
#[target_feature(enable = "avx2")]
pub unsafe fn blake3_g_folded(
    a_p: *mut __m256i,
    b_p: *mut __m256i,
    c_p: *mut __m256i,
    d_p: *mut __m256i,
    mx_p: *const __m256i,
    my_p: *const __m256i,
) {
    unsafe {
        let mut a = _mm256_loadu_si256(a_p);
        let mut b = _mm256_loadu_si256(b_p);
        let mut c = _mm256_loadu_si256(c_p);
        let mut d = _mm256_loadu_si256(d_p);
        let mx = _mm256_loadu_si256(mx_p);
        let my = _mm256_loadu_si256(my_p);
        let rot16 = _mm256_setr_epi8(
            2, 3, 0, 1, 6, 7, 4, 5, 10, 11, 8, 9, 14, 15, 12, 13,
            2, 3, 0, 1, 6, 7, 4, 5, 10, 11, 8, 9, 14, 15, 12, 13,
        );
        let rot8 = _mm256_setr_epi8(
            1, 2, 3, 0, 5, 6, 7, 4, 9, 10, 11, 8, 13, 14, 15, 12,
            1, 2, 3, 0, 5, 6, 7, 4, 9, 10, 11, 8, 13, 14, 15, 12,
        );
        a = _mm256_add_epi32(_mm256_add_epi32(a, b), mx);
        d = _mm256_shuffle_epi8(_mm256_xor_si256(d, a), rot16);
        c = _mm256_add_epi32(c, d);
        let bx = _mm256_xor_si256(b, c);
        b = _mm256_or_si256(_mm256_srli_epi32::<12>(bx), _mm256_slli_epi32::<20>(bx));
        a = _mm256_add_epi32(_mm256_add_epi32(a, b), my);
        d = _mm256_shuffle_epi8(_mm256_xor_si256(d, a), rot8);
        c = _mm256_add_epi32(c, d);
        let bx2 = _mm256_xor_si256(b, c);
        b = _mm256_or_si256(_mm256_srli_epi32::<7>(bx2), _mm256_slli_epi32::<25>(bx2));
        _mm256_storeu_si256(a_p, a);
        _mm256_storeu_si256(b_p, b);
        _mm256_storeu_si256(c_p, c);
        _mm256_storeu_si256(d_p, d);
    }
}

// VPERMQ-LABEL: <vpermq_unpack_shifts>:
// VPERMQ: vpermq $0xd8, (%rdi), %ymm
// VPERMQ: vpunpcklbw
// VPERMQ: vpunpckhbw
// VPERMQ: vpaddq
// VPERMQ: vpsrad $0x3
// VPERMQ: vpsrlq $0x5
// VPERMQ: vpsllq $0x2
// VPERMQ: vzeroupper
// VPERMQ: retq
#[unsafe(no_mangle)]
#[inline(never)]
#[target_feature(enable = "avx2")]
pub unsafe fn vpermq_unpack_shifts(a: *const __m256i, b: *const __m256i, out: *mut __m256i) {
    unsafe {
        let va = _mm256_loadu_si256(a);
        let vb = _mm256_loadu_si256(b);
        let p = _mm256_permute4x64_epi64::<0xD8>(va);
        let lo = _mm256_unpacklo_epi8(p, vb);
        let hi = _mm256_unpackhi_epi8(p, vb);
        let sum = _mm256_add_epi64(lo, hi);
        let s1 = _mm256_srai_epi32::<3>(sum);
        let s2 = _mm256_srli_epi64::<5>(s1);
        let s3 = _mm256_slli_epi64::<2>(s2);
        _mm256_storeu_si256(out, s3);
    }
}

#[cold]
#[inline(never)]
fn cold_trap_helper(tag: usize) -> ! {
    panic!("cold trap {tag}")
}

// VZU-LABEL: <clean_upper_paths>:
// VZU-NOT: vzeroupper
// VZU: vpcmpeqb (%rdi), %ymm
// VZU: vpmovmskb
// VZU: vzeroupper
// VZU-NOT: vzeroupper
// VZU: retq
// VZU-NOT: vzeroupper
// VZU: callq
#[unsafe(no_mangle)]
#[inline(never)]
#[target_feature(enable = "avx2")]
pub unsafe fn clean_upper_paths(ptr: *const u8, len: usize, fail: bool) -> usize {
    unsafe {
        if fail {
            cold_trap_helper(len);
        }
        if len < 32 {
            return len;
        }
        let v = _mm256_loadu_si256(ptr as *const __m256i);
        let eq = _mm256_cmpeq_epi8(v, _mm256_setzero_si256());
        _mm256_movemask_epi8(eq) as u32 as usize
    }
}

fn scalar_blake3_g(a: &mut [u32; 8], b: &mut [u32; 8], c: &mut [u32; 8], d: &mut [u32; 8], mx: &[u32; 8], my: &[u32; 8]) {
    for i in 0..8 {
        a[i] = a[i].wrapping_add(b[i]).wrapping_add(mx[i]);
        d[i] = (d[i] ^ a[i]).rotate_right(16);
        c[i] = c[i].wrapping_add(d[i]);
        b[i] = (b[i] ^ c[i]).rotate_right(12);
        a[i] = a[i].wrapping_add(b[i]).wrapping_add(my[i]);
        d[i] = (d[i] ^ a[i]).rotate_right(8);
        c[i] = c[i].wrapping_add(d[i]);
        b[i] = (b[i] ^ c[i]).rotate_right(7);
    }
}

fn main() {
    if !std::arch::is_x86_feature_detected!("avx2") {
        return;
    }
    unsafe {
        // 1. memchr_4x_folded across unaligned offsets and lengths
        let mut hay = vec![b'a'; 300];
        for pos in [0usize, 17, 31, 32, 63, 64, 95, 96, 127, 128, 255, 299] {
            hay.fill(b'a');
            hay[pos] = b'Z';
            assert_eq!(memchr_4x_folded(b'Z', hay.as_ptr(), hay.len()), pos);
        }
        hay.fill(b'a');
        assert_eq!(memchr_4x_folded(b'Z', hay.as_ptr(), hay.len()), hay.len());
        assert_eq!(memchr_4x_folded(b'Z', hay.as_ptr(), 15), 15);

        // 2. packedpair_folded
        hay.fill(b'x');
        hay[73] = b'A';
        hay[73 + 5] = b'B';
        assert_eq!(packedpair_folded(b'A', b'B', 5, hay.as_ptr(), hay.len()), 73);
        hay[73 + 5] = b'x';
        assert_eq!(packedpair_folded(b'A', b'B', 5, hay.as_ptr(), hay.len()), hay.len());

        // 3. teddy_3byte_fused: match pattern "XYZ" (0x58, 0x59, 0x5A) in bucket 0 (bit 0)
        let mut lo0 = [0u8; 32];
        let mut hi0 = [0u8; 32];
        let mut lo1 = [0u8; 32];
        let mut hi1 = [0u8; 32];
        let mut lo2 = [0u8; 32];
        let mut hi2 = [0u8; 32];
        for lane in [0usize, 16] {
            lo0[lane + (b'X' & 0xf) as usize] |= 1;
            hi0[lane + (b'X' >> 4) as usize] |= 1;
            lo1[lane + (b'Y' & 0xf) as usize] |= 1;
            hi1[lane + (b'Y' >> 4) as usize] |= 1;
            lo2[lane + (b'Z' & 0xf) as usize] |= 1;
            hi2[lane + (b'Z' >> 4) as usize] |= 1;
        }
        // Test cross-16B-lane boundary and cross-32B-chunk boundary
        for start in [14usize, 15, 30, 31, 62, 100] {
            hay.fill(b'.');
            hay[start] = b'X';
            hay[start + 1] = b'Y';
            hay[start + 2] = b'Z';
            let hit = teddy_3byte_fused(
                hay.as_ptr(),
                256,
                lo0.as_ptr() as *const __m256i,
                hi0.as_ptr() as *const __m256i,
                lo1.as_ptr() as *const __m256i,
                hi1.as_ptr() as *const __m256i,
                lo2.as_ptr() as *const __m256i,
                hi2.as_ptr() as *const __m256i,
            );
            assert_eq!(hit, start + 2);
        }

        // 4. fat_teddy_2byte_fused: match "PQ" (0x50, 0x51) in low lane bucket 0 and "RS" in high lane bucket 0
        let mut flo0 = [0u8; 32];
        let mut fhi0 = [0u8; 32];
        let mut flo1 = [0u8; 32];
        let mut fhi1 = [0u8; 32];
        flo0[(b'P' & 0xf) as usize] |= 1;
        fhi0[(b'P' >> 4) as usize] |= 1;
        flo1[(b'Q' & 0xf) as usize] |= 1;
        fhi1[(b'Q' >> 4) as usize] |= 1;
        flo0[16 + (b'R' & 0xf) as usize] |= 1;
        fhi0[16 + (b'R' >> 4) as usize] |= 1;
        flo1[16 + (b'S' & 0xf) as usize] |= 1;
        fhi1[16 + (b'S' >> 4) as usize] |= 1;
        for start in [0usize, 15, 16, 31, 79] {
            hay.fill(b'.');
            hay[start] = b'P';
            hay[start + 1] = b'Q';
            let hit = fat_teddy_2byte_fused(
                hay.as_ptr(),
                128,
                flo0.as_ptr() as *const __m256i,
                fhi0.as_ptr() as *const __m256i,
                flo1.as_ptr() as *const __m256i,
                fhi1.as_ptr() as *const __m256i,
            );
            assert_eq!(hit, start + 1);
        }
        hay.fill(b'.');
        hay[47] = b'R';
        hay[48] = b'S';
        let hit_hi = fat_teddy_2byte_fused(
            hay.as_ptr(),
            128,
            flo0.as_ptr() as *const __m256i,
            fhi0.as_ptr() as *const __m256i,
            flo1.as_ptr() as *const __m256i,
            fhi1.as_ptr() as *const __m256i,
        );
        assert_eq!(hit_hi, 48 + 16);

        // 5. blake3_g_folded vs scalar reference
        let mut a = [0x1111_2222u32, 0x3333_4444, 0x5555_6666, 0x7777_8888, 0x9999_aaaa, 0xbbbb_cccc, 0xdddd_eeee, 0xffff_0001];
        let mut b = [0x1234_5678u32, 0x9abc_def0, 0x0fed_cba9, 0x8765_4321, 0xdead_beef, 0xcafe_babe, 0x0123_4567, 0x89ab_cdef];
        let mut c = [0x6a09_e667u32, 0xbb67_ae85, 0x3c6e_f372, 0xa54f_f53a, 0x510e_527f, 0x9b05_688c, 0x1f83_d9ab, 0x5be0_cd19];
        let mut d = [0x428a_2f98u32, 0x7137_4491, 0xb5c0_fbcf, 0xe9b5_dba5, 0x3956_c25b, 0x59f1_11f1, 0x923f_82a4, 0xab1c_5ed5];
        let mx = [1u32, 2, 3, 4, 5, 6, 7, 8];
        let my = [10u32, 20, 30, 40, 50, 60, 70, 80];
        let (mut sa, mut sb, mut sc, mut sd) = (a, b, c, d);
        scalar_blake3_g(&mut sa, &mut sb, &mut sc, &mut sd, &mx, &my);
        blake3_g_folded(
            a.as_mut_ptr() as *mut __m256i,
            b.as_mut_ptr() as *mut __m256i,
            c.as_mut_ptr() as *mut __m256i,
            d.as_mut_ptr() as *mut __m256i,
            mx.as_ptr() as *const __m256i,
            my.as_ptr() as *const __m256i,
        );
        assert_eq!((a, b, c, d), (sa, sb, sc, sd));

        // 6. vpermq_unpack_shifts vs scalar reference
        let mut va = [0u8; 32];
        let mut vb = [0u8; 32];
        for i in 0..32 {
            va[i] = (i as u8).wrapping_mul(7).wrapping_add(3);
            vb[i] = (i as u8).wrapping_mul(13).wrapping_add(1);
        }
        let mut out = [0u8; 32];
        vpermq_unpack_shifts(
            va.as_ptr() as *const __m256i,
            vb.as_ptr() as *const __m256i,
            out.as_mut_ptr() as *mut __m256i,
        );
        // Scalar reference for vpermq 0xD8 (q0, q2, q1, q3), unpacklo/hi_epi8, add_epi64, srai_epi32<3>, srli_epi64<5>, slli_epi64<2>
        let mut p = [0u8; 32];
        p[0..8].copy_from_slice(&va[0..8]);
        p[8..16].copy_from_slice(&va[16..24]);
        p[16..24].copy_from_slice(&va[8..16]);
        p[24..32].copy_from_slice(&va[24..32]);
        let mut lo = [0u8; 32];
        let mut hi = [0u8; 32];
        for lane in 0..2 {
            let base = lane * 16;
            for j in 0..8 {
                lo[base + j * 2] = p[base + j];
                lo[base + j * 2 + 1] = vb[base + j];
                hi[base + j * 2] = p[base + 8 + j];
                hi[base + j * 2 + 1] = vb[base + 8 + j];
            }
        }
        let mut sum = [0u8; 32];
        for q in 0..4 {
            let lq = u64::from_le_bytes(lo[q * 8..q * 8 + 8].try_into().unwrap());
            let hq = u64::from_le_bytes(hi[q * 8..q * 8 + 8].try_into().unwrap());
            sum[q * 8..q * 8 + 8].copy_from_slice(&lq.wrapping_add(hq).to_le_bytes());
        }
        let mut s1 = [0u8; 32];
        for d_i in 0..8 {
            let v = i32::from_le_bytes(sum[d_i * 4..d_i * 4 + 4].try_into().unwrap());
            s1[d_i * 4..d_i * 4 + 4].copy_from_slice(&(v >> 3).to_le_bytes());
        }
        let mut expected = [0u8; 32];
        for q in 0..4 {
            let v = u64::from_le_bytes(s1[q * 8..q * 8 + 8].try_into().unwrap());
            expected[q * 8..q * 8 + 8].copy_from_slice(&((v >> 5) << 2).to_le_bytes());
        }
        assert_eq!(out, expected);

        // 7. clean_upper_paths
        assert_eq!(clean_upper_paths(hay.as_ptr(), 11, false), 11);
        let mut z = [1u8; 32];
        z[5] = 0;
        z[29] = 0;
        assert_eq!(clean_upper_paths(z.as_ptr(), 32, false), (1 << 5) | (1 << 29));
    }
}
