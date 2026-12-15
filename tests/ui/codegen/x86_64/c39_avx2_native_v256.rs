// RUN: env NANORUST_NO_FALLBACK=1 %rustc --target x86_64-unknown-linux-gnu --edition=2024 -C opt-level=3 %backend --emit=obj -o "%t.o" "%s"
// RUN: %llvm-objdump --triple=x86_64-unknown-linux-gnu -d --no-show-raw-insn --disassemble-symbols=memchr_avx2 "%t.o" | %FileCheck --check-prefix=MEMCHR "%s"
// RUN: %llvm-objdump --triple=x86_64-unknown-linux-gnu -d --no-show-raw-insn --disassemble-symbols=memchr_4x_avx2 "%t.o" | %FileCheck --check-prefix=MEMCHR4X "%s"
// RUN: %llvm-objdump --triple=x86_64-unknown-linux-gnu -d --no-show-raw-insn --disassemble-symbols=teddy_1byte_avx2 "%t.o" | %FileCheck --check-prefix=TEDDY1 "%s"
// RUN: %llvm-objdump --triple=x86_64-unknown-linux-gnu -d --no-show-raw-insn --disassemble-symbols=teddy_2byte_avx2 "%t.o" | %FileCheck --check-prefix=TEDDY2 "%s"
// RUN: %llvm-objdump --triple=x86_64-unknown-linux-gnu -d --no-show-raw-insn --disassemble-symbols=avx2_vptest_ops "%t.o" | %FileCheck --check-prefix=VPTEST "%s"
// RUN: %llvm-objdump --triple=x86_64-unknown-linux-gnu -d --no-show-raw-insn --disassemble-symbols=avx2_arith_bcast_shifts "%t.o" | %FileCheck --check-prefix=ARITH "%s"
// RUN: %llvm-objdump --triple=x86_64-unknown-linux-gnu -d --no-show-raw-insn --disassemble-symbols=sse2_baseline_no_vex "%t.o" | %FileCheck --check-prefix=SSE2 "%s"
// RUN: env NANORUST_NO_FALLBACK=1 %rustc --edition=2024 -C opt-level=0 %backend -o "%t.o0" "%s"
// RUN: "%t.o0"
// RUN: env NANORUST_NO_FALLBACK=1 %rustc --edition=2024 -C opt-level=3 %backend -o "%t.o3" "%s"
// RUN: "%t.o3"

use std::arch::x86_64::*;

// MEMCHR-LABEL: <memchr_avx2>:
// MEMCHR-NOT: %rsp
// MEMCHR: vpbroadcastb
// MEMCHR: vpcmpeqb
// MEMCHR: vpmovmskb
// MEMCHR-NOT: %rsp
// MEMCHR: vzeroupper
// MEMCHR: retq
#[unsafe(no_mangle)]
#[inline(never)]
#[target_feature(enable = "avx2")]
pub unsafe fn memchr_avx2(needle: u8, hay: *const u8, len: usize) -> usize {
    unsafe {
        let vn = _mm256_set1_epi8(needle as i8);
        let mut i = 0usize;
        while i + 32 <= len {
            let chunk = _mm256_loadu_si256(hay.add(i) as *const __m256i);
            let eq = _mm256_cmpeq_epi8(chunk, vn);
            let mask = _mm256_movemask_epi8(eq) as u32;
            if mask != 0 {
                return i + mask.trailing_zeros() as usize;
            }
            i += 32;
        }
        while i < len {
            if *hay.add(i) == needle {
                return i;
            }
            i += 1;
        }
        len
    }
}

// MEMCHR4X-LABEL: <memchr_4x_avx2>:
// MEMCHR4X-NOT: %rsp
// MEMCHR4X: vpbroadcastb
// MEMCHR4X: vpcmpeqb
// MEMCHR4X: vpcmpeqb
// MEMCHR4X: vpcmpeqb
// MEMCHR4X: vpcmpeqb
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
pub unsafe fn memchr_4x_avx2(needle: u8, hay: *const u8, len: usize) -> usize {
    unsafe {
        let vn = _mm256_set1_epi8(needle as i8);
        let mut i = 0usize;
        while i + 128 <= len {
            let a = _mm256_loadu_si256(hay.add(i) as *const __m256i);
            let b = _mm256_loadu_si256(hay.add(i + 32) as *const __m256i);
            let c = _mm256_loadu_si256(hay.add(i + 64) as *const __m256i);
            let d = _mm256_loadu_si256(hay.add(i + 96) as *const __m256i);
            let eqa = _mm256_cmpeq_epi8(a, vn);
            let eqb = _mm256_cmpeq_epi8(b, vn);
            let eqc = _mm256_cmpeq_epi8(c, vn);
            let eqd = _mm256_cmpeq_epi8(d, vn);
            let or1 = _mm256_or_si256(eqa, eqb);
            let or2 = _mm256_or_si256(eqc, eqd);
            let or3 = _mm256_or_si256(or1, or2);
            if _mm256_movemask_epi8(or3) != 0 {
                let ma = _mm256_movemask_epi8(eqa) as u32;
                if ma != 0 {
                    return i + ma.trailing_zeros() as usize;
                }
                let mb = _mm256_movemask_epi8(eqb) as u32;
                if mb != 0 {
                    return i + 32 + mb.trailing_zeros() as usize;
                }
                let mc = _mm256_movemask_epi8(eqc) as u32;
                if mc != 0 {
                    return i + 64 + mc.trailing_zeros() as usize;
                }
                let md = _mm256_movemask_epi8(eqd) as u32;
                return i + 96 + md.trailing_zeros() as usize;
            }
            i += 128;
        }
        while i < len {
            if *hay.add(i) == needle {
                return i;
            }
            i += 1;
        }
        len
    }
}

// TEDDY1-LABEL: <teddy_1byte_avx2>:
// TEDDY1-NOT: %rsp
// TEDDY1: vmovdqu
// TEDDY1: vmovdqu
// TEDDY1: vmovdqu
// TEDDY1: vpand
// TEDDY1: vpsrlw
// TEDDY1: vpand
// TEDDY1: vpshufb
// TEDDY1: vpshufb
// TEDDY1: vpand
// TEDDY1: vpcmpeqb
// TEDDY1: vpmovmskb
// TEDDY1-NOT: %rsp
// TEDDY1: vzeroupper
// TEDDY1: retq
#[unsafe(no_mangle)]
#[inline(never)]
#[target_feature(enable = "avx2")]
pub unsafe fn teddy_1byte_avx2(
    hay: *const u8,
    len: usize,
    lo_mask_ptr: *const u8,
    hi_mask_ptr: *const u8,
) -> usize {
    unsafe {
        let lo_mask = _mm256_loadu_si256(lo_mask_ptr as *const __m256i);
        let hi_mask = _mm256_loadu_si256(hi_mask_ptr as *const __m256i);
        let nib_mask = _mm256_set1_epi8(0x0f);
        let zero = _mm256_setzero_si256();
        let mut i = 0usize;
        while i + 32 <= len {
            let chunk = _mm256_loadu_si256(hay.add(i) as *const __m256i);
            let lo = _mm256_and_si256(chunk, nib_mask);
            let hi = _mm256_and_si256(_mm256_srli_epi16::<4>(chunk), nib_mask);
            let res_lo = _mm256_shuffle_epi8(lo_mask, lo);
            let res_hi = _mm256_shuffle_epi8(hi_mask, hi);
            let cand = _mm256_and_si256(res_lo, res_hi);
            let mask = _mm256_movemask_epi8(_mm256_cmpeq_epi8(cand, zero)) as u32;
            if mask != 0xffff_ffff {
                return i + (!mask).trailing_zeros() as usize;
            }
            i += 32;
        }
        len
    }
}

// TEDDY2-LABEL: <teddy_2byte_avx2>:
// TEDDY2-NOT: %rsp
// TEDDY2: vmovdqu
// TEDDY2: vpshufb
// TEDDY2: vpshufb
// TEDDY2: vpalignr
// TEDDY2: vpcmpeqb
// TEDDY2: vpmovmskb
// TEDDY2-NOT: %rsp
// TEDDY2: vzeroupper
// TEDDY2: retq
#[unsafe(no_mangle)]
#[inline(never)]
#[target_feature(enable = "avx2")]
pub unsafe fn teddy_2byte_avx2(
    hay: *const u8,
    len: usize,
    m0_lo: *const u8,
    m0_hi: *const u8,
    m1_lo: *const u8,
    m1_hi: *const u8,
) -> usize {
    unsafe {
        let mask0_lo = _mm256_loadu_si256(m0_lo as *const __m256i);
        let mask0_hi = _mm256_loadu_si256(m0_hi as *const __m256i);
        let mask1_lo = _mm256_loadu_si256(m1_lo as *const __m256i);
        let mask1_hi = _mm256_loadu_si256(m1_hi as *const __m256i);
        let lomask = _mm256_set1_epi8(0x0f);
        let zero = _mm256_set1_epi8(0);
        let mut prev0 = _mm256_set1_epi8(-1);
        let mut i = 0usize;
        while i + 32 <= len {
            let chunk = _mm256_loadu_si256(hay.add(i) as *const __m256i);
            let lo = _mm256_and_si256(chunk, lomask);
            let hi = _mm256_and_si256(_mm256_srli_epi16::<4>(chunk), lomask);
            let res0 = _mm256_and_si256(
                _mm256_shuffle_epi8(mask0_lo, lo),
                _mm256_shuffle_epi8(mask0_hi, hi),
            );
            let res1 = _mm256_and_si256(
                _mm256_shuffle_epi8(mask1_lo, lo),
                _mm256_shuffle_epi8(mask1_hi, hi),
            );
            let v = _mm256_permute2x128_si256::<0x21>(prev0, res0);
            let res0_shifted = _mm256_alignr_epi8::<15>(res0, v);
            let cand = _mm256_and_si256(res0_shifted, res1);
            prev0 = res0;
            let mask = _mm256_movemask_epi8(_mm256_cmpeq_epi8(cand, zero)) as u32;
            if mask != 0xffff_ffff {
                return i + (!mask).trailing_zeros() as usize;
            }
            i += 32;
        }
        len
    }
}

// VPTEST-LABEL: <avx2_vptest_ops>:
// VPTEST: vmovdqu
// VPTEST: vpand
// VPTEST: vpandn
// VPTEST: vptest
// VPTEST: vzeroupper
// VPTEST: retq
#[unsafe(no_mangle)]
#[inline(never)]
#[target_feature(enable = "avx2")]
pub unsafe fn avx2_vptest_ops(a: *const u8, b: *const u8) -> u32 {
    unsafe {
        let va = _mm256_loadu_si256(a as *const __m256i);
        let vb = _mm256_loadu_si256(b as *const __m256i);
        let z = _mm256_testz_si256(va, vb) as u32;
        let c = _mm256_testc_si256(va, vb) as u32;
        let nzc = _mm256_testnzc_si256(va, vb) as u32;
        z | (c << 1) | (nzc << 2)
    }
}

// ARITH-LABEL: <avx2_arith_bcast_shifts>:
// ARITH: vpbroadcastw
// ARITH: vpbroadcastd
// ARITH: vpbroadcastq
// ARITH: vpaddb
// ARITH: vpsubw
// ARITH: vpminub
// ARITH: vpmaxub
// ARITH: vpandn
// ARITH: vpxor
// ARITH: vpsrldq
// ARITH: vpslldq
// ARITH: vmovdqu
// ARITH: vzeroupper
// ARITH: retq
#[unsafe(no_mangle)]
#[inline(never)]
#[target_feature(enable = "avx2")]
pub unsafe fn avx2_arith_bcast_shifts(
    a: *const u8,
    b: *const u8,
    w: i16,
    d: i32,
    q: i64,
    out: *mut u8,
) {
    unsafe {
        let va = _mm256_loadu_si256(a as *const __m256i);
        let vb = _mm256_loadu_si256(b as *const __m256i);
        let vw = _mm256_set1_epi16(w);
        let vd = _mm256_set1_epi32(d);
        let vq = _mm256_set1_epi64x(q);
        let t1 = _mm256_add_epi8(va, vb);
        let t2 = _mm256_sub_epi16(t1, vw);
        let t3 = _mm256_min_epu8(t2, vd);
        let t4 = _mm256_max_epu8(t3, vq);
        let t5 = _mm256_andnot_si256(va, t4);
        let t6 = _mm256_xor_si256(t5, vb);
        let t7 = _mm256_srli_si256::<3>(t6);
        let t8 = _mm256_slli_si256::<2>(t7);
        _mm256_storeu_si256(out as *mut __m256i, t8);
    }
}

// SSE2-LABEL: <sse2_baseline_no_vex>:
// SSE2-NOT: ymm
// SSE2-NOT: vzeroupper
// SSE2-NOT: vpbroadcast
// SSE2-NOT: vpshufb
// SSE2: retq
#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe fn sse2_baseline_no_vex(needle: u8, hay: *const u8, len: usize) -> usize {
    unsafe {
        let vn = _mm_set1_epi8(needle as i8);
        let mut i = 0usize;
        while i + 16 <= len {
            let chunk = _mm_loadu_si128(hay.add(i) as *const __m128i);
            let eq = _mm_cmpeq_epi8(chunk, vn);
            let mask = _mm_movemask_epi8(eq) as u32;
            if mask != 0 {
                return i + mask.trailing_zeros() as usize;
            }
            i += 16;
        }
        len
    }
}

fn build_nibble_masks(bytes: &[(u8, u8)]) -> ([u8; 32], [u8; 32]) {
    let mut lo = [0u8; 32];
    let mut hi = [0u8; 32];
    for &(byte, bit) in bytes {
        let l = (byte & 0x0f) as usize;
        let h = ((byte >> 4) & 0x0f) as usize;
        lo[l] |= bit;
        lo[16 + l] |= bit;
        hi[h] |= bit;
        hi[16 + h] |= bit;
    }
    (lo, hi)
}

fn ref_teddy_1byte(hay: &[u8], lo_m: &[u8; 32], hi_m: &[u8; 32]) -> usize {
    let limit = (hay.len() / 32) * 32;
    for (i, &b) in hay[..limit].iter().enumerate() {
        let cand = lo_m[(b & 0x0f) as usize] & hi_m[((b >> 4) & 0x0f) as usize];
        if cand != 0 {
            return i;
        }
    }
    hay.len()
}

fn ref_teddy_2byte(
    hay: &[u8],
    m0_lo: &[u8; 32],
    m0_hi: &[u8; 32],
    m1_lo: &[u8; 32],
    m1_hi: &[u8; 32],
) -> usize {
    let limit = (hay.len() / 32) * 32;
    let mut prev = 0xffu8;
    for (i, &b) in hay[..limit].iter().enumerate() {
        let r0 = m0_lo[(b & 0x0f) as usize] & m0_hi[((b >> 4) & 0x0f) as usize];
        let r1 = m1_lo[(b & 0x0f) as usize] & m1_hi[((b >> 4) & 0x0f) as usize];
        if (prev & r1) != 0 {
            return i;
        }
        prev = r0;
    }
    hay.len()
}

fn main() {
    let mut buf = [0u8; 256];
    for i in 0..buf.len() {
        buf[i] = ((i * 37 + 11) & 0x7f) as u8;
    }

    unsafe {
        let base_pos = sse2_baseline_no_vex(0xfe, buf.as_ptr(), 64);
        assert_eq!(base_pos, 64);
        buf[37] = 0xfe;
        assert_eq!(sse2_baseline_no_vex(0xfe, buf.as_ptr(), 64), 37);
        buf[37] = 0x11;
    }

    if !is_x86_feature_detected!("avx2") {
        return;
    }

    unsafe {
        for len in 0..=129 {
            for align in [0usize, 1, 7, 15, 16, 17, 31] {
                let slice = &mut buf[align..align + len];
                for (k, b) in slice.iter_mut().enumerate() {
                    *b = ((k * 13 + 3) % 251) as u8;
                }
                let needle = 0xfd;
                assert_eq!(memchr_avx2(needle, slice.as_ptr(), len), len);
                assert_eq!(memchr_4x_avx2(needle, slice.as_ptr(), len), len);
                if len > 0 {
                    for &pos in &[0, len / 2, len - 1, 31.min(len - 1), 32.min(len - 1), 127.min(len - 1)] {
                        let saved = slice[pos];
                        slice[pos] = needle;
                        let expected = slice.iter().position(|&b| b == needle).unwrap();
                        assert_eq!(memchr_avx2(needle, slice.as_ptr(), len), expected);
                        assert_eq!(memchr_4x_avx2(needle, slice.as_ptr(), len), expected);
                        slice[pos] = saved;
                    }
                }
            }
        }

        let (lo1, hi1) = build_nibble_masks(&[(0x81, 1), (0xa5, 2), (0xfe, 4), (0x7f, 8)]);
        let (m0_lo, m0_hi) = build_nibble_masks(&[(0xde, 1), (0x9a, 2), (0x41, 4)]);
        let (m1_lo, m1_hi) = build_nibble_masks(&[(0xad, 1), (0xbc, 2), (0x42, 4)]);

        for len in [0usize, 15, 31, 32, 33, 63, 64, 65, 96, 128, 129] {
            for align in [0usize, 1, 15, 31] {
                let slice = &mut buf[align..align + len];
                slice.fill(0x20);
                assert_eq!(
                    teddy_1byte_avx2(slice.as_ptr(), len, lo1.as_ptr(), hi1.as_ptr()),
                    ref_teddy_1byte(slice, &lo1, &hi1)
                );
                assert_eq!(
                    teddy_2byte_avx2(
                        slice.as_ptr(),
                        len,
                        m0_lo.as_ptr(),
                        m0_hi.as_ptr(),
                        m1_lo.as_ptr(),
                        m1_hi.as_ptr()
                    ),
                    ref_teddy_2byte(slice, &m0_lo, &m0_hi, &m1_lo, &m1_hi)
                );
                if len >= 32 {
                    for &pos in &[0usize, 15, 16, 31, len - 1] {
                        slice[pos] = 0xfe;
                        assert_eq!(
                            teddy_1byte_avx2(slice.as_ptr(), len, lo1.as_ptr(), hi1.as_ptr()),
                            ref_teddy_1byte(slice, &lo1, &hi1)
                        );
                        slice[pos] = 0x20;
                    }
                    for &pos in &[0usize, 14, 15, 16, 30, 31, (len - 2).min(63)] {
                        if pos + 1 < len {
                            slice[pos] = 0xde;
                            slice[pos + 1] = 0xad;
                            assert_eq!(
                                teddy_2byte_avx2(
                                    slice.as_ptr(),
                                    len,
                                    m0_lo.as_ptr(),
                                    m0_hi.as_ptr(),
                                    m1_lo.as_ptr(),
                                    m1_hi.as_ptr()
                                ),
                                ref_teddy_2byte(slice, &m0_lo, &m0_hi, &m1_lo, &m1_hi)
                            );
                            slice[pos] = 0x20;
                            slice[pos + 1] = 0x20;
                        }
                    }
                }
            }
        }

        let zero32 = [0u8; 32];
        let ones32 = [0xffu8; 32];
        let mut lo_bit = [0u8; 32];
        lo_bit[0] = 0x01;
        let mut hi_bit = [0u8; 32];
        hi_bit[31] = 0x80;
        assert_eq!(avx2_vptest_ops(zero32.as_ptr(), ones32.as_ptr()), 0b001);
        assert_eq!(avx2_vptest_ops(ones32.as_ptr(), ones32.as_ptr()), 0b010);
        assert_eq!(avx2_vptest_ops(lo_bit.as_ptr(), hi_bit.as_ptr()), 0b001);
        assert_eq!(avx2_vptest_ops(hi_bit.as_ptr(), ones32.as_ptr()), 0b100);
        assert_eq!(avx2_vptest_ops(ones32.as_ptr(), hi_bit.as_ptr()), 0b010);

        let mut a = [0u8; 32];
        let mut b = [0u8; 32];
        for i in 0..32 {
            a[i] = (i as u8).wrapping_mul(19).wrapping_add(5);
            b[i] = (i as u8).wrapping_mul(29).wrapping_add(0x83);
        }
        let w: i16 = 0x1234;
        let d: i32 = 0x5678_9abc_u32 as i32;
        let q: i64 = 0x1122_3344_5566_7788_u64 as i64;
        let mut got = [0u8; 32];
        avx2_arith_bcast_shifts(a.as_ptr(), b.as_ptr(), w, d, q, got.as_mut_ptr());

        let wb = w.to_le_bytes();
        let db = d.to_le_bytes();
        let qb = q.to_le_bytes();
        let mut t1 = [0u8; 32];
        for i in 0..32 {
            t1[i] = a[i].wrapping_add(b[i]);
        }
        let mut t2 = [0u8; 32];
        for i in 0..16 {
            let x = u16::from_le_bytes([t1[2 * i], t1[2 * i + 1]]);
            let y = u16::from_le_bytes(wb);
            let r = x.wrapping_sub(y).to_le_bytes();
            t2[2 * i] = r[0];
            t2[2 * i + 1] = r[1];
        }
        let mut t6 = [0u8; 32];
        for i in 0..32 {
            let m1 = t2[i].min(db[i % 4]);
            let m2 = m1.max(qb[i % 8]);
            let an = (!a[i]) & m2;
            t6[i] = an ^ b[i];
        }
        let mut expected = [0u8; 32];
        for lane in 0..2 {
            let base = lane * 16;
            let mut s1 = [0u8; 16];
            for j in 0..13 {
                s1[j] = t6[base + j + 3];
            }
            for j in 2..16 {
                expected[base + j] = s1[j - 2];
            }
        }
        assert_eq!(got, expected);
    }
}
