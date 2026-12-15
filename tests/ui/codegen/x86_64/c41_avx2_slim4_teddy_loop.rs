// RUN: env NANORUST_NO_FALLBACK=1 NANORUST_BACKEND_THREADS=1 %rustc --target x86_64-unknown-linux-gnu --edition=2024 -C opt-level=3 %backend --emit=obj -o "%t.t1.o" "%s"
// RUN: env NANORUST_NO_FALLBACK=1 NANORUST_BACKEND_THREADS=4 %rustc --target x86_64-unknown-linux-gnu --edition=2024 -C opt-level=3 %backend --emit=obj -o "%t.t4.o" "%s"
// RUN: cmp "%t.t1.o" "%t.t4.o"
// RUN: %llvm-objdump --triple=x86_64-unknown-linux-gnu -d --no-show-raw-insn --disassemble-symbols=slim4_teddy_avx2 "%t.t1.o" | %FileCheck --check-prefix=SLIM4 "%s"
// RUN: %llvm-objdump --triple=x86_64-unknown-linux-gnu -d --no-show-raw-insn --disassemble-symbols=fat4_teddy_avx2 "%t.t1.o" | %FileCheck --check-prefix=FAT4 "%s"
// RUN: %llvm-objdump --triple=x86_64-unknown-linux-gnu -d --no-show-raw-insn --disassemble-symbols=slim2_idempotent_vptest "%t.t1.o" | %FileCheck --check-prefix=SLIM2 "%s"
// RUN: env NANORUST_NO_FALLBACK=1 %rustc --edition=2024 -C opt-level=0 %backend -o "%t.o0" "%s"
// RUN: "%t.o0"
// RUN: env NANORUST_NO_FALLBACK=1 %rustc --edition=2024 -C opt-level=3 %backend -o "%t.o3" "%s"
// RUN: "%t.o3"

use std::arch::x86_64::*;

#[repr(C)]
#[derive(Clone, Copy)]
pub struct MaskPair {
    lo: __m256i,
    hi: __m256i,
}

#[repr(C)]
pub struct TeddyMasks4 {
    masks: [MaskPair; 4],
    tag: u64,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FoundMatch {
    pub pos: usize,
    pub lane: usize,
    pub bit: usize,
    pub tag: u64,
}

// SLIM4-LABEL: <slim4_teddy_avx2>:
// SLIM4: vmovdqu {{.*}}(%rsi), %ymm
// SLIM4: vmovdqu {{.*}}(%rsi), %ymm
// SLIM4: vmovdqu {{.*}}(%rsi), %ymm
// SLIM4: vmovdqu {{.*}}(%rsi), %ymm
// SLIM4: vmovdqu {{.*}}(%rsi), %ymm
// SLIM4: vmovdqu {{.*}}(%rsi), %ymm
// SLIM4: vmovdqu {{.*}}(%rsi), %ymm
// SLIM4: vmovdqu {{.*}}(%rsi), %ymm
// SLIM4: vmovdqu (%{{.*}}), %ymm
// SLIM4-NOT: vbroadcasti128
// SLIM4-NOT: vpmovmskb
// SLIM4-NOT: vpcmpeqb
// SLIM4-NOT: vextracti128
// SLIM4: vpand {{.*}}(%rip), %ymm
// SLIM4: vpsrlw $0x4
// SLIM4: vpand {{.*}}(%rip), %ymm
// SLIM4-NOT: (%rsp), %ymm
// SLIM4: vpshufb
// SLIM4: vperm2i128 $0x21
// SLIM4: vpalignr $0xd
// SLIM4: vperm2i128 $0x21
// SLIM4: vpalignr $0xe
// SLIM4: vperm2i128 $0x21
// SLIM4: vpalignr $0xf
// SLIM4-NOT: (%rsp), %ymm
// SLIM4-NOT: vextracti128
// SLIM4-NOT: vpmovmskb
// SLIM4: vptest %ymm{{[0-9]+}}, %ymm{{[0-9]+}}
// SLIM4: je
// SLIM4: vzeroupper
// SLIM4: retq
#[unsafe(no_mangle)]
#[inline(never)]
#[target_feature(enable = "avx2")]
pub unsafe fn slim4_teddy_avx2(masks: &TeddyMasks4, start: *const u8, end: *const u8) -> Option<FoundMatch> {
    unsafe {
        let mut cur = start.add(3);
        let mut prev0 = _mm256_set1_epi8(-1);
        let mut prev1 = _mm256_set1_epi8(-1);
        let mut prev2 = _mm256_set1_epi8(-1);
        let zero = _mm256_setzero_si256();
        while cur <= end.sub(32) {
            let chunk = _mm256_loadu_si256(cur as *const __m256i);
            let nib0 = _mm256_set1_epi8(0x0f);
            let nib1 = _mm256_set1_epi8(0x0f);
            let hlo = _mm256_and_si256(chunk, nib0);
            let hhi = _mm256_and_si256(_mm256_and_si256(_mm256_srli_epi16::<4>(chunk), nib1), nib1);
            let r0 = _mm256_and_si256(
                _mm256_shuffle_epi8(_mm256_loadu_si256(&masks.masks[0].lo), hlo),
                _mm256_shuffle_epi8(_mm256_loadu_si256(&masks.masks[0].hi), hhi),
            );
            let r1 = _mm256_and_si256(
                _mm256_shuffle_epi8(_mm256_loadu_si256(&masks.masks[1].lo), hlo),
                _mm256_shuffle_epi8(_mm256_loadu_si256(&masks.masks[1].hi), hhi),
            );
            let r2 = _mm256_and_si256(
                _mm256_shuffle_epi8(_mm256_loadu_si256(&masks.masks[2].lo), hlo),
                _mm256_shuffle_epi8(_mm256_loadu_si256(&masks.masks[2].hi), hhi),
            );
            let r3 = _mm256_and_si256(
                _mm256_shuffle_epi8(_mm256_loadu_si256(&masks.masks[3].lo), hlo),
                _mm256_shuffle_epi8(_mm256_loadu_si256(&masks.masks[3].hi), hhi),
            );
            let r0p0 = _mm256_alignr_epi8::<13>(r0, _mm256_permute2x128_si256::<0x21>(prev0, r0));
            let r1p1 = _mm256_alignr_epi8::<14>(r1, _mm256_permute2x128_si256::<0x21>(prev1, r1));
            let r2p2 = _mm256_alignr_epi8::<15>(r2, _mm256_permute2x128_si256::<0x21>(prev2, r2));
            let cand = _mm256_and_si256(_mm256_and_si256(_mm256_and_si256(r0p0, r1p1), r2p2), r3);
            prev0 = r0;
            prev1 = r1;
            prev2 = r2;
            let is_zero = _mm256_movemask_epi8(_mm256_cmpeq_epi8(cand, zero)) as u32 == u32::MAX;
            if !is_zero {
                let base_pos = cur.sub(3).offset_from(start) as usize;
                let l0 = _mm256_extract_epi64::<0>(cand) as u64;
                if l0 != 0 {
                    let tz = l0.trailing_zeros() as usize;
                    return Some(FoundMatch {
                        pos: base_pos + (tz >> 3),
                        lane: 0,
                        bit: tz & 7,
                        tag: masks.tag,
                    });
                }
                let l1 = _mm256_extract_epi64::<1>(cand) as u64;
                if l1 != 0 {
                    let tz = l1.trailing_zeros() as usize;
                    return Some(FoundMatch {
                        pos: base_pos + 8 + (tz >> 3),
                        lane: 1,
                        bit: tz & 7,
                        tag: masks.tag,
                    });
                }
                let l2 = _mm256_extract_epi64::<2>(cand) as u64;
                if l2 != 0 {
                    let tz = l2.trailing_zeros() as usize;
                    return Some(FoundMatch {
                        pos: base_pos + 16 + (tz >> 3),
                        lane: 2,
                        bit: tz & 7,
                        tag: masks.tag,
                    });
                }
                let l3 = _mm256_extract_epi64::<3>(cand) as u64;
                if l3 != 0 {
                    let tz = l3.trailing_zeros() as usize;
                    return Some(FoundMatch {
                        pos: base_pos + 24 + (tz >> 3),
                        lane: 3,
                        bit: tz & 7,
                        tag: masks.tag,
                    });
                }
            }
            cur = cur.add(32);
        }
        None
    }
}

// FAT4-LABEL: <fat4_teddy_avx2>:
// FAT4: vmovdqu {{.*}}(%rsi), %ymm
// FAT4: vmovdqu {{.*}}(%rsi), %ymm
// FAT4: vmovdqu {{.*}}(%rsi), %ymm
// FAT4: vmovdqu {{.*}}(%rsi), %ymm
// FAT4: vmovdqu {{.*}}(%rsi), %ymm
// FAT4: vmovdqu {{.*}}(%rsi), %ymm
// FAT4: vmovdqu {{.*}}(%rsi), %ymm
// FAT4: vmovdqu {{.*}}(%rsi), %ymm
// FAT4-NOT: vpmovmskb
// FAT4-NOT: vpcmpeqb
// FAT4-NOT: vextracti128
// FAT4-NOT: (%rsp), %ymm
// FAT4: vpalignr $0xd
// FAT4: vpalignr $0xe
// FAT4: vpalignr $0xf
// FAT4-NOT: (%rsp), %ymm
// FAT4-NOT: vextracti128
// FAT4: vptest %ymm{{[0-9]+}}, %ymm{{[0-9]+}}
// FAT4: je
// FAT4: vextracti128
// FAT4: vzeroupper
// FAT4: retq
#[unsafe(no_mangle)]
#[inline(never)]
#[target_feature(enable = "avx2")]
pub unsafe fn fat4_teddy_avx2(masks: &TeddyMasks4, start: *const u8, end: *const u8) -> Option<FoundMatch> {
    unsafe {
        let mut cur = start.add(3);
        let mut prev0 = _mm256_set1_epi8(-1);
        let mut prev1 = _mm256_set1_epi8(-1);
        let mut prev2 = _mm256_set1_epi8(-1);
        let zero = _mm256_setzero_si256();
        while cur <= end.sub(16) {
            let half = _mm_loadu_si128(cur as *const __m128i);
            let chunk = _mm256_broadcastsi128_si256(half);
            let nib = _mm256_set1_epi8(0x0f);
            let hlo = _mm256_and_si256(chunk, nib);
            let hhi = _mm256_and_si256(_mm256_and_si256(_mm256_srli_epi16::<4>(chunk), nib), nib);
            let r0 = _mm256_and_si256(
                _mm256_shuffle_epi8(_mm256_loadu_si256(&masks.masks[0].lo), hlo),
                _mm256_shuffle_epi8(_mm256_loadu_si256(&masks.masks[0].hi), hhi),
            );
            let r1 = _mm256_and_si256(
                _mm256_shuffle_epi8(_mm256_loadu_si256(&masks.masks[1].lo), hlo),
                _mm256_shuffle_epi8(_mm256_loadu_si256(&masks.masks[1].hi), hhi),
            );
            let r2 = _mm256_and_si256(
                _mm256_shuffle_epi8(_mm256_loadu_si256(&masks.masks[2].lo), hlo),
                _mm256_shuffle_epi8(_mm256_loadu_si256(&masks.masks[2].hi), hhi),
            );
            let r3 = _mm256_and_si256(
                _mm256_shuffle_epi8(_mm256_loadu_si256(&masks.masks[3].lo), hlo),
                _mm256_shuffle_epi8(_mm256_loadu_si256(&masks.masks[3].hi), hhi),
            );
            let r0p0 = _mm256_alignr_epi8::<13>(r0, prev0);
            let r1p1 = _mm256_alignr_epi8::<14>(r1, prev1);
            let r2p2 = _mm256_alignr_epi8::<15>(r2, prev2);
            let cand = _mm256_and_si256(_mm256_and_si256(_mm256_and_si256(r0p0, r1p1), r2p2), r3);
            prev0 = r0;
            prev1 = r1;
            prev2 = r2;
            let is_zero = _mm256_movemask_epi8(_mm256_cmpeq_epi8(cand, zero)) as u32 == u32::MAX;
            if !is_zero {
                let base_pos = cur.sub(3).offset_from(start) as usize;
                let lo128 = _mm256_castsi256_si128(cand);
                let hi128 = _mm256_extracti128_si256::<1>(cand);
                let u = _mm_unpacklo_epi8(lo128, hi128);
                let bits = _mm_cvtsi128_si64(u) as u64;
                if bits != 0 {
                    let tz = bits.trailing_zeros() as usize;
                    return Some(FoundMatch {
                        pos: base_pos + (tz >> 4),
                        lane: 0,
                        bit: tz & 15,
                        tag: masks.tag,
                    });
                }
                let bits1 = _mm_extract_epi64::<1>(u) as u64;
                if bits1 != 0 {
                    let tz = bits1.trailing_zeros() as usize;
                    return Some(FoundMatch {
                        pos: base_pos + 4 + (tz >> 4),
                        lane: 1,
                        bit: tz & 15,
                        tag: masks.tag,
                    });
                }
                let u2 = _mm_unpackhi_epi8(lo128, hi128);
                let bits2 = _mm_cvtsi128_si64(u2) as u64;
                if bits2 != 0 {
                    let tz = bits2.trailing_zeros() as usize;
                    return Some(FoundMatch {
                        pos: base_pos + 8 + (tz >> 4),
                        lane: 2,
                        bit: tz & 15,
                        tag: masks.tag,
                    });
                }
                let bits3 = _mm_extract_epi64::<1>(u2) as u64;
                if bits3 != 0 {
                    let tz = bits3.trailing_zeros() as usize;
                    return Some(FoundMatch {
                        pos: base_pos + 12 + (tz >> 4),
                        lane: 3,
                        bit: tz & 15,
                        tag: masks.tag,
                    });
                }
            }
            cur = cur.add(16);
        }
        None
    }
}

// SLIM2-LABEL: <slim2_idempotent_vptest>:
// SLIM2-NOT: vbroadcasti128
// SLIM2-NOT: vpmovmskb
// SLIM2-NOT: vpcmpeqb
// SLIM2: vpand {{.*}}(%rip), %ymm
// SLIM2: vpsrlw $0x4
// SLIM2: vpand {{.*}}(%rip), %ymm
// SLIM2-NOT: vpand {{.*}}(%rip), %ymm
// SLIM2: vptest %ymm{{[0-9]+}}, %ymm{{[0-9]+}}
// SLIM2: vzeroupper
// SLIM2: retq
#[unsafe(no_mangle)]
#[inline(never)]
#[target_feature(enable = "avx2")]
pub unsafe fn slim2_idempotent_vptest(masks: &TeddyMasks4, hay: *const u8, len: usize) -> usize {
    unsafe {
        let mut i = 0usize;
        let zero = _mm256_setzero_si256();
        while i + 32 <= len {
            let chunk = _mm256_loadu_si256(hay.add(i) as *const __m256i);
            let m0 = masks.masks[0];
            let n0 = _mm256_set1_epi8(0x0f);
            let n1 = _mm256_set1_epi8(0x0f);
            let hlo = _mm256_and_si256(chunk, n0);
            let hhi = _mm256_and_si256(_mm256_and_si256(_mm256_srli_epi16::<4>(chunk), n1), n1);
            let r0 = _mm256_and_si256(_mm256_shuffle_epi8(m0.lo, hlo), _mm256_shuffle_epi8(m0.hi, hhi));
            if _mm256_movemask_epi8(_mm256_cmpeq_epi8(r0, zero)) as u32 != u32::MAX {
                return i;
            }
            i += 32;
        }
        len
    }
}

#[target_feature(enable = "avx2")]
unsafe fn build_slim_masks(patterns: &[[u8; 4]], tag: u64) -> TeddyMasks4 {
    let mut lo = [[0u8; 32]; 4];
    let mut hi = [[0u8; 32]; 4];
    for (bucket, pat) in patterns.iter().enumerate() {
        let bit = 1u8 << bucket;
        for byte_idx in 0..4 {
            let lo_nib = (pat[byte_idx] & 0x0f) as usize;
            let hi_nib = (pat[byte_idx] >> 4) as usize;
            lo[byte_idx][lo_nib] |= bit;
            lo[byte_idx][16 + lo_nib] |= bit;
            hi[byte_idx][hi_nib] |= bit;
            hi[byte_idx][16 + hi_nib] |= bit;
        }
    }
    unsafe {
        TeddyMasks4 {
            masks: [
                MaskPair {
                    lo: _mm256_loadu_si256(lo[0].as_ptr() as *const __m256i),
                    hi: _mm256_loadu_si256(hi[0].as_ptr() as *const __m256i),
                },
                MaskPair {
                    lo: _mm256_loadu_si256(lo[1].as_ptr() as *const __m256i),
                    hi: _mm256_loadu_si256(hi[1].as_ptr() as *const __m256i),
                },
                MaskPair {
                    lo: _mm256_loadu_si256(lo[2].as_ptr() as *const __m256i),
                    hi: _mm256_loadu_si256(hi[2].as_ptr() as *const __m256i),
                },
                MaskPair {
                    lo: _mm256_loadu_si256(lo[3].as_ptr() as *const __m256i),
                    hi: _mm256_loadu_si256(hi[3].as_ptr() as *const __m256i),
                },
            ],
            tag,
        }
    }
}

#[target_feature(enable = "avx2")]
unsafe fn build_fat_masks(patterns: &[[u8; 4]], tag: u64) -> TeddyMasks4 {
    let mut lo = [[0u8; 32]; 4];
    let mut hi = [[0u8; 32]; 4];
    for (bucket, pat) in patterns.iter().enumerate() {
        let lane_off = if bucket < 8 { 0 } else { 16 };
        let bit = 1u8 << (bucket & 7);
        for byte_idx in 0..4 {
            let lo_nib = (pat[byte_idx] & 0x0f) as usize;
            let hi_nib = (pat[byte_idx] >> 4) as usize;
            lo[byte_idx][lane_off + lo_nib] |= bit;
            hi[byte_idx][lane_off + hi_nib] |= bit;
        }
    }
    unsafe {
        TeddyMasks4 {
            masks: [
                MaskPair {
                    lo: _mm256_loadu_si256(lo[0].as_ptr() as *const __m256i),
                    hi: _mm256_loadu_si256(hi[0].as_ptr() as *const __m256i),
                },
                MaskPair {
                    lo: _mm256_loadu_si256(lo[1].as_ptr() as *const __m256i),
                    hi: _mm256_loadu_si256(hi[1].as_ptr() as *const __m256i),
                },
                MaskPair {
                    lo: _mm256_loadu_si256(lo[2].as_ptr() as *const __m256i),
                    hi: _mm256_loadu_si256(hi[2].as_ptr() as *const __m256i),
                },
                MaskPair {
                    lo: _mm256_loadu_si256(lo[3].as_ptr() as *const __m256i),
                    hi: _mm256_loadu_si256(hi[3].as_ptr() as *const __m256i),
                },
            ],
            tag,
        }
    }
}

fn main() {
    if !std::is_x86_feature_detected!("avx2") {
        return;
    }
    let pats = [*b"ABCD", *b"WXYZ", *b"1234", *b"rust"];
    let slim_m = unsafe { build_slim_masks(&pats, 0x41) };
    let fat_m = unsafe {
        build_fat_masks(
            &[
                *b"ABCD", *b"WXYZ", *b"1234", *b"rust", *b"AAAA", *b"BBBB", *b"CCCC", *b"DDDD", *b"EEEE", *b"QWER",
            ],
            0x42,
        )
    };

    let mut hay = vec![b'.'; 256];
    unsafe {
        assert_eq!(slim4_teddy_avx2(&slim_m, hay.as_ptr(), hay.as_ptr().add(hay.len())), None);
        assert_eq!(fat4_teddy_avx2(&fat_m, hay.as_ptr(), hay.as_ptr().add(hay.len())), None);
        assert_eq!(slim2_idempotent_vptest(&slim_m, hay.as_ptr(), hay.len()), hay.len());
    }

    for &(pos, pat_idx) in &[(0usize, 0usize), (17, 1), (32, 2), (33, 3), (34, 0), (35, 1), (63, 2), (96, 3), (129, 0)] {
        hay.fill(b'.');
        hay[pos..pos + 4].copy_from_slice(&pats[pat_idx]);
        let found = unsafe { slim4_teddy_avx2(&slim_m, hay.as_ptr(), hay.as_ptr().add(hay.len())) };
        let f = found.expect("slim4 match");
        assert_eq!(f.pos, pos);
        assert_eq!(f.bit, pat_idx);
        assert_eq!(f.tag, 0x41);
    }

    for &(pos, pat_idx, pat) in &[(0usize, 0usize, *b"ABCD"), (15, 3, *b"rust"), (17, 9, *b"QWER"), (49, 9, *b"QWER")] {
        hay.fill(b'.');
        hay[pos..pos + 4].copy_from_slice(&pat);
        let found = unsafe { fat4_teddy_avx2(&fat_m, hay.as_ptr(), hay.as_ptr().add(hay.len())) };
        let f = found.expect("fat4 match");
        assert_eq!(f.pos, pos);
        assert_eq!(f.bit, pat_idx);
        assert_eq!(f.tag, 0x42);
    }

    hay.fill(b'.');
    hay[70] = b'A';
    let idx = unsafe { slim2_idempotent_vptest(&slim_m, hay.as_ptr(), hay.len()) };
    assert_eq!(idx, 64);
}
