// RUN: env NANORUST_NO_FALLBACK=1 NANORUST_BACKEND_THREADS=1 %rustc --edition=2024 -C opt-level=3 -C panic=abort %backend --emit=obj -o "%t.t1.o" "%s"
// RUN: env NANORUST_NO_FALLBACK=1 NANORUST_BACKEND_THREADS=4 %rustc --edition=2024 -C opt-level=3 -C panic=abort %backend --emit=obj -o "%t.t4.o" "%s"
// RUN: cmp "%t.t1.o" "%t.t4.o"
// RUN: %llvm-objdump --disassemble --demangle --no-show-raw-insn "%t.t1.o" | %FileCheck "%s"
// RUN: env NANORUST_NO_FALLBACK=1 %rustc --edition=2024 -C opt-level=0 %backend -o "%t.o0" "%s"
// RUN: "%t.o0"
// RUN: env NANORUST_NO_FALLBACK=1 %rustc --edition=2024 -C opt-level=3 %backend -o "%t.o3" "%s"
// RUN: "%t.o3"

use std::hint::black_box;

#[cfg(target_arch = "x86_64")]
mod x86_cascade {
    use core::arch::x86_64::{
        __m128i, __m256i, _mm_shuffle_epi8, _mm256_and_si256, _mm256_cmpeq_epi8,
        _mm256_loadu_si256, _mm256_movemask_epi8, _mm256_or_si256, _mm256_set1_epi8,
        _mm256_shuffle_epi8, _mm256_srli_epi16,
    };

    pub trait SimdVec: Copy {
        const BYTES: usize;
        unsafe fn splat(b: u8) -> Self;
        unsafe fn loadu(ptr: *const u8) -> Self;
        unsafe fn cmpeq(self, other: Self) -> Self;
        unsafe fn or(self, other: Self) -> Self;
        unsafe fn and(self, other: Self) -> Self;
        unsafe fn movemask(self) -> u32;
        unsafe fn shuffle(self, idx: Self) -> Self;
        unsafe fn shr4(self) -> Self;
    }

    impl SimdVec for __m256i {
        const BYTES: usize = 32;

        #[inline]
        #[target_feature(enable = "avx2")]
        unsafe fn splat(b: u8) -> Self {
            _mm256_set1_epi8(b as i8)
        }

        #[inline]
        #[target_feature(enable = "avx2")]
        unsafe fn loadu(ptr: *const u8) -> Self {
            unsafe { _mm256_loadu_si256(ptr.cast::<__m256i>()) }
        }

        #[inline]
        #[target_feature(enable = "avx2")]
        unsafe fn cmpeq(self, other: Self) -> Self {
            _mm256_cmpeq_epi8(self, other)
        }

        #[inline]
        #[target_feature(enable = "avx2")]
        unsafe fn or(self, other: Self) -> Self {
            _mm256_or_si256(self, other)
        }

        #[inline]
        #[target_feature(enable = "avx2")]
        unsafe fn and(self, other: Self) -> Self {
            _mm256_and_si256(self, other)
        }

        #[inline]
        #[target_feature(enable = "avx2")]
        unsafe fn movemask(self) -> u32 {
            _mm256_movemask_epi8(self) as u32
        }

        #[inline]
        #[target_feature(enable = "avx2")]
        unsafe fn shuffle(self, idx: Self) -> Self {
            _mm256_shuffle_epi8(self, idx)
        }

        #[inline]
        #[target_feature(enable = "avx2")]
        unsafe fn shr4(self) -> Self {
            _mm256_srli_epi16::<4>(self)
        }
    }

    #[inline(always)]
    unsafe fn generic_scan_inner<V: SimdVec>(haystack: &[u8], n1: u8, n2: u8) -> usize {
        unsafe {
            let v1 = V::splat(n1);
            let v2 = V::splat(n2);
            let mut ptr = haystack.as_ptr();
            let end = ptr.add(haystack.len());
            let mut off = 0usize;
            while ptr.add(V::BYTES * 2) <= end {
                let c0 = V::loadu(ptr);
                let c1 = V::loadu(ptr.add(V::BYTES));
                let m0 = c0.cmpeq(v1).or(c0.cmpeq(v2));
                let m1 = c1.cmpeq(v1).or(c1.cmpeq(v2));
                let any = m0.or(m1).movemask();
                if any != 0 {
                    let b0 = m0.movemask();
                    if b0 != 0 {
                        return off + b0.trailing_zeros() as usize;
                    }
                    return off + V::BYTES + m1.movemask().trailing_zeros() as usize;
                }
                ptr = ptr.add(V::BYTES * 2);
                off += V::BYTES * 2;
            }
            while ptr < end {
                let b = *ptr;
                if b == n1 || b == n2 {
                    return off;
                }
                ptr = ptr.add(1);
                off += 1;
            }
            haystack.len()
        }
    }

    #[inline(always)]
    unsafe fn generic_scan_outer<V: SimdVec>(haystack: &[u8], n1: u8, n2: u8) -> usize {
        unsafe { generic_scan_inner::<V>(haystack, n1, n2) }
    }

    #[inline(always)]
    unsafe fn generic_teddy_step<V: SimdVec>(
        haystack: &[u8],
        lo_mask: V,
        hi_mask: V,
    ) -> u32 {
        unsafe {
            let mut ptr = haystack.as_ptr();
            let end = ptr.add(haystack.len());
            let mask_0f = V::splat(0x0f);
            let mut hits = 0u32;
            while ptr.add(V::BYTES) <= end {
                let chunk = V::loadu(ptr);
                let lo = chunk.and(mask_0f);
                let hi = chunk.shr4().and(mask_0f);
                let res = lo_mask.shuffle(lo).and(hi_mask.shuffle(hi));
                hits = hits.wrapping_add(res.movemask().count_ones());
                ptr = ptr.add(V::BYTES);
            }
            hits
        }
    }

    #[inline]
    #[target_feature(enable = "ssse3")]
    unsafe fn ssse3_shuffle_leaf(a: __m128i, b: __m128i) -> __m128i {
        _mm_shuffle_epi8(a, b)
    }

    // CHECK-LABEL: <c40_01_avx2_cascade_scan>:
    // CHECK-NOT: call{{q?}} {{.*}}_mm256_
    // CHECK: ret
    #[unsafe(no_mangle)]
    #[inline(never)]
    #[target_feature(enable = "avx2")]
    pub unsafe fn c40_01_avx2_cascade_scan(haystack: &[u8], n1: u8, n2: u8) -> usize {
        unsafe { generic_scan_outer::<__m256i>(haystack, n1, n2) }
    }

    // CHECK-LABEL: <c40_02_avx2_teddy_cascade>:
    // CHECK-NOT: call{{q?}} {{.*}}_mm256_
    // CHECK-NOT: call{{q?}} {{.*}}_mm_shuffle_epi8
    // CHECK: ret
    #[unsafe(no_mangle)]
    #[inline(never)]
    #[target_feature(enable = "avx2")]
    pub unsafe fn c40_02_avx2_teddy_cascade(haystack: &[u8], lo: &[u8; 32], hi: &[u8; 32]) -> u32 {
        unsafe {
            let lo_v = _mm256_loadu_si256(lo.as_ptr().cast::<__m256i>());
            let hi_v = _mm256_loadu_si256(hi.as_ptr().cast::<__m256i>());
            let s0 = core::ptr::read_unaligned(lo.as_ptr().cast::<__m128i>());
            let s1 = core::ptr::read_unaligned(hi.as_ptr().cast::<__m128i>());
            let shuf = ssse3_shuffle_leaf(s0, s1);
            let mut out = [0u8; 16];
            core::ptr::write_unaligned(out.as_mut_ptr().cast::<__m128i>(), shuf);
            generic_teddy_step::<__m256i>(haystack, lo_v, hi_v).wrapping_add(u32::from(out[0]))
        }
    }
}

#[cfg(not(target_arch = "x86_64"))]
mod x86_cascade {
    #[unsafe(no_mangle)]
    #[inline(never)]
    pub unsafe fn c40_01_avx2_cascade_scan(haystack: &[u8], n1: u8, n2: u8) -> usize {
        haystack.iter().position(|&b| b == n1 || b == n2).unwrap_or(haystack.len())
    }

    #[unsafe(no_mangle)]
    #[inline(never)]
    pub unsafe fn c40_02_avx2_teddy_cascade(haystack: &[u8], lo: &[u8; 32], hi: &[u8; 32]) -> u32 {
        let mut hits = 0u32;
        for &b in haystack {
            let l = lo[(b & 0x0f) as usize];
            let h = hi[((b >> 4) & 0x0f) as usize];
            if (l & h) & 0x80 != 0 {
                hits += 1;
            }
        }
        hits
    }
}

#[unsafe(no_mangle)]
#[inline(never)]
pub fn c40_03_slab_passes_pipeline(src: &[u64], dst: &mut [u64], factor: u64) -> u64 {
    let n = src.len().min(dst.len());
    let mut acc = 0u64;
    let mut tmp = [0u64; 4];
    tmp[0] = factor.wrapping_add(1);
    tmp[1] = factor.wrapping_mul(3);
    tmp[2] = factor ^ 0x55aa;
    tmp[3] = 0;
    let mut i = 0usize;
    while i < n {
        let inv = tmp[0].wrapping_add(tmp[1]);
        let v0 = src[i];
        let v1 = src[i];
        let s = v0.wrapping_add(v1).wrapping_add(inv);
        if i == 0 {
            tmp[2] = s;
        }
        let d = s ^ tmp[2];
        dst[i] = d;
        tmp[3] = d;
        acc = acc.wrapping_add(d);
        i += 1;
    }
    acc.wrapping_add(tmp[3])
}

fn main() {
    let mut hay = vec![b'a'; 192];
    hay[137] = b'Z';
    let mut lo = [0u8; 32];
    let mut hi = [0u8; 32];
    let z = b'Z';
    lo[(z & 0x0f) as usize] = 0x80;
    lo[16 + (z & 0x0f) as usize] = 0x80;
    hi[((z >> 4) & 0x0f) as usize] = 0x80;
    hi[16 + ((z >> 4) & 0x0f) as usize] = 0x80;

    #[cfg(target_arch = "x86_64")]
    {
        if std::is_x86_feature_detected!("avx2") {
            let pos = unsafe { x86_cascade::c40_01_avx2_cascade_scan(black_box(&hay), b'X', b'Z') };
            assert_eq!(pos, 137);
            let miss = unsafe { x86_cascade::c40_01_avx2_cascade_scan(black_box(&hay), b'X', b'Y') };
            assert_eq!(miss, 192);
            let hits = unsafe { x86_cascade::c40_02_avx2_teddy_cascade(black_box(&hay), black_box(&lo), black_box(&hi)) };
            assert_eq!(hits, 1);
        }
    }

    let src: Vec<u64> = (1..=64).map(|x| x * 17 + 3).collect();
    let mut dst = vec![0u64; 64];
    let res = c40_03_slab_passes_pipeline(black_box(&src), black_box(&mut dst), black_box(11));
    let mut ref_acc = 0u64;
    let inv = 12u64.wrapping_add(33);
    let mut t2 = 11u64 ^ 0x55aa;
    let mut t3 = 0u64;
    for (i, &v) in src.iter().enumerate() {
        let s = v.wrapping_add(v).wrapping_add(inv);
        if i == 0 {
            t2 = s;
        }
        let d = s ^ t2;
        assert_eq!(dst[i], d);
        t3 = d;
        ref_acc = ref_acc.wrapping_add(d);
    }
    assert_eq!(res, ref_acc.wrapping_add(t3));
}
