// UNSUPPORTED: darwin
// RUN: env NANORUST_NO_FALLBACK=1 NANORUST_DUMP_IR="%t.nir1" %rustc --target x86_64-unknown-linux-gnu --edition=2024 -C opt-level=3 %backend --emit=obj -o "%t.o1" "%s"
// RUN: env NANORUST_NO_FALLBACK=1 NANORUST_DUMP_IR="%t.nir2" %rustc --target x86_64-unknown-linux-gnu --edition=2024 -C opt-level=3 %backend --emit=obj -o "%t.o2" "%s"
// RUN: python3 -c "import glob, hashlib, sys; a=open(sys.argv[1],'rb').read(); b=open(sys.argv[2],'rb').read(); assert a == b, 'MIR->NIR object determinism failed'; n1=sorted(glob.glob(sys.argv[3]+'/*.nir')); n2=sorted(glob.glob(sys.argv[4]+'/*.nir')); assert n1 and len(n1)==len(n2); [assert_eq for x,y in zip(n1,n2) for assert_eq in [None] if open(x,'rb').read()==open(y,'rb').read() or (_ for _ in ()).throw(AssertionError('NIR mismatch'))]" "%t.o1" "%t.o2" "%t.nir1" "%t.nir2"
// RUN: python3 -c "import glob, sys; nir='\n'.join(open(p).read() for p in sorted(glob.glob(sys.argv[1]+'/*.nir'))); assert 'vunpack_lo.i8x16' in nir and 'vunpack_hi.i8x16' in nir and 'x86.pshufb' in nir and 'vshr_u.i16x8' in nir and 'vcmpeq.i8x16' in nir and 'movemask.i8x16' in nir and 'extract_lane.i64x2' in nir, 'missing vector NIR ops'" "%t.nir1"
// RUN: python3 -c "import os, sys; d=os.path.dirname(sys.argv[1].split('=',1)[1]); shim=sys.argv[2]+'.shim'; os.makedirs(shim, exist_ok=True); dst=os.path.join(shim,'ld.mold'); os.path.exists(dst) or os.symlink(os.path.join(d,'nanorust-ld'), dst)" %backend "%t"
// RUN: env NANORUST_NO_FALLBACK=1 NANORUST_LD_INCREMENTAL=0 %rustc --edition=2024 -C opt-level=3 %backend -Clinker-features=-lld -Clink-arg=-fuse-ld=mold -Clink-arg=-B"%t.shim" -Clink-arg=-Wl,--threads=1 -Clink-arg=-Wl,--icf=safe -o "%t.t1" "%s"
// RUN: env NANORUST_NO_FALLBACK=1 NANORUST_LD_INCREMENTAL=0 %rustc --edition=2024 -C opt-level=3 %backend -Clinker-features=-lld -Clink-arg=-fuse-ld=mold -Clink-arg=-B"%t.shim" -Clink-arg=-Wl,--threads=4 -Clink-arg=-Wl,--icf=safe -o "%t.t4" "%s"
// RUN: python3 -c "import sys; assert open(sys.argv[1],'rb').read() == open(sys.argv[2],'rb').read(), 'T=1 vs T=4 linked ELF determinism failed'" "%t.t1" "%t.t4"
// RUN: "%t.t4" | %FileCheck "%s"

// CHECK: avx2_ok=true
// CHECK: icf_merge_ok=true

use std::arch::x86_64::*;

#[unsafe(no_mangle)]
#[inline(never)]
#[target_feature(enable = "avx2")]
pub unsafe fn c40_avx2_kernel(
    a_ptr: *const u8,
    b_ptr: *const u8,
    c128_ptr: *const u8,
) -> (i32, i64) {
    unsafe {
        let a = _mm256_loadu_si256(a_ptr as *const __m256i);
        let b = _mm256_loadu_si256(b_ptr as *const __m256i);
        let mask_0f = _mm256_set1_epi8(0x0f);
        let lo = _mm256_and_si256(a, mask_0f);
        let hi = _mm256_and_si256(_mm256_srli_epi16::<4>(a), mask_0f);
        let s0 = _mm256_shuffle_epi8(b, lo);
        let s1 = _mm256_shuffle_epi8(b, hi);
        let al = _mm256_alignr_epi8::<3>(s0, s1);
        let p2 = _mm256_permute2x128_si256::<0x21>(al, s0);
        let ulo = _mm256_unpacklo_epi8(p2, s1);
        let uhi = _mm256_unpackhi_epi8(p2, s1);
        let comb = _mm256_or_si256(ulo, uhi);
        let bcast = _mm256_broadcastsi128_si256(_mm_loadu_si128(c128_ptr as *const __m128i));
        let signed = _mm256_sign_epi8(comb, bcast);
        let hr = _mm256_mulhrs_epi16(signed, b);
        let p4 = _mm256_permute4x64_epi64::<0x4e>(hr);
        let eq = _mm256_cmpeq_epi8(p4, _mm256_set1_epi8(0));
        let mask = _mm256_movemask_epi8(eq);
        let lane = _mm256_extract_epi64::<2>(p4);
        (mask, lane)
    }
}

#[unsafe(no_mangle)]
#[inline(never)]
#[target_feature(enable = "ssse3")]
pub unsafe fn c40_ssse3_kernel(a: __m128i, b: __m128i, mask: __m128i) -> i32 {
    let s = _mm_shuffle_epi8(a, mask);
    let al = _mm_alignr_epi8::<5>(s, b);
    _mm_movemask_epi8(al)
}

#[inline(never)]
fn icf_dup_a(x: u64) -> u64 {
    let s = "c40_shared_rodata_tail_string_alpha";
    x.wrapping_mul(31).wrapping_add(s.len() as u64)
}

#[inline(never)]
fn icf_dup_b(x: u64) -> u64 {
    let s = "tail_string_alpha";
    x.wrapping_mul(31).wrapping_add(s.len() as u64 + 18)
}

#[inline(never)]
fn slot_plan_stress(seed: u64) -> u64 {
    let mut a = [seed; 16];
    let mut b = [seed.wrapping_add(1); 16];
    let mut acc = 0u64;
    for i in 0..16 {
        a[i] = a[i].wrapping_add(i as u64);
        b[i] = b[i].wrapping_add(a[i]);
        acc = acc.wrapping_add(b[i]);
    }
    let c = a;
    let d = b;
    acc.wrapping_add(c[7]).wrapping_add(d[11])
}

fn main() {
    let mut a = [0u8; 32];
    let mut b = [0u8; 32];
    let mut c128 = [0u8; 16];
    for i in 0..32 {
        a[i] = (i as u8).wrapping_mul(19).wrapping_add(5);
        b[i] = (i as u8).wrapping_mul(37).wrapping_add(11);
    }
    for i in 0..16 {
        c128[i] = if i % 3 == 0 { 0 } else if i % 2 == 0 { 1 } else { 0xff };
    }
    let avx2_ok = if is_x86_feature_detected!("avx2") {
        let (m1, l1) = unsafe { c40_avx2_kernel(a.as_ptr(), b.as_ptr(), c128.as_ptr()) };
        let (m2, l2) = unsafe { c40_avx2_kernel(a.as_ptr(), b.as_ptr(), c128.as_ptr()) };
        let sm = unsafe {
            let va = _mm_loadu_si128(a.as_ptr() as *const __m128i);
            let vb = _mm_loadu_si128(b.as_ptr() as *const __m128i);
            let vm = _mm_loadu_si128(c128.as_ptr() as *const __m128i);
            c40_ssse3_kernel(va, vb, vm)
        };
        m1 == m2 && l1 == l2 && (sm != 0 || m1 != 0 || l1 != 0)
    } else {
        true
    };
    let v_a = icf_dup_a(slot_plan_stress(7));
    let v_b = icf_dup_b(slot_plan_stress(7));
    println!("avx2_ok={avx2_ok}");
    println!("icf_merge_ok={}", v_a == v_b);
}
