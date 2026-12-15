// RUN: env NANORUST_NO_FALLBACK=1 %rustc --target x86_64-unknown-linux-gnu --edition=2024 --crate-type=lib -O -C target-feature=-cmpxchg16b --cfg=check_nocx16 %backend --emit=obj -o "%t.nocx16.o" "%s"
// RUN: %llvm-objdump --triple=x86_64-unknown-linux-gnu -d -r --no-show-raw-insn "%t.nocx16.o" | %FileCheck "%s" --check-prefix=NOCX16
// RUN: env NANORUST_NO_FALLBACK=1 %rustc --target x86_64-unknown-linux-gnu --edition=2024 --crate-type=lib -O -C target-feature=+cmpxchg16b --cfg=check_cx16 %backend --emit=obj -o "%t.cx16.o" "%s"
// RUN: %llvm-objdump --triple=x86_64-unknown-linux-gnu -d -r --no-show-raw-insn "%t.cx16.o" | %FileCheck "%s" --check-prefix=CX16
// RUN: env NANORUST_NO_FALLBACK=1 %rustc --edition=2024 -C opt-level=0 %backend -o "%t.o0" "%s"
// RUN: "%t.o0"
// RUN: env NANORUST_NO_FALLBACK=1 %rustc --edition=2024 -C opt-level=2 %backend -o "%t.o2" "%s"
// RUN: "%t.o2"

#![allow(internal_features)]
#![cfg_attr(any(check_nocx16, check_cx16), feature(core_intrinsics))]

#[cfg(not(any(check_nocx16, check_cx16)))]
use core::arch::x86_64::*;

#[cfg(any(check_nocx16, check_cx16))]
// NOCX16-LABEL: <t_atomic_cas_128>:
// NOCX16-NOT: cmpxchg16b
// NOCX16: __atomic_compare_exchange_16
// CX16-LABEL: <t_atomic_cas_128>:
// CX16: cmpxchg16b
#[unsafe(no_mangle)]
pub unsafe fn t_atomic_cas_128(p: *mut u128, old: u128, new: u128) -> (u128, bool) {
    unsafe {
        core::intrinsics::atomic_cxchg::<
            u128,
            { core::intrinsics::AtomicOrdering::SeqCst },
            { core::intrinsics::AtomicOrdering::Acquire },
        >(p, old, new)
    }
}

#[cfg(any(check_nocx16, check_cx16))]
// NOCX16-LABEL: <t_atomic_load_128>:
// NOCX16-NOT: cmpxchg16b
// NOCX16: __atomic_load_16
// CX16-LABEL: <t_atomic_load_128>:
// CX16: cmpxchg16b
#[unsafe(no_mangle)]
pub unsafe fn t_atomic_load_128(p: *const u128) -> u128 {
    unsafe { core::intrinsics::atomic_load::<u128, { core::intrinsics::AtomicOrdering::SeqCst }, false>(p) }
}

// NOCX16-LABEL: <t_f32_sqrt>:
// NOCX16-NOT: sqrtf
// NOCX16: sqrtss
// NOCX16: retq
#[unsafe(no_mangle)]
pub fn t_f32_sqrt(x: f32) -> f32 {
    x.sqrt()
}

// NOCX16-LABEL: <t_f64_sqrt>:
// NOCX16-NOT: callq
// NOCX16: sqrtsd
// NOCX16: retq
#[unsafe(no_mangle)]
pub fn t_f64_sqrt(x: f64) -> f64 {
    x.sqrt()
}

#[repr(align(16384))]
pub struct BigAligned(#[allow(dead_code)] [u8; 64]);

// NOCX16-LABEL: <t_realign_16k>:
// NOCX16: andq $-0x4000,
// NOCX16: subq $0x1000, %rsp
// NOCX16: movq $0x0, (%rsp)
#[unsafe(no_mangle)]
#[inline(never)]
pub fn t_realign_16k(seed: u8) -> usize {
    let mut buf = BigAligned([seed; 64]);
    core::hint::black_box(&mut buf);
    (&buf as *const BigAligned as usize) & 16383
}

#[cfg(not(any(check_nocx16, check_cx16)))]
fn main() {
    assert_eq!(t_f32_sqrt(9.0), 3.0);
    assert_eq!(t_f64_sqrt(25.0), 5.0);
    assert_eq!(t_realign_16k(7), 0);
    unsafe {
        let a = _mm_setr_ps(1.0, 4.0, f32::NAN, -0.0);
        let b = _mm_setr_ps(2.0, 3.0, 5.0, 0.0);
        let mut out = [0.0f32; 4];
        _mm_storeu_ps(out.as_mut_ptr(), _mm_min_ps(a, b));
        assert_eq!(out[0], 1.0);
        assert_eq!(out[1], 3.0);
        assert_eq!(out[2], 5.0);
        assert_eq!(out[3].to_bits(), 0.0f32.to_bits());
        _mm_storeu_ps(out.as_mut_ptr(), _mm_max_ps(a, b));
        assert_eq!(out[0], 2.0);
        assert_eq!(out[1], 4.0);
        assert_eq!(out[2], 5.0);
        assert_eq!(out[3].to_bits(), 0.0f32.to_bits());

        _mm_storeu_ps(out.as_mut_ptr(), _mm_min_ss(a, b));
        assert_eq!(out[0], 1.0);
        assert_eq!(out[1], 4.0);
        assert!(out[2].is_nan());
        _mm_storeu_ps(out.as_mut_ptr(), _mm_max_ss(a, b));
        assert_eq!(out[0], 2.0);
        assert_eq!(out[1], 4.0);

        let ad = _mm_setr_pd(1.0, f64::NAN);
        let bd = _mm_setr_pd(2.0, 7.0);
        let mut outd = [0.0f64; 2];
        _mm_storeu_pd(outd.as_mut_ptr(), _mm_min_pd(ad, bd));
        assert_eq!(outd[0], 1.0);
        assert_eq!(outd[1], 7.0);
        _mm_storeu_pd(outd.as_mut_ptr(), _mm_max_pd(ad, bd));
        assert_eq!(outd[0], 2.0);
        assert_eq!(outd[1], 7.0);
        _mm_storeu_pd(outd.as_mut_ptr(), _mm_min_sd(ad, bd));
        assert_eq!(outd[0], 1.0);
        assert!(outd[1].is_nan());
        _mm_storeu_pd(outd.as_mut_ptr(), _mm_max_sd(ad, bd));
        assert_eq!(outd[0], 2.0);
        assert!(outd[1].is_nan());

        let cmpss = _mm_cmplt_ss(_mm_setr_ps(1.0, 9.0, 8.0, 7.0), _mm_setr_ps(2.0, 0.0, 0.0, 0.0));
        let mut cmpss_bits = [0u32; 4];
        _mm_storeu_ps(cmpss_bits.as_mut_ptr() as *mut f32, cmpss);
        assert_eq!(cmpss_bits[0], 0xffff_ffff);
        assert_eq!(f32::from_bits(cmpss_bits[1]), 9.0);
        assert_eq!(f32::from_bits(cmpss_bits[2]), 8.0);
        assert_eq!(f32::from_bits(cmpss_bits[3]), 7.0);

        let cmpsd = _mm_cmpeq_sd(_mm_setr_pd(3.0, 42.0), _mm_setr_pd(3.0, 0.0));
        let mut cmpsd_bits = [0u64; 2];
        _mm_storeu_pd(cmpsd_bits.as_mut_ptr() as *mut f64, cmpsd);
        assert_eq!(cmpsd_bits[0], 0xffff_ffff_ffff_ffff);
        assert_eq!(f64::from_bits(cmpsd_bits[1]), 42.0);

        let one = _mm_set_sd(1.0);
        let two = _mm_set_sd(2.0);
        let nan = _mm_set_sd(f64::NAN);
        assert_eq!(_mm_comieq_sd(one, one), 1);
        assert_eq!(_mm_comieq_sd(one, nan), 0);
        assert_eq!(_mm_comineq_sd(one, one), 0);
        assert_eq!(_mm_comineq_sd(one, two), 1);
        assert_eq!(_mm_comineq_sd(one, nan), 1);
        assert_eq!(_mm_comilt_sd(one, two), 1);
        assert_eq!(_mm_comilt_sd(one, nan), 0);
        assert_eq!(_mm_ucomieq_sd(one, one), 1);
        assert_eq!(_mm_ucomineq_sd(one, nan), 1);
        assert_eq!(_mm_ucomige_sd(two, one), 1);

        assert_eq!(_mm_cvtsd_si32(_mm_set_sd(2.5)), 2);
        assert_eq!(_mm_cvtsd_si32(_mm_set_sd(3.5)), 4);
        assert_eq!(_mm_cvtsd_si32(nan), i32::MIN);
        assert_eq!(_mm_cvttsd_si64(_mm_set_sd(-1234567890123.9)), -1234567890123);
        assert_eq!(_mm_cvttsd_si64(nan), i64::MIN);
        assert_eq!(_mm_cvttsd_si64(_mm_set_sd(9223372036854775808.0)), i64::MIN);

        let cvt = _mm_cvttpd_epi32(_mm_setr_pd(42.9, f64::NAN));
        let mut lanes = [0i32; 4];
        _mm_storeu_si128(lanes.as_mut_ptr() as *mut __m128i, cvt);
        assert_eq!(lanes, [42, i32::MIN, 0, 0]);
    }
}
