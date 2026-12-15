// RUN: env NANORUST_NO_FALLBACK=1 %rustc --target x86_64-unknown-linux-gnu --edition=2024 -O -C target-feature=+avx2,+fma %backend --emit=obj -o "%t.o" "%s"
// RUN: %llvm-objdump --triple=x86_64-unknown-linux-gnu -d -r --no-show-raw-insn "%t.o" | %FileCheck "%s"
// RUN: env NANORUST_NO_FALLBACK=1 %rustc --edition=2024 -C opt-level=0 -C target-feature=+avx2,+fma %backend -o "%t.o0" "%s"
// RUN: "%t.o0"
// RUN: env NANORUST_NO_FALLBACK=1 %rustc --edition=2024 -C opt-level=3 -C target-feature=+avx2,+fma %backend -o "%t.o3" "%s"
// RUN: "%t.o3"

use std::arch::x86_64::*;
use std::hint::black_box;

// CHECK-LABEL: <u128_div_1e19>:
// CHECK-NOT: __udivti3
// CHECK-NOT: __umodti3
// CHECK: mulq
// CHECK: retq
#[unsafe(no_mangle)]
#[inline(never)]
pub extern "C" fn u128_div_1e19(x: u128, rem_out: &mut u128) -> u128 {
    const D: u128 = 10_000_000_000_000_000_000;
    *rem_out = x % D;
    x / D
}

// CHECK-LABEL: <u128_div_3>:
// CHECK-NOT: __udivti3
// CHECK-NOT: __umodti3
// CHECK: mulq
// CHECK: retq
#[unsafe(no_mangle)]
#[inline(never)]
pub extern "C" fn u128_div_3(x: u128, rem_out: &mut u128) -> u128 {
    *rem_out = x % 3;
    x / 3
}

// CHECK-LABEL: <u128_div_7>:
// CHECK-NOT: __udivti3
// CHECK-NOT: __umodti3
// CHECK: mulq
// CHECK: retq
#[unsafe(no_mangle)]
#[inline(never)]
pub extern "C" fn u128_div_7(x: u128, rem_out: &mut u128) -> u128 {
    *rem_out = x % 7;
    x / 7
}

// CHECK-LABEL: <u128_div_rem_10>:
// CHECK-NOT: __udivti3
// CHECK-NOT: __umodti3
// CHECK: mulq
// CHECK: shrdq
// CHECK: retq
#[unsafe(no_mangle)]
#[inline(never)]
pub extern "C" fn u128_div_rem_10(x: u128, rem_out: &mut u128) -> u128 {
    let q = x / 10;
    *rem_out = x % 10;
    q
}

// CHECK-LABEL: <vex_fmadd256_pd>:
// CHECK-NOT: callq
// CHECK: vfmadd213pd
// CHECK: vzeroupper
// CHECK: retq
#[unsafe(no_mangle)]
#[inline(never)]
#[target_feature(enable = "avx2,fma")]
pub unsafe extern "C" fn vex_fmadd256_pd(a: *const f64, b: *const f64, c: *const f64, out: *mut f64) {
    unsafe {
        let va = _mm256_loadu_pd(a);
        let vb = _mm256_loadu_pd(b);
        let vc = _mm256_loadu_pd(c);
        let r = _mm256_fmadd_pd(va, vb, vc);
        _mm256_storeu_pd(out, r);
    }
}

// CHECK-LABEL: <vex_fmadd256_ps>:
// CHECK-NOT: callq
// CHECK: vfmadd213ps
// CHECK: vzeroupper
// CHECK: retq
#[unsafe(no_mangle)]
#[inline(never)]
#[target_feature(enable = "avx2,fma")]
pub unsafe extern "C" fn vex_fmadd256_ps(a: *const f32, b: *const f32, c: *const f32, out: *mut f32) {
    unsafe {
        let va = _mm256_loadu_ps(a);
        let vb = _mm256_loadu_ps(b);
        let vc = _mm256_loadu_ps(c);
        let r = _mm256_fmadd_ps(va, vb, vc);
        _mm256_storeu_ps(out, r);
    }
}

// CHECK-LABEL: <vex_fmadd_sd>:
// CHECK-NOT: callq
// CHECK: vfmadd213sd
// CHECK: retq
#[unsafe(no_mangle)]
#[inline(never)]
#[target_feature(enable = "avx2,fma")]
pub unsafe extern "C" fn vex_fmadd_sd(a: *const f64, b: *const f64, c: *const f64, out: *mut f64) {
    unsafe {
        let va = _mm_loadu_pd(a);
        let vb = _mm_loadu_pd(b);
        let vc = _mm_loadu_pd(c);
        let r = _mm_fmadd_sd(va, vb, vc);
        _mm_storeu_pd(out, r);
    }
}

// CHECK-LABEL: <vex_fmadd_ss>:
// CHECK-NOT: callq
// CHECK: vfmadd213ss
// CHECK: retq
#[unsafe(no_mangle)]
#[inline(never)]
#[target_feature(enable = "avx2,fma")]
pub unsafe extern "C" fn vex_fmadd_ss(a: *const f32, b: *const f32, c: *const f32, out: *mut f32) {
    unsafe {
        let va = _mm_loadu_ps(a);
        let vb = _mm_loadu_ps(b);
        let vc = _mm_loadu_ps(c);
        let r = _mm_fmadd_ss(va, vb, vc);
        _mm_storeu_ps(out, r);
    }
}

// CHECK-LABEL: <vex_fmsub_fnmadd_scalar>:
// CHECK-NOT: callq
// CHECK: vfmsub213sd
// CHECK: vfnmadd213ss
// CHECK: retq
#[unsafe(no_mangle)]
#[inline(never)]
#[target_feature(enable = "avx2,fma")]
pub unsafe extern "C" fn vex_fmsub_fnmadd_scalar(
    ad: *const f64,
    bd: *const f64,
    cd: *const f64,
    od: *mut f64,
    af: *const f32,
    bf: *const f32,
    cf: *const f32,
    of: *mut f32,
) {
    unsafe {
        let rd = _mm_fmsub_sd(_mm_loadu_pd(ad), _mm_loadu_pd(bd), _mm_loadu_pd(cd));
        _mm_storeu_pd(od, rd);
        let rf = _mm_fnmadd_ss(_mm_loadu_ps(af), _mm_loadu_ps(bf), _mm_loadu_ps(cf));
        _mm_storeu_ps(of, rf);
    }
}

// CHECK-LABEL: <vex_varshifts_256>:
// CHECK-NOT: callq
// CHECK: vpsllvd
// CHECK: vpsrlvd
// CHECK: vpsravd
// CHECK: vpsllvq
// CHECK: vpsrlvq
// CHECK: retq
#[unsafe(no_mangle)]
#[inline(never)]
#[target_feature(enable = "avx2")]
pub unsafe extern "C" fn vex_varshifts_256(a: *const i32, b: *const i32, out: *mut i32) {
    unsafe {
        let va = _mm256_loadu_si256(a as *const __m256i);
        let vb = _mm256_loadu_si256(b as *const __m256i);
        let r0 = _mm256_sllv_epi32(va, vb);
        let r1 = _mm256_srlv_epi32(va, vb);
        let r2 = _mm256_srav_epi32(va, vb);
        let r3 = _mm256_sllv_epi64(va, vb);
        let r4 = _mm256_srlv_epi64(va, vb);
        _mm256_storeu_si256(out as *mut __m256i, r0);
        _mm256_storeu_si256(out.add(8) as *mut __m256i, r1);
        _mm256_storeu_si256(out.add(16) as *mut __m256i, r2);
        _mm256_storeu_si256(out.add(24) as *mut __m256i, r3);
        _mm256_storeu_si256(out.add(32) as *mut __m256i, r4);
    }
}

macro_rules! check_const_div {
    ($d:expr) => {{
        const D: u128 = $d;
        let edges = [
            0u128,
            1,
            2,
            D.saturating_sub(1),
            D,
            D.saturating_add(1),
            D.saturating_mul(2).saturating_sub(1),
            D.saturating_mul(2),
            u64::MAX as u128,
            1u128 << 64,
            (1u128 << 64) + 1,
            (1u128 << 127) - 1,
            1u128 << 127,
            (1u128 << 127) + 1,
            u128::MAX - 1,
            u128::MAX,
        ];
        for &raw in &edges {
            let x = black_box(raw);
            let q = x / D;
            let r = x % D;
            assert!(r < D, "rem >= D for x={x}, D={D}, r={r}");
            assert_eq!(q.checked_mul(D).and_then(|p| p.checked_add(r)), Some(x), "mismatch for x={x}, D={D}");
        }
    }};
}

fn main() {
    check_const_div!(3);
    check_const_div!(5);
    check_const_div!(7);
    check_const_div!(10);
    check_const_div!(12);
    check_const_div!(100);
    check_const_div!(1_000_000_000);
    check_const_div!(10_000_000_000_000_000_000);
    check_const_div!((1u128 << 127) - 1);
    check_const_div!((1u128 << 127) + 1);
    check_const_div!(u128::MAX);

    let mut r = 0u128;
    assert_eq!(u128_div_rem_10(black_box(u128::MAX), &mut r), 34028236692093846346337460743176821145);
    assert_eq!(r, 5);
    assert_eq!(u128_div_1e19(black_box(u128::MAX), &mut r), 34028236692093846346);
    assert_eq!(r, 3374607431768211455);
    assert_eq!(u128_div_3(black_box(u128::MAX), &mut r), u128::MAX / 3);
    assert_eq!(r, 0);
    assert_eq!(u128_div_7(black_box(u128::MAX), &mut r), 48611766702991209066196372490252601636);
    assert_eq!(r, 3);

    if is_x86_feature_detected!("avx2") && is_x86_feature_detected!("fma") {
        unsafe {
            let eps64 = f64::from_bits(0x3cb0_0000_0000_0000);
            let ad = [1.0 + eps64, -2.5, 3.0, 4.0];
            let bd = [1.0 - eps64, 4.0, 7.0, 0.5];
            let cd = [-1.0, 1.5, 0.5, -2.0];
            let mut od = [0.0f64; 4];
            vex_fmadd256_pd(ad.as_ptr(), bd.as_ptr(), cd.as_ptr(), od.as_mut_ptr());
            assert_eq!(od[0], -(eps64 * eps64));
            assert_eq!(od[1], -8.5);
            assert_eq!(od[2], 21.5);
            assert_eq!(od[3], 0.0);

            let eps32 = f32::from_bits(0x3400_0000);
            let af = [1.0 + eps32, 2.0, 3.0, 4.0, 5.0, 6.0, 7.0, 8.0];
            let bf = [1.0 - eps32, 2.0, 2.0, 2.0, 2.0, 2.0, 2.0, 2.0];
            let cf = [-1.0, 0.5, 0.5, 0.5, 0.5, 0.5, 0.5, 0.5];
            let mut of = [0.0f32; 8];
            vex_fmadd256_ps(af.as_ptr(), bf.as_ptr(), cf.as_ptr(), of.as_mut_ptr());
            assert_eq!(of[0], -(eps32 * eps32));
            assert_eq!(of[1], 4.5);
            assert_eq!(of[7], 16.5);

            let mut sd_out = [0.0f64; 2];
            vex_fmadd_sd([1.0 + eps64, 99.0].as_ptr(), [1.0 - eps64, 0.0].as_ptr(), [-1.0, 0.0].as_ptr(), sd_out.as_mut_ptr());
            assert_eq!(sd_out[0], -(eps64 * eps64));
            assert_eq!(sd_out[1], 99.0);

            let mut ss_out = [0.0f32; 4];
            vex_fmadd_ss(
                [1.0 + eps32, 11.0, 22.0, 33.0].as_ptr(),
                [1.0 - eps32, 0.0, 0.0, 0.0].as_ptr(),
                [-1.0, 0.0, 0.0, 0.0].as_ptr(),
                ss_out.as_mut_ptr(),
            );
            assert_eq!(ss_out[0], -(eps32 * eps32));
            assert_eq!(ss_out[1..], [11.0, 22.0, 33.0]);

            vex_fmsub_fnmadd_scalar(
                [3.0, 77.0].as_ptr(),
                [5.0, 0.0].as_ptr(),
                [2.0, 0.0].as_ptr(),
                sd_out.as_mut_ptr(),
                [4.0, 3.0, 2.0, 1.0].as_ptr(),
                [5.0, 0.0, 0.0, 0.0].as_ptr(),
                [25.0, 0.0, 0.0, 0.0].as_ptr(),
                ss_out.as_mut_ptr(),
            );
            assert_eq!(sd_out, [13.0, 77.0]);
            assert_eq!(ss_out, [5.0, 3.0, 2.0, 1.0]);

            let va = [32i32, 16, 8, 4, -8, 32, 16, -16];
            let vb = [2i32, 0, 1, 2, 1, 3, 1, 2];
            let mut vout = [0i32; 40];
            vex_varshifts_256(va.as_ptr(), vb.as_ptr(), vout.as_mut_ptr());
            assert_eq!(vout[0], 32 << 2);
            assert_eq!(vout[7], (-16i32) << 2);
            assert_eq!(vout[15] as u32, (-16i32 as u32) >> 2);
            assert_eq!(vout[23], (-16i32) >> 2);
        }
    }
}
