// RUN: env NANORUST_NO_FALLBACK=1 %rustc --target x86_64-unknown-linux-gnu --edition=2024 --crate-type=lib -C opt-level=3 -C target-feature=+sse4.1,+avx2,+popcnt %backend --emit=obj -o "%t.o" "%s"
// RUN: %llvm-objdump --triple=x86_64-unknown-linux-gnu -d -r --no-show-raw-insn "%t.o" | %FileCheck "%s" --check-prefix=ASM
// RUN: %llvm-objdump -t "%t.o" | %FileCheck "%s" --check-prefix=SYM
// RUN: readelf -SW "%t.o" | %FileCheck "%s" --check-prefix=SEC
// RUN: %llvm-objdump --dwarf=frames "%t.o" | %FileCheck "%s" --check-prefix=EH
// RUN: env NANORUST_NO_FALLBACK=1 %rustc --edition=2024 -C opt-level=0 %backend -o "%t.o0" "%s"
// RUN: "%t.o0"
// RUN: env NANORUST_NO_FALLBACK=1 %rustc --edition=2024 -C opt-level=3 %backend -o "%t.o3" "%s"
// RUN: "%t.o3"

#![allow(dead_code)]

use core::arch::x86_64::*;

#[link(name = "m")]
unsafe extern "C" {
    fn fesetround(round: i32) -> i32;
}

// SYM-NOT: roundeven
// SYM-NOT: __nanorust_x86_

// SEC: .rodata.ISSUE61_STATIC_2M PROGBITS {{[0-9a-f]+}} {{[0-9a-f]+}} {{[0-9a-f]+}} 00 A 0 0 2097152

#[repr(align(131072))]
pub struct Align128K(pub [u8; 64]);

#[repr(align(262144))]
pub struct Align256K(pub [u8; 64]);

#[repr(align(1048576))]
pub struct Align1M(pub [u8; 64]);

#[repr(align(2097152))]
pub struct Align2M(pub [u8; 64]);

#[unsafe(no_mangle)]
pub static ISSUE61_STATIC_2M: Align2M = Align2M([0x5a; 64]);

// EH: DW_CFA_def_cfa: {{(R11|reg11)}} +1966
// EH: DW_CFA_def_cfa_register: {{(RSP|reg7)}}
// EH: CFA={{(R11|reg11)}}+1966
// EH: CFA={{(RSP|reg7)}}+1966

// ASM-LABEL: <frameless_probe_196k>:
// ASM: leaq -0x30000(%rsp), %r11
// ASM: subq $0x1000, %rsp
// ASM: movq $0x0, (%rsp)
// ASM: cmpq %r11, %rsp
// ASM: jne
#[inline(never)]
#[unsafe(no_mangle)]
pub fn frameless_probe_196k(i: usize, v: u8) -> u8 {
    let mut buf = [0u8; 196608];
    buf[i & 0x1ffff] = v;
    core::hint::black_box(&buf)[i & 0x1ffff]
}

#[inline(never)]
#[unsafe(no_mangle)]
pub fn stack_align_128k() -> u64 {
    let mut b = Align128K([1; 64]);
    let p = core::hint::black_box(&mut b as *mut Align128K as u64);
    p & (131072 - 1)
}

#[inline(never)]
#[unsafe(no_mangle)]
pub fn stack_align_1m() -> u64 {
    let mut b = Align1M([3; 64]);
    let p = core::hint::black_box(&mut b as *mut Align1M as u64);
    p & (1048576 - 1)
}

#[inline(never)]
#[unsafe(no_mangle)]
pub fn stack_align_256k() -> u64 {
    let mut b = Align256K([2; 64]);
    let p = core::hint::black_box(&mut b as *mut Align256K as u64);
    p & (262144 - 1)
}

#[inline(never)]
#[unsafe(no_mangle)]
pub fn stack_align_2m() -> u64 {
    let mut b = Align2M([4; 64]);
    let p = core::hint::black_box(&mut b as *mut Align2M as u64);
    p & (2097152 - 1)
}

// ASM-LABEL: <t_bt_branch>:
// ASM: btq
// ASM: jb
#[inline(never)]
#[unsafe(no_mangle)]
pub fn t_bt_branch(x: u64, b: u32) -> u64 {
    if ((x >> (b & 63)) & 1) != 0 {
        core::hint::black_box(111)
    } else {
        core::hint::black_box(222)
    }
}

// ASM-LABEL: <t_bt_of_u8>:
// ASM: btl
// ASM: setb
// ASM: retq
#[inline(never)]
#[unsafe(no_mangle)]
pub fn t_bt_of_u8(x: u8, b: u8) -> bool {
    ((x >> (b & 7)) & 1) != 0
}

// ASM-LABEL: <t_bt_select>:
// ASM: btq
// ASM: cmovbq
// ASM: retq
#[inline(never)]
#[unsafe(no_mangle)]
pub fn t_bt_select(x: u64, b: u32, a: u64, c: u64) -> u64 {
    if ((x >> (b & 63)) & 1) != 0 { a } else { c }
}

// ASM-LABEL: <t_bt_u8_ret>:
// ASM: btq
// ASM: setb
// ASM: retq
#[inline(never)]
#[unsafe(no_mangle)]
pub fn t_bt_u8_ret(x: u64, b: u32) -> u8 {
    ((x >> (b & 63)) & 1) as u8
}

// ASM-LABEL: <t_cvtpd_epi32>:
// ASM-NOT: callq
// ASM: cvtpd2dq %xmm0, %xmm0
// ASM: retq
#[inline(never)]
#[unsafe(no_mangle)]
pub fn t_cvtpd_epi32(a: __m128d) -> __m128i {
    unsafe { _mm_cvtpd_epi32(a) }
}

// ASM-LABEL: <t_cvtps_epi32>:
// ASM-NOT: callq
// ASM: cvtps2dq %xmm0, %xmm0
// ASM: retq
#[inline(never)]
#[unsafe(no_mangle)]
pub fn t_cvtps_epi32(a: __m128) -> __m128i {
    unsafe { _mm_cvtps_epi32(a) }
}

// ASM-LABEL: <t_cvtsd_si32>:
// ASM-NOT: callq
// ASM: cvtsd2si %xmm0, %eax
// ASM: retq
#[inline(never)]
#[unsafe(no_mangle)]
pub fn t_cvtsd_si32(a: __m128d) -> i32 {
    unsafe { _mm_cvtsd_si32(a) }
}

// ASM-LABEL: <t_cvtsd_si64>:
// ASM-NOT: callq
// ASM: cvtsd2si %xmm0, %rax
// ASM: retq
#[inline(never)]
#[unsafe(no_mangle)]
pub fn t_cvtsd_si64(a: __m128d) -> i64 {
    unsafe { _mm_cvtsd_si64(a) }
}

// ASM-LABEL: <t_cvtss_si32>:
// ASM-NOT: callq
// ASM: cvtss2si %xmm0, %eax
// ASM: retq
#[inline(never)]
#[unsafe(no_mangle)]
pub fn t_cvtss_si32(a: __m128) -> i32 {
    unsafe { _mm_cvtss_si32(a) }
}

// ASM-LABEL: <t_cvtss_si64>:
// ASM-NOT: callq
// ASM: cvtss2si %xmm0, %rax
// ASM: retq
#[inline(never)]
#[unsafe(no_mangle)]
pub fn t_cvtss_si64(a: __m128) -> i64 {
    unsafe { _mm_cvtss_si64(a) }
}

// ASM-LABEL: <t_round_pd_cur>:
// ASM-NOT: callq
// ASM: roundpd $0xc, %xmm0, %xmm0
// ASM: retq
#[target_feature(enable = "sse4.1")]
#[inline(never)]
#[unsafe(no_mangle)]
pub unsafe fn t_round_pd_cur(a: __m128d) -> __m128d {
    _mm_round_pd::<{ _MM_FROUND_CUR_DIRECTION | _MM_FROUND_NO_EXC }>(a)
}

// ASM-LABEL: <t_round_ps_cur>:
// ASM-NOT: callq
// ASM: roundps $0xc, %xmm0, %xmm0
// ASM: retq
#[target_feature(enable = "sse4.1")]
#[inline(never)]
#[unsafe(no_mangle)]
pub unsafe fn t_round_ps_cur(a: __m128) -> __m128 {
    _mm_round_ps::<{ _MM_FROUND_CUR_DIRECTION | _MM_FROUND_NO_EXC }>(a)
}

// ASM-LABEL: <t_round_sd_cur>:
// ASM-NOT: callq
// ASM: roundsd $0xc, %xmm1, %xmm0
// ASM: retq
#[target_feature(enable = "sse4.1")]
#[inline(never)]
#[unsafe(no_mangle)]
pub unsafe fn t_round_sd_cur(a: __m128d, b: __m128d) -> __m128d {
    _mm_round_sd::<{ _MM_FROUND_CUR_DIRECTION | _MM_FROUND_NO_EXC }>(a, b)
}

// ASM-LABEL: <t_round_ss_cur>:
// ASM-NOT: callq
// ASM: roundss $0xc, %xmm1, %xmm0
// ASM: retq
#[target_feature(enable = "sse4.1")]
#[inline(never)]
#[unsafe(no_mangle)]
pub unsafe fn t_round_ss_cur(a: __m128, b: __m128) -> __m128 {
    _mm_round_ss::<{ _MM_FROUND_CUR_DIRECTION | _MM_FROUND_NO_EXC }>(a, b)
}

// ASM-LABEL: <t_srlv_epi32>:
// ASM-NOT: callq
// ASM: vpsrlvd %xmm1, %xmm0, %xmm0
// ASM: retq
#[target_feature(enable = "avx2")]
#[inline(never)]
#[unsafe(no_mangle)]
pub unsafe fn t_srlv_epi32(a: __m128i, b: __m128i) -> __m128i {
    _mm_srlv_epi32(a, b)
}

// ASM-LABEL: <t_u128_is_power_of_two>:
// ASM-NOT: popcnt
// ASM: sbbq
// ASM: setb
// ASM: retq
#[inline(never)]
#[unsafe(no_mangle)]
pub fn t_u128_is_power_of_two(x: u128) -> bool {
    x.is_power_of_two()
}

fn main() {
    assert_eq!(stack_align_128k(), 0);
    assert_eq!(stack_align_256k(), 0);
    assert_eq!(stack_align_1m(), 0);
    assert_eq!(stack_align_2m(), 0);
    let sp = core::hint::black_box(&ISSUE61_STATIC_2M as *const Align2M as u64);
    assert_eq!(sp & (2097152 - 1), 0);
    assert_eq!(frameless_probe_196k(1234, 42), 42);

    unsafe {
        assert_eq!(t_cvtsd_si32(_mm_set_sd(2.5)), 2);
        assert_eq!(t_cvtsd_si32(_mm_set_sd(3.5)), 4);
        assert_eq!(t_cvtsd_si64(_mm_set_sd(-3.5)), -4);
        assert_eq!(t_cvtss_si32(_mm_set_ss(2.5)), 2);
        assert_eq!(t_cvtss_si64(_mm_set_ss(3.5)), 4);

        let mut out_ps = [0i32; 4];
        let v_ps = t_cvtps_epi32(_mm_setr_ps(1.5, 2.5, -2.5, -3.5));
        _mm_storeu_si128(out_ps.as_mut_ptr() as *mut __m128i, v_ps);
        assert_eq!(out_ps, [2, 2, -2, -4]);

        let mut out_pd = [0i32; 4];
        let v_pd = t_cvtpd_epi32(_mm_setr_pd(2.5, -3.5));
        _mm_storeu_si128(out_pd.as_mut_ptr() as *mut __m128i, v_pd);
        assert_eq!(out_pd, [2, -4, 0, 0]);

        assert_eq!(fesetround(0x800), 0);
        if is_x86_feature_detected!("sse4.1") {
            let r_ss = t_round_ss_cur(_mm_setr_ps(9.0, 8.0, 7.0, 6.0), _mm_set_ss(1.25));
            let mut rf = [0.0f32; 4];
            _mm_storeu_ps(rf.as_mut_ptr(), r_ss);
            assert_eq!(rf, [2.0, 8.0, 7.0, 6.0]);

            let r_sd = t_round_sd_cur(_mm_setr_pd(9.0, 8.0), _mm_set_sd(1.25));
            let mut rd = [0.0f64; 2];
            _mm_storeu_pd(rd.as_mut_ptr(), r_sd);
            assert_eq!(rd, [2.0, 8.0]);

            let r_ps = t_round_ps_cur(_mm_setr_ps(1.25, -1.25, 2.1, 0.0));
            _mm_storeu_ps(rf.as_mut_ptr(), r_ps);
            assert_eq!(rf, [2.0, -1.0, 3.0, 0.0]);

            let r_pd = t_round_pd_cur(_mm_setr_pd(1.25, -1.25));
            _mm_storeu_pd(rd.as_mut_ptr(), r_pd);
            assert_eq!(rd, [2.0, -1.0]);
        }
        assert_eq!(t_cvtsd_si32(_mm_set_sd(1.25)), 2);
        assert_eq!(t_cvtss_si32(_mm_set_ss(1.25)), 2);
        assert_eq!(fesetround(0), 0);

        if is_x86_feature_detected!("avx2") {
            let mut sv = [0u32; 4];
            let srl = t_srlv_epi32(
                _mm_setr_epi32(0x100, 0x200, 0x400, -16),
                _mm_setr_epi32(1, 2, 3, 4),
            );
            _mm_storeu_si128(sv.as_mut_ptr() as *mut __m128i, srl);
            assert_eq!(sv, [0x80, 0x80, 0x80, 0x0fff_ffff]);
        }
    }

    assert!(!t_u128_is_power_of_two(0));
    assert!(t_u128_is_power_of_two(1));
    assert!(t_u128_is_power_of_two(1u128 << 63));
    assert!(t_u128_is_power_of_two(1u128 << 64));
    assert!(t_u128_is_power_of_two(1u128 << 127));
    assert!(!t_u128_is_power_of_two((1u128 << 64) | 1));
    assert!(!t_u128_is_power_of_two(3));
    assert!(!t_u128_is_power_of_two(u128::MAX));

    assert_eq!(t_bt_select(1u64 << 42, 42, 10, 20), 10);
    assert_eq!(t_bt_select(1u64 << 42, 41, 10, 20), 20);
    assert_eq!(t_bt_branch(1u64 << 17, 17), 111);
    assert_eq!(t_bt_branch(1u64 << 17, 16), 222);
    assert_eq!(t_bt_u8_ret(1u64 << 63, 63), 1);
    assert_eq!(t_bt_u8_ret(1u64 << 63, 62), 0);
    assert!(t_bt_of_u8(0b0010_0000, 5));
    assert!(!t_bt_of_u8(0b0010_0000, 4));
}
