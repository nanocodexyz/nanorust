// RUN: rm -rf "%t" && mkdir -p "%t"
// RUN: grep -v '^//' "%s" > "%t/lib.rs"
// RUN: sh -c 'set -eu; bd=$(dirname "$1"); nf="$bd/nanorust-front"; sysroot=$(find "${NANORUST_HOME:-$HOME/.nanorust}/sysroot-export" -name "std-*.nrx" -printf "%h\n" | head -n 1); out=$("$nf" compile-crate "$2/lib.rs" --crate c53_stdlib_waker_successors_simd --edition 2024 --deps "$sysroot" --emit-obj "$2/out.o" --strict -v); echo "$out" | grep -q "sig_err=0 refused=0"; echo "$out" | grep -q "unresolved_ext=0"; test -s "$2/out.o"; echo "c53-stdlib-waker-simd-ok"' _ "%nanorust" "%t" | %FileCheck "%s"
// CHECK: c53-stdlib-waker-simd-ok

use std::arch::x86_64::{
    __m128i, __m256i, __m512i, _addcarry_u64, _mm256_add_ps, _mm256_cvtepi32_ps,
    _mm256_cvttps_epi32, _mm256_packus_epi16, _mm256_set1_epi32, _mm256_set1_ps, _mm512_add_epi64,
    _mm512_reduce_add_epi64, _mm512_zextsi128_si512, _mm_add_epi64, _mm_set1_epi64x,
    _subborrow_u64,
};
use std::cmp::Ordering;
use std::iter::successors;
use std::net::{IpAddr, Ipv4Addr, Ipv6Addr, SocketAddr};
use std::num::Wrapping;
use std::process::ExitCode;
use std::task::{Context, Poll, Waker};
use std::time::Duration;

pub fn test_waker_context_poll() -> bool {
    let w1 = Waker::noop().clone();
    let w2 = w1.clone();
    let same = w1.will_wake(&w2);
    w1.wake_by_ref();
    let _cx = Context::from_waker(&w1);
    w2.wake();
    let p1: Poll<u32> = Poll::Ready(7);
    let p2: Poll<u32> = Poll::Pending;
    same && p1.is_ready() && !p1.is_pending() && p2.is_pending()
}

pub fn test_successors(start: u64) -> u64 {
    let mut sum = 0u64;
    for x in successors(Some(start), |&n| if n < 16 { Some(n * 2) } else { None }) {
        sum += x;
    }
    sum
}

pub unsafe fn test_simd_and_adx(a: u64, b: u64) -> (u64, i64) {
    let mut carry_out = 0u64;
    let c = unsafe { _addcarry_u64(0, a, b, &mut carry_out) };
    let mut borrow_out = 0u64;
    let bw = unsafe { _subborrow_u64(c, carry_out, b, &mut borrow_out) };
    let v128: __m128i = unsafe { _mm_set1_epi64x(a as i64) };
    let v128_c = v128.clone();
    let sum128 = unsafe { _mm_add_epi64(v128, v128_c) };
    let v256: __m256i = unsafe { _mm256_set1_epi32(3) };
    let v256_c = v256.clone();
    let _packed = unsafe { _mm256_packus_epi16(v256, v256_c) };
    let f256 = unsafe { _mm256_cvtepi32_ps(v256) };
    let fsum = unsafe { _mm256_add_ps(f256, _mm256_set1_ps(1.5)) };
    let _back = unsafe { _mm256_cvttps_epi32(fsum) };
    let v512: __m512i = unsafe { _mm512_zextsi128_si512(sum128) };
    let v512_c = v512.clone();
    let s512 = unsafe { _mm512_add_epi64(v512, v512_c) };
    let red = unsafe { _mm512_reduce_add_epi64(s512) };
    (borrow_out.wrapping_add(u64::from(bw)), red)
}

pub fn test_numeric_time_net(x: u64, y: i64, code: ExitCode) -> u64 {
    let w = (Wrapping(x) + Wrapping(3u64)) ^ (Wrapping(x) << 1);
    let rev = Ordering::Less.reverse();
    let log10 = x.max(1).checked_ilog10().unwrap_or(0) as u64;
    let pow = 3u64.checked_pow(4).unwrap_or(0);
    let add_s = x.checked_add_signed(y).unwrap_or(0);
    let sat_s = x.saturating_add_signed(y);
    let abs_y = y.saturating_abs() as u64;
    let d1 = Duration::from_secs(5);
    let d2 = Duration::from_secs(2);
    let ds = d1.saturating_sub(d2);
    let dz = Duration::ZERO.is_zero();
    let ctrl = b'\n'.is_ascii_control();
    let r: Result<&u32, u8> = Ok(&42);
    let copied = r.copied().unwrap_or(0) as u64;
    let v4 = Ipv4Addr::new(127, 0, 0, 1);
    let v6 = Ipv6Addr::LOCALHOST;
    let ip1 = IpAddr::V4(v4);
    let ip2 = ip1.clone();
    let sa1 = SocketAddr::new(ip1, 8080);
    let sa2 = SocketAddr::new(ip2, 8080);
    let eq_exit = ExitCode::from(0) == code;
    w.0.wrapping_add(log10)
        .wrapping_add(pow)
        .wrapping_add(add_s)
        .wrapping_add(sat_s)
        .wrapping_add(abs_y)
        .wrapping_add(ds.as_secs())
        .wrapping_add(u64::from(dz))
        .wrapping_add(u64::from(ctrl))
        .wrapping_add(copied)
        .wrapping_add(u64::from(v4.to_bits()))
        .wrapping_add(v6.to_bits() as u64)
        .wrapping_add(u64::from(ip1 == ip2 && sa1 == sa2 && eq_exit && rev == Ordering::Greater))
}
