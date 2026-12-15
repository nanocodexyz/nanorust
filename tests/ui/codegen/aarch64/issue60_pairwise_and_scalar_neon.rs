// RUN: env NANORUST_NO_FALLBACK=1 %rustc --target aarch64-apple-darwin --edition=2024 --crate-type=lib -O -C panic=abort %backend --emit=obj -o %t.o %s
// RUN: llvm-objdump --disassemble --no-show-raw-insn %t.o | FileCheck %s

#![no_std]
#![feature(link_llvm_intrinsics)]

use core::arch::aarch64::*;

const RC: [u64; 24] = [
    0x0000000000000001, 0x0000000000008082, 0x800000000000808a, 0x8000000080008000,
    0x000000000000808b, 0x0000000080000001, 0x8000000080008081, 0x0000000000008009,
    0x000000000000008a, 0x0000000000000088, 0x0000000080008009, 0x000000008000000a,
    0x000000008000808b, 0x000000000000008b, 0x0000000000008089, 0x0000000000008003,
    0x0000000000008002, 0x0000000000000080, 0x000000000000800a, 0x800000008000000a,
    0x8000000080008081, 0x0000000000008080, 0x0000000080000001, 0x8000000080008008,
];
const RHO: [u32; 24] = [
    1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 2, 14, 27, 41, 56, 8, 25, 43, 62, 18, 39, 61, 20, 44,
];
const PI: [usize; 24] = [
    10, 7, 11, 17, 18, 3, 5, 16, 8, 21, 24, 4, 15, 23, 19, 13, 12, 2, 20, 14, 22, 9, 6, 1,
];

#[inline]
fn keccak_round(a: &mut [u64; 25], rc: u64) {
    let mut c = [0u64; 5];
    for x in 0..5 {
        c[x] = a[x] ^ a[x + 5] ^ a[x + 10] ^ a[x + 15] ^ a[x + 20];
    }
    for x in 0..5 {
        let d = c[(x + 4) % 5] ^ c[(x + 1) % 5].rotate_left(1);
        for y in 0..5 {
            a[x + 5 * y] ^= d;
        }
    }
    let mut last = a[1];
    for i in 0..24 {
        let j = PI[i];
        let tmp = a[j];
        a[j] = last.rotate_left(RHO[i]);
        last = tmp;
    }
    for y in 0..5 {
        let b = [a[5 * y], a[5 * y + 1], a[5 * y + 2], a[5 * y + 3], a[5 * y + 4]];
        for x in 0..5 {
            a[5 * y + x] = b[x] ^ ((!b[(x + 1) % 5]) & b[(x + 2) % 5]);
        }
    }
    a[0] ^= rc;
}

// CHECK-LABEL: <_i60_keccak_f1600_a>:
// CHECK: bl
#[unsafe(no_mangle)]
pub fn i60_keccak_f1600_a(a: &mut [u64; 25]) {
    for &rc in &RC {
        keccak_round(a, rc);
    }
}

// CHECK-LABEL: <_i60_keccak_f1600_b>:
// CHECK: bl
#[unsafe(no_mangle)]
pub fn i60_keccak_f1600_b(a: &mut [u64; 25]) {
    for i in 0..24 {
        keccak_round(a, RC[i]);
    }
}

const K: [u64; 80] = [
    0x428a2f98d728ae22, 0x7137449123ef65cd, 0xb5c0fbcfec4d3b2f, 0xe9b5dba58189dbbc,
    0x3956c25bf348b538, 0x59f111f1b605d019, 0x923f82a4af194f9b, 0xab1c5ed5da6d8118,
    0xd807aa98a3030242, 0x12835b0145706fbe, 0x243185be4ee4b28c, 0x550c7dc3d5ffb4e2,
    0x72be5d74f27b896f, 0x80deb1fe3b1696b1, 0x9bdc06a725c71235, 0xc19bf174cf692694,
    0xe49b69c19ef14ad2, 0xefbe4786384f25e3, 0x0fc19dc68b8cd5b5, 0x240ca1cc77ac9c65,
    0x2de92c6f592b0275, 0x4a7484aa6ea6e483, 0x5cb0a9dcbd41fbd4, 0x76f988da831153b5,
    0x983e5152ee66dfab, 0xa831c66d2db43210, 0xb00327c898fb213f, 0xbf597fc7beef0ee4,
    0xc6e00bf33da88fc2, 0xd5a79147930aa725, 0x06ca6351e003826f, 0x142929670a0e6e70,
    0x27b70a8546d22ffc, 0x2e1b21385c26c926, 0x4d2c6dfc5ac42aed, 0x53380d139d95b3df,
    0x650a73548baf63de, 0x766a0abb3c77b2a8, 0x81c2c92e47edaee6, 0x92722c851482353b,
    0xa2bfe8a14cf10364, 0xa81a664bbc423001, 0xc24b8b70d0f89791, 0xc76c51a30654be30,
    0xd192e819d6ef5218, 0xd69906245565a910, 0xf40e35855771202a, 0x106aa07032bbd1b8,
    0x19a4c116b8d2d0c8, 0x1e376c085141ab53, 0x2748774cdf8eeb99, 0x34b0bcb5e19b48a8,
    0x391c0cb3c5c95a63, 0x4ed8aa4ae3418acb, 0x5b9cca4f7763e373, 0x682e6ff3d6b2b8a3,
    0x748f82ee5defb2fc, 0x78a5636f43172f60, 0x84c87814a1f0ab72, 0x8cc702081a6439ec,
    0x90befffa23631e28, 0xa4506cebde82bde9, 0xbef9a3f7b2c67915, 0xc67178f2e372532b,
    0xca273eceea26619c, 0xd186b8c721c0c207, 0xeada7dd6cde0eb1e, 0xf57d4f7fee6ed178,
    0x06f067aa72176fba, 0x0a637dc5a2c898a6, 0x113f9804bef90dae, 0x1b710b35131c471b,
    0x28db77f523047d84, 0x32caab7b40c72493, 0x3c9ebe0a15c9bebc, 0x431d67c49c100d4c,
    0x4cc5d4becb3e42b6, 0x597f299cfc657e2a, 0x5fcb6fab3ad6faec, 0x6c44198c4a475817,
];

#[inline]
fn sha512_round_val(s: [u64; 8], w: u64, k: u64) -> [u64; 8] {
    let [a, b, c, d, e, f, g, h] = s;
    let s1 = e.rotate_right(14) ^ e.rotate_right(18) ^ e.rotate_right(41);
    let ch = (e & f) ^ ((!e) & g);
    let t1 = h.wrapping_add(s1).wrapping_add(ch).wrapping_add(k).wrapping_add(w);
    let s0 = a.rotate_right(28) ^ a.rotate_right(34) ^ a.rotate_right(39);
    let maj = (a & b) ^ (a & c) ^ (b & c);
    let t2 = s0.wrapping_add(maj);
    [t1.wrapping_add(t2), a, b, c, d.wrapping_add(t1), e, f, g]
}

// CHECK-LABEL: <_i60_sha512_80_rounds>:
// CHECK-NOT: bl
// CHECK: ret
#[unsafe(no_mangle)]
pub fn i60_sha512_80_rounds(mut s: [u64; 8], w: &[u64; 80]) -> [u64; 8] {
    macro_rules! r8 {
        ($base:expr) => {
            s = sha512_round_val(s, w[$base], K[$base]);
            s = sha512_round_val(s, w[$base + 1], K[$base + 1]);
            s = sha512_round_val(s, w[$base + 2], K[$base + 2]);
            s = sha512_round_val(s, w[$base + 3], K[$base + 3]);
            s = sha512_round_val(s, w[$base + 4], K[$base + 4]);
            s = sha512_round_val(s, w[$base + 5], K[$base + 5]);
            s = sha512_round_val(s, w[$base + 6], K[$base + 6]);
            s = sha512_round_val(s, w[$base + 7], K[$base + 7]);
        };
    }
    r8!(0);
    r8!(8);
    r8!(16);
    r8!(24);
    r8!(32);
    r8!(40);
    r8!(48);
    r8!(56);
    r8!(64);
    r8!(72);
    s
}

// CHECK-LABEL: <_i60_vcvtnd_s64_f64>:
// CHECK: fcvtns x0, d0
// CHECK-NEXT: ret
#[unsafe(no_mangle)]
pub unsafe fn i60_vcvtnd_s64_f64(x: f64) -> i64 {
    unsafe { vcvtnd_s64_f64(x) }
}

// CHECK-LABEL: <_i60_vcvtnd_u64_f64>:
// CHECK: fcvtnu x0, d0
// CHECK-NEXT: ret
#[unsafe(no_mangle)]
pub unsafe fn i60_vcvtnd_u64_f64(x: f64) -> u64 {
    unsafe { vcvtnd_u64_f64(x) }
}

// CHECK-LABEL: <_i60_vcvtns_s32_f32>:
// CHECK: fcvtns w0, s0
// CHECK-NEXT: ret
#[unsafe(no_mangle)]
pub unsafe fn i60_vcvtns_s32_f32(x: f32) -> i32 {
    unsafe { vcvtns_s32_f32(x) }
}

// CHECK-LABEL: <_i60_vcvtns_u32_f32>:
// CHECK: fcvtnu w0, s0
// CHECK-NEXT: ret
#[unsafe(no_mangle)]
pub unsafe fn i60_vcvtns_u32_f32(x: f32) -> u32 {
    unsafe { vcvtns_u32_f32(x) }
}

// CHECK-LABEL: <_i60_vpmax_f32>:
// CHECK-NOT: fmaxp.4s
// CHECK: fmaxp.2s v0,
// CHECK-NEXT: ret
#[unsafe(no_mangle)]
pub unsafe fn i60_vpmax_f32(a: float32x2_t, b: float32x2_t) -> float32x2_t {
    unsafe { vpmax_f32(a, b) }
}

// CHECK-LABEL: <_i60_vpmaxnm_f32>:
// CHECK-NOT: fmaxnmp.4s
// CHECK: fmaxnmp.2s v0,
// CHECK-NEXT: ret
#[unsafe(no_mangle)]
pub unsafe fn i60_vpmaxnm_f32(a: float32x2_t, b: float32x2_t) -> float32x2_t {
    unsafe { vpmaxnm_f32(a, b) }
}

// CHECK-LABEL: <_i60_vpmin_f32>:
// CHECK-NOT: fminp.4s
// CHECK: fminp.2s v0,
// CHECK-NEXT: ret
#[unsafe(no_mangle)]
pub unsafe fn i60_vpmin_f32(a: float32x2_t, b: float32x2_t) -> float32x2_t {
    unsafe { vpmin_f32(a, b) }
}

// CHECK-LABEL: <_i60_vpminnm_f32>:
// CHECK-NOT: fminnmp.4s
// CHECK: fminnmp.2s v0,
// CHECK-NEXT: ret
#[unsafe(no_mangle)]
pub unsafe fn i60_vpminnm_f32(a: float32x2_t, b: float32x2_t) -> float32x2_t {
    unsafe { vpminnm_f32(a, b) }
}

// CHECK-LABEL: <_i60_vrecped_f64>:
// CHECK: frecpe d0, d0
// CHECK-NEXT: ret
#[unsafe(no_mangle)]
pub unsafe fn i60_vrecped_f64(x: f64) -> f64 {
    unsafe { vrecped_f64(x) }
}

// CHECK-LABEL: <_i60_vrecpes_f32>:
// CHECK: frecpe s0, s0
// CHECK-NEXT: ret
#[unsafe(no_mangle)]
pub unsafe fn i60_vrecpes_f32(x: f32) -> f32 {
    unsafe { vrecpes_f32(x) }
}

// CHECK-LABEL: <_i60_vrndnd_f64>:
// CHECK: frintn d0, d0
// CHECK-NEXT: ret
unsafe extern "llvm-intrinsic" {
    #[link_name = "llvm.roundeven.f64"]
    fn roundeven_f64(x: f64) -> f64;
}

#[unsafe(no_mangle)]
pub unsafe fn i60_vrndnd_f64(x: f64) -> f64 {
    unsafe { roundeven_f64(x) }
}

// CHECK-LABEL: <_i60_vrndns_f32>:
// CHECK: frintn s0, s0
// CHECK-NEXT: ret
#[unsafe(no_mangle)]
pub unsafe fn i60_vrndns_f32(x: f32) -> f32 {
    unsafe { vrndns_f32(x) }
}

// CHECK-LABEL: <_i60_vrsqrted_f64>:
// CHECK: frsqrte d0, d0
// CHECK-NEXT: ret
#[unsafe(no_mangle)]
pub unsafe fn i60_vrsqrted_f64(x: f64) -> f64 {
    unsafe { vrsqrted_f64(x) }
}

// CHECK-LABEL: <_i60_vrsqrtes_f32>:
// CHECK: frsqrte s0, s0
// CHECK-NEXT: ret
#[unsafe(no_mangle)]
pub unsafe fn i60_vrsqrtes_f32(x: f32) -> f32 {
    unsafe { vrsqrtes_f32(x) }
}

