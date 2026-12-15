// RUN: env NANORUST_NO_FALLBACK=1 %rustc --target aarch64-apple-darwin --edition=2024 --crate-type=lib -O -C panic=abort %backend --emit=obj -o "%t.o" "%s"
// RUN: %llvm-objdump --disassemble --no-show-raw-insn --mattr=+sha3 "%t.o" | %FileCheck "%s"

#![no_std]
use core::{arch::aarch64::*, array};

const RC: [u64; 24] = [
    0x0000_0000_0000_0001, 0x0000_0000_0000_8082, 0x8000_0000_0000_808a, 0x8000_0000_8000_8000,
    0x0000_0000_0000_808b, 0x0000_0000_8000_0001, 0x8000_0000_8000_8081, 0x8000_0000_0000_8009,
    0x0000_0000_0000_008a, 0x0000_0000_0000_0088, 0x0000_0000_8000_8009, 0x0000_0000_8000_000a,
    0x0000_0000_8000_808b, 0x8000_0000_0000_008b, 0x8000_0000_0000_8089, 0x8000_0000_0000_8003,
    0x8000_0000_0000_8002, 0x8000_0000_0000_0080, 0x0000_0000_0000_800a, 0x8000_0000_8000_000a,
    0x8000_0000_8000_8081, 0x8000_0000_0000_8080, 0x0000_0000_8000_0001, 0x8000_0000_8000_8008,
];

#[target_feature(enable = "sha3")]
unsafe fn k_theta(s: &[uint64x2_t; 25]) -> (uint64x2_t, uint64x2_t, uint64x2_t, uint64x2_t, uint64x2_t) {
    let c0 = veor3q_u64(s[0], s[5], veor3q_u64(s[10], s[15], s[20]));
    let c1 = veor3q_u64(s[1], s[6], veor3q_u64(s[11], s[16], s[21]));
    let c2 = veor3q_u64(s[2], s[7], veor3q_u64(s[12], s[17], s[22]));
    let c3 = veor3q_u64(s[3], s[8], veor3q_u64(s[13], s[18], s[23]));
    let c4 = veor3q_u64(s[4], s[9], veor3q_u64(s[14], s[19], s[24]));
    (vrax1q_u64(c4, c1), vrax1q_u64(c0, c2), vrax1q_u64(c1, c3), vrax1q_u64(c2, c4), vrax1q_u64(c3, c0))
}

#[target_feature(enable = "sha3")]
unsafe fn k_rho_pi(s: &[uint64x2_t; 25], d0: uint64x2_t, d1: uint64x2_t, d2: uint64x2_t, d3: uint64x2_t, d4: uint64x2_t) -> [uint64x2_t; 25] {
    let v0 = veorq_u64(s[0], d0); let v25 = vxarq_u64::<63>(s[1], d1); let v1 = vxarq_u64::<20>(s[6], d1);
    let v6 = vxarq_u64::<44>(s[9], d4); let v9 = vxarq_u64::<3>(s[22], d2); let v22 = vxarq_u64::<25>(s[14], d4);
    let v14 = vxarq_u64::<46>(s[20], d0); let v26 = vxarq_u64::<2>(s[2], d2); let v2 = vxarq_u64::<21>(s[12], d2);
    let v12 = vxarq_u64::<39>(s[13], d3); let v13 = vxarq_u64::<56>(s[19], d4); let v19 = vxarq_u64::<8>(s[23], d3);
    let v23 = vxarq_u64::<23>(s[15], d0); let v15 = vxarq_u64::<37>(s[4], d4); let v28 = vxarq_u64::<50>(s[24], d4);
    let v24 = vxarq_u64::<62>(s[21], d1); let v8 = vxarq_u64::<9>(s[8], d3); let v4 = vxarq_u64::<19>(s[16], d1);
    let v16 = vxarq_u64::<28>(s[5], d0); let v5 = vxarq_u64::<36>(s[3], d3); let v27 = vxarq_u64::<43>(s[18], d3);
    let v3 = vxarq_u64::<49>(s[17], d2); let v30 = vxarq_u64::<54>(s[11], d1); let v31 = vxarq_u64::<58>(s[7], d2);
    let v29 = vxarq_u64::<61>(s[10], d0);
    [v0, v25, v26, v5, v15, v16, v1, v31, v8, v6, v29, v30, v2, v12, v22, v23, v4, v3, v27, v13, v14, v24, v9, v19, v28]
}

#[target_feature(enable = "sha3")]
unsafe fn k_chi_iota(t: &[uint64x2_t; 25], rc: u64) -> [uint64x2_t; 25] {
    let rc_v = vdupq_n_u64(rc);
    let v20 = vbcaxq_u64(t[2], t[14], t[8]); let v21 = vbcaxq_u64(t[8], t[15], t[14]);
    let v22 = vbcaxq_u64(t[14], t[21], t[15]); let v23 = vbcaxq_u64(t[15], t[2], t[21]);
    let v24 = vbcaxq_u64(t[21], t[8], t[2]); let v17 = vbcaxq_u64(t[11], t[23], t[17]);
    let v18 = vbcaxq_u64(t[17], t[4], t[23]); let v19 = vbcaxq_u64(t[23], t[5], t[4]);
    let v15 = vbcaxq_u64(t[4], t[11], t[5]); let v16 = vbcaxq_u64(t[5], t[17], t[11]);
    let v10 = vbcaxq_u64(t[1], t[13], t[7]); let v11 = vbcaxq_u64(t[7], t[19], t[13]);
    let v12 = vbcaxq_u64(t[13], t[20], t[19]); let v13 = vbcaxq_u64(t[19], t[1], t[20]);
    let v14 = vbcaxq_u64(t[20], t[7], t[1]); let v7 = vbcaxq_u64(t[10], t[22], t[16]);
    let v8 = vbcaxq_u64(t[16], t[3], t[22]); let v9 = vbcaxq_u64(t[22], t[9], t[3]);
    let v5 = vbcaxq_u64(t[3], t[10], t[9]); let v6 = vbcaxq_u64(t[9], t[16], t[10]);
    let v3 = vbcaxq_u64(t[18], t[0], t[24]); let v4 = vbcaxq_u64(t[24], t[6], t[0]);
    let v0 = vbcaxq_u64(t[0], t[12], t[6]); let v1 = vbcaxq_u64(t[6], t[18], t[12]);
    let v2 = vbcaxq_u64(t[12], t[24], t[18]);
    [veorq_u64(v0, rc_v), v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17, v18, v19, v20, v21, v22, v23, v24]
}

#[target_feature(enable = "sha3")]
unsafe fn p1600_times2(state: &mut [[u64; 25]; 2], round_count: usize) {
    assert!(round_count <= 24);
    let mut s: [uint64x2_t; 25] = array::from_fn(|i| vcombine_u64(vcreate_u64(state[0][i]), vcreate_u64(state[1][i])));
    for &rc in &RC[(24 - round_count)..] {
        let (d0, d1, d2, d3, d4) = unsafe { k_theta(&s) };
        let t = unsafe { k_rho_pi(&s, d0, d1, d2, d3, d4) };
        s = unsafe { k_chi_iota(&t, rc) };
    }
    for i in 0..25 {
        state[0][i] = vgetq_lane_u64::<0>(s[i]);
        state[1][i] = vgetq_lane_u64::<1>(s[i]);
    }
}

#[unsafe(no_mangle)]
#[target_feature(enable = "sha3")]
pub unsafe fn i63_keccak_p1600_par(state: &mut [[u64; 25]; 2]) {
    unsafe { p1600_times2(state, 24) };
}

// CHECK-LABEL: <_i63_keccak_p1600_rlib>:
// CHECK-NOT: bl
// CHECK: eor3.16b
// CHECK: rax1.2d
// CHECK: xar.2d
// CHECK: bcax.16b
// CHECK-NOT: bl
#[unsafe(no_mangle)]
#[target_feature(enable = "sha3")]
pub unsafe fn i63_keccak_p1600_rlib(state: &mut [u64; 25]) {
    let mut s = [*state, [0u64; 25]];
    unsafe { p1600_times2(&mut s, 24) };
    *state = s[0];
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

fn sha512_round_no_attr(s: &mut [u64; 8], w: u64, k: u64) {
    let [a, b, c, d, e, f, g, h] = *s;
    let s1 = e.rotate_right(14) ^ e.rotate_right(18) ^ e.rotate_right(41);
    let ch = (e & f) ^ ((!e) & g);
    let t1 = h.wrapping_add(s1).wrapping_add(ch).wrapping_add(k).wrapping_add(w);
    let s0 = a.rotate_right(28) ^ a.rotate_right(34) ^ a.rotate_right(39);
    let maj = (a & b) ^ (a & c) ^ (b & c);
    let t2 = s0.wrapping_add(maj);
    *s = [t1.wrapping_add(t2), a, b, c, d.wrapping_add(t1), e, f, g];
}

// CHECK-LABEL: <_i63_sha512_80_rounds_no_attr>:
// CHECK-NOT: bl
// CHECK: ret
#[unsafe(no_mangle)]
pub fn i63_sha512_80_rounds_no_attr(s: &mut [u64; 8], w: &[u64; 80]) {
    macro_rules! r8 {
        ($base:expr) => {
            sha512_round_no_attr(s, w[$base], K[$base]);
            sha512_round_no_attr(s, w[$base + 1], K[$base + 1]);
            sha512_round_no_attr(s, w[$base + 2], K[$base + 2]);
            sha512_round_no_attr(s, w[$base + 3], K[$base + 3]);
            sha512_round_no_attr(s, w[$base + 4], K[$base + 4]);
            sha512_round_no_attr(s, w[$base + 5], K[$base + 5]);
            sha512_round_no_attr(s, w[$base + 6], K[$base + 6]);
            sha512_round_no_attr(s, w[$base + 7], K[$base + 7]);
        };
    }
    r8!(0); r8!(8); r8!(16); r8!(24); r8!(32);
    r8!(40); r8!(48); r8!(56); r8!(64); r8!(72);
}
