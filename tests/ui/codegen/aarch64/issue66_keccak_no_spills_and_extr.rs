// RUN: env NANORUST_NO_FALLBACK=1 %rustc --target aarch64-apple-darwin --edition=2024 --crate-type=lib -O -C panic=abort %backend --emit=obj -o "%t.darwin.o" "%s"
// RUN: %llvm-objdump --disassemble --no-show-raw-insn --mattr=+sha3 "%t.darwin.o" | %FileCheck "%s" --check-prefix=DARWIN-KECCAK
// RUN: %llvm-objdump --disassemble --no-show-raw-insn --mattr=+sha3 "%t.darwin.o" | %FileCheck "%s" --check-prefix=DARWIN-EXTR
// RUN: env NANORUST_NO_FALLBACK=1 %rustc --target aarch64-unknown-linux-gnu --edition=2024 --crate-type=lib -O -C panic=abort %backend --emit=obj -o "%t.linux.o" "%s"
// RUN: %llvm-objdump --disassemble --no-show-raw-insn --mattr=+sha3 "%t.linux.o" | %FileCheck "%s" --check-prefix=LINUX-KECCAK
// RUN: %llvm-objdump --disassemble --no-show-raw-insn --mattr=+sha3 "%t.linux.o" | %FileCheck "%s" --check-prefix=LINUX-EXTR

#![no_std]
#![allow(unsafe_op_in_unsafe_fn)]
use core::{arch::aarch64::*, array, hint::black_box, ops::{BitXorAssign, Shr}};

const PLEN: usize = 25;
const RC: [u64; 24] = [
    0x0000_0000_0000_0001, 0x0000_0000_0000_8082, 0x8000_0000_0000_808a, 0x8000_0000_8000_8000,
    0x0000_0000_0000_808b, 0x0000_0000_8000_0001, 0x8000_0000_8000_8081, 0x8000_0000_0000_8009,
    0x0000_0000_0000_008a, 0x0000_0000_0000_0088, 0x0000_0000_8000_0009, 0x0000_0000_8000_000a,
    0x0000_0000_8000_808b, 0x8000_0000_0000_008b, 0x8000_0000_0000_8089, 0x8000_0000_0000_8003,
    0x8000_0000_0000_8002, 0x8000_0000_0000_0080, 0x0000_0000_0000_800a, 0x8000_0000_8000_000a,
    0x8000_0000_8000_8081, 0x8000_0000_0000_8080, 0x0000_0000_8000_0001, 0x8000_0000_8000_8008,
];

#[target_feature(enable = "sha3")]
unsafe fn theta(s: &[uint64x2_t; 25]) -> (uint64x2_t, uint64x2_t, uint64x2_t, uint64x2_t, uint64x2_t) {
    let c0 = veor3q_u64(s[0], s[5], veor3q_u64(s[10], s[15], s[20]));
    let c1 = veor3q_u64(s[1], s[6], veor3q_u64(s[11], s[16], s[21]));
    let c2 = veor3q_u64(s[2], s[7], veor3q_u64(s[12], s[17], s[22]));
    let c3 = veor3q_u64(s[3], s[8], veor3q_u64(s[13], s[18], s[23]));
    let c4 = veor3q_u64(s[4], s[9], veor3q_u64(s[14], s[19], s[24]));
    (vrax1q_u64(c4, c1), vrax1q_u64(c0, c2), vrax1q_u64(c1, c3), vrax1q_u64(c2, c4), vrax1q_u64(c3, c0))
}

#[target_feature(enable = "sha3")]
unsafe fn rho_pi(s: &[uint64x2_t; 25], d0: uint64x2_t, d1: uint64x2_t, d2: uint64x2_t, d3: uint64x2_t, d4: uint64x2_t) -> [uint64x2_t; 25] {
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
unsafe fn chi_iota(t: &[uint64x2_t; 25], rc: u64) -> [uint64x2_t; 25] {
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
unsafe fn p1600_times2_fmt_assert(state: &mut [[u64; PLEN]; 2], round_count: usize) {
    assert!(round_count <= 24, "invalid round count greater than 24: {round_count}");
    let mut s: [uint64x2_t; PLEN] =
        array::from_fn(|i| vcombine_u64(vcreate_u64(state[0][i]), vcreate_u64(state[1][i])));
    for &rc in &RC[(24 - round_count)..] {
        let (d0, d1, d2, d3, d4) = theta(&s);
        let t = rho_pi(&s, d0, d1, d2, d3, d4);
        s = chi_iota(&t, rc);
    }
    for i in 0..PLEN {
        state[0][i] = vgetq_lane_u64::<0>(s[i]);
        state[1][i] = vgetq_lane_u64::<1>(s[i]);
    }
}

// DARWIN-KECCAK-LABEL: <_i66_p1600_armv8_sha3>:
// DARWIN-KECCAK: ldp d{{[0-9]+}}, d{{[0-9]+}}, [x0]
// DARWIN-KECCAK-NOT: fmov d
// DARWIN-KECCAK-NOT: stp q
// DARWIN-KECCAK-NOT: ldp q
// DARWIN-KECCAK-NOT: ldr q
// DARWIN-KECCAK-NOT: str q
// DARWIN-KECCAK: eor3.16b
// DARWIN-KECCAK-NOT: ldp q
// DARWIN-KECCAK-NOT: ldr q
// DARWIN-KECCAK: rax1.2d
// DARWIN-KECCAK: xar.2d
// DARWIN-KECCAK: ld1r.2d
// DARWIN-KECCAK: bcax.16b
// DARWIN-KECCAK-NOT: stp q
// DARWIN-KECCAK-NOT: str q
// DARWIN-KECCAK: ret

// LINUX-KECCAK-LABEL: <i66_p1600_armv8_sha3>:
// LINUX-KECCAK: ldp d{{[0-9]+}}, d{{[0-9]+}}, [x0]
// LINUX-KECCAK-NOT: fmov d
// LINUX-KECCAK-NOT: stp q
// LINUX-KECCAK-NOT: ldp q
// LINUX-KECCAK-NOT: ldr q
// LINUX-KECCAK-NOT: str q
// LINUX-KECCAK: eor3
// LINUX-KECCAK-NOT: ldp q
// LINUX-KECCAK-NOT: ldr q
// LINUX-KECCAK: rax1
// LINUX-KECCAK: xar
// LINUX-KECCAK: ld1r
// LINUX-KECCAK: bcax
// LINUX-KECCAK-NOT: stp q
// LINUX-KECCAK-NOT: str q
// LINUX-KECCAK: ret
#[unsafe(no_mangle)]
#[target_feature(enable = "sha3")]
pub unsafe fn i66_p1600_armv8_sha3(state: &mut [u64; PLEN], round_count: usize) {
    let mut s = [*state, Default::default()];
    p1600_times2_fmt_assert(&mut s, round_count);
    *state = s[0];
}

#[derive(Clone, Copy)]
struct U([u64; 4]);

impl BitXorAssign for U {
    #[inline]
    fn bitxor_assign(&mut self, o: U) { for i in 0..4 { self.0[i] ^= o.0[i]; } }
}
impl Shr<u32> for U {
    type Output = U;
    #[inline]
    fn shr(self, s: u32) -> U {
        let mut r = [0u64; 4];
        for i in 0..4 {
            let hi = if i + 1 < 4 { self.0[i + 1] } else { 0 };
            r[i] = (self.0[i] >> s) | if s == 0 { 0 } else { hi << (64 - s) };
        }
        U(r)
    }
}

// DARWIN-EXTR-LABEL: <_i66_extr_countdown>:
// DARWIN-EXTR: extr x
// DARWIN-EXTR: extr x
// DARWIN-EXTR: extr x
// DARWIN-EXTR-NOT: movk w
// DARWIN-EXTR: sub w{{[0-9]+}}, w{{[0-9]+}}, #0x1
// DARWIN-EXTR: cbnz w
// DARWIN-EXTR: ret

// LINUX-EXTR-LABEL: <i66_extr_countdown>:
// LINUX-EXTR: extr x
// LINUX-EXTR: extr x
// LINUX-EXTR: extr x
// LINUX-EXTR-NOT: movk w
// LINUX-EXTR: sub w{{[0-9]+}}, w{{[0-9]+}}, #0x1
// LINUX-EXTR: cbnz w
// LINUX-EXTR: ret
#[unsafe(no_mangle)]
pub fn i66_extr_countdown() -> u64 {
    let mut x = U([1, 2, 3, 4]);
    for _ in 0..100_000_000u32 {
        x = black_box(x);
        x ^= x >> 3;
    }
    x.0[0] ^ x.0[1] ^ x.0[2] ^ x.0[3]
}
