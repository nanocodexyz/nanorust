use super::ast::{Stmt, Ty};
use super::expr::Gen;

pub const SIMD_ITEMS: &str = r#"pub mod vx {
    pub const OPS: u8 = 43;

    fn l16(a: [u8; 16]) -> [u16; 8] {
        core::array::from_fn(|i| u16::from_le_bytes([a[2 * i], a[2 * i + 1]]))
    }

    fn f16(v: [u16; 8]) -> [u8; 16] {
        let mut o = [0u8; 16];
        for i in 0..8 {
            o[2 * i..2 * i + 2].copy_from_slice(&v[i].to_le_bytes());
        }
        o
    }

    fn l32(a: [u8; 16]) -> [u32; 4] {
        core::array::from_fn(|i| u32::from_le_bytes([a[4 * i], a[4 * i + 1], a[4 * i + 2], a[4 * i + 3]]))
    }

    fn f32x(v: [u32; 4]) -> [u8; 16] {
        let mut o = [0u8; 16];
        for i in 0..4 {
            o[4 * i..4 * i + 4].copy_from_slice(&v[i].to_le_bytes());
        }
        o
    }

    fn l64(a: [u8; 16]) -> [u64; 2] {
        [u64::from_le_bytes(a[..8].try_into().unwrap()), u64::from_le_bytes(a[8..].try_into().unwrap())]
    }

    fn f64x(v: [u64; 2]) -> [u8; 16] {
        let mut o = [0u8; 16];
        o[..8].copy_from_slice(&v[0].to_le_bytes());
        o[8..].copy_from_slice(&v[1].to_le_bytes());
        o
    }

    fn ext5(a: [u8; 16], b: [u8; 16]) -> [u8; 16] {
        core::array::from_fn(|i| if i + 5 < 16 { a[i + 5] } else { b[i - 11] })
    }

    pub fn scalar(k: u8, a: [u8; 16], b: [u8; 16]) -> [u8; 16] {
        let (x16, y16, x32, y32, x64, y64) = (l16(a), l16(b), l32(a), l32(b), l64(a), l64(b));
        match k % OPS {
            0 => core::array::from_fn(|i| a[i].wrapping_add(b[i])),
            1 => f16(core::array::from_fn(|i| x16[i].wrapping_sub(y16[i]))),
            2 => f32x(core::array::from_fn(|i| x32[i].wrapping_add(y32[i]))),
            3 => f64x(core::array::from_fn(|i| x64[i].wrapping_add(y64[i]))),
            4 => core::array::from_fn(|i| if a[i] == b[i] { 0xff } else { 0 }),
            5 => core::array::from_fn(|i| if (a[i] as i8) > (b[i] as i8) { 0xff } else { 0 }),
            6 => core::array::from_fn(|i| a[i].min(b[i])),
            7 => f16(core::array::from_fn(|i| (x16[i] as i16).max(y16[i] as i16) as u16)),
            8 => core::array::from_fn(|i| a[i].saturating_add(b[i])),
            9 => core::array::from_fn(|i| (a[i] as i8).saturating_sub(b[i] as i8) as u8),
            10 => core::array::from_fn(|i| ((a[i] as u16 + b[i] as u16 + 1) >> 1) as u8),
            11 => f16(core::array::from_fn(|i| x16[i].wrapping_mul(y16[i]))),
            12 => f16(core::array::from_fn(|i| ((x16[i] as u32 * y16[i] as u32) >> 16) as u16)),
            13 => core::array::from_fn(|i| if i % 2 == 0 { a[i / 2] } else { b[i / 2] }),
            14 => f16(core::array::from_fn(|i| if i % 2 == 0 { x16[4 + i / 2] } else { y16[4 + i / 2] })),
            15 => core::array::from_fn(|i| a[i] & b[i]),
            16 => core::array::from_fn(|i| !a[i] & b[i]),
            17 => core::array::from_fn(|i| a[i] ^ b[i]),
            18 => core::array::from_fn(|i| {
                let v = if i < 8 { x16[i] } else { y16[i - 8] } as i16;
                v.clamp(0, 255) as u8
            }),
            19 => f32x(core::array::from_fn(|i| {
                let p = |s: [u16; 8], t: [u16; 8], j: usize| (s[j] as i16 as i32).wrapping_mul(t[j] as i16 as i32);
                p(x16, y16, 2 * i).wrapping_add(p(x16, y16, 2 * i + 1)) as u32
            })),
            20 => f64x(core::array::from_fn(|i| (0..8).map(|j| a[8 * i + j].abs_diff(b[8 * i + j]) as u64).sum())),
            21 => f32x(core::array::from_fn(|i| x32[3 - i])),
            22 => f32x(core::array::from_fn(|i| x32[i] << 3)),
            23 => f64x(core::array::from_fn(|i| x64[i] >> 7)),
            24 => f16(core::array::from_fn(|i| ((x16[i] as i16) >> 5) as u16)),
            25 => core::array::from_fn(|i| if i >= 3 { a[i - 3] } else { 0 }),
            26 => f32x(core::array::from_fn(|i| if x32[i] == y32[i] { u32::MAX } else { 0 })),
            27 => f64x(core::array::from_fn(|i| (x64[i] ^ y64[i]).rotate_right(13))),
            28 => f64x(core::array::from_fn(|i| x64[i] ^ y64[i].rotate_left(1))),
            29 => core::array::from_fn(|i| a[i] ^ b[i] ^ ext5(a, b)[i]),
            30 => core::array::from_fn(|i| a[i] ^ (b[i] & !ext5(a, b)[i])),
            31 => core::array::from_fn(|i| a[i] << 4),
            32 => core::array::from_fn(|i| a[i] >> 3),
            33 => core::array::from_fn(|i| ((a[i] as i8) >> 2) as u8),
            34 => core::array::from_fn(|i| a[i].max(b[i])),
            35 => f16(core::array::from_fn(|i| (x16[i] as i16).min(y16[i] as i16) as u16)),
            36 => [*a.iter().max().unwrap(); 16],
            37 => [*a.iter().min().unwrap(); 16],
            38 => f32x([x32.iter().fold(0u32, |s, v| s.wrapping_add(*v)); 4]),
            39 => f16([x16.iter().map(|v| *v as i16).max().unwrap() as u16; 8]),
            40 => [a.iter().fold(0u8, |s, v| s.wrapping_add(*v)); 16],
            41 => f64x([x64[0].wrapping_add(x64[1]); 2]),
            _ => core::array::from_fn(|i| a[i] | b[i]),
        }
    }

    pub fn scalar_mask(a: [u8; 16]) -> u32 {
        (0..16).fold(0, |m, i| m | (((a[i] >> 7) as u32) << i))
    }

    #[cfg(target_arch = "x86_64")]
    pub fn op(k: u8, a: [u8; 16], b: [u8; 16]) -> [u8; 16] {
        use core::arch::x86_64::*;
        if (27..34).contains(&(k % OPS)) || (36..42).contains(&(k % OPS)) {
            return scalar(k, a, b);
        }
        unsafe {
            let x = _mm_loadu_si128(a.as_ptr().cast());
            let y = _mm_loadu_si128(b.as_ptr().cast());
            let r = match k % OPS {
                0 => _mm_add_epi8(x, y),
                1 => _mm_sub_epi16(x, y),
                2 => _mm_add_epi32(x, y),
                3 => _mm_add_epi64(x, y),
                4 => _mm_cmpeq_epi8(x, y),
                5 => _mm_cmpgt_epi8(x, y),
                6 => _mm_min_epu8(x, y),
                7 => _mm_max_epi16(x, y),
                8 => _mm_adds_epu8(x, y),
                9 => _mm_subs_epi8(x, y),
                10 => _mm_avg_epu8(x, y),
                11 => _mm_mullo_epi16(x, y),
                12 => _mm_mulhi_epu16(x, y),
                13 => _mm_unpacklo_epi8(x, y),
                14 => _mm_unpackhi_epi16(x, y),
                15 => _mm_and_si128(x, y),
                16 => _mm_andnot_si128(x, y),
                17 => _mm_xor_si128(x, y),
                18 => _mm_packus_epi16(x, y),
                19 => _mm_madd_epi16(x, y),
                20 => _mm_sad_epu8(x, y),
                21 => _mm_shuffle_epi32::<0x1b>(x),
                22 => _mm_slli_epi32::<3>(x),
                23 => _mm_srli_epi64::<7>(x),
                24 => _mm_srai_epi16::<5>(x),
                25 => _mm_bslli_si128::<3>(x),
                26 => _mm_cmpeq_epi32(x, y),
                34 => _mm_max_epu8(x, y),
                35 => _mm_min_epi16(x, y),
                _ => _mm_or_si128(x, y),
            };
            let mut o = [0u8; 16];
            _mm_storeu_si128(o.as_mut_ptr().cast(), r);
            o
        }
    }

    #[cfg(not(any(target_arch = "x86_64", target_arch = "aarch64")))]
    pub fn op(k: u8, a: [u8; 16], b: [u8; 16]) -> [u8; 16] {
        scalar(k, a, b)
    }

    #[cfg(target_arch = "x86_64")]
    pub fn mask(a: [u8; 16]) -> u32 {
        use core::arch::x86_64::*;
        unsafe { _mm_movemask_epi8(_mm_loadu_si128(a.as_ptr().cast())) as u32 }
    }

    #[cfg(not(any(target_arch = "x86_64", target_arch = "aarch64")))]
    pub fn mask(a: [u8; 16]) -> u32 {
        scalar_mask(a)
    }

    #[cfg(target_arch = "aarch64")]
    pub fn op(k: u8, a: [u8; 16], b: [u8; 16]) -> [u8; 16] {
        use core::arch::aarch64::*;
        unsafe {
            let x = vld1q_u8(a.as_ptr());
            let y = vld1q_u8(b.as_ptr());
            let (x16, y16) = (vreinterpretq_u16_u8(x), vreinterpretq_u16_u8(y));
            let (s16x, s16y) = (vreinterpretq_s16_u8(x), vreinterpretq_s16_u8(y));
            let r = match k % OPS {
                0 => vaddq_u8(x, y),
                1 => vreinterpretq_u8_u16(vsubq_u16(x16, y16)),
                2 => vreinterpretq_u8_u32(vaddq_u32(vreinterpretq_u32_u8(x), vreinterpretq_u32_u8(y))),
                3 => vreinterpretq_u8_u64(vaddq_u64(vreinterpretq_u64_u8(x), vreinterpretq_u64_u8(y))),
                4 => vceqq_u8(x, y),
                5 => vcgtq_s8(vreinterpretq_s8_u8(x), vreinterpretq_s8_u8(y)),
                6 => vminq_u8(x, y),
                7 => vreinterpretq_u8_s16(vmaxq_s16(s16x, s16y)),
                8 => vqaddq_u8(x, y),
                9 => vreinterpretq_u8_s8(vqsubq_s8(vreinterpretq_s8_u8(x), vreinterpretq_s8_u8(y))),
                10 => vrhaddq_u8(x, y),
                11 => vreinterpretq_u8_u16(vmulq_u16(x16, y16)),
                12 => {
                    let lo = vmull_u16(vget_low_u16(x16), vget_low_u16(y16));
                    let hi = vmull_high_u16(x16, y16);
                    vreinterpretq_u8_u16(vuzp2q_u16(vreinterpretq_u16_u32(lo), vreinterpretq_u16_u32(hi)))
                }
                13 => vzip1q_u8(x, y),
                14 => vreinterpretq_u8_u16(vzip2q_u16(x16, y16)),
                15 => vandq_u8(x, y),
                16 => vbicq_u8(y, x),
                17 => veorq_u8(x, y),
                18 => vcombine_u8(vqmovun_s16(s16x), vqmovun_s16(s16y)),
                19 => {
                    let lo = vmull_s16(vget_low_s16(s16x), vget_low_s16(s16y));
                    let hi = vmull_high_s16(s16x, s16y);
                    vreinterpretq_u8_s32(vpaddq_s32(lo, hi))
                }
                20 => vreinterpretq_u8_u64(vpaddlq_u32(vpaddlq_u16(vpaddlq_u8(vabdq_u8(x, y))))),
                21 => {
                    let r = vrev64q_u32(vreinterpretq_u32_u8(x));
                    vreinterpretq_u8_u32(vextq_u32::<2>(r, r))
                }
                22 => vreinterpretq_u8_u32(vshlq_n_u32::<3>(vreinterpretq_u32_u8(x))),
                23 => vreinterpretq_u8_u64(vshrq_n_u64::<7>(vreinterpretq_u64_u8(x))),
                24 => vreinterpretq_u8_s16(vshrq_n_s16::<5>(s16x)),
                25 => vextq_u8::<13>(vdupq_n_u8(0), x),
                26 => vreinterpretq_u8_u32(vceqq_u32(vreinterpretq_u32_u8(x), vreinterpretq_u32_u8(y))),
                #[cfg(target_feature = "sha3")]
                27 => vreinterpretq_u8_u64(vxarq_u64::<13>(vreinterpretq_u64_u8(x), vreinterpretq_u64_u8(y))),
                #[cfg(target_feature = "sha3")]
                28 => vreinterpretq_u8_u64(vrax1q_u64(vreinterpretq_u64_u8(x), vreinterpretq_u64_u8(y))),
                #[cfg(target_feature = "sha3")]
                29 => veor3q_u8(x, y, vextq_u8::<5>(x, y)),
                #[cfg(target_feature = "sha3")]
                30 => vbcaxq_u8(x, y, vextq_u8::<5>(x, y)),
                #[cfg(not(target_feature = "sha3"))]
                27..=30 => return scalar(k, a, b),
                31 => vshlq_n_u8::<4>(x),
                32 => vshrq_n_u8::<3>(x),
                33 => vreinterpretq_u8_s8(vshrq_n_s8::<2>(vreinterpretq_s8_u8(x))),
                34 => vmaxq_u8(x, y),
                35 => vreinterpretq_u8_s16(vminq_s16(s16x, s16y)),
                36 => vdupq_n_u8(vmaxvq_u8(x)),
                37 => vdupq_n_u8(vminvq_u8(x)),
                38 => vreinterpretq_u8_u32(vdupq_n_u32(vaddvq_u32(vreinterpretq_u32_u8(x)))),
                39 => vreinterpretq_u8_s16(vdupq_n_s16(vmaxvq_s16(s16x))),
                40 => vdupq_n_u8(vaddvq_u8(x)),
                41 => vreinterpretq_u8_u64(vdupq_n_u64(vaddvq_u64(vreinterpretq_u64_u8(x)))),
                _ => vorrq_u8(x, y),
            };
            let mut o = [0u8; 16];
            vst1q_u8(o.as_mut_ptr(), r);
            o
        }
    }

    #[cfg(target_arch = "aarch64")]
    fn neon_mask(v: core::arch::aarch64::uint8x16_t) -> u32 {
        use core::arch::aarch64::*;
        unsafe {
            let weights: [u8; 16] = [1, 2, 4, 8, 16, 32, 64, 128, 1, 2, 4, 8, 16, 32, 64, 128];
            let bits = vandq_u8(vshrq_n_u8::<7>(v), vdupq_n_u8(1));
            let w = vmulq_u8(bits, vld1q_u8(weights.as_ptr()));
            vaddv_u8(vget_low_u8(w)) as u32 | (vaddv_u8(vget_high_u8(w)) as u32) << 8
        }
    }

    #[cfg(target_arch = "aarch64")]
    pub fn mask(a: [u8; 16]) -> u32 {
        neon_mask(unsafe { core::arch::aarch64::vld1q_u8(a.as_ptr()) })
    }

    #[cfg(target_arch = "aarch64")]
    pub fn group_match(group: &[u8], tag: u8) -> u32 {
        use core::arch::aarch64::*;
        assert!(group.len() >= 16);
        neon_mask(unsafe { vceqq_u8(vld1q_u8(group.as_ptr()), vdupq_n_u8(tag)) })
    }

    #[cfg(target_arch = "x86_64")]
    pub fn group_match(group: &[u8], tag: u8) -> u32 {
        use core::arch::x86_64::*;
        assert!(group.len() >= 16);
        unsafe {
            let g = _mm_loadu_si128(group.as_ptr().cast());
            _mm_movemask_epi8(_mm_cmpeq_epi8(g, _mm_set1_epi8(tag as i8))) as u32
        }
    }

    #[cfg(not(any(target_arch = "x86_64", target_arch = "aarch64")))]
    pub fn group_match(group: &[u8], tag: u8) -> u32 {
        (0..16).fold(0, |m, i| if group[i] == tag { m | 1 << i } else { m })
    }

    #[cfg(target_arch = "aarch64")]
    pub fn group8(group: &[u8], tag: u8) -> (u64, u64) {
        use core::arch::aarch64::*;
        assert!(group.len() >= 8);
        unsafe {
            let g = vld1_u8(group.as_ptr());
            let hits = vget_lane_u64::<0>(vreinterpret_u64_u8(vceq_u8(g, vdup_n_u8(tag))));
            let special = vget_lane_u64::<0>(vreinterpret_u64_u8(vcltz_s8(vreinterpret_s8_u8(g))));
            (hits & 0x8080_8080_8080_8080, special)
        }
    }

    #[cfg(not(target_arch = "aarch64"))]
    pub fn group8(group: &[u8], tag: u8) -> (u64, u64) {
        assert!(group.len() >= 8);
        (0..8).fold((0, 0), |(hits, special), i| {
            let hits = if group[i] == tag { hits | 0x80 << (8 * i) } else { hits };
            let special = if group[i] >= 0x80 { special | 0xff << (8 * i) } else { special };
            (hits, special)
        })
    }
}
"#;

pub const SIMD_CHAIN_MAX: u64 = 6;
pub const SIMD_OPS: u64 = 43;
pub const SIMD_FILL_MAX: u64 = 60;

impl Gen {
    pub fn simd_stmt(&mut self, out: &mut Vec<Stmt>) {
        match self.prng.below(4) {
            0 => self.simd_chain(out),
            1 => self.simd_probe(out),
            2 => self.simd_probe8(out),
            _ => self.simd_scalar(out),
        }
    }

    fn simd_chain(&mut self, out: &mut Vec<Stmt>) {
        let x = self.expr(&Ty::u64(), 2);
        let y = self.expr(&Ty::u64(), 2);
        let ops: Vec<String> = (0..self.between(1, SIMD_CHAIN_MAX))
            .map(|_| format!("{}u8", self.prng.below(SIMD_OPS)))
            .collect();
        let ops = ops.join(", ");
        out.push(Stmt::line(
            format!("{{ let x: u64 = $0; let y: u64 = $1; let mut a = [0u8; 16]; let mut b = [0u8; 16]; for i in 0..16 {{ a[i] = (x >> ((i % 8) * 8)) as u8 ^ i as u8; b[i] = y.rotate_left(i as u32 * 5) as u8; }} let mut acc = 0u64; for k in [{ops}] {{ let r = vx::op(k, a, b); acc = mix(acc, u64::from_le_bytes(r[..8].try_into().unwrap()) ^ u64::from_le_bytes(r[8..].try_into().unwrap()).rotate_left(1) ^ vx::mask(r) as u64); b = a; a = r; }} *h = mix(*h, acc); }}"),
            vec![x, y],
        ));
    }

    fn simd_probe(&mut self, out: &mut Vec<Stmt>) {
        let seed = self.expr(&Ty::u64(), 2);
        let fill = self.between(0, SIMD_FILL_MAX);
        out.push(Stmt::line(
            format!("{{ let seed: u64 = $0; let mut ctrl = [0xffu8; 80]; for i in 0..{fill}u64 {{ let pos = (seed.wrapping_add(i).wrapping_mul(0x9e37_79b9_7f4a_7c15) >> 58) as usize; ctrl[pos] = (seed.wrapping_mul(i + 3) >> 57) as u8; if pos < 16 {{ ctrl[64 + pos] = ctrl[pos]; }} }} let tag = (seed >> 57) as u8; let mut pos = (seed % 64) as usize; let mut found: Vec<u64> = Vec::new(); for _ in 0..5 {{ let hits = vx::group_match(&ctrl[pos..], tag); let empty = vx::group_match(&ctrl[pos..], 0xff); let mut bits = hits; while bits != 0 {{ found.push(((pos + bits.trailing_zeros() as usize) % 64) as u64); bits &= bits - 1; }} if empty != 0 {{ found.push(1000 + empty.trailing_zeros() as u64); break; }} pos = (pos + 16) % 64; }} *h = mix(*h, g_fold(&found, tag as u64)); }}"),
            vec![seed],
        ));
    }

    fn simd_probe8(&mut self, out: &mut Vec<Stmt>) {
        let seed = self.expr(&Ty::u64(), 2);
        let fill = self.between(0, SIMD_FILL_MAX);
        out.push(Stmt::line(
            format!("{{ let seed: u64 = $0; let mut ctrl = [0xffu8; 72]; for i in 0..{fill}u64 {{ let pos = (seed.wrapping_add(i).wrapping_mul(0x9e37_79b9_7f4a_7c15) >> 58) as usize; ctrl[pos] = if i % 7 == 3 {{ 0x80 }} else {{ (seed.wrapping_mul(i + 3) >> 57) as u8 }}; if pos < 8 {{ ctrl[64 + pos] = ctrl[pos]; }} }} let tag = (seed >> 57) as u8; let mut pos = (seed % 64) as usize; let mut found: Vec<u64> = Vec::new(); for _ in 0..9 {{ let (hits, special) = vx::group8(&ctrl[pos..], tag); let mut bits = hits; while bits != 0 {{ found.push(((pos + bits.trailing_zeros() as usize / 8) % 64) as u64); bits &= bits - 1; }} if special != 0 {{ found.push(1000 + special.trailing_zeros() as u64 / 8); found.push(special); break; }} pos = (pos + 8) % 64; }} *h = mix(*h, g_fold(&found, tag as u64)); }}"),
            vec![seed],
        ));
    }

    fn simd_scalar(&mut self, out: &mut Vec<Stmt>) {
        let x = self.expr(&Ty::u64(), 2);
        let k = self.expr(&Ty::u64(), 2);
        out.push(Stmt::line(
            "{ let x: u64 = $0; let k = ($1 % vx::OPS as u64) as u8; let a: [u8; 16] = core::array::from_fn(|i| (x.rotate_right(i as u32 * 3) as u8).wrapping_mul(i as u8 + 1)); let b: [u8; 16] = core::array::from_fn(|i| a[15 - i] ^ 0x5a); let fast = vx::op(k, a, b); let slow = vx::scalar(k, a, b); *h = mix(*h, g_fold(&fast, (fast == slow) as u64 ^ (vx::mask(fast) as u64) << 1 ^ (vx::scalar_mask(slow) as u64) << 20)); }".to_string(),
            vec![x, k],
        ));
    }
}
