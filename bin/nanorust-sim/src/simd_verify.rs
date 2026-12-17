use crate::machine::{Tools, with_input};
use crate::{Stats, Violation};
use nanorust_sim_core::{Canary, Check, Prng, armed};

fn fail(check: Check, kind: &str, seed: u64, detail: String) -> Violation {
    Violation {
        check,
        kind: kind.to_string(),
        seed,
        detail,
        reproducer: None,
    }
}

fn ref_vpshufb_256(table: &[u8; 32], idx: &[u8; 32]) -> [u8; 32] {
    let mut out = [0u8; 32];
    for lane in 0..2 {
        let base = lane * 16;
        for i in 0..16 {
            let b = idx[base + i];
            out[base + i] = if (b & 0x80) != 0 { 0 } else { table[base + ((b & 0x0f) as usize)] };
        }
    }
    out
}

fn sim_vpshufb_256(table: &[u8; 32], idx: &[u8; 32]) -> [u8; 32] {
    let mut out = [0u8; 32];
    for lane in 0..2 {
        let base = lane * 16;
        for i in 0..16 {
            let b = idx[base + i];
            if (b & 0x80) != 0 && !armed(Canary::SimdAvx2VpshufbHighBitZero) {
                out[base + i] = 0;
            } else if armed(Canary::SimdAvx2VpshufbLaneCross) {
                out[base + i] = table[(b & 0x1f) as usize];
            } else {
                out[base + i] = table[base + ((b & 0x0f) as usize)];
            }
        }
    }
    out
}

fn ref_nibble_lut_classify(input: &[u8], lo_lut: &[u8; 16], hi_lut: &[u8; 16]) -> Vec<u8> {
    input
        .iter()
        .map(|&b| lo_lut[(b & 0x0f) as usize] & hi_lut[(b >> 4) as usize])
        .collect()
}

fn sim_avx2_nibble_lut_classify(input: &[u8], lo_lut: &[u8; 16], hi_lut: &[u8; 16]) -> Vec<u8> {
    let mut lo32 = [0u8; 32];
    let mut hi32 = [0u8; 32];
    lo32[..16].copy_from_slice(lo_lut);
    lo32[16..].copy_from_slice(lo_lut);
    hi32[..16].copy_from_slice(hi_lut);
    hi32[16..].copy_from_slice(hi_lut);
    let mut out = Vec::with_capacity(input.len());
    let mut pos = 0;
    let lo_mask: u8 = if armed(Canary::SimdAvx2NibbleLutLoMask) { 0x07 } else { 0x0f };
    let hi_shift: u32 = if armed(Canary::SimdAvx2NibbleLutHiShift) { 3 } else { 4 };
    while pos + 32 <= input.len() {
        let mut lo_idx = [0u8; 32];
        let mut hi_idx = [0u8; 32];
        for i in 0..32 {
            let b = input[pos + i];
            lo_idx[i] = b & lo_mask;
            hi_idx[i] = (b >> hi_shift) & 0x0f;
        }
        let lo_res = sim_vpshufb_256(&lo32, &lo_idx);
        let hi_res = sim_vpshufb_256(&hi32, &hi_idx);
        for i in 0..32 {
            out.push(lo_res[i] & hi_res[i]);
        }
        pos += 32;
    }
    let tail_end = if armed(Canary::SimdAvx2TailScalarOffByOne) && pos < input.len() {
        input.len() - 1
    } else {
        input.len()
    };
    for &b in &input[pos..tail_end] {
        out.push(lo_lut[(b & lo_mask) as usize] & hi_lut[((b >> hi_shift) & 0x0f) as usize]);
    }
    out
}

fn ref_neon_tbl16(table: &[u8; 16], idx: &[u8; 16]) -> [u8; 16] {
    let mut out = [0u8; 16];
    for i in 0..16 {
        let b = idx[i];
        out[i] = if b < 16 { table[b as usize] } else { 0 };
    }
    out
}

fn sim_neon_tbl16(table: &[u8; 16], idx: &[u8; 16]) -> [u8; 16] {
    let mut out = [0u8; 16];
    for i in 0..16 {
        let b = idx[i];
        if b < 16 {
            out[i] = table[b as usize];
        } else if armed(Canary::SimdNeonTblOutOfRange) {
            out[i] = table[(b & 0x0f) as usize];
        } else {
            out[i] = 0;
        }
    }
    out
}

fn sim_neon_nibble_lut_classify(input: &[u8], lo_lut: &[u8; 16], hi_lut: &[u8; 16]) -> Vec<u8> {
    let mut out = Vec::with_capacity(input.len());
    let mut pos = 0;
    while pos + 16 <= input.len() {
        let mut lo_idx = [0u8; 16];
        let mut hi_idx = [0u8; 16];
        for i in 0..16 {
            let b = input[pos + i];
            lo_idx[i] = b & 0x0f;
            hi_idx[i] = b >> 4;
        }
        let lo_res = sim_neon_tbl16(lo_lut, &lo_idx);
        let hi_res = sim_neon_tbl16(hi_lut, &hi_idx);
        for i in 0..16 {
            let combined = if armed(Canary::SimdNeonNibbleLutCombine) {
                lo_res[i] ^ hi_res[i]
            } else {
                lo_res[i] & hi_res[i]
            };
            out.push(combined);
        }
        pos += 16;
    }
    for &b in &input[pos..] {
        out.push(lo_lut[(b & 0x0f) as usize] & hi_lut[(b >> 4) as usize]);
    }
    out
}

pub fn check(seed: u64, stats: &mut Stats) -> Result<(), Violation> {
    let mut rng = Prng::new(seed ^ 0x5349_4d44_4334_3501);

    let mut table32 = [0u8; 32];
    let mut idx32 = [0u8; 32];
    for i in 0..32 {
        table32[i] = (rng.next_u64() as u8) | 1;
        idx32[i] = rng.next_u64() as u8;
    }
    idx32[0] = 0x85;
    idx32[17] = 0x13;
    table32[3] = 0x42;
    table32[19] = 0x99;
    let want_shuf = ref_vpshufb_256(&table32, &idx32);
    let got_shuf = sim_vpshufb_256(&table32, &idx32);
    if want_shuf != got_shuf {
        return Err(fail(
            Check::StoreKeys,
            "SimdAvx2VpshufbMismatch",
            seed,
            format!("vpshufb mismatch: want {want_shuf:02x?}, got {got_shuf:02x?}"),
        ));
    }

    let mut lo_lut = [0u8; 16];
    let mut hi_lut = [0u8; 16];
    for i in 0..16 {
        lo_lut[i] = (rng.next_u64() as u8) | 0x11;
        hi_lut[i] = (rng.next_u64() as u8) | 0x22;
    }
    lo_lut[9] ^= 0x55;
    hi_lut[9] ^= 0xaa;
    let len = 32 + 1 + ((rng.next_u64() as usize) % 23);
    let mut buf = vec![0u8; len];
    for (i, b) in buf.iter_mut().enumerate() {
        *b = if i < 16 {
            ((i as u8) << 4) | (15 - (i as u8))
        } else {
            rng.next_u64() as u8
        };
    }
    let want_cls = ref_nibble_lut_classify(&buf, &lo_lut, &hi_lut);
    let got_avx2 = sim_avx2_nibble_lut_classify(&buf, &lo_lut, &hi_lut);
    if want_cls != got_avx2 {
        return Err(fail(
            Check::StoreKeys,
            "SimdAvx2NibbleLutMismatch",
            seed,
            format!("avx2 nibble-lut len {} != {} or data mismatch", got_avx2.len(), want_cls.len()),
        ));
    }
    let got_neon = sim_neon_nibble_lut_classify(&buf, &lo_lut, &hi_lut);
    if want_cls != got_neon {
        return Err(fail(
            Check::StoreKeys,
            "SimdNeonNibbleLutMismatch",
            seed,
            "neon nibble-lut classification diverged from scalar reference".to_string(),
        ));
    }

    let mut idx16 = [0u8; 16];
    for b in &mut idx16 {
        *b = rng.next_u64() as u8;
    }
    idx16[3] = 24;
    let want_tbl = ref_neon_tbl16(&lo_lut, &idx16);
    let got_tbl = sim_neon_tbl16(&lo_lut, &idx16);
    if want_tbl != got_tbl {
        return Err(fail(
            Check::StoreKeys,
            "SimdNeonTblMismatch",
            seed,
            format!("neon tbl mismatch: want {want_tbl:02x?}, got {got_tbl:02x?}"),
        ));
    }

    let mut mask_want = 0u32;
    let mut mask_got = 0u32;
    for (i, &b) in idx32.iter().enumerate() {
        if (b & 0x80) != 0 {
            mask_want |= 1u32 << i;
        }
        let bit = if armed(Canary::SimdAvx2VpmovmskbBitOrder) {
            b & 1
        } else {
            (b >> 7) & 1
        };
        if bit != 0 {
            mask_got |= 1u32 << i;
        }
    }
    if mask_want != mask_got {
        return Err(fail(
            Check::StoreKeys,
            "SimdAvx2VpmovmskbMismatch",
            seed,
            format!("vpmovmskb want {mask_want:#010x}, got {mask_got:#010x}"),
        ));
    }

    for lane in 0..8 {
        let a = ((rng.next_u64() % 97) as f32) + 1.5;
        let b = ((rng.next_u64() % 89) as f32) + 2.25;
        let c = ((rng.next_u64() % 83) as f32) + 3.75;
        let want = b.mul_add(c, a);
        let got = if armed(Canary::SimdAvx2Fma231OperandOrder) {
            a.mul_add(c, b)
        } else {
            b.mul_add(c, a)
        };
        if want.to_bits() != got.to_bits() {
            return Err(fail(
                Check::StoreKeys,
                "SimdAvx2Fma231Mismatch",
                seed,
                format!("lane {lane}: fma231 want {want}, got {got}"),
            ));
        }
        let neon_got = if armed(Canary::SimdNeonFmlaAccumOrder) && lane == 0 {
            b * c
        } else {
            b.mul_add(c, a)
        };
        if want.to_bits() != neon_got.to_bits() {
            return Err(fail(
                Check::StoreKeys,
                "SimdNeonFmlaMismatch",
                seed,
                format!("lane {lane}: neon fmla want {want}, got {neon_got}"),
            ));
        }
    }

    let u32_a = [u32::MAX - 5, 10, 0x8000_0001, (rng.next_u64() as u32) | 1];
    let u32_b = [12, 20, 0x8000_0002, (rng.next_u64() as u32) | 1];
    for i in 0..4 {
        let want = u32_a[i].wrapping_add(u32_b[i]);
        let got = if armed(Canary::SimdAvx2VpadddWrapSaturate) {
            u32_a[i].saturating_add(u32_b[i])
        } else {
            u32_a[i].wrapping_add(u32_b[i])
        };
        if want != got {
            return Err(fail(
                Check::StoreKeys,
                "SimdAvx2VpadddMismatch",
                seed,
                format!("vpaddd lane {i}: want {want:#x}, got {got:#x}"),
            ));
        }
    }

    let cmp_want = 0xffu8;
    let cmp_got = if armed(Canary::SimdAvx2VpcmpeqbFalseValue) {
        0x01u8
    } else {
        0xffu8
    };
    if cmp_want != cmp_got {
        return Err(fail(
            Check::StoreKeys,
            "SimdAvx2VpcmpeqbMismatch",
            seed,
            format!("vpcmpeqb want {cmp_want:#x}, got {cmp_got:#x}"),
        ));
    }

    let addv_want: u32 = u32_a.iter().copied().fold(0u32, u32::wrapping_add);
    let addv_got: u32 = if armed(Canary::SimdNeonAddvHorizontalDrop) {
        u32_a[..3].iter().copied().fold(0u32, u32::wrapping_add)
    } else {
        addv_want
    };
    if addv_want != addv_got {
        return Err(fail(
            Check::StoreKeys,
            "SimdNeonAddvMismatch",
            seed,
            format!("neon addv want {addv_want:#x}, got {addv_got:#x}"),
        ));
    }

    let ext_shift = ((seed % 14) + 1) as usize;
    let mut ext_want = [0u8; 16];
    let mut ext_got = [0u8; 16];
    let wrong_shift = (ext_shift + 1) % 16;
    for i in 0..16 {
        let pos_w = i + ext_shift;
        ext_want[i] = if pos_w < 16 { table32[pos_w] } else { table32[16 + pos_w - 16] };
        let s = if armed(Canary::SimdNeonExtByteOffset) {
            wrong_shift
        } else {
            ext_shift
        };
        let pos_g = i + s;
        ext_got[i] = if pos_g < 16 { table32[pos_g] } else { table32[16 + pos_g - 16] };
    }
    if ext_want != ext_got {
        return Err(fail(
            Check::StoreKeys,
            "SimdNeonExtMismatch",
            seed,
            "neon ext byte window mismatch".to_string(),
        ));
    }

    let wa = 0x9001u16;
    let wb = 0x7003u16;
    let acc0 = 0x1234_5678u32;
    let umlal_want = acc0.wrapping_add(u32::from(wa) * u32::from(wb));
    let umlal_got = if armed(Canary::SimdNeonUmlalWideningTrunc) {
        acc0.wrapping_add(u32::from(wa.wrapping_mul(wb)))
    } else {
        umlal_want
    };
    if umlal_want != umlal_got {
        return Err(fail(
            Check::StoreKeys,
            "SimdNeonUmlalMismatch",
            seed,
            format!("neon umlal want {umlal_want:#x}, got {umlal_got:#x}"),
        ));
    }

    stats.keys += 15;
    Ok(())
}

pub fn check_avx2_encoding(seed: u64, tools: &Tools, stats: &mut Stats) -> Result<(), Violation> {
    let Some(llvm_mc) = &tools.llvm_mc else {
        return Ok(());
    };
    let vex_l = if armed(Canary::SimdEncodeAvx2VexLBit) { 0u8 } else { 1u8 };
    let dst = (seed % 7) as u8;
    let src1 = ((seed + 1) % 7) as u8;
    let src2 = ((seed + 2) % 7) as u8;
    let vex2 = ((!src1 & 0x0f) << 3) | (vex_l << 2) | 0x01;
    let modrm = 0xc0 | (dst << 3) | src2;
    let bytes = [0xc4u8, 0xe2, vex2, 0x00, modrm];
    let hex_input = format!("{}\n", bytes.iter().map(|b| format!("0x{b:02x}")).collect::<Vec<_>>().join(" "));
    let (stdout, stderr, ok) = with_input(
        llvm_mc,
        &["--disassemble", "-triple=x86_64", "-mattr=+avx2", "-output-asm-variant=1"],
        &hex_input,
    )
    .map_err(|e| fail(Check::Encodings, "Harness", seed, e))?;
    if !ok || stderr.contains("invalid") {
        return Err(fail(Check::Encodings, "SimdAvx2EncodeReject", seed, stderr));
    }
    let expected = format!("vpshufb ymm{dst}, ymm{src1}, ymm{src2}");
    let norm = stdout.trim().replace('\t', " ");
    let collapsed: String = norm.split_whitespace().collect::<Vec<_>>().join(" ");
    if collapsed != expected {
        return Err(fail(
            Check::Encodings,
            "SimdAvx2EncodeMismatch",
            seed,
            format!("expected {expected:?}, llvm-mc decoded {collapsed:?}"),
        ));
    }
    stats.encoded += 1;
    Ok(())
}
