use ruint::aliases::U256;
use std::hint::black_box;
use std::time::Instant;

fn mix(mut checksum: u64, value: U256) -> u64 {
    let limbs = value.as_limbs();
    for limb in limbs {
        checksum = checksum.rotate_left(7) ^ limb;
        checksum = checksum.wrapping_mul(0x9e37_79b9_7f4a_7c15);
    }
    checksum
}

fn main() {
    let iterations: u64 = std::env::args().nth(1).and_then(|value| value.parse().ok()).unwrap_or(100_000);
    let a = U256::from_limbs([
        0x0123_4567_89ab_cdef,
        0xfedc_ba98_7654_3210,
        0x0f0f_0f0f_0f0f_0f0f,
        0x1122_3344_5566_7788,
    ]);
    let b = U256::from_limbs([
        0x9e37_79b9_7f4a_7c15,
        0xbf58_476d_1ce4_e5b9,
        0x94d0_49bb_1331_11eb,
        0x2545_f491_4f6c_dd1d,
    ]);
    let dividend = U256::from_limbs([
        0xffff_ffff_ffff_fffb,
        0xeeee_eeee_eeee_eeee,
        0xdddd_dddd_dddd_dddd,
        0xcccc_cccc_cccc_cccc,
    ]);
    let moduli = [
        U256::from_limbs([0xffff_ffff_ffff_fffb, 0x0000_0000_0000_0001, 0, 0]),
        U256::from_limbs([0xffff_ffff_ffff_ffff, 0xffff_ffff_ffff_ffff, 0xffff_ffff_ffff_ffff, 0x7fff_ffff_ffff_ffff]),
        U256::from_limbs([0xffff_ffff_ffff_ffc5, 0x0000_0000_0000_0000, 0, 0]),
        U256::from_limbs([
            0xa1b2_c3d4_e5f6_0708,
            0x1020_3040_5060_7080,
            0x90a0_b0c0_d0e0_f001,
            0x0102_0304_0506_0708,
        ]),
    ];
    let mut checksum = 0u64;

    let start = Instant::now();
    let mut acc = a;
    for _ in 0..iterations {
        acc = acc.wrapping_add(black_box(b));
    }
    checksum = mix(checksum, acc);
    let add_ns = start.elapsed().as_nanos() as f64 / iterations.max(1) as f64;

    let start = Instant::now();
    let mut acc = a;
    for _ in 0..iterations {
        acc = acc.wrapping_sub(black_box(b));
    }
    checksum = mix(checksum, acc);
    let sub_ns = start.elapsed().as_nanos() as f64 / iterations.max(1) as f64;

    let start = Instant::now();
    let mut acc = a;
    for _ in 0..iterations {
        acc = black_box(acc).wrapping_mul(black_box(b));
    }
    checksum = mix(checksum, acc);
    let mul_ns = start.elapsed().as_nanos() as f64 / iterations.max(1) as f64;

    let start = Instant::now();
    let mut acc = a;
    for index in 0..iterations {
        let amount = (index as usize) & 255;
        acc = acc.wrapping_shl(amount) ^ acc.wrapping_shr(256 - amount);
    }
    checksum = mix(checksum, acc);
    let shift_ns = start.elapsed().as_nanos() as f64 / iterations.max(1) as f64;

    let start = Instant::now();
    let mut bits = 0u64;
    for index in 0..iterations {
        let x = if index & 1 == 0 { black_box(a) } else { black_box(b) };
        bits = bits.rotate_left(1) | u64::from(x < black_box(b));
    }
    checksum = checksum.rotate_left(5) ^ bits;
    let cmp_ns = start.elapsed().as_nanos() as f64 / iterations.max(1) as f64;

    let start = Instant::now();
    let mut acc = U256::ZERO;
    let divisor = b | U256::ONE;
    for _ in 0..iterations {
        let (q, r) = black_box(dividend).div_rem(black_box(divisor));
        acc = acc.wrapping_add(q ^ r);
    }
    checksum = mix(checksum, acc);
    let divrem_ns = start.elapsed().as_nanos() as f64 / iterations.max(1) as f64;

    let start = Instant::now();
    let mut acc = U256::ZERO;
    for index in 0..iterations {
        let modulus = moduli[(index as usize) % moduli.len()];
        let result = black_box(a).add_mod(black_box(b), modulus);
        acc = acc.wrapping_add(result);
    }
    checksum = mix(checksum, acc);
    let addmod_ns = start.elapsed().as_nanos() as f64 / iterations.max(1) as f64;

    let start = Instant::now();
    let mut acc = U256::ZERO;
    for index in 0..iterations {
        let modulus = moduli[(index as usize) % moduli.len()];
        let result = black_box(a).mul_mod(black_box(b), modulus);
        acc = acc.wrapping_add(result);
    }
    checksum = mix(checksum, acc);
    let mulmod_ns = start.elapsed().as_nanos() as f64 / iterations.max(1) as f64;

    let start = Instant::now();
    let exp_iterations = iterations / 1000 + 1;
    let mut acc = U256::ZERO;
    for _ in 0..exp_iterations {
        let result = black_box(a).wrapping_pow(black_box(b));
        acc = acc.wrapping_add(result);
    }
    checksum = mix(checksum, acc);
    let exp_ns = start.elapsed().as_nanos() as f64 / exp_iterations.max(1) as f64;

    println!(
        "iterations={iterations} add_ns={add_ns:.2} sub_ns={sub_ns:.2} mul_ns={mul_ns:.2} shift_ns={shift_ns:.2} cmp_ns={cmp_ns:.2} divrem_ns={divrem_ns:.2} addmod_ns={addmod_ns:.2} mulmod_ns={mulmod_ns:.2} exp_ns={exp_ns:.2} checksum={checksum:016x}"
    );
}
