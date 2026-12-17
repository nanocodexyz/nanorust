// RUN: env NANORUST_NO_FALLBACK=1 %rustc --edition=2024 -C opt-level=3 -C panic=abort %backend --emit=obj -o "%t.o" "%s"
// RUN: %llvm-objdump --disassemble --no-show-raw-insn "%t.o" | %FileCheck "%s"
// RUN: env NANORUST_NO_FALLBACK=1 %rustc --edition=2024 -C opt-level=0 %backend -o "%t.o0" "%s"
// RUN: "%t.o0" > "%t.o0.out"
// RUN: env NANORUST_NO_FALLBACK=1 %rustc --edition=2024 -C opt-level=3 %backend -o "%t.o3" "%s"
// RUN: "%t.o3" > "%t.o3.out"
// RUN: python3 -c "import sys; assert open(sys.argv[1]).read() == open(sys.argv[2]).read()" "%t.o0.out" "%t.o3.out"

use std::hint::black_box;

const RC: [u64; 24] = [
    0x0000000000000001, 0x0000000000008082, 0x800000000000808a, 0x8000000080008000,
    0x000000000000808b, 0x0000000080000001, 0x8000000080008081, 0x8000000000008009,
    0x000000000000008a, 0x0000000000000088, 0x0000000080008009, 0x000000008000000a,
    0x000000008000808b, 0x800000000000008b, 0x8000000000008089, 0x8000000000008003,
    0x8000000000008002, 0x8000000000000080, 0x000000000000800a, 0x800000008000000a,
    0x8000000080008081, 0x8000000000008080, 0x0000000080000001, 0x8000000080008008,
];

const PI: [usize; 24] = [
    10, 7, 11, 17, 18, 3, 5, 16, 8, 21, 24, 4, 15, 23, 19, 13, 12, 2, 20, 14, 22, 9, 6, 1,
];

const RHO: [u32; 24] = [
    1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 2, 14, 27, 41, 56, 8, 25, 43, 62, 18, 39, 61, 20, 44,
];

// CHECK-LABEL: <c51_01_keccak_p24>:
// CHECK-NOT: panic_bounds_check
// CHECK-NOT: pxor
// CHECK-NOT: movdqu
// CHECK-NOT: movups
// CHECK: {{retq|ret}}
#[unsafe(no_mangle)]
#[inline(never)]
pub fn c51_01_keccak_p24(state: &mut [u64; 25]) {
    let round_consts = RC.last_chunk::<24>().expect("checked");
    for rc in round_consts {
        let mut array = [0u64; 5];
        for x in 0..5 {
            for y in 0..5 {
                array[x] ^= state[5 * y + x];
            }
        }
        for x in 0..5 {
            let t1 = array[(x + 4) % 5];
            let t2 = array[(x + 1) % 5].rotate_left(1);
            for y in 0..5 {
                state[5 * y + x] ^= t1 ^ t2;
            }
        }
        let mut last = state[1];
        for x in 0..24 {
            array[0] = state[PI[x]];
            state[PI[x]] = last.rotate_left(RHO[x]);
            last = array[0];
        }
        for y_step in 0..5 {
            let y = 5 * y_step;
            array.copy_from_slice(&state[y..][..5]);
            for x in 0..5 {
                let t1 = !array[(x + 1) % 5];
                let t2 = array[(x + 2) % 5];
                state[y + x] = array[x] ^ (t1 & t2);
            }
        }
        state[0] ^= *rc;
    }
}

// CHECK-LABEL: <c51_02_batch_promote_20_lanes>:
// CHECK-NOT: panic_bounds_check
// CHECK: {{retq|ret}}
#[unsafe(no_mangle)]
#[inline(never)]
pub fn c51_02_batch_promote_20_lanes(buf: &mut [u64; 20], rounds: usize) {
    for r in 0..rounds {
        let k = (r as u64).wrapping_mul(0x9e37_79b9_7f4a_7c15);
        for i in 0..20 {
            let next = buf[(i + 1) % 20];
            buf[i] = buf[i].rotate_left(((i % 7) + 1) as u32) ^ next.wrapping_add(k);
        }
    }
}

#[unsafe(no_mangle)]
#[inline(never)]
pub fn c51_03_cond_dirty_promote(buf: &mut [u64; 8], n: usize, threshold: u64) {
    for i in 0..n {
        let v = (i as u64).wrapping_mul(17);
        buf[0] = buf[0].wrapping_add(v);
        if v > threshold {
            buf[1] = buf[1].wrapping_add(buf[0]);
            buf[7] ^= v;
        }
    }
}

#[unsafe(no_mangle)]
#[inline(never)]
pub fn c51_04_template_o0_ops(x: i64, y: u64, n: usize) -> u128 {
    let mut wide: u128 = 0x1234_5678_9abc_def0_fedc_ba98_7654_3210;
    let z = u128::from(y);
    let s = (x as i128) as u128;
    wide = wide.wrapping_add(z).wrapping_add(s);
    let picked = if (n & 1) == 0 { y.wrapping_add(7) } else { y.wrapping_sub(3) };
    let mut a = [0u8; 192];
    let mut b = [0u8; 192];
    for i in 0..192 {
        a[i] = (i as u8).wrapping_add(picked as u8);
    }
    b.copy_from_slice(&a);
    b.copy_within(16..180, 4);
    b[0..140].fill(0x5a);
    let mut acc = (wide as u64).wrapping_add(picked);
    match n & 3 {
        0 => acc = acc.wrapping_add(b[150] as u64),
        1 => acc = acc.wrapping_add(b[160] as u64),
        2 => acc = acc.wrapping_add(b[170] as u64),
        _ => acc = acc.wrapping_add(b[180] as u64),
    }
    wide ^ u128::from(acc)
}

fn main() {
    let mut state = [0u64; 25];
    for i in 0..25 {
        state[i] = (i as u64).wrapping_mul(0x9e37_79b9_7f4a_7c15);
    }
    for _ in 0..16 {
        c51_01_keccak_p24(black_box(&mut state));
    }
    println!("keccak {:016x} {:016x} {:016x}", state[0], state[12], state[24]);

    let mut b20 = [0u64; 20];
    for i in 0..20 {
        b20[i] = (i as u64).wrapping_mul(0x1234_5678_9abc_def1) ^ 0x55aa;
    }
    c51_02_batch_promote_20_lanes(black_box(&mut b20), black_box(0));
    let zero_check = b20[0];
    c51_02_batch_promote_20_lanes(black_box(&mut b20), black_box(37));
    println!("b20 {:016x} {:016x} {:016x}", zero_check, b20[0], b20[19]);

    let mut b8 = [10, 20, 30, 40, 50, 60, 70, 80];
    c51_03_cond_dirty_promote(black_box(&mut b8), black_box(5), black_box(1000));
    assert_eq!(b8[1], 20);
    assert_eq!(b8[7], 80);
    c51_03_cond_dirty_promote(black_box(&mut b8), black_box(20), black_box(50));
    println!("b8 {:016x} {:016x} {:016x}", b8[0], b8[1], b8[7]);

    let mut w = 0u128;
    for n in 0..8 {
        w ^= c51_04_template_o0_ops(black_box(-(n as i64) * 19), black_box(n as u64 * 31 + 5), black_box(n));
    }
    println!("o0 {:032x}", w);
}
