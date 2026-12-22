// RUN: env NANORUST_NO_FALLBACK=1 %rustc --edition=2024 -C opt-level=0 %backend -o "%t.o0" "%s"
// RUN: "%t.o0" > "%t.o0.out"
// RUN: env NANORUST_NO_FALLBACK=1 %rustc --edition=2024 -C opt-level=3 %backend -o "%t.o3" "%s"
// RUN: "%t.o3" > "%t.o3.out"
// RUN: python3 -c "import sys; assert open(sys.argv[1]).read() == open(sys.argv[2]).read()" "%t.o0.out" "%t.o3.out"

use std::hint::black_box;

struct DropAcc<'a>(&'a mut u64, u64);

impl Drop for DropAcc<'_> {
    fn drop(&mut self) {
        *self.0 = self.0.wrapping_add(self.1);
    }
}

#[inline(never)]
fn loop_with_drops_and_edges(n: usize, seed: u64) -> (u64, u128) {
    let mut drop_sum = 0u64;
    let mut a = seed;
    let mut b = seed.wrapping_mul(3).wrapping_add(7);
    let mut c = seed ^ 0xdead_beef_cafe_babe;
    let mut wide = 0u128;
    for i in 0..n {
        let _g = DropAcc(&mut drop_sum, (i as u64).wrapping_add(1));
        let cond = ((a ^ b) & 1) == 0;
        let (na, nb, nc) = if cond {
            (b.wrapping_add(i as u64), c ^ a, a.wrapping_mul(5).wrapping_add(1))
        } else {
            (c.wrapping_sub(i as u64), a.wrapping_add(b), b ^ 0x1234_5678)
        };
        a = na;
        b = nb;
        c = nc;
        let s128 = ((a as i64) as i128) as u128;
        let z128 = u128::from(b);
        wide = wide.wrapping_add(s128 ^ z128 ^ 0x0123_4567_89ab_cdef_fedc_ba98_7654_3210);
        match i & 3 {
            0 => wide = wide.wrapping_add(u128::from(c)),
            1 => wide ^= u128::from(a & 0xffff),
            2 => a = a.wrapping_add((wide as u64) & 0xff),
            _ => b = b.wrapping_add((wide >> 64) as u64),
        }
        if i == n / 2 && (seed & 4) != 0 {
            continue;
        }
    }
    (drop_sum ^ a ^ b ^ c, wide)
}

#[inline(never)]
fn mem_ops_stress(fill_byte: u8, n: usize) -> u64 {
    let mut src = [0u8; 256];
    let mut dst = [0u8; 256];
    for i in 0..256 {
        src[i] = (i as u8).wrapping_mul(3).wrapping_add(fill_byte);
    }
    dst[..n].copy_from_slice(&src[..n]);
    dst.copy_within(12..200, 3);
    dst[10..150].fill(fill_byte);
    dst[200..216].fill(0);
    let mut h = 0xcbf2_9ce4_8422_2325u64;
    for &byte in &dst {
        h = (h ^ u64::from(byte)).wrapping_mul(0x0100_0000_01b3);
    }
    h
}

fn main() {
    let (s1, w1) = loop_with_drops_and_edges(black_box(40), black_box(0x1357_9bdf));
    let (s2, w2) = loop_with_drops_and_edges(black_box(25), black_box(0x2468_ace4));
    let m1 = mem_ops_stress(black_box(0x3c), black_box(220));
    let m2 = mem_ops_stress(black_box(0xa5), black_box(64));
    println!("{s1:016x} {w1:032x} {s2:016x} {w2:032x} {m1:016x} {m2:016x}");
}
