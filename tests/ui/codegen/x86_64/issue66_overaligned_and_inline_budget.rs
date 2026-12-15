// RUN: env NANORUST_NO_FALLBACK=1 %rustc --edition=2024 -C opt-level=0 -C panic=abort %backend --crate-type=lib --emit=obj -o "%t.o0.o" "%s"
// RUN: env NANORUST_NO_FALLBACK=1 %rustc --edition=2024 -C opt-level=3 -C panic=abort %backend --crate-type=lib --emit=obj -o "%t.o3.o" "%s"
// RUN: %llvm-objdump --disassemble --no-show-raw-insn "%t.o3.o" | %FileCheck "%s" --check-prefix=SINGLE
// RUN: %llvm-objdump --disassemble --no-show-raw-insn "%t.o3.o" | %FileCheck "%s" --check-prefix=TWO1M
// RUN: %llvm-objdump --disassemble --no-show-raw-insn "%t.o3.o" | %FileCheck "%s" --check-prefix=TWO64K
// RUN: %llvm-objdump --disassemble --no-show-raw-insn "%t.o3.o" | %FileCheck "%s" --check-prefix=TWO256M
// RUN: env NANORUST_NO_FALLBACK=1 %rustc --edition=2024 -C opt-level=0 -C panic=abort %backend --cfg run_main -o "%t.o0.bin" "%s"
// RUN: "%t.o0.bin"
// RUN: env NANORUST_NO_FALLBACK=1 %rustc --edition=2024 -C opt-level=3 -C panic=abort %backend --cfg run_main --cfg big -o "%t.o3.bin" "%s"
// RUN: "%t.o3.bin"
// RUN: %llvm-objdump --disassemble --no-show-raw-insn "%t.o3.bin" | %FileCheck "%s" --check-prefix=BIG

#![allow(unused)]
use std::hint::black_box;
use std::ops::{BitXorAssign, Shr};

#[repr(align(536870912))]
pub struct A512m(pub u64);
#[repr(align(268435456))]
pub struct A256m(pub u64);
#[repr(align(1048576))]
pub struct A1m(pub u64);
#[repr(align(65536))]
pub struct A64k(pub u64);
#[repr(align(4096))]
pub struct A4k(pub u64);

// SINGLE-LABEL: <i66_single_512m>:
// SINGLE-NOT: -0x40000000
// SINGLE: leaq -0x20000000(%rsp)
#[unsafe(no_mangle)]
#[inline(never)]
pub extern "C" fn i66_single_512m(x: u64) -> u64 {
    let mut l1 = A512m(x);
    let p1 = black_box(&mut l1 as *mut A512m);
    unsafe { (*p1).0 ^= 0x1111; }
    let a1 = p1 as usize as u64;
    if (a1 & (536870912 - 1)) != 0 || l1.0 != (x ^ 0x1111) { 1 } else { 0 }
}

// TWO1M-LABEL: <i66_two_512m_1m>:
// TWO1M: leaq -0x2010
// TWO1M: retq
#[unsafe(no_mangle)]
#[inline(never)]
pub extern "C" fn i66_two_512m_1m(x: u64, n: u32, a: u64, b: u64) -> u64 {
    let s0 = black_box(x ^ a);
    let mut l1 = A512m(x);
    let s1 = black_box(b.wrapping_add(n as u64));
    let mut l2 = A1m(a);
    let mut small = [s0, s1, x, a, b];
    let s2 = black_box(s0.rotate_left(n & 63));
    let p1 = black_box(&mut l1 as *mut A512m);
    let p2 = black_box(&mut l2 as *mut A1m);
    let p3 = black_box(small.as_mut_ptr());
    unsafe { (*p1).0 ^= 0x1111; (*p2).0 ^= 0x2222; *p3.add(4) ^= 0x4444; }
    let (a1, a2, a3) = (p1 as usize as u64, p2 as usize as u64, p3 as usize as u64);
    let mut bad = 0u64;
    if a1 & (536870912 - 1) != 0 { bad |= 1; }
    if a2 & (1048576 - 1) != 0 { bad |= 2; }
    if a1 == a2 || (a1 < a2 + 8 && a2 < a1 + 8) { bad |= 4; }
    if a3 + 40 > a1 && a3 < a1 + 8 { bad |= 8; }
    if a3 + 40 > a2 && a3 < a2 + 8 { bad |= 16; }
    if l1.0 != x ^ 0x1111 { bad |= 32; }
    if l2.0 != a ^ 0x2222 { bad |= 64; }
    if small != [s0, s1, x, a, b ^ 0x4444] { bad |= 128; }
    if s0 != x ^ a || s1 != b.wrapping_add(n as u64) || s2 != (x ^ a).rotate_left(n & 63) { bad |= 256; }
    bad
}

// TWO64K-LABEL: <i66_two_64k_512m>:
// TWO64K: leaq -0x20010000(%rsp)
// TWO64K: retq
#[unsafe(no_mangle)]
#[inline(never)]
pub extern "C" fn i66_two_64k_512m(x: u64, a: u64) -> u64 {
    let mut l1 = A64k(x);
    let mut l2 = A512m(a);
    let p1 = black_box(&mut l1 as *mut A64k);
    let p2 = black_box(&mut l2 as *mut A512m);
    unsafe { (*p1).0 ^= 0x3333; (*p2).0 ^= 0x5555; }
    if (p1 as usize as u64) & (65536 - 1) != 0 { return 1; }
    if (p2 as usize as u64) & (536870912 - 1) != 0 { return 2; }
    if l1.0 != x ^ 0x3333 || l2.0 != a ^ 0x5555 { return 4; }
    0
}

// TWO256M-LABEL: <i66_two_256m_512m>:
// TWO256M: leaq -0x30000000(%rsp)
// TWO256M: retq
#[unsafe(no_mangle)]
#[inline(never)]
pub extern "C" fn i66_two_256m_512m(x: u64, a: u64) -> u64 {
    let mut l1 = A256m(x);
    let mut l2 = A512m(a);
    let p1 = black_box(&mut l1 as *mut A256m);
    let p2 = black_box(&mut l2 as *mut A512m);
    unsafe { (*p1).0 ^= 0x7777; (*p2).0 ^= 0x9999; }
    if (p1 as usize as u64) & (268435456 - 1) != 0 { return 1; }
    if (p2 as usize as u64) & (536870912 - 1) != 0 { return 2; }
    if l1.0 != x ^ 0x7777 || l2.0 != a ^ 0x9999 { return 4; }
    0
}

#[unsafe(no_mangle)]
#[inline(never)]
pub extern "C" fn i66_two_64k_4k_exec(x: u64, n: u32, a: u64, b: u64) -> u64 {
    let s0 = black_box(x ^ a);
    let mut l1 = A64k(x);
    let s1 = black_box(b.wrapping_add(n as u64));
    let mut l2 = A4k(a);
    let mut small = [s0, s1, x, a, b];
    let s2 = black_box(s0.rotate_left(n & 63));
    let p1 = black_box(&mut l1 as *mut A64k);
    let p2 = black_box(&mut l2 as *mut A4k);
    let p3 = black_box(small.as_mut_ptr());
    unsafe { (*p1).0 ^= 0x1111; (*p2).0 ^= 0x2222; *p3.add(4) ^= 0x4444; }
    let (a1, a2, a3) = (p1 as usize as u64, p2 as usize as u64, p3 as usize as u64);
    let mut bad = 0u64;
    if a1 & (65536 - 1) != 0 { bad |= 1; }
    if a2 & (4096 - 1) != 0 { bad |= 2; }
    if a1 == a2 || (a1 < a2 + 8 && a2 < a1 + 8) { bad |= 4; }
    if a3 + 40 > a1 && a3 < a1 + 8 { bad |= 8; }
    if a3 + 40 > a2 && a3 < a2 + 8 { bad |= 16; }
    if l1.0 != x ^ 0x1111 { bad |= 32; }
    if l2.0 != a ^ 0x2222 { bad |= 64; }
    if small != [s0, s1, x, a, b ^ 0x4444] { bad |= 128; }
    if s0 != x ^ a || s1 != b.wrapping_add(n as u64) || s2 != (x ^ a).rotate_left(n & 63) { bad |= 256; }
    bad
}

#[derive(Clone, Copy)]
struct U([u64; 4]);

impl BitXorAssign for U {
    #[inline]
    fn bitxor_assign(&mut self, o: U) {
        for i in 0..4 {
            self.0[i] ^= o.0[i];
        }
    }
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

macro_rules! arm {
    ($v:ident, $sel:ident, $k:expr) => {{
        let mut a = $sel;
        a = (a.wrapping_mul(11400714819323198474 + $k) ^ black_box(0)).rotate_left(2);
        a = (a.wrapping_mul(11400714819323198517 + $k) ^ black_box(1)).rotate_left(3);
        a = (a.wrapping_mul(11400714819323198516 + $k) ^ black_box(2)).rotate_left(4);
        a = (a.wrapping_mul(11400714819323198519 + $k) ^ black_box(3)).rotate_left(5);
        a = (a.wrapping_mul(11400714819323198518 + $k) ^ black_box(4)).rotate_left(6);
        a = (a.wrapping_mul(11400714819323198513 + $k) ^ black_box(5)).rotate_left(7);
        a = (a.wrapping_mul(11400714819323198512 + $k) ^ black_box(6)).rotate_left(8);
        a = (a.wrapping_mul(11400714819323198515 + $k) ^ black_box(7)).rotate_left(9);
        a = (a.wrapping_mul(11400714819323198514 + $k) ^ black_box(8)).rotate_left(10);
        a = (a.wrapping_mul(11400714819323198525 + $k) ^ black_box(9)).rotate_left(11);
        a = (a.wrapping_mul(11400714819323198524 + $k) ^ black_box(10)).rotate_left(12);
        a = (a.wrapping_mul(11400714819323198527 + $k) ^ black_box(11)).rotate_left(13);
        $v.push(a);
    }};
}
macro_rules! arms {
    ($v:ident, $sel:ident, $($n:literal)*) => { match black_box($sel) { $($n => arm!($v, $sel, $n),)* _ => {} } };
}

// BIG-LABEL: <i66_big_caller_hot_loop>:
// BIG: shrq $0x3
// BIG-NOT: callq
// BIG: shlq $0x3d
// BIG-NOT: callq
// BIG: xorq
// BIG-NOT: callq
// BIG: cmpl $0x186a0
// BIG: jb
#[unsafe(no_mangle)]
#[inline(never)]
pub fn i66_big_caller_hot_loop(sel: u64) -> u64 {
    let mut v: Vec<u64> = Vec::new();
    #[cfg(big)]
    arms!(v, sel, 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16 17 18 19 20 21 22 23 24 25 26 27 28 29 30
        31 32 33 34 35 36 37 38 39 40 41 42 43 44 45 46 47 48 49 50 51 52 53 54 55 56 57 58 59 60);
    let mut x = U([1, 2, 3, 4]);
    for _ in 0..100_000u32 {
        x = black_box(x);
        x ^= x >> 3;
    }
    (x.0[0] ^ x.0[1] ^ x.0[2] ^ x.0[3]) ^ (v.len() as u64)
}

#[cfg(run_main)]
fn main() {
    assert_eq!(i66_two_64k_4k_exec(0x1234_5678, 7, 0x9abc_def0, 0xfedc_ba98), 0);
    let mut ref_x = [1u64, 2, 3, 4];
    for _ in 0..100_000u32 {
        let mut r = [0u64; 4];
        for i in 0..4 {
            let hi = if i + 1 < 4 { ref_x[i + 1] } else { 0 };
            r[i] = (ref_x[i] >> 3) | (hi << 61);
        }
        for i in 0..4 {
            ref_x[i] ^= r[i];
        }
    }
    let expected = ref_x[0] ^ ref_x[1] ^ ref_x[2] ^ ref_x[3];
    assert_eq!(i66_big_caller_hot_loop(999), expected);
}
