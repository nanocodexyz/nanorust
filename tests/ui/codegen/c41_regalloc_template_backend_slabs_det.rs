// RUN: env NANORUST_NO_FALLBACK=1 NANORUST_BACKEND_THREADS=1 %rustc --target x86_64-unknown-linux-gnu --edition=2024 -C opt-level=0 -C codegen-units=1 -Z threads=1 %backend --emit=obj -o "%t.o0.t1.o" "%s"
// RUN: env NANORUST_NO_FALLBACK=1 NANORUST_BACKEND_THREADS=4 %rustc --target x86_64-unknown-linux-gnu --edition=2024 -C opt-level=0 -C codegen-units=1 -Z threads=4 %backend --emit=obj -o "%t.o0.t4.o" "%s"
// RUN: cmp "%t.o0.t1.o" "%t.o0.t4.o"
// RUN: env NANORUST_NO_FALLBACK=1 NANORUST_BACKEND_THREADS=1 %rustc --target x86_64-unknown-linux-gnu --edition=2024 -C opt-level=3 -C codegen-units=1 -Z threads=1 %backend --emit=obj -o "%t.o3.t1.o" "%s"
// RUN: env NANORUST_NO_FALLBACK=1 NANORUST_BACKEND_THREADS=4 %rustc --target x86_64-unknown-linux-gnu --edition=2024 -C opt-level=3 -C codegen-units=1 -Z threads=4 %backend --emit=obj -o "%t.o3.t4.o" "%s"
// RUN: cmp "%t.o3.t1.o" "%t.o3.t4.o"
// RUN: %llvm-objdump --triple=x86_64-unknown-linux-gnu -d --no-show-raw-insn "%t.o3.t1.o" | %FileCheck "%s"
// RUN: env NANORUST_NO_FALLBACK=1 %rustc --edition=2024 -C opt-level=0 %backend -o "%t.o0" "%s"
// RUN: "%t.o0" > "%t.o0.out"
// RUN: env NANORUST_NO_FALLBACK=1 %rustc --edition=2024 -C opt-level=3 %backend -o "%t.o3" "%s"
// RUN: "%t.o3" > "%t.o3.out"
// RUN: %rustc --edition=2024 -C opt-level=3 -o "%t.llvm" "%s"
// RUN: "%t.llvm" > "%t.llvm.out"
// RUN: cmp "%t.o0.out" "%t.llvm.out"
// RUN: cmp "%t.o3.out" "%t.llvm.out"

use std::hint::black_box;

#[unsafe(no_mangle)]
#[inline(never)]
pub extern "C" fn c41_helper_call(a: u64, b: u64) -> u64 {
    a.wrapping_mul(0x9e3779b97f4a7c15).rotate_left(19) ^ b.wrapping_add(0x517cc1b727220a95)
}

// CHECK-LABEL: <c41_union_high_pressure>:
// CHECK: rolq $0x7,
// CHECK: callq
// CHECK: retq
#[unsafe(no_mangle)]
#[inline(never)]
pub extern "C" fn c41_union_high_pressure(
    n: u64,
    mut r0: u64,
    mut r1: u64,
    mut r2: u64,
    mut r3: u64,
    mut r4: u64,
    mut r5: u64,
    mut r6: u64,
    mut r7: u64,
    mut r8: u64,
    mut r9: u64,
    mut r10: u64,
    mut r11: u64,
) -> u64 {
    let mut i = 0u64;
    while i < n {
        r0 = r0.wrapping_add(r1).rotate_left(7);
        r1 = (r1 ^ r2).wrapping_add(r3);
        r2 = r2.wrapping_add(r3).rotate_left(11);
        r3 = (r3 ^ r4).wrapping_add(r5);
        r4 = r4.wrapping_add(r5).rotate_left(13);
        r5 = (r5 ^ r6).wrapping_add(r7);
        r6 = r6.wrapping_add(r7).rotate_left(17);
        r7 = (r7 ^ r8).wrapping_add(r9);
        r8 = r8.wrapping_add(r9).rotate_left(23);
        r9 = (r9 ^ r10).wrapping_add(r11);
        r10 = r10.wrapping_add(r11).rotate_left(29);
        r11 = (r11 ^ r0).wrapping_add(i);
        if (i & 7) == 5 {
            r0 ^= c41_helper_call(r2 ^ r6, r4 ^ r10);
            r5 = r5.wrapping_add(c41_helper_call(r1, r9));
        } else if (i & 7) == 2 {
            r3 = r3.wrapping_mul(31).wrapping_add(r8);
            r7 ^= r11.rotate_right(5);
        }
        i += 1;
    }
    r0 ^ r1 ^ r2 ^ r3 ^ r4 ^ r5 ^ r6 ^ r7 ^ r8 ^ r9 ^ r10 ^ r11
}

#[unsafe(no_mangle)]
#[inline(never)]
pub extern "C" fn c41_template_switch_and_slots(ptr: *const u8, len: usize, seed: u64) -> u64 {
    let mut slots = [0u64; 8];
    let mut k = 0usize;
    while k < 8 {
        slots[k] = seed.wrapping_add((k as u64).wrapping_mul(0x10001));
        k += 1;
    }
    let mut acc = seed;
    let mut i = 0usize;
    while i < len {
        let b = unsafe { *ptr.add(i) } as u64;
        let slot_idx = (i ^ (b as usize)) & 7;
        match b & 7 {
            0 => { slots[slot_idx] = slots[slot_idx].wrapping_add(b); acc ^= slots[slot_idx]; }
            1 => { acc = acc.rotate_left(5).wrapping_add(b); slots[slot_idx] ^= acc; }
            2 => { acc = c41_helper_call(acc, slots[slot_idx] ^ b); }
            3 => { slots[slot_idx] = slots[slot_idx].wrapping_mul(3).wrapping_add(acc); }
            4 => { if acc > slots[slot_idx] { acc -= slots[slot_idx]; } else { acc += b; } }
            5 => { acc ^= b.rotate_left(13); }
            6 => { slots[slot_idx] = slots[slot_idx].rotate_right(7) ^ b; }
            _ => { acc = acc.wrapping_add(slots[slot_idx]); }
        }
        i += 1;
    }
    let mut out = acc;
    let mut j = 0usize;
    while j < 8 {
        out ^= slots[j].rotate_left((j * 5) as u32);
        j += 1;
    }
    out
}

macro_rules! c41_dedup_cluster {
    ($($name:ident => $c:expr),* $(,)?) => {
        $(
            #[unsafe(no_mangle)]
            #[inline(never)]
            pub extern "C" fn $name(mut x: u64, y: u64, z: u64) -> u64 {
                let mut acc = y ^ ($c as u64);
                let mut i = 0u64;
                while i < (z & 31) {
                    acc = acc.wrapping_add(x.rotate_left(3)) ^ y;
                    x = x.wrapping_mul(0x5851f42d4c957f2d).wrapping_add(1);
                    i += 1;
                }
                acc ^ x
            }
        )*
    };
}

c41_dedup_cluster!(
    c41_dup_a0 => 0x1111,
    c41_dup_a1 => 0x1111,
    c41_dup_a2 => 0x1111,
    c41_dup_a3 => 0x1111,
    c41_dup_b0 => 0x2222,
    c41_dup_b1 => 0x2222,
    c41_dup_b2 => 0x2222,
    c41_dup_b3 => 0x2222,
    c41_dup_c0 => 0x3333,
    c41_dup_c1 => 0x3333,
    c41_dup_c2 => 0x3333,
    c41_dup_c3 => 0x3333,
    c41_dup_d0 => 0x4444,
    c41_dup_d1 => 0x4444,
    c41_dup_d2 => 0x4444,
    c41_dup_d3 => 0x4444,
);

fn c41_unwind_checked(x: u64) -> u64 {
    let mut v = vec![x, x ^ 0x55aa, x.wrapping_mul(17)];
    v.push(c41_helper_call(v[0], v[2]));
    v.into_iter().fold(0u64, |a, b| a.wrapping_add(b))
}

fn main() {
    let r0 = c41_union_high_pressure(
        black_box(200),
        black_box(1), black_box(2), black_box(3), black_box(4),
        black_box(5), black_box(6), black_box(7), black_box(8),
        black_box(9), black_box(10), black_box(11), black_box(12),
    );
    let mut buf = Vec::with_capacity(256);
    for idx in 0..256usize {
        buf.push(((idx * 37 + 13) & 0xff) as u8);
    }
    let r1 = c41_template_switch_and_slots(black_box(buf.as_ptr()), black_box(buf.len()), black_box(0xdeadbeef));
    let d = c41_dup_a0(black_box(7), black_box(11), black_box(19))
        ^ c41_dup_a3(black_box(7), black_box(11), black_box(19))
        ^ c41_dup_b1(black_box(13), black_box(17), black_box(23))
        ^ c41_dup_c2(black_box(29), black_box(31), black_box(15))
        ^ c41_dup_d3(black_box(41), black_box(43), black_box(27));
    let u = c41_unwind_checked(black_box(r0 ^ r1 ^ d));
    println!("{r0} {r1} {d} {u}");
}
