// RUN: env NANORUST_NO_FALLBACK=1 %rustc --target x86_64-unknown-linux-gnu --edition=2024 -O -C codegen-units=1 -Z threads=1 %backend --emit=obj -o "%t.t1.o" "%s"
// RUN: env NANORUST_NO_FALLBACK=1 %rustc --target x86_64-unknown-linux-gnu --edition=2024 -O -C codegen-units=1 -Z threads=4 %backend --emit=obj -o "%t.t4.o" "%s"
// RUN: cmp "%t.t1.o" "%t.t4.o"
// RUN: %llvm-objdump --triple=x86_64-unknown-linux-gnu -d --no-show-raw-insn "%t.t1.o" | %FileCheck "%s"
// RUN: env NANORUST_NO_FALLBACK=1 %rustc --edition=2024 -C opt-level=0 %backend -o "%t.o0" "%s"
// RUN: "%t.o0" > "%t.o0.out"
// RUN: env NANORUST_NO_FALLBACK=1 %rustc --edition=2024 -C opt-level=3 %backend -o "%t.o3" "%s"
// RUN: "%t.o3" > "%t.o3.out"
// RUN: %rustc --edition=2024 -C opt-level=3 -o "%t.llvm" "%s"
// RUN: "%t.llvm" > "%t.llvm.out"
// RUN: cmp "%t.o0.out" "%t.llvm.out"
// RUN: cmp "%t.o3.out" "%t.llvm.out"

use std::hint::black_box;

// CHECK-LABEL: <c39_01_arx_multi_accum>:
// CHECK-NOT: subq
// CHECK: rolq $0x7,
// CHECK-NOT: (%rsp)
// CHECK: retq
#[unsafe(no_mangle)]
#[inline(never)]
pub extern "C" fn c39_01_arx_multi_accum(
    n: u64,
    mut a: u64,
    mut b: u64,
    mut c: u64,
    mut d: u64,
    mut e: u64,
    mut f: u64,
    mut g: u64,
    mut h: u64,
    mut k: u64,
    mut m: u64,
) -> u64 {
    let mut i = 0u64;
    while i < n {
        a = a.wrapping_add(b).rotate_left(7);
        b = (b ^ a).wrapping_add(c);
        c = c.wrapping_add(d).rotate_left(11);
        d = (d ^ c).wrapping_add(e);
        e = e.wrapping_add(f).rotate_left(13);
        f = (f ^ e).wrapping_add(g);
        g = g.wrapping_add(h).rotate_left(17);
        h = (h ^ g).wrapping_add(k);
        k = k.wrapping_add(m).rotate_left(19);
        m = (m ^ k).wrapping_add(a).wrapping_add(i);
        i += 1;
    }
    a ^ b ^ c ^ d ^ e ^ f ^ g ^ h ^ k ^ m
}

// CHECK-LABEL: <c39_02_nested_high_pressure>:
// CHECK: rolq $0x5,
// CHECK-NOT: (%rsp)
// CHECK: rolq $0x15,
// CHECK-NOT: (%rsp)
// CHECK: ja
// CHECK: retq
#[unsafe(no_mangle)]
#[inline(never)]
pub extern "C" fn c39_02_nested_high_pressure(
    outer: u64,
    inner: u64,
    p0: u64,
    p1: u64,
    p2: u64,
    p3: u64,
    p4: u64,
    p5: u64,
    p6: u64,
    p7: u64,
) -> u64 {
    if outer == u64::MAX {
        panic!("cold outer sentinel {}", p0 ^ p7);
    }
    let c0 = p0 ^ p4;
    let c1 = p1 ^ p5;
    let mut total = 0u64;
    let mut i = 0u64;
    while i < outer {
        let mut s0 = p0.wrapping_add(i);
        let mut s1 = p1 ^ i;
        let mut s2 = p2.wrapping_add(s0);
        let mut s3 = p3 ^ s1;
        let mut s4 = p4.wrapping_add(s2);
        let mut s5 = p5 ^ s3;
        let mut s6 = p6.wrapping_add(s4);
        let mut s7 = p7 ^ s5;
        let mut s8 = c0.wrapping_add(i);
        let mut s9 = c1.wrapping_add(s8);
        let mut j = 0u64;
        while j < inner {
            s0 = s0.wrapping_add(s1).rotate_left(5);
            s1 = (s1 ^ s2).wrapping_add(s3);
            s2 = s2.wrapping_add(s3).rotate_left(9);
            s3 = (s3 ^ s4).wrapping_add(s5);
            s4 = s4.wrapping_add(s5).rotate_left(13);
            s5 = (s5 ^ s6).wrapping_add(s7);
            s6 = s6.wrapping_add(s7).rotate_left(17);
            s7 = (s7 ^ s8).wrapping_add(s9);
            s8 = s8.wrapping_add(s9).rotate_left(21);
            s9 = (s9 ^ s0).wrapping_add(j);
            j += 1;
        }
        total = total
            .wrapping_add(s0 ^ p0)
            .wrapping_add(s1 ^ p1)
            .wrapping_add(s2 ^ p2)
            .wrapping_add(s3 ^ p3)
            .wrapping_add(s4 ^ p4)
            .wrapping_add(s5 ^ p5)
            .wrapping_add(s6 ^ p6)
            .wrapping_add(s7 ^ p7)
            .wrapping_add(s8)
            .wrapping_add(s9);
        i += 1;
    }
    total
}

// CHECK-LABEL: <c39_03_phi_branch_loop>:
// CHECK-NOT: (%rsp)
// CHECK: imulq
// CHECK: incq %{{r[a-z0-9]+}}
// CHECK-NEXT: andl $0x3,
// CHECK-NOT: (%rsp)
// CHECK: retq
#[unsafe(no_mangle)]
#[inline(never)]
pub extern "C" fn c39_03_phi_branch_loop(data: *const u8, len: usize) -> u64 {
    let mut i = 0usize;
    let mut state = 0u64;
    let mut hash = 0xcbf29ce484222325u64;
    let mut run = 0u64;
    let mut max_run = 0u64;
    let mut lines = 0u64;
    let mut mix = 0x100000001b3u64;
    while i < len {
        let b = unsafe { *data.add(i) } as u64;
        if b == b'\n' as u64 {
            lines += 1;
            if run > max_run {
                max_run = run;
            }
            run = 0;
            state = 0;
        } else if b >= b'a' as u64 && b <= b'z' as u64 {
            hash = (hash ^ b).wrapping_mul(0x100000001b3);
            run += 1;
            state = (state + 1) & 3;
        } else if b >= b'0' as u64 && b <= b'9' as u64 {
            mix = mix.wrapping_add(b.wrapping_mul(state + 1));
            run += 2;
            state = (state + 2) & 3;
        } else {
            hash = hash.rotate_left(3) ^ mix;
            mix = mix.wrapping_add(b);
            run = run.saturating_sub(1);
        }
        i += 1;
    }
    hash ^ mix ^ max_run ^ lines ^ run ^ state
}

#[unsafe(no_mangle)]
#[inline(never)]
pub extern "C" fn c39_cold_helper(a: u64, b: u64) -> u64 {
    a.wrapping_mul(0x9e3779b97f4a7c15).rotate_left(17) ^ b
}

// CHECK-LABEL: <c39_04_loop_cold_call_no_hot_spill>:
// CHECK: callq
// CHECK: incq %{{r[a-z0-9]+}}
// CHECK-NEXT: cmpq %{{r[a-z0-9]+}}, %{{r[a-z0-9]+}}
// CHECK: retq
#[unsafe(no_mangle)]
#[inline(never)]
pub extern "C" fn c39_04_loop_cold_call_no_hot_spill(
    n: u64,
    mut acc: u64,
    mut a: u64,
    mut b: u64,
    mut c: u64,
    mut d: u64,
    mut e: u64,
) -> u64 {
    let mut i = 0u64;
    while i < n {
        acc = acc.wrapping_add(a ^ i);
        a = a.wrapping_add(b).rotate_left(7);
        b = b.wrapping_add(c ^ acc);
        c = c.wrapping_add(d).rotate_left(11);
        d = d.wrapping_add(e ^ b);
        e = e.wrapping_add(acc).rotate_left(13);
        if (acc & 0xffff_ffff) == 0xdead_beef {
            acc ^= c39_cold_helper(a, b);
        }
        i += 1;
    }
    acc ^ a ^ b ^ c ^ d ^ e
}

fn main() {
    let r1 = c39_01_arx_multi_accum(
        black_box(1000),
        black_box(1),
        black_box(2),
        black_box(3),
        black_box(4),
        black_box(5),
        black_box(6),
        black_box(7),
        black_box(8),
        black_box(9),
        black_box(10),
    );
    let r2 = c39_02_nested_high_pressure(
        black_box(40),
        black_box(50),
        black_box(11),
        black_box(22),
        black_box(33),
        black_box(44),
        black_box(55),
        black_box(66),
        black_box(77),
        black_box(88),
    );
    let mut buf = Vec::with_capacity(1024);
    for idx in 0..1024usize {
        let b = match idx % 17 {
            0 => b'\n',
            1..=9 => b'a' + (idx % 26) as u8,
            10..=14 => b'0' + (idx % 10) as u8,
            _ => b'_',
        };
        buf.push(b);
    }
    let r3 = c39_03_phi_branch_loop(black_box(buf.as_ptr()), black_box(buf.len()));
    let r4 = c39_04_loop_cold_call_no_hot_spill(
        black_box(2000),
        black_box(0x1234),
        black_box(0x5678),
        black_box(0x9abc),
        black_box(0xdef0),
        black_box(0x1357),
        black_box(0x2468),
    );
    println!("{r1} {r2} {r3} {r4}");
}
