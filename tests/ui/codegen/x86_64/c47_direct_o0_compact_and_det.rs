// RUN: %rustc --crate-type bin -C opt-level=0 %backend -o "%t" "%s"
// RUN: "%t" | %FileCheck "%s"
// RUN: env NANORUST_MAX_THREADS=1 %rustc --crate-type bin -C opt-level=0 %backend --emit=obj -o "%t.t1.o" "%s"
// RUN: env NANORUST_MAX_THREADS=4 %rustc --crate-type bin -C opt-level=0 %backend --emit=obj -o "%t.t4.o" "%s"
// RUN: cmp "%t.t1.o" "%t.t4.o"
// RUN: sh -c 'set -eu; sz=$(wc -c < "$1"); [ "$sz" -lt 262144 ]; objdump -d "$1" | grep -q "	leave"; echo "c47-o0-compact-det-ok"' _ "%t.t1.o" | %FileCheck --check-prefix=OBJ "%s"

// CHECK: scalar=6112816014179390430
// CHECK-NEXT: narrow=17 49218 -14 14
// CHECK-NEXT: wide=340282366920938463463374607431768211388
// CHECK-NEXT: mem=1360 176
// CHECK-NEXT: fp=42.25 129.5
// CHECK-NEXT: unwind=caught
// OBJ: c47-o0-compact-det-ok

use std::cmp::Ordering;
use std::hint::black_box;
use std::panic::{AssertUnwindSafe, catch_unwind};

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Tag {
    Alpha(u8),
    Beta(u16),
    Gamma(i32),
}

#[derive(Clone, Copy)]
struct Packet {
    a: u64,
    b: u64,
    c: u32,
    d: u16,
    e: u8,
    f: u8,
}

#[inline(never)]
fn scalar_and_phi(n: usize, seed: u64, table: &[u64; 8]) -> u64 {
    let mut acc = seed;
    let mut i = 0usize;
    while i < n {
        let v = table[i & 7];
        let (sum, ov) = acc.overflowing_add(v.rotate_left((i & 7) as u32 + 1));
        let mixed = if ov { sum ^ 0x55aa_55aa_1234_5678 } else { sum.wrapping_mul(3) };
        acc = mixed.rotate_right(5) ^ (i as u64);
        i += 1;
    }
    acc
}

#[inline(never)]
fn narrow_cmp_and_select(x: u8, y: u16, t0: Tag, t1: Tag) -> (u8, u16, i8) {
    let a = if x < 120 { x.wrapping_add(17) } else { x.wrapping_sub(19) };
    let b = if y == 0 {
        42
    } else if y > 40000 {
        y.wrapping_sub(1000)
    } else {
        y.wrapping_add(77)
    };
    let ord = match t0.cmp(&t1) {
        Ordering::Less => -14i8,
        Ordering::Equal => 0i8,
        Ordering::Greater => 14i8,
    };
    (a, b, ord)
}

#[inline(never)]
fn wide_math(x: u128, y: u128) -> u128 {
    let (s, ov) = x.overflowing_add(y);
    if ov { s ^ 0xff } else { s.wrapping_sub(17) }
}

#[inline(never)]
fn struct_copy_zero(p: Packet) -> (u64, u64) {
    let mut arr = [0u64; 16];
    let mut i = 0usize;
    while i < 16 {
        arr[i] = p.a.wrapping_add(i as u64 * 10);
        i += 1;
    }
    let copied = arr;
    let mut sum = 0u64;
    let mut j = 0usize;
    while j < 16 {
        sum = sum.wrapping_add(copied[j]);
        j += 1;
    }
    let p2 = Packet {
        a: p.b,
        b: p.a,
        c: p.c.wrapping_add(1),
        d: p.d,
        e: p.e,
        f: p.f,
    };
    (sum, p2.a + p2.b + p2.c as u64 + p2.d as u64 + p2.e as u64 + p2.f as u64)
}

#[inline(never)]
fn indirect_fp(f: fn(f32, f64) -> (f32, f64), a: f32, b: f64) -> (f32, f64) {
    f(a, b)
}

#[inline(never)]
fn fp_kernel(a: f32, b: f64) -> (f32, f64) {
    (a * 2.0 + 0.25, b * 3.0 - 0.5)
}

#[inline(never)]
fn maybe_panic(trigger: bool) -> u64 {
    if trigger {
        panic!("o0-unwind-check");
    }
    7
}

fn main() {
    let table: [u64; 8] = [11, 29, 47, 71, 97, 131, 173, 211];
    let s = scalar_and_phi(black_box(24), black_box(0x1234_5678_9abc_def0), black_box(&table));
    println!("scalar={s}");

    let (na, nb, nc) = narrow_cmp_and_select(
        black_box(256u16 as u8),
        black_box(50218),
        black_box(Tag::Alpha(3)),
        black_box(Tag::Beta(1)),
    );
    let (_, _, nc2) = narrow_cmp_and_select(
        black_box(200),
        black_box(0),
        black_box(Tag::Gamma(-5)),
        black_box(Tag::Beta(1)),
    );
    println!("narrow={} {} {} {}", na, nb, nc, nc2);

    let w = wide_math(black_box(u128::MAX - 100), black_box(50));
    println!("wide={w}");

    let pkt = Packet {
        a: 10,
        b: 20,
        c: 30,
        d: 40,
        e: 50,
        f: 25,
    };
    let (m0, m1) = struct_copy_zero(black_box(pkt));
    println!("mem={m0} {m1}");

    let (fa, fb) = indirect_fp(black_box(fp_kernel), black_box(21.0), black_box(43.333333333333336));
    println!("fp={fa} {fb:.1}");

    let caught = catch_unwind(AssertUnwindSafe(|| maybe_panic(black_box(true)))).is_err();
    println!("unwind={}", if caught { "caught" } else { "missed" });
}
