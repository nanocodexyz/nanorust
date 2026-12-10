// RUN: env NANORUST_NO_FALLBACK=1 %rustc --edition=2024 -O %backend -o "%t.bin" "%s"
// RUN: "%t.bin" | %FileCheck "%s"
// CHECK: ok 1 1 0 1

#[inline(never)]
fn combine_flags(a: u64, b: u64, c: u64, d: u64, e: u64, f: u64) -> u8 {
    let p0 = (a & 1) != 0;
    let p1 = (b & 2) != 0;
    let p2 = c == d;
    let p3 = e < f;
    let x = core::hint::black_box(p0) | core::hint::black_box(p1);
    let y = p2 | p3;
    let z = (a ^ b) == (c ^ d);
    let w = (e ^ f) != 0;
    u8::from((x && y) || (z || w))
}

#[inline(never)]
fn fused_setcc_or(x: i64, y: i64, z: i64) -> (bool, bool, bool, bool) {
    let a = x == y;
    let b = y == z;
    let c = x == z;
    let d = a || b;
    let e = b || c;
    let f = a || c;
    let g = d || e;
    (d, e, f, g && (combine_flags(x as u64, y as u64, z as u64, 0, 1, 2) != 0))
}

fn main() {
    let (d, e, f, g) = fused_setcc_or(
        core::hint::black_box(5),
        core::hint::black_box(5),
        core::hint::black_box(7),
    );
    let (d2, _, _, _) = fused_setcc_or(
        core::hint::black_box(1),
        core::hint::black_box(2),
        core::hint::black_box(3),
    );
    println!("ok {} {} {} {}", u8::from(d), u8::from(e || f), u8::from(d2), u8::from(g));
}
