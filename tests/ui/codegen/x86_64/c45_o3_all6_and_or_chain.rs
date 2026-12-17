// UNSUPPORTED: darwin
// RUN: env NANORUST_NO_FALLBACK=1 %rustc --target x86_64-unknown-linux-gnu --edition=2024 -C opt-level=3 -C target-feature=+avx2,+fma,+popcnt %backend --emit=obj -o "%t.o" "%s"
// RUN: %llvm-objdump --triple=x86_64-unknown-linux-gnu -d --no-show-raw-insn "%t.o" | %FileCheck "%s"
// RUN: env NANORUST_NO_FALLBACK=1 %rustc --edition=2024 -C opt-level=0 %backend -o "%t.o0" "%s"
// RUN: "%t.o0" > "%t.o0.out"
// RUN: env NANORUST_NO_FALLBACK=1 %rustc --edition=2024 -C opt-level=3 -C target-feature=+avx2,+fma,+popcnt %backend -o "%t.o3" "%s"
// RUN: "%t.o3" > "%t.o3.out"
// RUN: python3 -c "import sys; assert open(sys.argv[1]).read() == open(sys.argv[2]).read()" "%t.o0.out" "%t.o3.out"

use std::hint::black_box;

// CHECK-LABEL: <c45_binsearch>:
// CHECK-NOT: callq
// CHECK: cmoveq
// CHECK: cmovneq
// CHECK-NOT: callq
// CHECK: retq
#[unsafe(no_mangle)]
#[inline(never)]
pub fn c45_binsearch(arr: &[u64], key: u64) -> usize {
    let mut lo = 0usize;
    let mut hi = arr.len();
    while lo < hi {
        let mid = lo + ((hi - lo) >> 1);
        if arr[mid] < key {
            lo = mid + 1;
        } else {
            hi = mid;
        }
    }
    lo
}

// CHECK-LABEL: <c45_chacha>:
// CHECK-NOT: callq
// CHECK: roll $0x10
// CHECK: roll $0xc
// CHECK: roll $0x8
// CHECK: roll $0x7
// CHECK: retq
#[unsafe(no_mangle)]
#[inline(never)]
pub fn c45_chacha(state: &mut [u32; 16]) {
    let mut x = *state;
    for _ in 0..10 {
        let mut qr = |a: usize, b: usize, c: usize, d: usize| {
            x[a] = x[a].wrapping_add(x[b]);
            x[d] ^= x[a];
            x[d] = x[d].rotate_left(16);
            x[c] = x[c].wrapping_add(x[d]);
            x[b] ^= x[c];
            x[b] = x[b].rotate_left(12);
            x[a] = x[a].wrapping_add(x[b]);
            x[d] ^= x[a];
            x[d] = x[d].rotate_left(8);
            x[c] = x[c].wrapping_add(x[d]);
            x[b] ^= x[c];
            x[b] = x[b].rotate_left(7);
        };
        qr(0, 4, 8, 12);
        qr(1, 5, 9, 13);
        qr(2, 6, 10, 14);
        qr(3, 7, 11, 15);
        qr(0, 5, 10, 15);
        qr(1, 6, 11, 12);
        qr(2, 7, 8, 13);
        qr(3, 4, 9, 14);
    }
    for i in 0..16 {
        state[i] = state[i].wrapping_add(x[i]);
    }
}

// CHECK-LABEL: <c45_dot_f32_8acc>:
// CHECK-NOT: vinserti128
// CHECK-NOT: panic_bounds_check
// CHECK: vmovdqu
// CHECK: vmovdqu
// CHECK: vmovdqu
// CHECK: vmovdqu
// CHECK: vfmadd231ps
// CHECK: vfmadd231ps
// CHECK: vfmadd231ps
// CHECK: vfmadd231ps
// CHECK-NOT: vinserti128
// CHECK: vzeroupper
// CHECK: retq
#[unsafe(no_mangle)]
#[inline(never)]
pub fn c45_dot_f32_8acc(a: &[f32], b: &[f32]) -> f32 {
    let n = a.len().min(b.len());
    let end = n & !7;
    let (mut s0, mut s1, mut s2, mut s3) = (0.0f32, 0.0f32, 0.0f32, 0.0f32);
    let (mut s4, mut s5, mut s6, mut s7) = (0.0f32, 0.0f32, 0.0f32, 0.0f32);
    let mut i = 0;
    while i < end {
        s0 = a[i].mul_add(b[i], s0);
        s1 = a[i + 1].mul_add(b[i + 1], s1);
        s2 = a[i + 2].mul_add(b[i + 2], s2);
        s3 = a[i + 3].mul_add(b[i + 3], s3);
        s4 = a[i + 4].mul_add(b[i + 4], s4);
        s5 = a[i + 5].mul_add(b[i + 5], s5);
        s6 = a[i + 6].mul_add(b[i + 6], s6);
        s7 = a[i + 7].mul_add(b[i + 7], s7);
        i += 8;
    }
    ((s0 + s1) + (s2 + s3)) + ((s4 + s5) + (s6 + s7))
}

// CHECK-LABEL: <c45_dot_f32_8acc_ptr>:
// CHECK-NOT: vinserti128
// CHECK: vmovdqu
// CHECK: vmovdqu
// CHECK: vmovdqu
// CHECK: vmovdqu
// CHECK: vfmadd231ps
// CHECK: vfmadd231ps
// CHECK: vfmadd231ps
// CHECK: vfmadd231ps
// CHECK-NOT: vinserti128
// CHECK: vzeroupper
// CHECK: retq
#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe fn c45_dot_f32_8acc_ptr(a: *const f32, b: *const f32, n: usize) -> f32 {
    let end = n & !7;
    let (mut s0, mut s1, mut s2, mut s3) = (0.0f32, 0.0f32, 0.0f32, 0.0f32);
    let (mut s4, mut s5, mut s6, mut s7) = (0.0f32, 0.0f32, 0.0f32, 0.0f32);
    let mut i = 0;
    unsafe {
        while i < end {
            s0 = (*a.add(i)).mul_add(*b.add(i), s0);
            s1 = (*a.add(i + 1)).mul_add(*b.add(i + 1), s1);
            s2 = (*a.add(i + 2)).mul_add(*b.add(i + 2), s2);
            s3 = (*a.add(i + 3)).mul_add(*b.add(i + 3), s3);
            s4 = (*a.add(i + 4)).mul_add(*b.add(i + 4), s4);
            s5 = (*a.add(i + 5)).mul_add(*b.add(i + 5), s5);
            s6 = (*a.add(i + 6)).mul_add(*b.add(i + 6), s6);
            s7 = (*a.add(i + 7)).mul_add(*b.add(i + 7), s7);
            i += 8;
        }
    }
    ((s0 + s1) + (s2 + s3)) + ((s4 + s5) + (s6 + s7))
}

// CHECK-LABEL: <c45_dot_f32_scalar>:
// CHECK: movss 0x4(
// CHECK: mulss 0x4(
// CHECK: retq
#[unsafe(no_mangle)]
#[inline(never)]
pub fn c45_dot_f32_scalar(a: &[f32], b: &[f32]) -> f32 {
    let n = a.len().min(b.len());
    let mut s = 0.0f32;
    for i in 0..n {
        s += a[i] * b[i];
    }
    s
}

// CHECK-LABEL: <c45_json_scan_match>:
// CHECK: vpshufb
// CHECK: vpcmpeqb
// CHECK: vpmovmskb
// CHECK: popcntl
// CHECK: vzeroupper
// CHECK: retq
#[unsafe(no_mangle)]
#[inline(never)]
pub fn c45_json_scan_match(data: &[u8]) -> usize {
    let mut n = 0usize;
    for &b in data {
        match b {
            b' ' | b'\t' | b'\n' | b'\r' | b',' | b':' | b'{' | b'}' | b'[' | b']' => n += 1,
            _ => {}
        }
    }
    n
}

// CHECK-LABEL: <c45_json_scan_or_chain>:
// CHECK: vpshufb
// CHECK: vpcmpeqb
// CHECK: vpmovmskb
// CHECK: popcntl
// CHECK: vzeroupper
// CHECK: retq
#[unsafe(no_mangle)]
#[inline(never)]
pub fn c45_json_scan_or_chain(data: &[u8]) -> usize {
    let mut n = 0usize;
    for &b in data {
        if b == b' '
            || b == b'\t'
            || b == b'\n'
            || b == b'\r'
            || b == b','
            || b == b':'
            || b == b'{'
            || b == b'}'
            || b == b'['
            || b == b']'
            || b == b'"'
        {
            n += 1;
        }
    }
    n
}

// CHECK-LABEL: <c45_json_scan_or_indexed>:
// CHECK: vzeroupper
// CHECK: retq
// CHECK: vpshufb
// CHECK: vpcmpeqb
// CHECK: vpmovmskb
// CHECK: popcntl
#[unsafe(no_mangle)]
#[inline(never)]
pub fn c45_json_scan_or_indexed(data: &[u8]) -> usize {
    let mut n = 0usize;
    for i in 0..data.len() {
        let b = data[i];
        if b == b' ' || b == b'\t' || b == b'\n' || b == b'\r' || b == b';' {
            n += 1;
        }
    }
    n
}

// CHECK-LABEL: <c45_json_scan_or_range>:
// CHECK: vzeroupper
// CHECK: retq
// CHECK: vpshufb
// CHECK: vpcmpeqb
// CHECK: vpmovmskb
// CHECK: popcntl
#[unsafe(no_mangle)]
#[inline(never)]
pub fn c45_json_scan_or_range(data: &[u8]) -> usize {
    let mut n = 0usize;
    for &b in data {
        if (b'0'..=b'9').contains(&b) || b == b'-' || b == b'.' || b == b'+' {
            n += 1;
        }
    }
    n
}

// CHECK-LABEL: <c45_slice_add>:
// CHECK: vmovdqu
// CHECK: vaddps
// CHECK: vmovdqu
// CHECK: vzeroupper
// CHECK: retq
#[unsafe(no_mangle)]
#[inline(never)]
pub fn c45_slice_add(a: &[f32], b: &[f32], out: &mut [f32]) {
    let n = a.len().min(b.len()).min(out.len());
    for i in 0..n {
        out[i] = a[i] + b[i];
    }
}

fn main() {
    for &n in &[0usize, 1, 7, 8, 15, 31, 32, 33, 63, 64, 65, 257] {
        let a: Vec<f32> = (0..n).map(|i| ((i % 37) as f32) * 0.125 - 2.0).collect();
        let b: Vec<f32> = (0..n).map(|i| ((i % 29) as f32) * 0.25 - 3.5).collect();
        let mut out = vec![0.0f32; n];
        c45_slice_add(black_box(&a), black_box(&b), black_box(&mut out));
        let sum_add = out.iter().fold(0u32, |acc, x| acc ^ x.to_bits());
        let ds = c45_dot_f32_scalar(black_box(&a), black_box(&b)).to_bits();
        let d8 = c45_dot_f32_8acc(black_box(&a), black_box(&b)).to_bits();
        let d8p = unsafe { c45_dot_f32_8acc_ptr(black_box(a.as_ptr()), black_box(b.as_ptr()), black_box(n)) }.to_bits();
        println!("n={n} add={sum_add:08x} ds={ds:08x} d8={d8:08x} d8p={d8p:08x}");

        let buf: Vec<u8> = (0..n).map(|i| (i * 37 + 11) as u8).collect();
        let jm = c45_json_scan_match(black_box(&buf));
        let jo = c45_json_scan_or_chain(black_box(&buf));
        let ji = c45_json_scan_or_indexed(black_box(&buf));
        let jr = c45_json_scan_or_range(black_box(&buf));
        println!("scan={n} {jm} {jo} {ji} {jr}");

        let arr: Vec<u64> = (0..n as u64).map(|i| i * 5 + 3).collect();
        let mut bs = 0usize;
        for q in [0u64, 3, 4, 13, (n as u64) * 5 + 10] {
            bs = bs.wrapping_add(c45_binsearch(black_box(&arr), black_box(q)));
        }
        println!("bs={n} {bs}");
    }
    let mut st = [0u32; 16];
    for (i, s) in st.iter_mut().enumerate() {
        *s = 0x6170_7865u32.wrapping_add((i as u32).wrapping_mul(0x9e37_79b9));
    }
    c45_chacha(black_box(&mut st));
    println!("chacha={:08x}", st.iter().fold(0u32, |a, &x| a ^ x));
}
