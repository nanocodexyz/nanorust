// UNSUPPORTED: darwin
// RUN: env NANORUST_NO_FALLBACK=1 %rustc --target x86_64-unknown-linux-gnu --edition=2024 -C opt-level=3 -C target-feature=+avx2,+fma,+popcnt %backend --emit=obj -o "%t.o" "%s"
// RUN: %llvm-objdump --triple=x86_64-unknown-linux-gnu -d --no-show-raw-insn "%t.o" | %FileCheck "%s"
// RUN: env NANORUST_NO_FALLBACK=1 %rustc --edition=2024 -C opt-level=0 %backend -o "%t.o0" "%s"
// RUN: "%t.o0" > "%t.o0.out"
// RUN: env NANORUST_NO_FALLBACK=1 %rustc --edition=2024 -C opt-level=3 -C target-feature=+avx2,+fma,+popcnt %backend -o "%t.o3" "%s"
// RUN: "%t.o3" > "%t.o3.out"
// RUN: python3 -c "import sys; assert open(sys.argv[1]).read() == open(sys.argv[2]).read()" "%t.o0.out" "%t.o3.out"

use std::hint::black_box;

// CHECK-LABEL: <c44_binsearch>:
// CHECK: cmoveq
// CHECK: cmovneq
// CHECK: retq
#[unsafe(no_mangle)]
#[inline(never)]
pub fn c44_binsearch(arr: &[u64], key: u64) -> usize {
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

// CHECK-LABEL: <c44_chacha>:
// CHECK-NOT: callq
// CHECK: roll $0x10
// CHECK: roll $0xc
// CHECK: roll $0x8
// CHECK: roll $0x7
// CHECK: retq
#[unsafe(no_mangle)]
#[inline(never)]
pub fn c44_chacha(state: &mut [u32; 16]) {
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

// CHECK-LABEL: <c44_dot_f32_8acc_avx2_fma>:
// CHECK: vmovdqu
// CHECK: vfmadd231ps
// CHECK: vzeroupper
// CHECK: retq
#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe fn c44_dot_f32_8acc_avx2_fma(a: *const f32, b: *const f32, n: usize) -> f32 {
    let end = n & !7;
    let mut s0 = 0.0f32;
    let mut s1 = 0.0f32;
    let mut s2 = 0.0f32;
    let mut s3 = 0.0f32;
    let mut s4 = 0.0f32;
    let mut s5 = 0.0f32;
    let mut s6 = 0.0f32;
    let mut s7 = 0.0f32;
    let mut i = 0usize;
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

// CHECK-LABEL: <c44_dot_f32_clean_sib>:
// CHECK: movss 0x4(
// CHECK: movss 0x8(
// CHECK: movss 0xc(
// CHECK: movss 0x10(
// CHECK: mulss 0x4(
// CHECK: mulss 0x8(
// CHECK: retq
#[unsafe(no_mangle)]
#[inline(never)]
pub fn c44_dot_f32_clean_sib(a: &[f32], b: &[f32]) -> f32 {
    let n = a.len().min(b.len());
    let mut acc = 0.0f32;
    for i in 0..n {
        acc += a[i] * b[i];
    }
    acc
}

// CHECK-LABEL: <c44_json_scan>:
// CHECK: vbroadcasti128
// CHECK: vmovdqu
// CHECK: vpsrlw $0x4
// CHECK: vpshufb
// CHECK: vpshufb
// CHECK: vpcmpeqb
// CHECK: vpmovmskb
// CHECK: notl
// CHECK: popcntl
// CHECK: vzeroupper
// CHECK: retq
#[unsafe(no_mangle)]
#[inline(never)]
pub fn c44_json_scan(data: &[u8]) -> usize {
    let mut count = 0usize;
    for &b in data {
        match b {
            b' ' | b'\t' | b'\n' | b'\r' | b',' | b':' | b'{' | b'}' | b'[' | b']' => {
                count += 1;
            }
            _ => {}
        }
    }
    count
}

// CHECK-LABEL: <c44_slice_add_f32>:
// CHECK: vmovdqu
// CHECK: vaddps
// CHECK: vmovdqu
// CHECK: leaq 0x80(
// CHECK: vzeroupper
// CHECK: retq
#[unsafe(no_mangle)]
#[inline(never)]
pub fn c44_slice_add_f32(a: &[f32], b: &[f32], out: &mut [f32]) {
    let n = a.len().min(b.len()).min(out.len());
    for i in 0..n {
        out[i] = a[i] + b[i];
    }
}

fn main() {
    let mut jbuf = Vec::new();
    for _ in 0..17 {
        jbuf.extend_from_slice(b"{\"k\": [1, 2, 3], \"s\": \"abc\"}\n\t\r ");
    }
    for len in [0usize, 1, 15, 31, 32, 33, 63, 64, 65, 95, 96, 100, jbuf.len()] {
        println!("json[{len}]={}", c44_json_scan(black_box(&jbuf[..len])));
    }
    let all_bytes: Vec<u8> = (0..=255u8).collect();
    println!("json_all={}", c44_json_scan(black_box(&all_bytes)));

    for len in [0usize, 1, 7, 8, 15, 16, 24, 31, 32, 33, 40, 45, 73] {
        let a: Vec<f32> = (0..len).map(|i| (i as f32) * 0.25 - 3.0).collect();
        let b: Vec<f32> = (0..len).map(|i| (i as f32) * 0.5 + 1.0).collect();
        let mut out = vec![0.0f32; len];
        c44_slice_add_f32(black_box(&a), black_box(&b), black_box(&mut out));
        let sum: u32 = out.iter().fold(0u32, |acc, x| acc.wrapping_add(x.to_bits()));
        println!("add[{len}]={sum:x}");
    }

    let fa: Vec<f32> = (0..73).map(|i| (i as f32) * 0.125 - 4.0).collect();
    let fb: Vec<f32> = (0..73).map(|i| (i as f32) * 0.25 + 0.5).collect();
    println!("dot_sib={:x}", c44_dot_f32_clean_sib(black_box(&fa), black_box(&fb)).to_bits());
    let dot8 = unsafe { c44_dot_f32_8acc_avx2_fma(black_box(fa.as_ptr()), black_box(fb.as_ptr()), black_box(fa.len())) };
    println!("dot8_fma={:x}", dot8.to_bits());

    let mut st = [0x61707865u32, 0x3320646e, 0x79622d32, 0x6b206574, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12];
    c44_chacha(black_box(&mut st));
    println!("chacha={:x}", st.iter().fold(0u32, |x, &y| x ^ y));

    let arr: Vec<u64> = (0..128u64).map(|i| i * 3 + 1).collect();
    let mut bs = 0usize;
    for k in 0..400u64 {
        bs = bs.wrapping_add(c44_binsearch(black_box(&arr), black_box(k)));
    }
    println!("bs={bs}");
}
