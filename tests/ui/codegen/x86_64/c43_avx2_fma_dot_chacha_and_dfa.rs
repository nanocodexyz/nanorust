// UNSUPPORTED: darwin
// RUN: env NANORUST_NO_FALLBACK=1 %rustc --target x86_64-unknown-linux-gnu --edition=2024 -C opt-level=3 -C target-feature=+avx2,+fma %backend --emit=obj -o "%t.o" "%s"
// RUN: %llvm-objdump --triple=x86_64-unknown-linux-gnu -d --no-show-raw-insn "%t.o" | %FileCheck "%s"
// RUN: env NANORUST_NO_FALLBACK=1 %rustc --edition=2024 -C opt-level=0 %backend -o "%t.o0" "%s"
// RUN: "%t.o0" > "%t.o0.out"
// RUN: env NANORUST_NO_FALLBACK=1 %rustc --edition=2024 -C opt-level=3 -C target-feature=+avx2,+fma %backend -o "%t.o3" "%s"
// RUN: "%t.o3" > "%t.o3.out"
// RUN: python3 -c "import sys; assert open(sys.argv[1]).read() == open(sys.argv[2]).read()" "%t.o0.out" "%t.o3.out"

use std::hint::black_box;

// CHECK-LABEL: <c43_binsearch_lohi>:
// CHECK: cmoveq
// CHECK: cmovneq
// CHECK: retq
#[unsafe(no_mangle)]
#[inline(never)]
pub fn c43_binsearch_lohi(arr: &[u64], key: u64) -> usize {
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

// CHECK-LABEL: <c43_binsearch_std>:
// CHECK: cmovaeq
// CHECK-NOT: movzbl
// CHECK: retq
#[unsafe(no_mangle)]
#[inline(never)]
pub fn c43_binsearch_std(arr: &[u64], key: u64) -> usize {
    match arr.binary_search(&key) {
        Ok(i) | Err(i) => i,
    }
}

// CHECK-LABEL: <c43_chacha_block>:
// CHECK-NOT: callq
// CHECK: roll $0x10
// CHECK: roll $0xc
// CHECK: roll $0x8
// CHECK: roll $0x7
// CHECK: retq
#[unsafe(no_mangle)]
#[inline(never)]
pub fn c43_chacha_block(state: &mut [u32; 16]) {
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

// CHECK-LABEL: <c43_dot_f32_fma>:
// CHECK: vfmadd231ss
// CHECK: vfmadd231ss
// CHECK: vfmadd231ss
// CHECK: vfmadd231ss
// CHECK: retq
#[unsafe(no_mangle)]
#[inline(never)]
pub fn c43_dot_f32_fma(a: &[f32], b: &[f32]) -> f32 {
    let n = a.len().min(b.len());
    let mut acc = 0.0f32;
    for i in 0..n {
        acc = a[i].mul_add(b[i], acc);
    }
    acc
}

// CHECK-LABEL: <c43_json_scan_dfa>:
// CHECK: movzbl
// CHECK: btl
// CHECK: adcq $0x0
// CHECK: retq
#[unsafe(no_mangle)]
#[inline(never)]
pub fn c43_json_scan_dfa(data: &[u8]) -> u64 {
    let mut in_str = false;
    let mut esc = false;
    let mut ws = 0u64;
    let mut structural = 0u64;
    let mut strings = 0u64;
    for &b in data {
        if in_str {
            if esc {
                esc = false;
            } else if b == b'\\' {
                esc = true;
            } else if b == b'"' {
                in_str = false;
            }
        } else {
            match b {
                b' ' | b'\t' | b'\n' | b'\r' => ws += 1,
                b'{' | b'}' | b'[' | b']' | b':' | b',' => structural += 1,
                b'"' => {
                    in_str = true;
                    strings += 1;
                }
                _ => {}
            }
        }
    }
    ws.wrapping_mul(17) ^ structural.wrapping_mul(31) ^ strings
}

// CHECK-LABEL: <c43_slice_add_u32>:
// CHECK: vmovdqu
// CHECK: vpaddd
// CHECK: vmovdqu
// CHECK: addq $0x80
// CHECK: vzeroupper
// CHECK: retq
#[unsafe(no_mangle)]
#[inline(never)]
pub fn c43_slice_add_u32(a: &mut [u32], b: &[u32], c: &[u32]) {
    let n = a.len().min(b.len()).min(c.len());
    for i in 0..n {
        a[i] = b[i].wrapping_add(c[i]);
    }
}

fn main() {
    let mut a = vec![0u32; 131];
    let b: Vec<u32> = (0..131u32).map(|x| x.wrapping_mul(17) ^ 0x5555).collect();
    let c: Vec<u32> = (0..131u32).map(|x| x.wrapping_mul(31) ^ 0xaaaa).collect();
    c43_slice_add_u32(black_box(&mut a), black_box(&b), black_box(&c));
    println!("slice_add={}", a.iter().fold(0u32, |x, &y| x.wrapping_add(y)));

    let fa: Vec<f32> = (0..67).map(|i| (i as f32) * 0.25 - 5.0).collect();
    let fb: Vec<f32> = (0..67).map(|i| (i as f32) * 0.125 + 1.0).collect();
    println!("dot_fma={:x}", c43_dot_f32_fma(black_box(&fa), black_box(&fb)).to_bits());

    let mut st = [0x61707865u32, 0x3320646e, 0x79622d32, 0x6b206574, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12];
    c43_chacha_block(black_box(&mut st));
    println!("chacha={:x}", st.iter().fold(0u32, |x, &y| x ^ y));

    let js = br#"{"id": 123, "name": "hi \"there\" \\ ok", "arr": [1, 2, 3]}
"#;
    println!("json={}", c43_json_scan_dfa(black_box(js)));

    let arr: Vec<u64> = (0..128u64).map(|i| i * 3 + 1).collect();
    let mut s1 = 0usize;
    let mut s2 = 0usize;
    for k in 0..400u64 {
        s1 = s1.wrapping_add(c43_binsearch_std(black_box(&arr), black_box(k)));
        s2 = s2.wrapping_add(c43_binsearch_lohi(black_box(&arr), black_box(k)));
    }
    assert_eq!(s1, s2);
    println!("bs={s1}");
}
