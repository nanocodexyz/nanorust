// UNSUPPORTED: darwin
// RUN: env NANORUST_NO_FALLBACK=1 %rustc --target x86_64-unknown-linux-gnu --edition=2024 -C opt-level=3 -C target-cpu=native %backend --emit=obj -o "%t.o" "%s"
// RUN: %llvm-objdump --triple=x86_64-unknown-linux-gnu -d --no-show-raw-insn "%t.o" | %FileCheck "%s"
// RUN: env NANORUST_NO_FALLBACK=1 %rustc --edition=2024 -C opt-level=0 %backend -o "%t.o0" "%s"
// RUN: "%t.o0" > "%t.o0.out"
// RUN: env NANORUST_NO_FALLBACK=1 %rustc --edition=2024 -C opt-level=3 -C target-cpu=native %backend -o "%t.o3" "%s"
// RUN: "%t.o3" > "%t.o3.out"
// RUN: python3 -c "import sys; assert open(sys.argv[1]).read() == open(sys.argv[2]).read()" "%t.o0.out" "%t.o3.out"

use std::hint::black_box;

// CHECK-LABEL: <c47_arx_elem_zmm>:
// CHECK-NOT: vextracti128
// CHECK: vmovdqu32
// CHECK: vpaddd
// CHECK: vpxord
// CHECK: vprold $0x10
// CHECK: vmovdqu32
// CHECK: vzeroupper
// CHECK: retq
#[unsafe(no_mangle)]
#[inline(never)]
pub fn c47_arx_elem_zmm(a: &[u32], b: &[u32], out: &mut [u32]) {
    let n = a.len().min(b.len()).min(out.len());
    for i in 0..n {
        let t = a[i].wrapping_add(b[i]);
        out[i] = (t ^ b[i]).rotate_left(16);
    }
}

// CHECK-LABEL: <c47_arx_slp_4>:
// CHECK: paddd
// CHECK: pxor
// CHECK: vprold $0x10
// CHECK: retq
#[unsafe(no_mangle)]
#[inline(never)]
pub fn c47_arx_slp_4(a: &[u32; 4], b: &[u32; 4], out: &mut [u32; 4]) {
    for i in 0..4 {
        let t = a[i].wrapping_add(b[i]);
        out[i] = (t ^ b[i]).rotate_left(16);
    }
}

// CHECK-LABEL: <c47_chacha_clean>:
// CHECK-NOT: callq
// CHECK: roll $0x10
// CHECK: roll $0xc
// CHECK: roll $0x8
// CHECK: roll $0x7
// CHECK: decl
// CHECK: retq
#[unsafe(no_mangle)]
#[inline(never)]
pub fn c47_chacha_clean(state: &mut [u32; 16]) {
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

// CHECK-LABEL: <c47_json_scan_zmm>:
// CHECK: vzeroupper
// CHECK: retq
// CHECK: vbroadcasti32x4
// CHECK: vmovdqu32
// CHECK: vpshufb
// CHECK: vptestmb
// CHECK: kmovq
// CHECK: popcntq
#[unsafe(no_mangle)]
#[inline(never)]
pub fn c47_json_scan_zmm(data: &[u8]) -> usize {
    let mut n = 0usize;
    for &b in data {
        match b {
            b' ' | b'\t' | b'\n' | b'\r' | b',' | b':' | b'{' | b'}' | b'[' | b']' => n += 1,
            _ => {}
        }
    }
    n
}

// CHECK-LABEL: <c47_slice_add_zmm>:
// CHECK: vmovups
// CHECK-SAME: %zmm
// CHECK: vaddps
// CHECK-SAME: %zmm
// CHECK: vmovups %zmm
// CHECK: vzeroupper
// CHECK: retq
#[unsafe(no_mangle)]
#[inline(never)]
pub fn c47_slice_add_zmm(a: &[f32], b: &[f32], out: &mut [f32]) {
    let n = a.len().min(b.len()).min(out.len());
    for i in 0..n {
        out[i] = a[i] + b[i];
    }
}

fn main() {
    for &n in &[0usize, 1, 7, 8, 15, 16, 31, 32, 33, 63, 64, 65, 127, 128, 129, 257] {
        let fa: Vec<f32> = (0..n).map(|i| ((i % 37) as f32) * 0.125 - 2.0).collect();
        let fb: Vec<f32> = (0..n).map(|i| ((i % 29) as f32) * 0.25 - 3.5).collect();
        let mut fout = vec![0.0f32; n];
        c47_slice_add_zmm(black_box(&fa), black_box(&fb), black_box(&mut fout));
        let fck = fout.iter().fold(0u32, |acc, x| acc ^ x.to_bits());

        let ua: Vec<u32> = (0..n).map(|i| (i as u32).wrapping_mul(0x9e37_79b9) ^ 0x1234_5678).collect();
        let ub: Vec<u32> = (0..n).map(|i| (i as u32).wrapping_mul(0x85eb_ca6b) ^ 0x9abc_def0).collect();
        let mut uout = vec![0u32; n];
        c47_arx_elem_zmm(black_box(&ua), black_box(&ub), black_box(&mut uout));
        let uck = uout.iter().fold(0u32, |acc, &x| acc ^ x);

        let buf: Vec<u8> = (0..n).map(|i| (i.wrapping_mul(37).wrapping_add(11)) as u8).collect();
        let jck = c47_json_scan_zmm(black_box(&buf));
        println!("n={n} add={fck:08x} arx={uck:08x} json={jck}");
    }
    let a4 = [0x1122_3344u32, 0x5566_7788, 0x99aa_bbcc, 0xddee_ff00];
    let b4 = [0x0102_0304u32, 0x1020_3040, 0xf0e0_d0c0, 0x8040_2010];
    let mut o4 = [0u32; 4];
    c47_arx_slp_4(black_box(&a4), black_box(&b4), black_box(&mut o4));
    println!("slp4={:08x} {:08x} {:08x} {:08x}", o4[0], o4[1], o4[2], o4[3]);

    let mut st = [0u32; 16];
    for (i, s) in st.iter_mut().enumerate() {
        *s = 0x6170_7865u32.wrapping_add((i as u32).wrapping_mul(0x9e37_79b9));
    }
    c47_chacha_clean(black_box(&mut st));
    println!("chacha={:08x}", st.iter().fold(0u32, |acc, &x| acc ^ x));
}
