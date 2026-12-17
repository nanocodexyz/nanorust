// UNSUPPORTED: darwin
// RUN: env NANORUST_NO_FALLBACK=1 %rustc --target x86_64-unknown-linux-gnu --edition=2024 -C opt-level=3 -C target-cpu=native %backend --emit=obj -o "%t.o" "%s"
// RUN: %llvm-objdump --triple=x86_64-unknown-linux-gnu -d --no-show-raw-insn "%t.o" | %FileCheck "%s"
// RUN: env NANORUST_NO_FALLBACK=1 %rustc --edition=2024 -C opt-level=0 %backend -o "%t.o0" "%s"
// RUN: "%t.o0" > "%t.o0.out"
// RUN: env NANORUST_NO_FALLBACK=1 %rustc --edition=2024 -C opt-level=3 -C target-cpu=native %backend -o "%t.o3" "%s"
// RUN: "%t.o3" > "%t.o3.out"
// RUN: python3 -c "import sys; assert open(sys.argv[1]).read() == open(sys.argv[2]).read()" "%t.o0.out" "%t.o3.out"

use std::hint::black_box;

// CHECK-LABEL: <c48_binsearch_fused>:
// CHECK-NOT: callq
// CHECK-NOT: seta
// CHECK-NOT: testb
// CHECK: cmpq
// CHECK: leaq
// CHECK: cmovaq
// CHECK: cmovbeq
// CHECK: cmpq
// CHECK: jb
// CHECK: retq
#[unsafe(no_mangle)]
#[inline(never)]
pub fn c48_binsearch_fused(arr: &[u64], key: u64) -> usize {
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

#[inline(always)]
fn qr(a: &mut u32, b: &mut u32, c: &mut u32, d: &mut u32) {
    *a = a.wrapping_add(*b);
    *d = (*d ^ *a).rotate_left(16);
    *c = c.wrapping_add(*d);
    *b = (*b ^ *c).rotate_left(12);
    *a = a.wrapping_add(*b);
    *d = (*d ^ *a).rotate_left(8);
    *c = c.wrapping_add(*d);
    *b = (*b ^ *c).rotate_left(7);
}

// CHECK-LABEL: <c48_chacha20_soa16>:
// CHECK-NOT: callq
// CHECK-NOT: vextracti128
// CHECK: vmovdqu32
// CHECK: vpaddd
// CHECK: vpxord
// CHECK: vprold $0x10
// CHECK: vprold $0xc
// CHECK: vprold $0x8
// CHECK: vprold $0x7
// CHECK: vmovdqu32
// CHECK: vzeroupper
// CHECK: retq
#[unsafe(no_mangle)]
#[inline(never)]
#[allow(clippy::too_many_arguments)]
pub fn c48_chacha20_soa16(
    s0: &mut [u32],
    s1: &mut [u32],
    s2: &mut [u32],
    s3: &mut [u32],
    s4: &mut [u32],
    s5: &mut [u32],
    s6: &mut [u32],
    s7: &mut [u32],
    s8: &mut [u32],
    s9: &mut [u32],
    s10: &mut [u32],
    s11: &mut [u32],
    s12: &mut [u32],
    s13: &mut [u32],
    s14: &mut [u32],
    s15: &mut [u32],
) {
    let n = s0
        .len()
        .min(s1.len())
        .min(s2.len())
        .min(s3.len())
        .min(s4.len())
        .min(s5.len())
        .min(s6.len())
        .min(s7.len())
        .min(s8.len())
        .min(s9.len())
        .min(s10.len())
        .min(s11.len())
        .min(s12.len())
        .min(s13.len())
        .min(s14.len())
        .min(s15.len());
    for i in 0..n {
        let mut x0 = s0[i];
        let mut x1 = s1[i];
        let mut x2 = s2[i];
        let mut x3 = s3[i];
        let mut x4 = s4[i];
        let mut x5 = s5[i];
        let mut x6 = s6[i];
        let mut x7 = s7[i];
        let mut x8 = s8[i];
        let mut x9 = s9[i];
        let mut x10 = s10[i];
        let mut x11 = s11[i];
        let mut x12 = s12[i];
        let mut x13 = s13[i];
        let mut x14 = s14[i];
        let mut x15 = s15[i];
        for _ in 0..10 {
            qr(&mut x0, &mut x4, &mut x8, &mut x12);
            qr(&mut x1, &mut x5, &mut x9, &mut x13);
            qr(&mut x2, &mut x6, &mut x10, &mut x14);
            qr(&mut x3, &mut x7, &mut x11, &mut x15);
            qr(&mut x0, &mut x5, &mut x10, &mut x15);
            qr(&mut x1, &mut x6, &mut x11, &mut x12);
            qr(&mut x2, &mut x7, &mut x8, &mut x13);
            qr(&mut x3, &mut x4, &mut x9, &mut x14);
        }
        s0[i] = s0[i].wrapping_add(x0);
        s1[i] = s1[i].wrapping_add(x1);
        s2[i] = s2[i].wrapping_add(x2);
        s3[i] = s3[i].wrapping_add(x3);
        s4[i] = s4[i].wrapping_add(x4);
        s5[i] = s5[i].wrapping_add(x5);
        s6[i] = s6[i].wrapping_add(x6);
        s7[i] = s7[i].wrapping_add(x7);
        s8[i] = s8[i].wrapping_add(x8);
        s9[i] = s9[i].wrapping_add(x9);
        s10[i] = s10[i].wrapping_add(x10);
        s11[i] = s11[i].wrapping_add(x11);
        s12[i] = s12[i].wrapping_add(x12);
        s13[i] = s13[i].wrapping_add(x13);
        s14[i] = s14[i].wrapping_add(x14);
        s15[i] = s15[i].wrapping_add(x15);
    }
}

// CHECK-LABEL: <c48_chacha_qr_soa4>:
// CHECK-NOT: callq
// CHECK-NOT: vextracti128
// CHECK: vmovdqu32
// CHECK: vpaddd
// CHECK: vpxord
// CHECK: vprold $0x10
// CHECK: vpaddd
// CHECK: vpxord
// CHECK: vprold $0xc
// CHECK: vpaddd
// CHECK: vpxord
// CHECK: vprold $0x8
// CHECK: vpaddd
// CHECK: vpxord
// CHECK: vprold $0x7
// CHECK: vmovdqu32
// CHECK: vzeroupper
// CHECK: retq
#[unsafe(no_mangle)]
#[inline(never)]
pub fn c48_chacha_qr_soa4(a: &mut [u32], b: &mut [u32], c: &mut [u32], d: &mut [u32]) {
    let n = a.len().min(b.len()).min(c.len()).min(d.len());
    for i in 0..n {
        let mut va = a[i];
        let mut vb = b[i];
        let mut vc = c[i];
        let mut vd = d[i];
        va = va.wrapping_add(vb);
        vd = (vd ^ va).rotate_left(16);
        vc = vc.wrapping_add(vd);
        vb = (vb ^ vc).rotate_left(12);
        va = va.wrapping_add(vb);
        vd = (vd ^ va).rotate_left(8);
        vc = vc.wrapping_add(vd);
        vb = (vb ^ vc).rotate_left(7);
        a[i] = va;
        b[i] = vb;
        c[i] = vc;
        d[i] = vd;
    }
}

fn main() {
    for &n in &[0usize, 1, 7, 15, 16, 17, 31, 32, 33, 47, 48, 63, 64, 65, 129] {
        let mut a: Vec<u32> = (0..n).map(|i| (i as u32).wrapping_mul(0x9e37_79b9) ^ 0x1111_2222).collect();
        let mut b: Vec<u32> = (0..n).map(|i| (i as u32).wrapping_mul(0x85eb_ca6b) ^ 0x3333_4444).collect();
        let mut c: Vec<u32> = (0..n).map(|i| (i as u32).wrapping_mul(0xc2b2_ae35) ^ 0x5555_6666).collect();
        let mut d: Vec<u32> = (0..n).map(|i| (i as u32).wrapping_mul(0x27d4_eb2f) ^ 0x7777_8888).collect();
        c48_chacha_qr_soa4(black_box(&mut a), black_box(&mut b), black_box(&mut c), black_box(&mut d));
        let ck4 = a
            .iter()
            .chain(&b)
            .chain(&c)
            .chain(&d)
            .fold(0u32, |acc, &x| acc.rotate_left(3) ^ x);

        let mut lanes: Vec<Vec<u32>> = (0..16)
            .map(|w| {
                (0..n)
                    .map(|i| 0x6170_7865u32.wrapping_add(((w * 17 + i) as u32).wrapping_mul(0x9e37_79b9)))
                    .collect()
            })
            .collect();
        let (r0, rest) = lanes.split_at_mut(1);
        let (r1, rest) = rest.split_at_mut(1);
        let (r2, rest) = rest.split_at_mut(1);
        let (r3, rest) = rest.split_at_mut(1);
        let (r4, rest) = rest.split_at_mut(1);
        let (r5, rest) = rest.split_at_mut(1);
        let (r6, rest) = rest.split_at_mut(1);
        let (r7, rest) = rest.split_at_mut(1);
        let (r8, rest) = rest.split_at_mut(1);
        let (r9, rest) = rest.split_at_mut(1);
        let (r10, rest) = rest.split_at_mut(1);
        let (r11, rest) = rest.split_at_mut(1);
        let (r12, rest) = rest.split_at_mut(1);
        let (r13, rest) = rest.split_at_mut(1);
        let (r14, r15) = rest.split_at_mut(1);
        c48_chacha20_soa16(
            black_box(&mut r0[0]),
            black_box(&mut r1[0]),
            black_box(&mut r2[0]),
            black_box(&mut r3[0]),
            black_box(&mut r4[0]),
            black_box(&mut r5[0]),
            black_box(&mut r6[0]),
            black_box(&mut r7[0]),
            black_box(&mut r8[0]),
            black_box(&mut r9[0]),
            black_box(&mut r10[0]),
            black_box(&mut r11[0]),
            black_box(&mut r12[0]),
            black_box(&mut r13[0]),
            black_box(&mut r14[0]),
            black_box(&mut r15[0]),
        );
        let ck16 = lanes
            .iter()
            .flat_map(|v| v.iter())
            .fold(0u32, |acc, &x| acc.rotate_left(5) ^ x);

        let arr: Vec<u64> = (0..n as u64).map(|i| i * 5 + 3).collect();
        let mut bs = 0usize;
        for q in [0u64, 3, 4, 13, (n as u64) * 5 + 10] {
            bs = bs.wrapping_add(c48_binsearch_fused(black_box(&arr), black_box(q)));
        }
        println!("n={n} qr4={ck4:08x} soa16={ck16:08x} bs={bs}");
    }
}
