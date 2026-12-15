// RUN: env NANORUST_NO_FALLBACK=1 %rustc --edition=2024 -C opt-level=3 -C panic=abort %backend --emit=obj -o "%t.o" "%s"
// RUN: %llvm-objdump --disassemble --no-show-raw-insn "%t.o" | %FileCheck "%s"
// RUN: env NANORUST_NO_FALLBACK=1 %rustc --edition=2024 -C opt-level=0 %backend -o "%t.o0" "%s"
// RUN: "%t.o0"
// RUN: env NANORUST_NO_FALLBACK=1 %rustc --edition=2024 -C opt-level=3 %backend -o "%t.o3" "%s"
// RUN: "%t.o3"

use std::hint::black_box;

// CHECK-LABEL: <c38_slp_01_f32_minmax>:
// CHECK: {{minps|fcmgt}}
// CHECK: {{maxps|fcmgt}}
#[unsafe(no_mangle)]
#[inline(never)]
pub fn c38_slp_01_f32_minmax(a: &[[f32; 4]], b: &[[f32; 4]], out_min: &mut [[f32; 4]], out_max: &mut [[f32; 4]]) {
    let n = a.len().min(b.len()).min(out_min.len()).min(out_max.len());
    let mut i = 0;
    while i < n {
        let va = &a[i];
        let vb = &b[i];
        let mn = &mut out_min[i];
        let mx = &mut out_max[i];
        mn[0] = if va[0] < vb[0] { va[0] } else { vb[0] };
        mn[1] = if va[1] < vb[1] { va[1] } else { vb[1] };
        mn[2] = if va[2] < vb[2] { va[2] } else { vb[2] };
        mn[3] = if va[3] < vb[3] { va[3] } else { vb[3] };
        mx[0] = if va[0] > vb[0] { va[0] } else { vb[0] };
        mx[1] = if va[1] > vb[1] { va[1] } else { vb[1] };
        mx[2] = if va[2] > vb[2] { va[2] } else { vb[2] };
        mx[3] = if va[3] > vb[3] { va[3] } else { vb[3] };
        i += 1;
    }
}

// CHECK-LABEL: <c38_slp_02_f32_fcmp_select>:
// CHECK: {{cmpps|cmpleps|cmpltps|fcmge|fcmgt}}
#[unsafe(no_mangle)]
#[inline(never)]
pub fn c38_slp_02_f32_fcmp_select(a: &[[f32; 4]], b: &[[f32; 4]], c: &[[f32; 4]], d: &[[f32; 4]], out: &mut [[f32; 4]]) {
    let n = a.len().min(b.len()).min(c.len()).min(d.len()).min(out.len());
    let mut i = 0;
    while i < n {
        let va = &a[i];
        let vb = &b[i];
        let vc = &c[i];
        let vd = &d[i];
        let vo = &mut out[i];
        let (c0, c1, c2, c3) = (vc[0], vc[1], vc[2], vc[3]);
        let (d0, d1, d2, d3) = (vd[0], vd[1], vd[2], vd[3]);
        vo[0] = if va[0] <= vb[0] { c0 } else { d0 };
        vo[1] = if va[1] <= vb[1] { c1 } else { d1 };
        vo[2] = if va[2] <= vb[2] { c2 } else { d2 };
        vo[3] = if va[3] <= vb[3] { c3 } else { d3 };
        i += 1;
    }
}

// CHECK-LABEL: <c38_slp_03_f32_neg_abs>:
// CHECK: {{por|orps|orr}}
#[unsafe(no_mangle)]
#[inline(never)]
pub fn c38_slp_03_f32_neg_abs(a: &[[f32; 4]], out: &mut [[f32; 4]]) {
    let n = a.len().min(out.len());
    let mut i = 0;
    while i < n {
        let va = &a[i];
        let vo = &mut out[i];
        vo[0] = -va[0].abs();
        vo[1] = -va[1].abs();
        vo[2] = -va[2].abs();
        vo[3] = -va[3].abs();
        i += 1;
    }
}

// CHECK-LABEL: <c38_slp_04_f64_ops>:
// CHECK: {{minpd|fcmgt}}
// CHECK: {{por|orpd|orr}}
// CHECK: {{cmpeqpd|cmppd|fcmeq}}
#[unsafe(no_mangle)]
#[inline(never)]
pub fn c38_slp_04_f64_ops(a: &[[f64; 2]], b: &[[f64; 2]], out_min: &mut [[f64; 2]], out_nabs: &mut [[f64; 2]], out_sel: &mut [[f64; 2]]) {
    let n = a.len().min(b.len()).min(out_min.len()).min(out_nabs.len()).min(out_sel.len());
    let mut i = 0;
    while i < n {
        let va = &a[i];
        let vb = &b[i];
        let mn = &mut out_min[i];
        let na = &mut out_nabs[i];
        let sl = &mut out_sel[i];
        mn[0] = if va[0] < vb[0] { va[0] } else { vb[0] };
        mn[1] = if va[1] < vb[1] { va[1] } else { vb[1] };
        na[0] = -va[0].abs();
        na[1] = -va[1].abs();
        sl[0] = if va[0] == vb[0] { va[0] } else { vb[0] };
        sl[1] = if va[1] == vb[1] { va[1] } else { vb[1] };
        i += 1;
    }
}

#[inline(never)]
fn scalar_min_f32(a: f32, b: f32) -> u32 {
    (if black_box(a) < black_box(b) { a } else { b }).to_bits()
}

#[inline(never)]
fn scalar_max_f32(a: f32, b: f32) -> u32 {
    (if black_box(a) > black_box(b) { a } else { b }).to_bits()
}

#[inline(never)]
fn scalar_le_sel_f32(a: f32, b: f32, c: f32, d: f32) -> u32 {
    (if black_box(a) <= black_box(b) { c } else { d }).to_bits()
}

#[inline(never)]
fn scalar_nabs_f32(a: f32) -> u32 {
    (-black_box(a).abs()).to_bits()
}

#[inline(never)]
fn scalar_min_f64(a: f64, b: f64) -> u64 {
    (if black_box(a) < black_box(b) { a } else { b }).to_bits()
}

#[inline(never)]
fn scalar_nabs_f64(a: f64) -> u64 {
    (-black_box(a).abs()).to_bits()
}

#[inline(never)]
fn scalar_eq_sel_f64(a: f64, b: f64) -> u64 {
    (if black_box(a) == black_box(b) { a } else { b }).to_bits()
}

fn main() {
    let qnan1 = f32::from_bits(0x7fc0_1234);
    let qnan2 = f32::from_bits(0xffc0_5678);
    let edge_f32 = [
        0.0f32,
        -0.0f32,
        1.5,
        -2.5,
        f32::INFINITY,
        f32::NEG_INFINITY,
        qnan1,
        qnan2,
    ];
    let mut a_flat = Vec::new();
    let mut b_flat = Vec::new();
    let mut c_flat = Vec::new();
    let mut d_flat = Vec::new();
    for (idx, &x) in edge_f32.iter().enumerate() {
        for (jdx, &y) in edge_f32.iter().enumerate() {
            a_flat.push(x);
            b_flat.push(y);
            c_flat.push(edge_f32[(idx + 1) % edge_f32.len()]);
            d_flat.push(edge_f32[(jdx + 3) % edge_f32.len()]);
        }
    }
    let a: Vec<[f32; 4]> = a_flat.chunks_exact(4).map(|s| [s[0], s[1], s[2], s[3]]).collect();
    let b: Vec<[f32; 4]> = b_flat.chunks_exact(4).map(|s| [s[0], s[1], s[2], s[3]]).collect();
    let c: Vec<[f32; 4]> = c_flat.chunks_exact(4).map(|s| [s[0], s[1], s[2], s[3]]).collect();
    let d: Vec<[f32; 4]> = d_flat.chunks_exact(4).map(|s| [s[0], s[1], s[2], s[3]]).collect();
    let n = a.len();
    let mut out_min = vec![[0.0f32; 4]; n];
    let mut out_max = vec![[0.0f32; 4]; n];
    let mut out_sel = vec![[0.0f32; 4]; n];
    let mut out_nabs = vec![[0.0f32; 4]; n];

    c38_slp_01_f32_minmax(&a, &b, &mut out_min, &mut out_max);
    c38_slp_02_f32_fcmp_select(&a, &b, &c, &d, &mut out_sel);
    c38_slp_03_f32_neg_abs(&a, &mut out_nabs);

    for i in 0..n {
        for lane in 0..4 {
            assert_eq!(out_min[i][lane].to_bits(), scalar_min_f32(a[i][lane], b[i][lane]));
            assert_eq!(out_max[i][lane].to_bits(), scalar_max_f32(a[i][lane], b[i][lane]));
            assert_eq!(out_sel[i][lane].to_bits(), scalar_le_sel_f32(a[i][lane], b[i][lane], c[i][lane], d[i][lane]));
            assert_eq!(out_nabs[i][lane].to_bits(), scalar_nabs_f32(a[i][lane]));
        }
    }

    let qnan1_64 = f64::from_bits(0x7ff8_0000_0000_1234);
    let qnan2_64 = f64::from_bits(0xfff8_0000_0000_5678);
    let edge_f64 = [
        0.0f64,
        -0.0f64,
        3.25,
        -4.75,
        f64::INFINITY,
        f64::NEG_INFINITY,
        qnan1_64,
        qnan2_64,
    ];
    let mut a64_flat = Vec::new();
    let mut b64_flat = Vec::new();
    for &x in &edge_f64 {
        for &y in &edge_f64 {
            a64_flat.push(x);
            b64_flat.push(y);
        }
    }
    let a64: Vec<[f64; 2]> = a64_flat.chunks_exact(2).map(|s| [s[0], s[1]]).collect();
    let b64: Vec<[f64; 2]> = b64_flat.chunks_exact(2).map(|s| [s[0], s[1]]).collect();
    let n64 = a64.len();
    let mut min64 = vec![[0.0f64; 2]; n64];
    let mut nabs64 = vec![[0.0f64; 2]; n64];
    let mut sel64 = vec![[0.0f64; 2]; n64];
    c38_slp_04_f64_ops(&a64, &b64, &mut min64, &mut nabs64, &mut sel64);
    for i in 0..n64 {
        for lane in 0..2 {
            assert_eq!(min64[i][lane].to_bits(), scalar_min_f64(a64[i][lane], b64[i][lane]));
            assert_eq!(nabs64[i][lane].to_bits(), scalar_nabs_f64(a64[i][lane]));
            assert_eq!(sel64[i][lane].to_bits(), scalar_eq_sel_f64(a64[i][lane], b64[i][lane]));
        }
    }
}
