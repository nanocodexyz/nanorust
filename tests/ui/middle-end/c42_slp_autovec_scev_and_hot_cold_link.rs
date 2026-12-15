// UNSUPPORTED: darwin
// RUN: env NANORUST_NO_FALLBACK=1 %rustc --edition=2024 -C opt-level=3 -C panic=abort %backend --emit=obj -o "%t.o" "%s"
// RUN: %llvm-objdump --disassemble --no-show-raw-insn "%t.o" | %FileCheck "%s"
// RUN: env NANORUST_NO_FALLBACK=1 %rustc --edition=2024 -C opt-level=0 %backend -o "%t.o0" "%s"
// RUN: "%t.o0" > "%t.o0.out"
// RUN: python3 -c "import os, sys; d=os.path.dirname(sys.argv[1].split('=',1)[1]); shim=sys.argv[2]+'.shim'; os.makedirs(shim, exist_ok=True); dst=os.path.join(shim,'ld.mold'); os.path.exists(dst) or os.symlink(os.path.join(d,'nanorust-ld'), dst)" %backend "%t"
// RUN: env NANORUST_NO_FALLBACK=1 NANORUST_LD_INCREMENTAL=0 %rustc --edition=2024 -C opt-level=3 %backend -Clinker-features=-lld -Clink-arg=-fuse-ld=mold -Clink-arg=-B"%t.shim" -Clink-arg=-Wl,--threads=1 -o "%t.t1" "%s"
// RUN: env NANORUST_NO_FALLBACK=1 NANORUST_LD_INCREMENTAL=0 %rustc --edition=2024 -C opt-level=3 %backend -Clinker-features=-lld -Clink-arg=-fuse-ld=mold -Clink-arg=-B"%t.shim" -Clink-arg=-Wl,--threads=4 -o "%t.t4" "%s"
// RUN: python3 -c "import sys; assert open(sys.argv[1],'rb').read() == open(sys.argv[2],'rb').read(), 'T=1 vs T=4 linked ELF determinism failed'" "%t.t1" "%t.t4"
// RUN: python3 -c "import subprocess, sys; out=subprocess.check_output(['nm','-n',sys.argv[1]], text=True); syms={}; [syms.setdefault(p[2], int(p[0],16)) for l in out.splitlines() for p in [l.split()] if len(p)>=3 and p[1] in ('t','T')]; hots=[v for k,v in syms.items() if k.startswith('c42_')]; colds=[v for k,v in syms.items() if 'panic_bounds_check' in k or 'panic_fmt' in k]; assert hots and all(a % 32 == 0 for a in hots), f'hot funcs not 32B aligned: {hots}'; assert not colds or max(hots) < min(colds), f'hot not before cold: max_hot={hex(max(hots))} min_cold={hex(min(colds))}'" "%t.t4"
// RUN: "%t.t4" > "%t.o3.out"
// RUN: python3 -c "import sys; assert open(sys.argv[1]).read() == open(sys.argv[2]).read()" "%t.o0.out" "%t.o3.out"
// RUN: env NANORUST_NO_FALLBACK=1 NANORUST_LD_INCREMENTAL=1 %rustc --edition=2024 -C opt-level=3 %backend -Clinker-features=-lld -Clink-arg=-fuse-ld=mold -Clink-arg=-B"%t.shim" -o "%t.inc" "%s"
// RUN: "%t.inc" > "%t.inc.out"
// RUN: python3 -c "import sys; assert open(sys.argv[1]).read() == open(sys.argv[2]).read(), 'incremental link output mismatch'" "%t.o0.out" "%t.inc.out"

use std::hint::black_box;

// CHECK-LABEL: <c42_01_slice_add_mul3_u32>:
// CHECK-NOT: panic_bounds_check
// CHECK: paddd
// CHECK: retq
#[unsafe(no_mangle)]
#[inline(never)]
pub fn c42_01_slice_add_mul3_u32(a: &mut [u32], b: &[u32], c: &[u32]) {
    let n = a.len().min(b.len()).min(c.len());
    for i in 0..n {
        a[i] = b[i].wrapping_add(c[i]).wrapping_mul(3);
    }
}

// CHECK-LABEL: <c42_02_slice_4way_f32>:
// CHECK-NOT: panic_bounds_check
// CHECK: mulps
// CHECK: addps
// CHECK: retq
#[unsafe(no_mangle)]
#[inline(never)]
pub fn c42_02_slice_4way_f32(out: &mut [f32], a: &[f32], b: &[f32], c: &[f32]) {
    let n = out.len().min(a.len()).min(b.len()).min(c.len());
    for i in 0..n {
        out[i] = a[i] * b[i] + c[i];
    }
}

// CHECK-LABEL: <c42_03_slice_inplace_u64>:
// CHECK-NOT: panic_bounds_check
// CHECK: psubq
// CHECK: pxor
// CHECK: retq
#[unsafe(no_mangle)]
#[inline(never)]
pub fn c42_03_slice_inplace_u64(a: &mut [u64], b: &[u64], c: &[u64]) {
    let n = a.len().min(b.len()).min(c.len());
    for i in 0..n {
        a[i] ^= b[i].wrapping_sub(c[i]);
    }
}

// CHECK-LABEL: <c42_04_slice_add_u8>:
// CHECK-NOT: panic_bounds_check
// CHECK: paddb
// CHECK: retq
#[unsafe(no_mangle)]
#[inline(never)]
pub fn c42_04_slice_add_u8(a: &mut [u8], b: &[u8], c: &[u8]) {
    let n = a.len().min(b.len()).min(c.len());
    for i in 0..n {
        a[i] = b[i].wrapping_add(c[i]);
    }
}

// CHECK-LABEL: <c42_05_slp_int_u32x4>:
// CHECK: paddd
// CHECK: pxor
// CHECK: retq
#[unsafe(no_mangle)]
#[inline(never)]
pub fn c42_05_slp_int_u32x4(a: &[u32; 4], b: &[u32; 4], c: &[u32; 4], out: &mut [u32; 4]) {
    out[0] = (a[0].wrapping_add(b[0]) ^ c[0]).wrapping_mul(3);
    out[1] = (a[1].wrapping_add(b[1]) ^ c[1]).wrapping_mul(3);
    out[2] = (a[2].wrapping_add(b[2]) ^ c[2]).wrapping_mul(3);
    out[3] = (a[3].wrapping_add(b[3]) ^ c[3]).wrapping_mul(3);
}

// CHECK-LABEL: <c42_06_chacha_inline_sroa>:
// CHECK-NOT: callq
// CHECK-NOT: panic_bounds_check
// CHECK: retq
#[unsafe(no_mangle)]
#[inline(never)]
pub fn c42_06_chacha_inline_sroa(rounds: usize) -> u32 {
    let mut s = [
        0x61707865u32, 0x3320646e, 0x79622d32, 0x6b206574,
        1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12,
    ];
    for r in 0..rounds {
        s[12] = s[12].wrapping_add(r as u32);
        for _ in 0..10 {
            let mut qr = |a: usize, b: usize, c: usize, d: usize| {
                s[a] = s[a].wrapping_add(s[b]); s[d] ^= s[a]; s[d] = s[d].rotate_left(16);
                s[c] = s[c].wrapping_add(s[d]); s[b] ^= s[c]; s[b] = s[b].rotate_left(12);
                s[a] = s[a].wrapping_add(s[b]); s[d] ^= s[a]; s[d] = s[d].rotate_left(8);
                s[c] = s[c].wrapping_add(s[d]); s[b] ^= s[c]; s[b] = s[b].rotate_left(7);
            };
            qr(0, 4, 8, 12); qr(1, 5, 9, 13); qr(2, 6, 10, 14); qr(3, 7, 11, 15);
            qr(0, 5, 10, 15); qr(1, 6, 11, 12); qr(2, 7, 8, 13); qr(3, 4, 9, 14);
        }
    }
    let mut acc = 0u32;
    let mut i = 0;
    while i < 16 {
        acc ^= s[i];
        i += 1;
    }
    acc
}

#[unsafe(no_mangle)]
#[inline(never)]
pub unsafe fn c42_07_raw_ptr_alias_safe(dst: *mut u32, src: *const u32, n: usize) {
    let mut i = 0usize;
    while i < n {
        unsafe {
            *dst.add(i) = (*src.add(i)).wrapping_add(7);
        }
        i += 1;
    }
}

fn main() {
    for &n in &[0usize, 1, 3, 7, 8, 15, 16, 17, 31, 32, 37, 100] {
        let mut a = vec![0u32; n];
        let b: Vec<u32> = (0..n as u32).map(|x| x.wrapping_mul(17) ^ 0x5555).collect();
        let c: Vec<u32> = (0..n as u32).map(|x| x.wrapping_mul(31) ^ 0xaaaa).collect();
        c42_01_slice_add_mul3_u32(black_box(&mut a), black_box(&b), black_box(&c));
        let h_u32 = a.iter().fold(0u32, |x, &y| x.wrapping_add(y));

        let mut fo = vec![0.0f32; n];
        let fa: Vec<f32> = (0..n).map(|i| (i as f32) * 0.25).collect();
        let fb: Vec<f32> = (0..n).map(|i| (i as f32) * 0.5 + 1.0).collect();
        let fc: Vec<f32> = (0..n).map(|i| (i as f32) * 0.125).collect();
        c42_02_slice_4way_f32(black_box(&mut fo), black_box(&fa), black_box(&fb), black_box(&fc));
        let h_f32: u32 = fo.iter().fold(0u32, |x, &y| x.wrapping_add(y.to_bits()));

        let mut ua: Vec<u64> = (0..n as u64).map(|x| x.wrapping_mul(13)).collect();
        let ub: Vec<u64> = (0..n as u64).map(|x| x.wrapping_mul(29) + 3).collect();
        let uc: Vec<u64> = (0..n as u64).map(|x| x.wrapping_mul(7) + 1).collect();
        c42_03_slice_inplace_u64(black_box(&mut ua), black_box(&ub), black_box(&uc));
        let h_u64 = ua.iter().fold(0u64, |x, &y| x ^ y);

        let mut ba = vec![0u8; n];
        let bb: Vec<u8> = (0..n).map(|i| (i as u8).wrapping_mul(5)).collect();
        let bc: Vec<u8> = (0..n).map(|i| (i as u8).wrapping_mul(11).wrapping_add(3)).collect();
        c42_04_slice_add_u8(black_box(&mut ba), black_box(&bb), black_box(&bc));
        let h_u8 = ba.iter().fold(0u32, |x, &y| x.wrapping_add(y as u32));

        println!("{n}:{h_u32}:{h_f32}:{h_u64}:{h_u8}");
    }

    let mut slp_out = [0u32; 4];
    c42_05_slp_int_u32x4(
        black_box(&[10, 20, 30, 40]),
        black_box(&[3, 5, 7, 9]),
        black_box(&[0x11, 0x22, 0x33, 0x44]),
        black_box(&mut slp_out),
    );
    println!("slp:{:?}", slp_out);
    println!("chacha:{}", c42_06_chacha_inline_sroa(black_box(16)));

    let mut overlap: Vec<u32> = (0..64u32).collect();
    unsafe {
        let p = overlap.as_mut_ptr();
        c42_07_raw_ptr_alias_safe(black_box(p.add(1)), black_box(p), black_box(60));
    }
    println!("overlap:{}", overlap.iter().fold(0u32, |x, &y| x.wrapping_add(y)));
}
