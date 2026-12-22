// UNSUPPORTED: darwin
// RUN: env NANORUST_NO_FALLBACK=1 %rustc --target x86_64-unknown-linux-gnu --edition=2024 -C opt-level=3 -C target-feature=+avx512f,+avx512vl,+avx512bw,+avx512dq %backend --emit=obj -o "%t.o" "%s"
// RUN: %llvm-objdump --triple=x86_64-unknown-linux-gnu -d --no-show-raw-insn "%t.o" | %FileCheck "%s"
// RUN: env NANORUST_NO_FALLBACK=1 %rustc --edition=2024 -C opt-level=0 %backend -o "%t.o0" "%s"
// RUN: "%t.o0" > "%t.o0.out"
// RUN: env NANORUST_NO_FALLBACK=1 %rustc --edition=2024 -C opt-level=3 -C target-feature=+avx512f,+avx512vl,+avx512bw,+avx512dq %backend -o "%t.o3" "%s"
// RUN: "%t.o3" > "%t.o3.out"
// RUN: python3 -c "import sys; assert open(sys.argv[1]).read() == open(sys.argv[2]).read()" "%t.o0.out" "%t.o3.out"

use std::hint::black_box;

#[inline(never)]
fn nocapture_mix(buf: &mut [u64; 8], a: u64, b: u64) -> u64 {
    buf[2] = (a ^ b).wrapping_mul(0x9e37_79b9_7f4a_7c15);
    buf[0].wrapping_add(buf[1]).wrapping_add(buf[2])
}

// CHECK-LABEL: <c52_slot_color_loop_switch>:
// CHECK-NOT: subq $0x1
// CHECK-NOT: subq $0x2
// CHECK: retq
#[unsafe(no_mangle)]
#[inline(never)]
pub fn c52_slot_color_loop_switch(ops: &[u8], mut acc: u64, mut aux: u64) -> u64 {
    for &op in ops {
        match op & 7 {
            0 => {
                let mut s = [0u64; 8];
                s[0] = acc;
                s[1] = aux;
                acc ^= nocapture_mix(&mut s, acc, aux);
            }
            1 => {
                let mut s = [0u64; 8];
                s[0] = aux;
                s[1] = acc;
                aux = aux.wrapping_add(nocapture_mix(&mut s, aux, acc));
            }
            2 => {
                let mut s = [0u64; 8];
                s[0] = acc ^ 1;
                s[1] = aux ^ 2;
                acc = acc.wrapping_add(nocapture_mix(&mut s, acc ^ 3, aux));
            }
            3 => {
                let mut s = [0u64; 8];
                s[0] = acc.rotate_left(5);
                s[1] = aux.rotate_right(3);
                aux ^= nocapture_mix(&mut s, acc, aux ^ 7);
            }
            4 => {
                let mut s = [0u64; 8];
                s[0] = acc.wrapping_add(11);
                s[1] = aux.wrapping_sub(13);
                acc ^= nocapture_mix(&mut s, acc ^ aux, 17);
            }
            5 => {
                let mut s = [0u64; 8];
                s[0] = acc ^ 0x55aa;
                s[1] = aux ^ 0xaa55;
                aux = aux.wrapping_sub(nocapture_mix(&mut s, 19, acc ^ aux));
            }
            _ => acc = acc.wrapping_add(aux ^ u64::from(op)),
        }
    }
    acc ^ aux
}

// CHECK-LABEL: <c52_slp_chi_rho_8>:
// CHECK: vpternlogq
// CHECK: vprolq
// CHECK: retq
#[unsafe(no_mangle)]
#[inline(never)]
pub fn c52_slp_chi_rho_8(a: &[u64; 8], b: &[u64; 8], c: &[u64; 8], out: &mut [u64; 8]) {
    for i in 0..8 {
        out[i] = (a[i] ^ ((!b[i]) & c[i])).rotate_left(17);
    }
}

fn main() {
    let mut ops = [0u8; 64];
    for (i, slot) in ops.iter_mut().enumerate() {
        *slot = (i % 8) as u8;
    }
    let vm = c52_slot_color_loop_switch(black_box(&ops), black_box(0x1234_5678), black_box(0x9abc_def0));
    let a = [1u64, 2, 3, 4, 5, 6, 7, 8];
    let b = [0x1111_2222_3333_4444u64; 8];
    let c = [0x5555_6666_7777_8888u64; 8];
    let mut out = [0u64; 8];
    c52_slp_chi_rho_8(black_box(&a), black_box(&b), black_box(&c), black_box(&mut out));
    let sum = out.iter().fold(0u64, |acc, &x| acc ^ x);
    println!("{vm:#018x} {sum:#018x}");
}
