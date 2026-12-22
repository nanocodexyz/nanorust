// UNSUPPORTED: darwin
// RUN: env NANORUST_NO_FALLBACK=1 %rustc --target x86_64-unknown-linux-gnu --edition=2024 -C opt-level=3 %backend --emit=obj -o "%t.o" "%s"
// RUN: %llvm-objdump --triple=x86_64-unknown-linux-gnu -d --no-show-raw-insn "%t.o" | %FileCheck "%s"
// RUN: env NANORUST_NO_FALLBACK=1 %rustc --edition=2024 -C opt-level=0 %backend -o "%t.o0" "%s"
// RUN: "%t.o0" > "%t.o0.out"
// RUN: env NANORUST_NO_FALLBACK=1 %rustc --edition=2024 -C opt-level=3 %backend -o "%t.o3" "%s"
// RUN: "%t.o3" > "%t.o3.out"
// RUN: python3 -c "import sys; assert open(sys.argv[1]).read() == open(sys.argv[2]).read()" "%t.o0.out" "%t.o3.out"

use std::hint::black_box;

#[inline(never)]
fn cold_slow_op(a: u64, b: u64, c: u64) -> u64 {
    black_box(a.wrapping_mul(0x9e37_79b9_7f4a_7c15) ^ b.rotate_left(13) ^ c)
}

// CHECK-LABEL: <c51_interp_switch_loop>:
// CHECK: jmpq *
// CHECK: retq
#[unsafe(no_mangle)]
#[inline(never)]
pub fn c51_interp_switch_loop(
    code: &[u8],
    k0: u64,
    k1: u64,
    k2: u64,
    k3: u64,
    k4: u64,
    k5: u64,
    k6: u64,
    mut fuel: i64,
) -> u64 {
    let mut pc = 0usize;
    let mut acc = 1u64;
    let mut aux = k0 ^ k1;
    while fuel > 0 && pc < code.len() {
        let op = code[pc];
        match op {
            0 => acc = acc.wrapping_add(k0),
            1 => acc = acc.wrapping_sub(k1),
            2 => acc ^= k2,
            3 => acc = acc.wrapping_add(k3).rotate_left(5),
            4 => acc = acc.wrapping_mul(3).wrapping_add(k4),
            5 => aux = aux.wrapping_add(k5 ^ acc),
            6 => acc ^= aux.wrapping_add(k6),
            7 => acc = acc.wrapping_add(k0 ^ k2),
            8 => {
                if (acc & 15) == 7 {
                    acc = cold_slow_op(acc, k0, k1);
                } else {
                    acc = acc.wrapping_add(k1);
                }
            }
            9 => {
                if (aux & 15) == 3 {
                    aux = cold_slow_op(aux, k2, k3);
                } else {
                    aux ^= k3;
                }
            }
            10 => acc = cold_slow_op(acc, k4, k5),
            11 => aux = cold_slow_op(aux, k5, k6),
            12 => acc = cold_slow_op(acc ^ aux, k0, k6),
            13 => acc = acc.wrapping_add(k2.rotate_right(7)),
            14 => aux = aux.wrapping_sub(k4),
            15 => acc = acc.wrapping_add(aux ^ k6),
            _ => acc = acc.wrapping_add(u64::from(op)),
        }
        pc += 1;
        fuel -= 1;
    }
    acc ^ aux
}

fn main() {
    let mut prog = [0u8; 96];
    for (i, b) in prog.iter_mut().enumerate() {
        *b = (i % 17) as u8;
    }
    let out = c51_interp_switch_loop(
        black_box(&prog),
        black_box(11),
        black_box(22),
        black_box(33),
        black_box(44),
        black_box(55),
        black_box(66),
        black_box(77),
        black_box(96),
    );
    println!("{out:#018x}");
}
