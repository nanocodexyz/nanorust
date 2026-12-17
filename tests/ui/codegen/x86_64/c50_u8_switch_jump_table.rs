// UNSUPPORTED: darwin
// RUN: env NANORUST_NO_FALLBACK=1 %rustc --target x86_64-unknown-linux-gnu --edition=2024 -C opt-level=3 %backend --emit=obj -o "%t.o" "%s"
// RUN: %llvm-objdump --triple=x86_64-unknown-linux-gnu -d --no-show-raw-insn "%t.o" | %FileCheck "%s"
// RUN: env NANORUST_NO_FALLBACK=1 %rustc --edition=2024 -C opt-level=0 %backend -o "%t.o0" "%s"
// RUN: "%t.o0" > "%t.o0.out"
// RUN: env NANORUST_NO_FALLBACK=1 %rustc --edition=2024 -C opt-level=3 %backend -o "%t.o3" "%s"
// RUN: "%t.o3" > "%t.o3.out"
// RUN: python3 -c "import sys; assert open(sys.argv[1]).read() == open(sys.argv[2]).read()" "%t.o0.out" "%t.o3.out"

use std::hint::black_box;

// CHECK-LABEL: <c50_i8_signed_dispatch>:
// CHECK: leaq {{.*}}(%rip), [[SBASE:%r[a-z0-9]+]]
// CHECK-NEXT: movslq ([[SBASE]],{{%r[a-z0-9]+}},4), [[SENT:%r[a-z0-9]+]]
// CHECK-NEXT: addq [[SBASE]], [[SENT]]
// CHECK-NEXT: jmpq *[[SENT]]
#[unsafe(no_mangle)]
#[inline(never)]
pub fn c50_i8_signed_dispatch(op: i8, x: u64) -> u64 {
    match op {
        -6 => x.wrapping_add(101),
        -4 => x.wrapping_mul(3),
        -2 => x ^ 0x22,
        -1 => x.wrapping_sub(5),
        0 => x.wrapping_add(7),
        1 => x.rotate_left(2),
        3 => x.wrapping_mul(11),
        5 => x ^ 0x77,
        6 => x.wrapping_sub(13),
        _ => x.wrapping_add(op as i64 as u64),
    }
}

// CHECK-LABEL: <c50_u8_dispatch>:
// CHECK: leaq {{.*}}(%rip), [[BASE:%r[a-z0-9]+]]
// CHECK-NEXT: movslq ([[BASE]],{{%r[a-z0-9]+}},4), [[ENT:%r[a-z0-9]+]]
// CHECK-NEXT: addq [[BASE]], [[ENT]]
// CHECK-NEXT: jmpq *[[ENT]]
#[unsafe(no_mangle)]
#[inline(never)]
pub fn c50_u8_dispatch(op: u8, x: u64) -> u64 {
    match op {
        120 => x.wrapping_add(1),
        122 => x.wrapping_add(3),
        124 => x.wrapping_mul(5),
        126 => x ^ 0x11,
        127 => x.wrapping_sub(7),
        128 => x.rotate_left(3),
        129 => x.wrapping_add(19),
        130 => x ^ 0x55,
        132 => x.wrapping_mul(9),
        134 => x.wrapping_add(29),
        136 => x.rotate_right(5),
        138 => x.wrapping_sub(31),
        140 => x ^ 0xaa,
        142 => x.wrapping_mul(13),
        144 => x.wrapping_add(41),
        146 => x.rotate_left(7),
        148 => x.wrapping_sub(43),
        150 => x ^ 0xff,
        _ => x.wrapping_add(u64::from(op)),
    }
}

fn main() {
    let mut sum = 0u64;
    for b in 0u8..=255 {
        sum = sum.wrapping_add(c50_u8_dispatch(black_box(b), black_box(sum ^ u64::from(b))));
        sum = sum.wrapping_add(c50_i8_signed_dispatch(black_box(b as i8), black_box(sum.wrapping_add(3))));
    }
    println!("{sum:#018x}");
}
