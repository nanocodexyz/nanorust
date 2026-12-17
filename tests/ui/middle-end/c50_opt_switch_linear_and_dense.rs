// RUN: env NANORUST_NO_FALLBACK=1 %rustc --edition=2024 -C opt-level=3 -C panic=abort %backend --emit=obj -o "%t.o" "%s"
// RUN: %llvm-objdump --disassemble --no-show-raw-insn "%t.o" | %FileCheck "%s"
// RUN: env NANORUST_NO_FALLBACK=1 %rustc --edition=2024 -C opt-level=0 %backend -o "%t.o0" "%s"
// RUN: "%t.o0"
// RUN: env NANORUST_NO_FALLBACK=1 %rustc --edition=2024 -C opt-level=3 %backend -o "%t.o3" "%s"
// RUN: "%t.o3"

use std::hint::black_box;

#[repr(u8)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Tag {
    T0 = 0, T1 = 1, T2 = 2, T3 = 3,
    T4 = 4, T5 = 5, T6 = 6, T7 = 7,
    T8 = 8, T9 = 9, T10 = 10, T11 = 11,
    T12 = 12, T13 = 13, T14 = 14, T15 = 15,
}

#[cold]
#[inline(never)]
fn invalid_tag(raw: u32) -> ! {
    panic!("invalid tag {}", raw);
}

// CHECK-LABEL: <c50_01_linear_select>:
// CHECK-NOT: jmpq *
// CHECK-NOT: {{[[:space:]]j[a-z]+[[:space:]]}}
// CHECK: cmov
// CHECK: retq
#[unsafe(no_mangle)]
#[inline(never)]
pub fn c50_01_linear_select(x: u8) -> u64 {
    match x {
        0 => 0,
        1 => 1,
        2 => 2,
        3 => 3,
        _ => 5,
    }
}

// CHECK-LABEL: <c50_02_linear_range_cold_default>:
// CHECK-NOT: jmpq *
// CHECK: cmpl $0xf
// CHECK: ja
// CHECK: retq
#[unsafe(no_mangle)]
#[inline(never)]
pub fn c50_02_linear_range_cold_default(raw: u32) -> Tag {
    match raw {
        0 => Tag::T0,
        1 => Tag::T1,
        2 => Tag::T2,
        3 => Tag::T3,
        4 => Tag::T4,
        5 => Tag::T5,
        6 => Tag::T6,
        7 => Tag::T7,
        8 => Tag::T8,
        9 => Tag::T9,
        10 => Tag::T10,
        11 => Tag::T11,
        12 => Tag::T12,
        13 => Tag::T13,
        14 => Tag::T14,
        15 => Tag::T15,
        _ => invalid_tag(raw),
    }
}

// CHECK-LABEL: <c50_03_dense_u8_unsigned_jump_table>:
// CHECK: jmpq *
#[unsafe(no_mangle)]
#[inline(never)]
pub fn c50_03_dense_u8_unsigned_jump_table(op: u8, a: u64, b: u64) -> u64 {
    match op {
        120 => a.wrapping_add(b),
        121 => a.wrapping_sub(b),
        122 => a.wrapping_mul(b),
        123 => a ^ b,
        124 => a & b,
        125 => a | b,
        126 => a.rotate_left(3) ^ b,
        127 => a.rotate_right(5).wrapping_add(b),
        128 => a.wrapping_add(b.wrapping_mul(3)),
        129 => a.wrapping_sub(b.wrapping_mul(5)),
        130 => (a ^ 0x5555).wrapping_add(b),
        131 => (b ^ 0xaaaa).wrapping_sub(a),
        132 => a.wrapping_add(b).wrapping_add(1),
        133 => a.wrapping_sub(b).wrapping_add(2),
        134 => (a ^ b).wrapping_mul(7),
        135 => (a | b).wrapping_add(11),
        136 => (a & b).wrapping_add(13),
        137 => a.rotate_left(7).wrapping_add(b),
        138 => b.rotate_left(9).wrapping_add(a),
        139 => a.wrapping_mul(17) ^ b,
        _ => a ^ b.rotate_left(1),
    }
}

fn main() {
    for x in 0u8..=255 {
        let want = if x <= 3 { x as u64 } else { 5 };
        assert_eq!(c50_01_linear_select(black_box(x)), want);
    }
    for raw in 0u32..16 {
        let t = c50_02_linear_range_cold_default(black_box(raw));
        assert_eq!(t as u32, raw);
    }
    let a = 0x1234_5678_9abc_def0u64;
    let b = 0x0fed_cba9_8765_4321u64;
    for op in 0u8..=255 {
        let got = c50_03_dense_u8_unsigned_jump_table(black_box(op), black_box(a), black_box(b));
        let want = match op {
            120 => a.wrapping_add(b),
            121 => a.wrapping_sub(b),
            122 => a.wrapping_mul(b),
            123 => a ^ b,
            124 => a & b,
            125 => a | b,
            126 => a.rotate_left(3) ^ b,
            127 => a.rotate_right(5).wrapping_add(b),
            128 => a.wrapping_add(b.wrapping_mul(3)),
            129 => a.wrapping_sub(b.wrapping_mul(5)),
            130 => (a ^ 0x5555).wrapping_add(b),
            131 => (b ^ 0xaaaa).wrapping_sub(a),
            132 => a.wrapping_add(b).wrapping_add(1),
            133 => a.wrapping_sub(b).wrapping_add(2),
            134 => (a ^ b).wrapping_mul(7),
            135 => (a | b).wrapping_add(11),
            136 => (a & b).wrapping_add(13),
            137 => a.rotate_left(7).wrapping_add(b),
            138 => b.rotate_left(9).wrapping_add(a),
            139 => a.wrapping_mul(17) ^ b,
            _ => a ^ b.rotate_left(1),
        };
        assert_eq!(got, want);
    }
}
