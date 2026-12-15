// RUN: env NANORUST_NO_FALLBACK=1 %rustc --edition=2024 -C opt-level=3 -C panic=abort %backend --crate-type=lib --emit=obj -o "%t.o" "%s"
// RUN: %llvm-objdump --disassemble --no-show-raw-insn "%t.o" | %FileCheck "%s"

#![no_std]

fn scalar_leaf_40(mut x: u64, k: u64) -> u64 {
    x = x.wrapping_mul(0x9e37_79b9_7f4a_7c15).wrapping_add(k ^ 1).rotate_left(3);
    x = x.wrapping_mul(0x9e37_79b9_7f4a_7c17).wrapping_add(k ^ 2).rotate_left(4);
    x = x.wrapping_mul(0x9e37_79b9_7f4a_7c19).wrapping_add(k ^ 3).rotate_left(5);
    x = x.wrapping_mul(0x9e37_79b9_7f4a_7c1b).wrapping_add(k ^ 4).rotate_left(6);
    x = x.wrapping_mul(0x9e37_79b9_7f4a_7c1d).wrapping_add(k ^ 5).rotate_left(7);
    x = x.wrapping_mul(0x9e37_79b9_7f4a_7c1f).wrapping_add(k ^ 6).rotate_left(8);
    x = x.wrapping_mul(0x9e37_79b9_7f4a_7c21).wrapping_add(k ^ 7).rotate_left(9);
    x = x.wrapping_mul(0x9e37_79b9_7f4a_7c23).wrapping_add(k ^ 8).rotate_left(10);
    x = x.wrapping_mul(0x9e37_79b9_7f4a_7c25).wrapping_add(k ^ 9).rotate_left(11);
    x = x.wrapping_mul(0x9e37_79b9_7f4a_7c27).wrapping_add(k ^ 10).rotate_left(12);
    x = x.wrapping_mul(0x9e37_79b9_7f4a_7c29).wrapping_add(k ^ 11).rotate_left(13);
    x = x.wrapping_mul(0x9e37_79b9_7f4a_7c2b).wrapping_add(k ^ 12).rotate_left(14);
    x = x.wrapping_mul(0x9e37_79b9_7f4a_7c2d).wrapping_add(k ^ 13).rotate_left(15);
    x
}

// CHECK-LABEL: <i66_scalar_80_sites_stays_compact>:
// CHECK: callq
// CHECK: callq
// CHECK: jmp
#[unsafe(no_mangle)]
pub fn i66_scalar_80_sites_stays_compact(mut x: u64, w: &[u64; 80]) -> u64 {
    macro_rules! c8 {
        ($base:expr) => {
            x = scalar_leaf_40(x, w[$base]);
            x = scalar_leaf_40(x, w[$base + 1]);
            x = scalar_leaf_40(x, w[$base + 2]);
            x = scalar_leaf_40(x, w[$base + 3]);
            x = scalar_leaf_40(x, w[$base + 4]);
            x = scalar_leaf_40(x, w[$base + 5]);
            x = scalar_leaf_40(x, w[$base + 6]);
            x = scalar_leaf_40(x, w[$base + 7]);
        };
    }
    c8!(0); c8!(8); c8!(16); c8!(24); c8!(32);
    c8!(40); c8!(48); c8!(56); c8!(64); c8!(72);
    x
}
