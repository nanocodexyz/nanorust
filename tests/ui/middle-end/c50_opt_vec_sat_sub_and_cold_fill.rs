// RUN: env NANORUST_NO_FALLBACK=1 %rustc --edition=2024 -C opt-level=3 -C panic=abort %backend --emit=obj -o "%t.o" "%s"
// RUN: %llvm-objdump --disassemble --no-show-raw-insn "%t.o" | %FileCheck "%s"
// RUN: env NANORUST_NO_FALLBACK=1 %rustc --edition=2024 -C opt-level=0 %backend -o "%t.o0" "%s"
// RUN: "%t.o0"
// RUN: env NANORUST_NO_FALLBACK=1 %rustc --edition=2024 -C opt-level=3 %backend -o "%t.o3" "%s"
// RUN: "%t.o3"

use std::hint::black_box;

// CHECK-LABEL: <c50_01_ptr_iv_sat_sub_u16>:
// CHECK: psubusw
// CHECK: retq
#[unsafe(no_mangle)]
#[inline(never)]
pub fn c50_01_ptr_iv_sat_sub_u16(table: &mut [u16], dist: u16) {
    for entry in table {
        *entry = entry.saturating_sub(dist);
    }
}

// CHECK-LABEL: <c50_02_cold_vec_zero_fill>:
// CHECK-NOT: movb $0
// CHECK: callq
// CHECK: retq
#[cold]
#[unsafe(no_mangle)]
#[inline(never)]
pub fn c50_02_cold_vec_zero_fill(buf: &mut Vec<u8>, target: usize) {
    if target > buf.len() {
        buf.resize(target, 0);
    }
}

fn main() {
    for &len in &[0usize, 1, 7, 15, 16, 31, 32, 63, 64, 65, 127, 128, 129, 255, 256, 300] {
        let mut got: Vec<u16> = (0..len).map(|i| ((i * 513) ^ 0x1234) as u16).collect();
        let expected: Vec<u16> = got.iter().map(|&v| v.saturating_sub(32768)).collect();
        c50_01_ptr_iv_sat_sub_u16(black_box(&mut got), black_box(32768));
        assert_eq!(got, expected);

        let mut got2: Vec<u16> = (0..len).map(|i| (i * 19) as u16).collect();
        let expected2: Vec<u16> = got2.iter().map(|&v| v.saturating_sub(500)).collect();
        c50_01_ptr_iv_sat_sub_u16(black_box(&mut got2), black_box(500));
        assert_eq!(got2, expected2);
    }

    let mut v = vec![1u8, 2, 3, 4];
    c50_02_cold_vec_zero_fill(black_box(&mut v), black_box(4096));
    assert_eq!(v.len(), 4096);
    assert_eq!(&v[..4], &[1, 2, 3, 4]);
    assert!(v[4..].iter().all(|&b| b == 0));
}
