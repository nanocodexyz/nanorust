// RUN: env NANORUST_NO_FALLBACK=1 %rustc --edition=2024 -C opt-level=3 -C panic=abort %backend --emit=obj -o "%t.o" "%s"
// RUN: %llvm-objdump --disassemble --no-show-raw-insn "%t.o" | %FileCheck "%s"
// RUN: env NANORUST_NO_FALLBACK=1 %rustc --edition=2024 -C opt-level=0 %backend -o "%t.o0" "%s"
// RUN: "%t.o0"
// RUN: env NANORUST_NO_FALLBACK=1 %rustc --edition=2024 -C opt-level=3 %backend -o "%t.o3" "%s"
// RUN: "%t.o3"

use std::hint::black_box;

// CHECK-LABEL: <c50_01_bounds_first_chunk>:
// CHECK-NOT: subq
// CHECK: retq
#[unsafe(no_mangle)]
#[inline(never)]
pub fn c50_01_bounds_first_chunk(bytes: &[u8], off: u32) -> u64 {
    let off = off as usize;
    if off.saturating_add(8) <= bytes.len()
        && let Some(chunk) = bytes.get(off..).and_then(<[u8]>::first_chunk::<8>)
    {
        u64::from_le_bytes(*chunk)
    } else {
        0
    }
}

// CHECK-LABEL: <c50_02_bitfield_zero_tag>:
// CHECK-NOT: shrq
// CHECK: 0xFFFFFFFF00000000
// CHECK-NOT: shrq
// CHECK: retq
#[unsafe(no_mangle)]
#[inline(never)]
pub fn c50_02_bitfield_zero_tag(bits: u64) -> Option<i32> {
    if (bits & 0xffff_0000_0000_0000) == 0x7ff9_0000_0000_0000 && ((bits >> 32) as u16) == 0 {
        Some(bits as i32)
    } else {
        None
    }
}

// CHECK-LABEL: <c50_03_bitfield_nonzero_tag>:
// CHECK-NOT: shrq
// CHECK: 0xFFFFFFFF00000000
// CHECK-NOT: shrq
// CHECK: retq
#[unsafe(no_mangle)]
#[inline(never)]
pub fn c50_03_bitfield_nonzero_tag(bits: u64) -> Option<u32> {
    if (bits & 0xffff_0000_0000_0000) == 0xfff8_0000_0000_0000 && ((bits >> 32) as u16) == 9 {
        Some(bits as u32)
    } else {
        None
    }
}

fn main() {
    let buf: Vec<u8> = (0u8..32).collect();
    for off in 0u32..40 {
        let got = c50_01_bounds_first_chunk(black_box(&buf), black_box(off));
        let expected = if (off as usize) + 8 <= buf.len() {
            u64::from_le_bytes(buf[off as usize..off as usize + 8].try_into().unwrap())
        } else {
            0
        };
        assert_eq!(got, expected);
    }

    let cases = [
        0u64,
        0x7ff9_0000_0000_002a,
        0x7ff9_0000_ffff_ffff,
        0x7ff9_0001_0000_002a,
        0x7ff8_0000_0000_002a,
        0xfff8_0009_1234_5678,
        0xfff8_0008_1234_5678,
        0xfff8_0009_0000_0000,
        0xfff9_0009_1234_5678,
        u64::MAX,
    ];
    for &b in &cases {
        let want_i = if (b & 0xffff_0000_0000_0000) == 0x7ff9_0000_0000_0000 && ((b >> 32) as u16) == 0 {
            Some(b as i32)
        } else {
            None
        };
        let want_o = if (b & 0xffff_0000_0000_0000) == 0xfff8_0000_0000_0000 && ((b >> 32) as u16) == 9 {
            Some(b as u32)
        } else {
            None
        };
        assert_eq!(c50_02_bitfield_zero_tag(black_box(b)), want_i);
        assert_eq!(c50_03_bitfield_nonzero_tag(black_box(b)), want_o);
    }
}
