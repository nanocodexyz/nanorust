// RUN: env NANORUST_NO_FALLBACK=1 %rustc --target aarch64-apple-darwin --edition=2024 --crate-type=lib -O %backend --emit=obj -o "%t.o" "%s"
// RUN: %llvm-objdump --disassemble --no-show-raw-insn "%t.o" | %FileCheck "%s"

#![no_std]

use core::arch::aarch64::*;

// CHECK-LABEL: <_match_empty_or_deleted>:
// CHECK-NEXT: ldr d[[G:[0-9]+]], [x0]
// CHECK-NEXT: movi.2d v[[Z:[0-9]+]], #0000000000000000
// CHECK-NEXT: cmgt.16b v[[M:[0-9]+]], v[[Z]], v[[G]]
// CHECK-NEXT: mov.d x[[R:[0-9]+]], v[[M]][0]
// CHECK-NEXT: and x0, x[[R]], #0x8080808080808080
// CHECK-NEXT: ret
#[unsafe(no_mangle)]
pub unsafe extern "C" fn match_empty_or_deleted(group: *const u8) -> u64 {
    unsafe {
        let g = vld1_u8(group);
        vget_lane_u64::<0>(vreinterpret_u64_u8(vcltz_s8(vreinterpret_s8_u8(g)))) & 0x8080_8080_8080_8080
    }
}

// CHECK-LABEL: <_match_tag>:
// CHECK-NEXT: ldr d[[G:[0-9]+]], [x0]
// CHECK-NEXT: dup.16b v[[T:[0-9]+]], w1
// CHECK-NOT: ret
// CHECK: cmeq.16b v[[M:[0-9]+]], v[[G]], v{{[0-9]+}}
// CHECK-NEXT: mov.d x[[R:[0-9]+]], v[[M]][0]
// CHECK-NEXT: and x0, x[[R]], #0x8080808080808080
// CHECK-NEXT: ret
#[unsafe(no_mangle)]
pub unsafe extern "C" fn match_tag(group: *const u8, tag: u8) -> u64 {
    unsafe {
        let g = vld1_u8(group);
        vget_lane_u64::<0>(vreinterpret_u64_u8(vceq_u8(g, vdup_n_u8(tag)))) & 0x8080_8080_8080_8080
    }
}

// CHECK-LABEL: <_probe>:
// CHECK: dup.16b
// CHECK: ldr d[[G:[0-9]+]], [x0, x{{[0-9]+}}]
// CHECK-NEXT: cmeq.16b v[[M:[0-9]+]], v[[G]], v{{[0-9]+}}
// CHECK-NEXT: mov.d x[[R:[0-9]+]], v[[M]][0]
// CHECK-NEXT: and x[[R]], x[[R]], #0x8080808080808080
// CHECK-NEXT: cbnz x[[R]]
// CHECK-NOT: dup.16b
// CHECK: ret
#[unsafe(no_mangle)]
pub unsafe extern "C" fn probe(ctrl: *const u8, mask: usize, hash: u64) -> usize {
    unsafe {
        let tag = vdup_n_u8((hash >> 57) as u8);
        let mut pos = hash as usize & mask;
        let mut stride = 0;
        loop {
            let g = vld1_u8(ctrl.add(pos));
            let hits = vget_lane_u64::<0>(vreinterpret_u64_u8(vceq_u8(g, tag))) & 0x8080_8080_8080_8080;
            if hits != 0 {
                return (pos + hits.trailing_zeros() as usize / 8) & mask;
            }
            if vget_lane_u64::<0>(vreinterpret_u64_u8(vceq_u8(g, vdup_n_u8(0xff)))) != 0 {
                return usize::MAX;
            }
            stride += 8;
            pos = (pos + stride) & mask;
        }
    }
}
