// RUN: %rustc --target aarch64-apple-darwin --edition=2024 --crate-type=lib -O %backend --emit=obj -o "%t.o" "%s"
// RUN: %llvm-objdump --disassemble --no-show-raw-insn "%t.o" | %FileCheck "%s"

// CHECK-LABEL: <_and_cmp>:
// CHECK: cmp x0, #0x400
// CHECK: ccmp x0, #0x2, #0x0, ls
// CHECK-NOT: cset
// CHECK: ret

// CHECK-LABEL: <_copy16>:
// CHECK: ldr q{{[0-9]+}}, [x1]
// CHECK-NEXT: str q{{[0-9]+}}, [x0]
// CHECK-NEXT: ret

// CHECK-LABEL: <_copy32>:
// CHECK: ldp q{{[0-9]+}}, q{{[0-9]+}}, [x1]
// CHECK-NEXT: stp q{{[0-9]+}}, q{{[0-9]+}}, [x0]
// CHECK-NEXT: ret

// CHECK-LABEL: <_dup2>:
// CHECK-NOT: stp x29, x30
// CHECK-NOT: nop
// CHECK: ldp q{{[0-9]+}}, q{{[0-9]+}},
// CHECK: stp q{{[0-9]+}}, q{{[0-9]+}},
// CHECK: ret
// CHECK: mov w0, #0x2d
// CHECK-NEXT: ret

// CHECK-LABEL: <_loop_sum>:
// CHECK-NOT: stp x29, x30
// CHECK-NOT: nop
// CHECK: ret

// CHECK-LABEL: <_or_cmp>:
// CHECK: cmp x{{[0-9]+}}, #0x400
// CHECK: ccmp x0, #0x2, #0x0, ls
// CHECK-NOT: cset
// CHECK: ret

#[inline(never)]
#[unsafe(no_mangle)]
pub fn copy16(dst: &mut [u64; 2], src: &[u64; 2]) {
    *dst = *src;
}

#[inline(never)]
#[unsafe(no_mangle)]
pub fn copy32(dst: &mut [u64; 4], src: &[u64; 4]) {
    *dst = *src;
}

pub struct St {
    pub data: *mut [u64; 4],
    pub len: usize,
}

#[inline(never)]
#[unsafe(no_mangle)]
pub fn dup2(s: &mut St) -> u8 {
    if s.len < 2 || s.len + 1 > 1024 {
        return 45;
    }
    unsafe {
        *s.data.add(s.len) = *s.data.add(s.len - 2);
    }
    s.len += 1;
    0
}

#[inline(never)]
#[unsafe(no_mangle)]
pub fn or_cmp(x: u64) -> u8 {
    if (x < 2) | (x.wrapping_add(1) > 1024) { 45 } else { 0 }
}

#[inline(never)]
#[unsafe(no_mangle)]
pub fn and_cmp(x: u64) -> u8 {
    if (x >= 2) & (x <= 1024) { 0 } else { 45 }
}

#[inline(never)]
#[unsafe(no_mangle)]
pub fn loop_sum(mut n: u64) -> u64 {
    let mut acc = 0u64;
    while n != 0 {
        acc = acc.wrapping_add(n);
        n -= 1;
    }
    acc
}
