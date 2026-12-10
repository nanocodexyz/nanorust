// RUN: env NANORUST_NO_FALLBACK=1 %rustc --target aarch64-apple-darwin --edition=2024 --crate-type=lib -O %backend --emit=obj -o "%t.o" "%s"
// RUN: %llvm-objdump --disassemble --no-show-raw-insn "%t.o" | %FileCheck "%s"

// CHECK-LABEL: <_reload_once>:
// CHECK: mov [[COUNT:x[0-9]+]], x1
// CHECK-NEXT: str [[COUNT]], [sp, #{{0x[0-9a-f]+}}]
// CHECK-NEXT: cbnz [[COUNT]],
// CHECK: ret
// CHECK: ldr [[BASE:x[0-9]+]], [sp]{{$}}
// CHECK-NEXT: add {{x[0-9]+}}, [[BASE]], [[INDEX:x[0-9]+]], lsl #3
// CHECK-NEXT: ldr x0, {{\[}}[[BASE]], [[INDEX]], lsl #3]
// CHECK-NEXT: bl

#![no_std]

unsafe extern "C" {
    fn sink(a: u64) -> u64;
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn reload_once(base: *const u64, n: u64) -> u64 {
    let mut acc = 0u64;
    let mut i = 0u64;
    while i < n {
        let p = unsafe { base.add(i as usize) };
        let a = unsafe { sink(*p) };
        let b = unsafe { sink(a ^ *p.add(1)) };
        let c = unsafe { sink(b ^ *p.add(2)) };
        let d = unsafe { sink(c ^ *p.add(3)) };
        let e = unsafe { sink(d ^ *p.add(4)) };
        let f = unsafe { sink(e ^ *p.add(5)) };
        let g = unsafe { sink(f ^ *p.add(6)) };
        let h = unsafe { sink(g ^ *p.add(7)) };
        let j = unsafe { sink(h ^ *p.add(8)) };
        let k = unsafe { sink(j ^ *p.add(9)) };
        let l = unsafe { sink(k ^ *p.add(10)) };
        acc = acc.wrapping_add(a ^ b).wrapping_add(c ^ d).wrapping_add(e ^ f).wrapping_add(g ^ h).wrapping_add(j ^ k).wrapping_add(l ^ n ^ i ^ (base as u64));
        acc = acc.wrapping_mul(a | b).wrapping_mul(c | d).wrapping_mul(e | f).wrapping_mul(g | h).wrapping_mul(j | k).wrapping_mul(l | n | i | (base as u64));
        i += 1;
    }
    acc
}
