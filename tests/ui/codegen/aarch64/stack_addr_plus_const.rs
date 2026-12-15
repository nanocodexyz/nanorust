// RUN: %rustc --target aarch64-apple-darwin --edition=2024 --crate-type=lib -O %backend --emit=obj -o "%t.o" "%s"
// RUN: %llvm-objdump --disassemble --no-show-raw-insn "%t.o" | %FileCheck "%s"

// A pointer into a stack array, passed to a call, is one `add xd, sp, #off`
// rather than materializing the slot address and adding the offset to it.

unsafe extern "C" {
    fn fill(p: *mut u64);
}

// CHECK-LABEL: <_second_field>:
// CHECK-NOT: mov x{{[0-9]+}}, sp
// CHECK: add x0, sp, #0x8
// CHECK-NEXT: bl
#[unsafe(no_mangle)]
pub fn second_field() -> u64 {
    let mut buf = [0u64; 4];
    unsafe { fill(buf.as_mut_ptr().add(1)) };
    buf[0] ^ buf[3]
}
