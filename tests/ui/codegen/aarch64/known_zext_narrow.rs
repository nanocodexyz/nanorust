// RUN: %rustc --target aarch64-apple-darwin --edition=2024 --crate-type=lib -O %backend --emit=obj -o "%t.o" "%s"
// RUN: %llvm-objdump --disassemble --no-show-raw-insn "%t.o" | %FileCheck "%s"

unsafe extern "C" {
    fn flag() -> bool;
    fn take(b: bool);
}

// CHECK-LABEL: <_branch_on_call>:
// CHECK: bl
// CHECK-NOT: tst
// CHECK: cb{{n?}}z w0,
#[unsafe(no_mangle)]
pub fn branch_on_call(n: u64) {
    if unsafe { flag() } {
        unsafe { take(n == 3) }
    }
}

// CHECK-LABEL: <_byte_in_range>:
// CHECK-NOT: uxtb
// CHECK: ret
#[unsafe(no_mangle)]
pub fn byte_in_range(s: &[u8], i: usize) -> bool {
    let c = s[i];
    c >= b'0' && c <= b'9'
}

// CHECK-LABEL: <_carry_or>:
// CHECK-NOT: uxtb
// CHECK: ret
#[unsafe(no_mangle)]
pub fn carry_or(a: u64, b: u64, c: u64) -> (u64, u64) {
    let (s, c1) = a.overflowing_add(b);
    let (t, c2) = s.overflowing_add(c);
    (t, (c1 | c2) as u64)
}

// CHECK-LABEL: <_pass_compare>:
// CHECK: cset w0,
// CHECK-NEXT: b
#[unsafe(no_mangle)]
pub fn pass_compare(a: u64) {
    unsafe { take(a == 7) }
}
