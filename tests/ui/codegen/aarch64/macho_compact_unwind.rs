// RUN: %rustc --target aarch64-apple-darwin --edition=2024 --crate-type=lib -O %backend --emit=obj -o "%t.o" "%s"
// RUN: %llvm-objdump --section-headers "%t.o" | %FileCheck "%s" --check-prefix=SECTIONS
// RUN: %llvm-objdump --unwind-info "%t.o" | %FileCheck "%s" --check-prefix=UNWIND

// SECTIONS: __compact_unwind
// SECTIONS-NOT: __eh_frame

// UNWIND: start: 0x0 _with_call
// UNWIND: compact encoding: 0x04000001
// UNWIND: start: 0x0 _with_many_regs
// UNWIND: compact encoding: 0x04000007
// UNWIND: start: 0x0 _with_panic
// UNWIND: compact encoding: 0x44000001
// UNWIND: personality function: 0x0 _rust_eh_personality
// UNWIND: LSDA:
// UNWIND: start: 0x0 _with_stack
// UNWIND: compact encoding: 0x04000001

unsafe extern "C" {
    fn ext(a: u64) -> u64;
    fn touch(p: *mut u64) -> u64;
}

#[inline(never)]
#[unsafe(no_mangle)]
pub fn with_call(a: u64, b: u64) -> u64 {
    unsafe { ext(a) + b }
}

#[inline(never)]
#[unsafe(no_mangle)]
pub fn with_many_regs(a: u64, b: u64, c: u64, d: u64, e: u64) -> u64 {
    unsafe {
        let r1 = ext(a);
        let r2 = ext(b);
        let r3 = ext(c);
        r1 + r2 + r3 + d + e
    }
}

#[inline(never)]
#[unsafe(no_mangle)]
pub fn with_panic(a: u64, b: u64) -> u64 {
    let v = vec![a, b];
    assert!(a > 0);
    v[0] + v[1]
}

#[inline(never)]
#[unsafe(no_mangle)]
pub fn with_stack(a: u64) -> u64 {
    let mut buf = [a; 8];
    unsafe { touch(buf.as_mut_ptr()) + a }
}
