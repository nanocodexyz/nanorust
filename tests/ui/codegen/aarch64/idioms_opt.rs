// RUN: %rustc --target aarch64-apple-darwin --edition=2024 --crate-type=lib -C opt-level=3 %backend --emit=obj -o "%t.a64.o" "%s"
// RUN: %llvm-objdump --disassemble --reloc --no-show-raw-insn --disassemble-symbols=_eq32,_grow,_sum "%t.a64.o" | %FileCheck --check-prefix=A64 "%s"
// RUN: %rustc --target x86_64-unknown-linux-gnu --edition=2024 --crate-type=lib -C opt-level=3 %backend --emit=obj -o "%t.x86.o" "%s"
// RUN: %llvm-objdump --disassemble --reloc --no-show-raw-insn --disassemble-symbols=eq32,grow,sum "%t.x86.o" | %FileCheck --check-prefix=X86 "%s"

// A64-LABEL: <_eq32>:
// A64-NOT: bl
// A64-NOT: _memcmp
// A64-NOT: _bcmp
// A64: eor
// A64: orr
// A64: ret
// A64-LABEL: <_grow>:
// A64: bl
// A64: _memset
// A64-LABEL: <_sum>:
// A64: add.2d

// X86-LABEL: <eq32>:
// X86-NOT: callq
// X86-NOT: memcmp
// X86-NOT: bcmp
// X86: xorq
// X86: orq
// X86: retq
// X86-LABEL: <grow>:
// X86: callq
// X86: memset
// X86-LABEL: <sum>:
// X86: paddq

#[inline(never)]
#[unsafe(no_mangle)]
pub fn grow(v: &mut Vec<u8>, n: usize) {
    v.resize(n, 0)
}

#[inline(never)]
#[unsafe(no_mangle)]
pub fn eq32(a: &[u8; 32], b: &[u8; 32]) -> bool {
    a == b
}

#[inline(never)]
#[unsafe(no_mangle)]
pub fn sum(v: &[u64]) -> u64 {
    v.iter().sum()
}
