// RUN: env NANORUST_NO_FALLBACK=1 %rustc --target aarch64-apple-darwin --edition=2024 --crate-type=lib -O %backend --emit=obj -o "%t.darwin.o" "%s"
// RUN: %llvm-objdump --disassemble --no-show-raw-insn --mattr=+sha3 "%t.darwin.o" | %FileCheck "%s" --check-prefix=DARWIN
// RUN: env NANORUST_NO_FALLBACK=1 %rustc --target aarch64-unknown-linux-gnu --edition=2024 --crate-type=lib -O %backend --emit=obj -o "%t.linux.o" "%s"
// RUN: %llvm-objdump --disassemble --no-show-raw-insn --mattr=+sha3 "%t.linux.o" | %FileCheck "%s" --check-prefix=LINUX

#![no_std]

use core::arch::aarch64::{uint64x2_t, vbcaxq_u64, veor3q_u64, vrax1q_u64, vxarq_u64};

// DARWIN-LABEL: <_sha3_round_ops>:
// DARWIN-NOT: umov
// DARWIN-NOT: ror
// DARWIN: eor3.16b
// DARWIN: rax1.2d
// DARWIN: xar.2d {{v[0-9]+}}, {{v[0-9]+}}, {{v[0-9]+}}, #0x7
// DARWIN: bcax.16b
// DARWIN: ret
// LINUX-LABEL: <sha3_round_ops>:
// LINUX-NOT: umov
// LINUX-NOT: ror
// LINUX: eor3 {{v[0-9]+}}.16b, {{v[0-9]+}}.16b, {{v[0-9]+}}.16b, {{v[0-9]+}}.16b
// LINUX: rax1 {{v[0-9]+}}.2d, {{v[0-9]+}}.2d, {{v[0-9]+}}.2d
// LINUX: xar {{v[0-9]+}}.2d, {{v[0-9]+}}.2d, {{v[0-9]+}}.2d, #0x7
// LINUX: bcax {{v[0-9]+}}.16b, {{v[0-9]+}}.16b, {{v[0-9]+}}.16b, {{v[0-9]+}}.16b
// LINUX: ret
#[unsafe(no_mangle)]
#[target_feature(enable = "sha3")]
pub unsafe fn sha3_round_ops(a: uint64x2_t, b: uint64x2_t, c: uint64x2_t) -> uint64x2_t {
    let e = veor3q_u64(a, b, c);
    let r = vrax1q_u64(e, b);
    let x = vxarq_u64::<7>(r, c);
    vbcaxq_u64(x, a, e)
}
