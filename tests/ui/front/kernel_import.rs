// REQUIRES: aarch64
// RUN: rm -rf "%t" && mkdir -p "%t/kern"
// RUN: cp "%S/../../../crates/kernels/src/u256.rs" "%t/kern/u256.rs"
// RUN: cp "%S/../../../crates/kernels/src/lib.rs" "%t/kern/lib.rs"
// RUN: sh -c 'set -eu; nf="$(dirname "$1")/nanorust-front"; "$nf" compile-crate "$2/kern/lib.rs" --crate nanorust_kernels --no-sysroot --edition 2024 --emit-nrx "$2/kern.nrx"; NANORUST_TIER=auto "$nf" compile-crate "$3" --crate kernel_addmod --no-sysroot --edition 2024 --extern "nanorust_kernels=$2/kern.nrx" --emit-ir "$2/addmod.ir" --emit-obj "$2/addmod.o"; if grep -q "kernel.u256.div_rem" "$2/addmod.ir"; then cat "$2/addmod.ir"; exit 1; fi; echo kernel-import-ok' _ "%nanorust" "%t" "%S/Inputs/addmod_caller.rs"
// RUN: FileCheck "%s" --check-prefix=IR < "%t/addmod.ir"
// RUN: %llvm-objdump -t "%t/addmod.o" | %FileCheck "%s" --check-prefix=SYM
// CHECK: kernel-import-ok

// IR: kernel.u256.addmod

// SYM-DAG: F .text.__nanorust_kernel_u256_addmod
// SYM-DAG: F .text.__nanorust_kernel_u256_div_rem
