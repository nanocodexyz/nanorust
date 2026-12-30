// REQUIRES: aarch64
// RUN: rm -rf "%t" && mkdir -p "%t/kern"
// RUN: cp "%S/../../../crates/kernels/src/u256.rs" "%t/kern/u256.rs"
// RUN: cp "%S/../../../crates/kernels/src/lib.rs" "%t/kern/lib.rs"
// RUN: sh -c 'set -eu; nf="$(dirname "$1")/nanorust-front"; "$nf" compile-crate "$2/kern/lib.rs" --crate nanorust_kernels --no-sysroot --edition 2024 --emit-nrx "$2/kern.nrx" 2>"$2/kern.err"; if grep -q "declares kernel" "$2/kern.err"; then cat "$2/kern.err"; exit 1; fi; "$nf" compile-crate "$3" --crate kernel_caller --no-sysroot --edition 2024 --extern "nanorust_kernels=$2/kern.nrx" --emit-ir "$2/caller.ir" --emit-obj "$2/caller.o"; if grep -q "^    call " "$2/caller.ir"; then cat "$2/caller.ir"; exit 1; fi; echo kernel-native-ok' _ "%nanorust" "%t" "%S/Inputs/kernel_caller.rs"
// RUN: FileCheck "%s" --check-prefix=IR < "%t/caller.ir"
// RUN: %llvm-objdump -t "%t/caller.o" | %FileCheck "%s" --check-prefix=SYM
// CHECK: kernel-native-ok

// IR-DAG: "add_words"
// IR-DAG: kernel.u256.add
// IR-DAG: "addmod_words"
// IR-DAG: kernel.u256.addmod
// IR-DAG: "mulmod_words"
// IR-DAG: kernel.u256.mulmod
// IR-DAG: "exp_words"
// IR-DAG: kernel.u256.exp
// IR-DAG: "div_words"
// IR-DAG: kernel.u256.div_rem
// IR-DAG: "eq_words"
// IR-DAG: kernel.u256.eq

// SYM-DAG: F .text.__nanorust_kernel_u256_addmod
// SYM-DAG: F .text.__nanorust_kernel_u256_mulmod
// SYM-DAG: F .text.__nanorust_kernel_u256_exp
// SYM-DAG: F .text.__nanorust_kernel_u256_div_rem
