// REQUIRES: aarch64
// RUN: rm -rf "%t" && mkdir -p "%t/forged"
// RUN: cp "%S/Inputs/forged_kernel.rs" "%t/forged/lib.rs"
// RUN: sh -c 'set -eu; nf="$(dirname "$1")/nanorust-front"; "$nf" compile-crate "$2/forged/lib.rs" --crate nanorust_kernels --no-sysroot --edition 2024 --emit-nrx "$2/forged.nrx" 2>"$2/forged.err"; "$nf" compile-crate "$3" --crate kernel_caller_forged --no-sysroot --edition 2024 --extern "nanorust_kernels=$2/forged.nrx" --emit-ir "$2/forged.ir" 2>"$2/forged_caller.err"; grep -q "declares kernel u256.add" "$2/forged.err"; if grep -q "kernel.u256" "$2/forged.ir"; then cat "$2/forged.ir"; exit 1; fi; grep -q "^    call " "$2/forged.ir"; echo kernel-forged-ok' _ "%nanorust" "%t" "%S/Inputs/forged_caller.rs"
// CHECK: kernel-forged-ok
