# Kernel integration benchmark

`ruint-1.21.1.patch` adds an opt-in `nanorust-kernels` feature that wires `U256` `wrapping_add`, `wrapping_sub`, `wrapping_mul`, comparisons, shifts, `div_rem`, `add_mod`, `mul_mod` and `wrapping_pow` to `nanorust-kernels`.

`run.sh RUINT_DIR NANORUST_DIR [WORK_DIR]` copies ruint 1.21.1 into a fresh directory under `WORK_DIR` (or the system temporary directory), applies the patch, and builds four isolated release configurations:

- `llvm-disabled`: LLVM with the feature off, upstream baseline.
- `llvm-enabled`: LLVM with the feature on, portable reference-body cost.
- `nanorust-disabled`: NanoRust with the feature off, general compiler quality.
- `nanorust-enabled`: NanoRust with the feature on, kernel specialization.

Every configuration gets its own target directory and freshly built executable. The benchmark prints timings and a deterministic checksum of its results; the script fails if any configuration disagrees on the checksum. On this branch kernels are lowered only for AArch64; on x86-64 the enabled configurations measure the portable reference bodies.

```sh
cargo build --release -p nanorust
bench/kernels/run.sh /path/to/ruint-1.21.1 /path/to/nanorust /tmp/kernel-bench
```
