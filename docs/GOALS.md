# nanorust End-to-End Goals

## North Star

On a clean machine with zero `cargo`, zero `rustc`, zero `rustup`, zero `gcc`/`clang`, and zero pre-installed Rust sysroot:

1. **Full Self-Host Bootstrap**: `nanorust` compiles all of its own compiler, linker, JIT, frontend, optimizer, and simulator binaries from source to a byte-identical fixed point (`SHA-256(Stage2) == SHA-256(Stage3)`).
2. **Full Ecosystem Coverage**: `nanorust build|check|test|run --native --no-rustc` compiles, links, and passes tests across `nanorust`, all `bench/corpus.txt` repositories (`harnesslang`, `libkrun`, `libnanocode`, `nanocode`, `nanoevolve`, `nanofactory`, `nanograde`, `nanoversion`, `alloy-core`, `alloy`, `foundry`, `reth`, `tempo`), and `ripgrep`.
3. **Hardware-Limit Compile Speed**:
   - Cold debug workspace builds: **10x–30x faster** than `cargo + rustc + LLVM` (`<1.0 s` cold for the 28-crate `nanorust` workspace; `>150 MB/s` sustained machine-code throughput).
   - Cold release builds: **5x–10x faster** than `cargo build --release`.
   - Single-function body edit to linked binary: **`<5 ms`** (in-place ELF/Mach-O delta patching + `.nrx` API firewall).
   - Single-function edit to executed test verdict: **`<2 ms`** via in-process `nanorust-jit`.
   - Warm no-op `build`/`check`/`test`: **`<1 ms`**.
   - Peak memory: **`<50%`** of `rustc` via static-slab arenas and zero hot allocator churn.
4. **Runtime Superiority (`-O3` + LTO + PGO)**:
   - Beat LLVM 23 `-O3` (**`<=0.90x`** wall time) across all 5 core compute kernels (`slice_add`, `dot_f32`, `chacha`, `json_scan`, `binsearch`) on both x86_64 AVX2/AVX-512 and aarch64 NEON.
   - Beat LLVM 23 `-O3` (**`<=0.95x`** wall time, `0` regressions `>1.00x`) on `ripgrep`, self-hosted `nanorust`, `foundry` fuzzing, and `reth`/`tempo` EVM execution.
   - Emit **`<=0.90x`** LLVM binary size at `-O3` and **`<=0.85x`** at `-Os`/`-Oz`.
5. **Multi-Platform Parity**: First-class native build, standalone linking (`nanorust-ld`), live patching, JIT (`nanorust-jit`), and `-O3` SIMD parity on `x86_64-unknown-linux-gnu`, `aarch64-unknown-linux-gnu`, and `aarch64-apple-darwin`.
6. **Soundness, Formal Verification & Determinism**:
   - Native NLL borrow checker enforcing move, borrow-conflict, mutability, and dangling-reference safety.
   - 100% SMT-verified algebraic/bitvector/overflow/BCE rewrites (`nanorust-sim --check smt`).
   - Strict bitwise determinism (`T=1 == T=N` across every emitted `.o`, `.rlib`, `.nrx`, and executable) and `>=250` active simulator canaries with `0` survived.
