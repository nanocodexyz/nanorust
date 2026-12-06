# nanorust Plan

nanorust is a fast, deterministic, std-only Rust compiler stack: a custom
rustc codegen backend (`rustc_codegen_nanorust`), a two-tier IR + x86_64 /
aarch64 native backend, a parallel + incremental-patching ELF linker
(`nanorust-ld`), a content-addressed build driver (`nanorust`), and a
differential simulation test suite (`nanorust-sim`).

## Targets

Every target below is measured wall-clock on the pinned corpus
(`bench/corpus.txt`) against stock `rustc` (LLVM) and Forge on bare-metal
x86_64 Linux:

- **One-line function body edit to running code / test result:** `< 100 ms` on `nanocode` (`~100x` faster than LLVM).
- **Fresh worktree or checkout (warm store):** `< 1 s` on every corpus repo.
- **No-op build:** `< 10 ms` on every corpus repo.
- **Comment-only edit:** `< 10 ms` on every corpus repo.
- **Cold debug build:** `10x` faster than LLVM across the corpus.
- **Cold release build:** `5-10x` faster than LLVM across the corpus, with generated-code runtime within `10%` (`<= 1.10x`) of LLVM `-O3` on every corpus simulator.
- **Incremental link patching (`nanorust-ld`):** `< 10 ms` on every corpus binary, including the 660 MB `nanocode-sim` binary.

## Live Scoreboard

Baseline measured at `16acc49` on 96-core `c7i.metal-24xl` x86_64 Linux
(build benchmarks at 32 jobs; runtime and linker benchmarks at 24 jobs).
Every lane updates its rows with measured head numbers before merging.

### Build Wall-Clock vs Speed-of-Light Bounds (`16acc49` baseline)

Format: `LLVM / Forge / nanorust (arithmetic bound)`.

| Repo | Cold debug | Cold release | No-op | Body edit | Comment edit | Fresh worktree |
| --- | --- | --- | --- | --- | --- | --- |
| `harnesslang` | 11.56s / 6.76s / 3.74s (6.69s) | 19.24s / 9.33s / 4.87s (7.55s) | 34ms / 15ms / **1ms** (73us) | 314ms / 395ms / 199ms (50ms) | 202ms / 288ms / 277ms (73us) | 11.44s / 776ms / **408ms** (1us) |
| `nanoevolve` | 4.50s / 3.66s / 3.01s (1.25s) | 7.25s / 4.30s / 3.26s (1.29s) | 28ms / 17ms / **1ms** (7us) | 183ms / 228ms / 147ms (50ms) | 111ms / 145ms / 162ms (7us) | 4.52s / 353ms / **211ms** (1us) |
| `nanograde` | 14.83s / 12.59s / 6.70s (4.47s) | 23.00s / 15.41s / 8.23s (5.47s) | 87ms / 67ms / **2ms** (5us) | 704ms / 1.47s / 462ms (50ms) | 518ms / 686ms / 359ms (5us) | 14.82s / 1.57s / **493ms** (1us) |
| `nanoversion` | 3.14s / 1.80s / 1.82s (630ms) | 5.86s / 2.75s / 2.04s (670ms) | 36ms / 16ms / **1ms** (50us) | 903ms / 2.20s / 947ms (50ms) | 506ms / 583ms / 302ms (50us) | 3.17s / 228ms / **351ms** (7us) |
| `libnanocode` | 25.97s / 24.67s / 15.55s (4.79s) | 173.36s / 38.86s / 29.48s (4.37s) | 136ms / 121ms / **3ms** (286us) | 1.92s / 4.96s / 1.60s (50ms) | 1.52s / 3.60s / 1.32s (286us) | 25.98s / 23.57s / 13.81s (3us) |
| `nanocode` | 113.82s / 134.67s / 100.10s (35.19s) | 155.67s / 152.81s / 106.16s (34.21s) | 232ms / 213ms / **3ms** (2ms) | 8.74s / 45.81s / 6.46s (50ms) | 8.25s / 10.49s / 5.69s (2ms) | 97.98s / 62.94s / 79.71s (22us) |
| **Target** | **10x LLVM** (`<=11.4s` on nanocode) | **5-10x LLVM** (`<=31s` on nanocode) | **`<10ms` everywhere** | **`<100ms` on nanocode** | **`<10ms` everywhere** | **`<1s` everywhere** |

### Component Speed-of-Light Bounds (`nanocode`)

| Component | Baseline (`16acc49`) | Current Head | Speed-of-Light Bound | Gap | Primary Owner |
| --- | ---: | ---: | ---: | ---: | --- |
| `nanocode` cold-dbg `rustc-queries` | 26.23 s | 26.23 s | 30 ms | 865.6x | `front-fastpath` / `syntax-macros` |
| `nanocode` cold-dbg `lowering` | 40.31 s | 40.31 s | 410 ms | 98.3x | `plugin-lower-export` |
| `nanocode` cold-dbg `codegen` | 48.13 s | 48.13 s | 723 ms | 66.5x | `template-jit` |
| `nanocode` cold-rel `codegen` | 139.59 s | 139.59 s | 1.64 s | 84.9x | `opt-codegen-perf` |
| `nanocode-sim` (660 MB) `nanorust-ld` patch | 9.48 ms | **4.00 ms** | ~1.5 ms | 2.7x | `linker-bench-plan` (target `<10ms` **MET**) |
| `nanocode-sim` (660 MB) `nanorust-ld` cold link | 639.2 ms | **486.1 ms** | ~150 ms | 3.2x | `linker-bench-plan` |
| `nanoversion-sim` (12.8 MB) `nanorust-ld` patch | 3.83 ms | **1.65 ms** | ~0.5 ms | 3.3x | `linker-bench-plan` (target `<10ms` **MET**) |
| `nanoversion-sim` (12.8 MB) `nanorust-ld` cold link | 30.72 ms | **21.89 ms** | ~8 ms | 2.7x | `linker-bench-plan` |

### Generated-Code Release Runtime (`nanorust-bench runtime`, median of 3 runs)

All six corpus simulator specs verify identical duration-masked stdout FNV-1a
hashes against LLVM `-O3` (`hash_match = yes`).

| Repo | Spec | LLVM `-O3` | Forge | nanorust | nanorust / LLVM | `<= 1.10x` | Hash match |
| --- | --- | ---: | ---: | ---: | ---: | --- | --- |
| `harnesslang` | `hl sim --target cloudflare --seeds 0..200 examples/agent.hl` | 1460.5 ms | 1255.8 ms | 1666.4 ms | 1.14x | FAIL | yes |
| `nanograde` | `nanograde-sim --seeds 64` | 3680.4 ms | 3624.0 ms | 5035.5 ms | 1.37x | FAIL | yes |
| `nanoversion` | `nanoversion-sim --seeds 0..32` | 19189.8 ms | 24475.9 ms | 29879.5 ms | 1.56x | FAIL | yes |
| `nanocode` | `nanocode-sim --seeds 0..16` | 965.6 ms | 988.9 ms | 1820.8 ms | 1.89x | FAIL | yes |
| `nanocode` | `nanocode-sim --scenario turns --seeds 0..16` | 19.3 ms | 19.5 ms | 27.6 ms | 1.43x | FAIL | yes |
| `nanocode` | `nanocode-sim --scenario executor --seeds 0..16` | 3007.3 ms | 3007.3 ms | 3008.1 ms | 1.00x | PASS | yes |

### Active Workstream Lanes

| Lane | Focus | Primary Targets | Status |
| --- | --- | --- | --- |
| `driver-fast` | Driver graph cache, comment-only fast path, warm worktree restore | No-op `<10ms`, comment `<10ms`, worktree `<1s` | Active |
| `front-fastpath` | Fast front-end / rustc query bypass, incremental item-level rebuild | One-line edit `<100ms` on `nanocode` | Active |
| `plugin-lower-export` | MIR lowering throughput, metadata / fnid export overhead | Cold lowering `40.31s -> <4s` | Active |
| `template-jit` | Single-pass template codegen for debug builds | Cold debug codegen `48.13s -> <5s` (`10x` LLVM) | Active |
| `opt-codegen-perf` | Release IR passes, inlining, regalloc, and x86_64/aarch64 code quality | Cold release `5-10x` LLVM; runtime `<=1.10x` LLVM `-O3` | Active |
| `syntax-macros` | Syntax-only edit detection and proc-macro / build-script caching | Comment `<10ms`, edit `<100ms` | Active |
| `linker-bench-plan` | `nanorust-ld` patch & parallel cold link, `nanorust-bench runtime`, plan scoreboard | Patch `<10ms` (**1.65ms / 4.00ms**), runtime bench, scoreboard | Wave 1 done |

## Architecture Principles

1. **Std-only workspace:** zero third-party crate dependencies (only `crates/rustc_codegen_nanorust` links `rustc_private`).
2. **Deterministic output:** every byte of emitted objects, linked binaries, and cache artifacts is independent of thread count, scheduling order, wall clock, and checkout path.
3. **Simulation-first verification:** `bin/nanorust-sim` is the sole test suite; every bug class carries an armed canary that must fail differential checks when enabled.
4. **Measure on head:** every performance change reports before/after wall-clock numbers against current head and the arithmetic speed-of-light bound.

## Verification & Benchmarking Commands

- Full repo check: `scripts/check` (format, clippy `-D warnings`, release build, `nanorust-sim` sweep, and canaries).
- Corpus build benchmark: `target/release/nanorust-bench build --corpus bench/corpus.txt --corpus-root /home/ubuntu/corpus --jobs 24 --markdown`
- Corpus runtime benchmark: `target/release/nanorust-bench runtime --corpus bench/corpus.txt --corpus-root /home/ubuntu/corpus --jobs 24 --runs 3`
- Component bounds: `target/release/nanorust-bench backend --ir <dir>`
