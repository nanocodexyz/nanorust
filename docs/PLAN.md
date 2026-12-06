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

Measured on 96-core `c7i.metal-24xl` x86_64 Linux (`--jobs 32`, `--runs 2` on
small repos, `--runs 1` on heavy repos, `--runs 3` median on runtime sims).
Baseline was `16acc49`; current head numbers below are measured at `f03118a`.
Every lane updates its rows with measured head numbers before merging.

### Build Wall-Clock vs Speed-of-Light Bounds (`f03118a`)

Format: `LLVM / Forge / nanorust (arithmetic bound)`. Bold marks targets met.

| Repo | Cold debug | Cold release | No-op | Body edit | Comment edit | Fresh worktree |
| --- | --- | --- | --- | --- | --- | --- |
| `harnesslang` | 11.45s / 6.72s / 4.14s (6.69s) | 19.13s / 9.28s / 4.97s (7.54s) | 34ms / 15ms / **1ms** (77us) | 313ms / 389ms / 176ms (50ms) | 199ms / 290ms / **1ms** (77us) | 11.43s / 775ms / **2ms** (1us) |
| `nanoevolve` | 4.50s / 3.63s / 3.22s (1.26s) | 7.24s / 4.30s / 3.39s (1.29s) | 30ms / 16ms / **1ms** (7us) | 181ms / 221ms / **18ms** (50ms) | 113ms / 147ms / **1ms** (7us) | 4.53s / 356ms / **1ms** (1us) |
| `nanograde` | 14.76s / 12.70s / 7.02s (4.46s) | 22.98s / 15.42s / 8.31s (5.47s) | 86ms / 68ms / **2ms** (5us) | 697ms / 1.46s / **81ms** (50ms) | 520ms / 693ms / **1ms** (5us) | 14.74s / 1.57s / **3ms** (1us) |
| `nanoversion` | 3.20s / 1.82s / 2.02s (630ms) | 5.86s / 2.79s / 2.20s (670ms) | 36ms / 16ms / **1ms** (53us) | 927ms / 2.23s / 1.09s (50ms) | 531ms / 606ms / **1ms** (53us) | 3.14s / 227ms / **2ms** (7us) |
| `libnanocode` | 26.31s / 25.00s / 19.38s (4.81s) | 173.26s / 39.32s / **28.67s** (4.39s) | 149ms / 126ms / **2ms** (292us) | 1.93s / 4.98s / 1.39s (50ms) | 1.53s / 3.61s / **2ms** (292us) | 26.35s / 23.65s / **16ms** (3us) |
| `nanocode` | 111.09s / 134.92s / 101.74s (32.82s) | 149.77s / 160.59s / 103.10s (30.17s) | 229ms / 217ms / **4ms** (2.3ms) | 8.77s / 45.44s / 8.17s (50ms) | 8.21s / 10.62s / **6ms** (2.3ms) | 98.86s / 63.54s / **451ms** (21us) |
| **Target** | **10x LLVM** (`<=11.1s` on nanocode) | **5-10x LLVM** (`<=30s` on nanocode) | **`<10ms` everywhere (6/6 MET)** | **`<100ms` on nanocode (2/6 MET)** | **`<10ms` everywhere (6/6 MET)** | **`<1s` everywhere (6/6 MET)** |

### Component Speed-of-Light Bounds (`nanocode`)

| Component | Baseline (`16acc49`) | Current (`f03118a`) | Speed-of-Light Bound | Gap | Status |
| --- | ---: | ---: | ---: | ---: | --- |
| `nanocode` cold-dbg `rustc-queries` | 26.23 s | **11.24 s** | 30 ms | 370.8x | 2.33x faster |
| `nanocode` cold-dbg `lowering` | 40.31 s | **29.56 s** | 383 ms | 77.1x | 1.36x faster |
| `nanocode` cold-dbg `codegen` | 48.13 s | **34.04 s** | 717 ms | 47.4x | 1.41x faster |
| `nanocode` cold-rel `codegen` | 139.59 s | **86.41 s** | 1.57 s | 54.9x | 1.62x faster |
| `nanocode-sim` (660 MB) `nanorust-ld` patch | 9.48 ms | **4.00 ms** | ~1.5 ms | 2.7x | target `<10ms` **MET** |
| `nanocode-sim` (660 MB) `nanorust-ld` cold link | 639.2 ms | **486.1 ms** | ~150 ms | 3.2x | 1.31x faster |
| `nanoversion-sim` (12.8 MB) `nanorust-ld` patch | 3.83 ms | **1.65 ms** | ~0.5 ms | 3.3x | target `<10ms` **MET** |
| `nanoversion-sim` (12.8 MB) `nanorust-ld` cold link | 30.72 ms | **21.89 ms** | ~8 ms | 2.7x | 1.40x faster |

### Generated-Code Release Runtime (`nanorust-bench runtime`, `f03118a`, median of 3 runs)

All six corpus simulator specs verify identical duration-masked stdout FNV-1a
hashes against LLVM `-O3` (`hash_match = yes`). 4-repo geomean improved from
`1.466x` (`16acc49`) to `1.320x` (`f03118a`).

| Repo | Spec | LLVM `-O3` | Forge | nanorust | nanorust / LLVM | `<= 1.10x` | Hash match |
| --- | --- | ---: | ---: | ---: | ---: | --- | --- |
| `harnesslang` | `hl sim --target cloudflare --seeds 0..200 examples/agent.hl` | 1228.1 ms | 1208.8 ms | 1500.9 ms | 1.22x | FAIL | yes |
| `nanograde` | `nanograde-sim --seeds 64` | 3667.9 ms | 3516.8 ms | 4707.0 ms | 1.28x | FAIL | yes |
| `nanoversion` | `nanoversion-sim --seeds 0..32` | 18000.9 ms | 23838.6 ms | 24306.6 ms | 1.35x | FAIL | yes |
| `nanocode` | `nanocode-sim --seeds 0..16` | 953.2 ms | 995.8 ms | 1368.7 ms | 1.44x | FAIL | yes |
| `nanocode` | `nanocode-sim --scenario turns --seeds 0..16` | 16.1 ms | 16.9 ms | 23.5 ms | 1.46x | FAIL | yes |
| `nanocode` | `nanocode-sim --scenario executor --seeds 0..16` | 3004.0 ms | 3003.9 ms | 3004.4 ms | **1.00x** | **PASS** | yes |

### Active Workstream Lanes

| Lane | Focus | Primary Targets | Status |
| --- | --- | --- | --- |
| `driver-fast` | Driver graph cache, comment-only fast path, warm worktree restore | No-op `<10ms`, comment `<10ms`, worktree `<1s` | **All 3 targets MET (6/6)**; Wave 3 tuning C/C++ cold & store cleanup |
| `front-fastpath` | Fast front-end / rustc query bypass, lazy world/layout loading, live ELF patch | One-line edit `<100ms` on all repos (`nanoevolve` 18ms, `nanograde` 81ms) | Wave 3: unlock `harnesslang`, `nanoversion`, `libnanocode`, `nanocode` |
| `plugin-lower-export` | MIR lowering throughput, metadata / shard export, template tier, IR scratch reuse | Cold debug `10x` LLVM, cold release `5-10x` LLVM | Wave 3 active |
| `opt-codegen-perf` | Release IR passes, unwind-invoke inlining, LICM, x86_64 addressing-mode folding | Runtime `1.32x -> <=1.10x` LLVM `-O3` across all 4 sims | Wave 3 active |
| `linker-bench-plan` | `nanorust-ld` patch & parallel cold link, `nanorust-bench runtime`, plan scoreboard | Patch `<10ms` (**1.65ms / 4.00ms**), runtime bench, scoreboard | **Targets MET** |

## Architecture Principles

1. **Std-only workspace:** zero third-party crate dependencies (only `crates/rustc_codegen_nanorust` links `rustc_private`).
2. **Deterministic output:** every byte of emitted objects, linked binaries, and cache artifacts is independent of thread count, scheduling order, wall clock, and checkout path.
3. **Simulation-first verification:** `bin/nanorust-sim` is the sole test suite; every bug class carries an armed canary that must fail differential checks when enabled.
4. **Measure on head:** every performance change reports before/after wall-clock numbers against current head and the arithmetic speed-of-light bound.

## Verification & Benchmarking Commands

- Full repo check: `scripts/check` (format, clippy `-D warnings`, release build, `nanorust-sim` sweep, and canaries).
- Corpus build benchmark: `target/release/nanorust-bench build --corpus bench/corpus.txt --corpus-root /home/ubuntu/corpus --jobs 32 --markdown`
- Corpus runtime benchmark: `target/release/nanorust-bench runtime --corpus bench/corpus.txt --corpus-root /home/ubuntu/corpus --jobs 32 --runs 3`
- Component bounds: `target/release/nanorust-bench backend --ir <dir>`
