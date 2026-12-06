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
Baseline was `16acc49`; current head numbers below are measured at `01bb2f1`
(same-box LLVM/Forge heavy reference from `bench-w1`). Every lane updates its
rows with measured head numbers before merging.

### Build Wall-Clock vs Speed-of-Light Bounds (`01bb2f1`)

Format: `LLVM / Forge / nanorust (arithmetic bound)`. Bold marks targets met.

| Repo | Cold debug | Cold release | No-op | Body edit | Comment edit | Fresh worktree |
| --- | --- | --- | --- | --- | --- | --- |
| `harnesslang` | 11.44s / 6.68s / 4.15s (6.70s) | 19.27s / 9.34s / 4.76s (7.61s) | 34ms / 15ms / **1ms** (75us) | 312ms / 388ms / **14ms** (50ms) | 200ms / 288ms / **2ms** (75us) | 11.55s / 778ms / **3ms** (2us) |
| `nanoevolve` | 4.50s / 3.64s / 3.24s (1.25s) | 7.22s / 4.32s / 3.49s (1.29s) | 28ms / 16ms / **1ms** (7us) | 180ms / 228ms / **8ms** (50ms) | 114ms / 146ms / **1ms** (7us) | 4.54s / 354ms / **2ms** (1us) |
| `nanograde` | 14.88s / 12.63s / 7.03s (4.53s) | 23.00s / 15.46s / 8.40s (5.49s) | 87ms / 68ms / **1ms** (5us) | 708ms / 1.48s / **18ms** (50ms) | 522ms / 696ms / **1ms** (5us) | 14.80s / 1.58s / **3ms** (1us) |
| `nanoversion` | 3.16s / 1.85s / 2.03s (630ms) | 5.87s / 2.76s / 2.22s (670ms) | 37ms / 16ms / **1ms** (52us) | 923ms / 2.22s / 1.02s (50ms) | 531ms / 607ms / **1ms** (52us) | 3.15s / 228ms / **2ms** (8us) |
| `libnanocode` | 26.31s / 25.00s / 16.18s (4.81s) | 173.26s / 39.32s / **28.54s** (4.39s) | 149ms / 126ms / **3ms** (292us) | 1.93s / 4.98s / **61ms** (50ms) | 1.53s / 3.61s / **3ms** (292us) | 26.35s / 23.65s / **7ms** (3us) |
| `nanocode` | 111.09s / 134.92s / 89.85s (32.82s) | 149.77s / 160.59s / 92.38s (30.17s) | 229ms / 217ms / **4ms** (2.3ms) | 8.77s / 45.44s / 367ms (50ms) | 8.21s / 10.62s / **6ms** (2.3ms) | 98.86s / 63.54s / **148ms** (21us) |
| **Target** | **10x LLVM** (`<=11.1s` on nanocode) | **5-10x LLVM** (`<=30s` on nanocode) | **`<10ms` everywhere (6/6 MET)** | **`<100ms` on nanocode (4/6 MET)** | **`<10ms` everywhere (6/6 MET)** | **`<1s` everywhere (6/6 MET)** |

### Component Speed-of-Light Bounds (`nanocode`)

| Component | Baseline (`16acc49`) | Current (`01bb2f1`) | Speed-of-Light Bound | Gap | Status |
| --- | ---: | ---: | ---: | ---: | --- |
| `nanocode` cold-dbg `rustc-queries` | 26.23 s | **11.52 s** | 30 ms | 380.2x | 2.28x faster |
| `nanocode` cold-dbg `lowering` | 40.31 s | **29.87 s** | 383 ms | 78.0x | 1.35x faster |
| `nanocode` cold-dbg `codegen` | 48.13 s | **35.41 s** | 717 ms | 49.4x | 1.36x faster |
| `nanocode` cold-rel `codegen` | 139.59 s | **124.73 s** | 1.58 s | 79.1x | 1.12x faster (heavier opt/inlining; wall -10.7s) |
| `nanocode` worktree `worktree` | 38.55 s | **142 ms** | 5.6 ms | 25.3x | target `<1s` **MET** (271x faster) |
| `nanocode-sim` (660 MB) `nanorust-ld` patch | 9.48 ms | **4.00 ms** | ~1.5 ms | 2.7x | target `<10ms` **MET** |
| `nanocode-sim` (660 MB) `nanorust-ld` cold link | 639.2 ms | **486.1 ms** | ~150 ms | 3.2x | 1.31x faster |
| `nanoversion-sim` (12.8 MB) `nanorust-ld` patch | 3.83 ms | **1.65 ms** | ~0.5 ms | 3.3x | target `<10ms` **MET** |
| `nanoversion-sim` (12.8 MB) `nanorust-ld` cold link | 30.72 ms | **21.89 ms** | ~8 ms | 2.7x | 1.40x faster |

### Generated-Code Release Runtime (`nanorust-bench runtime`, `01bb2f1`, median of 3 runs)

All six corpus simulator specs verify identical duration-masked stdout FNV-1a
hashes against LLVM `-O3` (`hash_match = yes`). 4-repo geomean improved from
`1.466x` (`16acc49`) to `1.320x` (`f03118a`) to `1.242x` (`01bb2f1`).

| Repo | Spec | LLVM `-O3` | Forge | nanorust | nanorust / LLVM | `<= 1.10x` | Hash match |
| --- | --- | ---: | ---: | ---: | ---: | --- | --- |
| `harnesslang` | `hl sim --target cloudflare --seeds 0..200 examples/agent.hl` | 1227.6 ms | 1208.5 ms | 1457.4 ms | 1.19x | FAIL | yes |
| `nanograde` | `nanograde-sim --seeds 64` | 3677.5 ms | 3537.0 ms | 4540.2 ms | 1.23x | FAIL | yes |
| `nanoversion` | `nanoversion-sim --seeds 0..32` | 17976.3 ms | 23840.9 ms | 23105.7 ms | 1.29x | FAIL | yes |
| `nanocode` | `nanocode-sim --seeds 0..16` | 956.3 ms | 987.6 ms | 1206.9 ms | 1.26x | FAIL | yes |
| `nanocode` | `nanocode-sim --scenario turns --seeds 0..16` | 15.6 ms | 17.0 ms | 22.2 ms | 1.42x | FAIL | yes |
| `nanocode` | `nanocode-sim --scenario executor --seeds 0..16` | 2994.0 ms | 2994.6 ms | 3004.0 ms | **1.00x** | **PASS** | yes |

### Active Workstream Lanes

| Lane | Focus | Primary Targets | Status |
| --- | --- | --- | --- |
| `driver-fast` | Driver graph cache, comment-only fast path, warm worktree restore, C/C++ build scripts | No-op `<10ms`, comment `<10ms`, worktree `<1s` | **All 3 targets MET (6/6)**; `libnanocode` worktree 7ms, `nanocode` worktree 148ms |
| `front-fastpath` | Lazy mmap export/shard loading, fast front-end body-edit coverage, live ELF patch | One-line edit `<100ms` on all repos | **4/6 MET** (`nanoevolve` 8ms, `harnesslang` 14ms, `nanograde` 18ms, `libnanocode` 61ms); `nanocode` 367ms (23.9x LLVM); next: `nanocode` `<100ms` & `nanoversion` cross-binary symbol suffix |
| `plugin-lower-export` | MIR lowering throughput, release export skip, template tier (`i128`/float casts), IR scratch reuse | Cold debug `10x` LLVM, cold release `5-10x` LLVM | `libnanocode` cold-rel **6.07x LLVM (MET)**, cold-dbg 16.18s; `nanocode` cold-dbg 89.85s, cold-rel 92.38s; next: own front end & `libnanocode` SIMD fallback removal |
| `opt-codegen-perf` | Unwind-aware inlining, pressure-throttled LICM, x86_64 codegen & addressing folds | Runtime `1.242x -> <=1.10x` LLVM `-O3` across all 4 sims | 4-repo geomean **1.242x** (down from 1.466x); next: cross-CGU stdlib/`BTreeMap`/`Vec` inlining & hot-loop regalloc |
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

