# nanorust Plan

nanorust is a fast, deterministic, std-only Rust compiler and build engine:
a custom rustc codegen backend (`rustc_codegen_nanorust`), our own Rust front
end (`crates/syntax`, `crates/resolve`, `crates/front`), a two-tier IR +
copy-and-patch template/JIT tier + x86_64/aarch64 native optimizing backend
(`crates/opt`, `crates/lto`, `crates/codegen`, `crates/x86_64`,
`crates/aarch64`), a parallel + incremental-patching ELF linker
(`nanorust-ld`), a content-addressed build driver (`nanorust`), and a
differential simulation test suite (`nanorust-sim`).

## North-Star Goals

Our mission is a **100% independent, zero-LLVM, zero-rustc, std-only,
deterministic Rust compiler and build engine** verified by differential
simulation against `rustc`+LLVM. Every target below is measured wall-clock on
the pinned corpus (`bench/corpus.txt`) against stock `rustc` (LLVM) and Forge
in the same run on the same bare-metal x86_64 Linux box:

1. **Edit-to-running-code / test loop:**
   - One-line function body edit: `< 25 ms` on `nanocode` (`>350x` LLVM), `< 25 ms` across all corpus repos.
   - Any edit (signatures, structs, traits, cross-crate library edits): `< 100 ms` on `nanocode`.
   - Selective `nanorust test` via zero-link lazy copy-and-patch JIT + reached-code-hash test selection: `< 50 ms`.
2. **Zero-rustc cold debug builds:**
   - `<= 10 s` on `nanocode` (`>= 10x` LLVM) and `10-30x` faster than LLVM across all 8 corpus repos.
   - Grow `crates/syntax` + `crates/front` into a full cold front end with a single work-stealing `Need`-parking scheduler, eliminating `rustc` on workspace and pure-Rust crates first and scaling to zero `rustc` anywhere.
3. **Cold release builds + premapped dependency bundles:**
   - `<= 15-20 s` on `nanocode` (`8-10x` LLVM) and `5-10x` faster than LLVM across all 8 corpus repos.
   - Content-addressed item-grain store (interface, layout, code, deep hashes), global cross-crate monomorphization deduplication, and premapped optimized dependency images.
4. **Generated-code release runtime (match or beat LLVM `-O3`):**
   - **`<= 1.00x` geomean** vs LLVM `-O3` across all corpus simulator specs (`<= 1.05x` worst-case spec), with 100% deterministic stdout hash match.
   - Driven by cross-CGU/cross-crate thin-LTO (`crates/lto`), SSA optimization (`crates/opt`: SROA, GVN, LICM, unrolling, vectorization, devirt, escape analysis), register allocation (live-range splitting, coalescing), and tight x86_64/aarch64 lowering.
5. **No-op, comment edit, fresh worktree, and parallel linker:**
   - No-op build `< 5 ms` everywhere (met: 1-5ms across all 7 measured repos).
   - Comment-only edit `< 10 ms` everywhere (met: 1-6ms across all 7 measured repos).
   - Fresh worktree (warm store) `< 100 ms` everywhere (met on 6/7 repos at 1-7ms; `nanocode` at 310ms).
   - `nanorust-ld` incremental patch `< 5 ms` (met: 1.65ms / 4.00ms) and parallel cold link `< 150 ms` on 660 MB `nanocode-sim`, plus binary size parity with LLVM (eliminate 3-5x release bloat via `--gc-sections`, ICF, and debug/symbol stripping).
6. **Completeness, zero fallbacks, self-hosting, and aarch64:**
   - **0 LLVM fallbacks** across all **8/8 corpus repos** (met on 7/7 public repos in debug and release; `nanofactory` private).
   - `nanorust` builds and tests itself on x86_64 Linux and aarch64 with 100% canary coverage.

## Measurement Integrity Rules

1. **Every attempted row counts:** errors, timeouts, refusals, OOMs, and LLVM fallbacks stay in the denominator and are reported explicitly.
2. **Never mix scoring and optimization changes:** changes to `bin/nanorust-bench`, `bench/corpus.txt`, or scoring logic land in separate commits with explicit impact notes.
3. **Full cell reruns only:** never rerun only failed rows and stitch them into an earlier run.
4. **Same-run arm comparisons:** LLVM, Forge, and nanorust arms are measured together on the same repos, reps, and machine; partial runs are labeled partial.
5. **No benchmark-specific hacks:** all optimizations are general compiler/build improvements.

## Live Scoreboard

Last measured at `297c32a` on 96-core `c7i.metal-24xl` x86_64 Linux
(`jobs=default (96)`, `--runs 3` median across all 7 public repos; `nanofactory`
was not attempted due to private repository access). All three arms (LLVM,
Forge, nanorust) were measured together on the same commit and box: `nanoversion`
and `nanocode` in the primary pass, and `harnesslang`, `nanoevolve`,
`nanograde`, `libkrun`, and `libnanocode` in an immediate follow-up pass on the
same box with `--work` outside the `nanorust` workspace (avoiding the default
`target/nanorust-bench` workspace-membership collision). **Zero nanorust build
failures across all 7/7 repos; zero nanorust LLVM fallbacks across all 6 repos
with captured fallback lines (`libnanocode` fallback tail truncated in log).**
Self-hosting built `28/29` workspace crates natively in `215.9 s` (1 LLVM
fallback in `nanorust_jit` on inline asm `fs:0`). `SWEEP_SEEDS=100 ./scripts/check`
had 0 simulation failures and caught `107/111` canaries (4 aarch64-only `Native`
canaries skipped on the box because `aarch64-linux-gnu-gcc` was not installed).

### Build Wall-Clock & Artifact Sizes (`297c32a`, 7/8 repos attempted, `--runs 3`)

Format: `LLVM / Forge / nanorust`. Note: debug body edit regressed at `297c32a`
because `fastpath::try_live_patch` fell through to full direct rebuilds when
`CARGO_INCREMENTAL` was unset (tracked and targeted for immediate fix).

| Repo | Cold debug | Cold release | No-op | Body edit | Comment edit | Fresh worktree | Rel size (LLVM / nanorust) |
| --- | --- | --- | --- | --- | --- | --- | --- |
| `harnesslang` | 11.55s / 4.76s / **4.10s** | 19.23s / 6.70s / **6.02s** | 35ms / 15ms / **1ms** | 324ms / 382ms / 155ms | 212ms / 297ms / **1ms** | 11.44s / 761ms / **2ms** | 45.5 / 15.8 MiB |
| `nanoevolve` | 4.53s / 2.89s / 3.26s | 7.23s / 3.52s / 3.78s | 29ms / 17ms / **1ms** | 188ms / 234ms / 119ms | 117ms / 152ms / **1ms** | 4.51s / 354ms / **1ms** | 14.3 / **4.1 MiB** |
| `nanograde` | 14.84s / 9.36s^1 / **7.05s** | 22.99s / 11.91s^1 / **9.31s** | 86ms / 69ms / **2ms** | 723ms / 1.27s / 463ms | 533ms / 706ms / **1ms** | 14.75s / 1.57s / **3ms** | 2.3 / 2.6 MiB |
| `nanoversion` | 3.24s / 1.58s / 2.04s | 5.89s / 2.55s / 2.62s | 36ms / 16ms / **1ms** | 941ms / 1.87s / 1.04s | 541ms / 635ms / **1ms** | 3.20s / 224ms / **2ms** | 63.9 / **11.6 MiB** |
| `libnanocode` | 26.39s / 25.21s / **14.50s** | 173.53s / 37.84s / **28.92s** | 137ms / 127ms / **3ms** | 1.87s / 4.57s / 5.01s | 1.46s / 3.89s / **2ms** | 26.41s / 15.06s / **8ms** | 92.0 / 207.8 MiB |
| `nanocode` | 106.46s / 118.71s^2 / **87.21s**^3 | 145.72s / 125.33s^2 / **92.49s**^3 | 247ms / 309ms / **4ms** | 8.78s / 41.18s / 6.84s | 8.23s / 10.55s / **6ms** | 99.58s / 58.90s / 306ms | 627.3 / 1729.0 MiB |
| `libkrun` | 9.23s / 6.60s / 6.90s^4 | 10.32s / 9.44s / **7.28s**^4 | 78ms / 67ms / **2ms** | 600ms / 1.54s / 536ms | 577ms / 1.13s / **2ms** | 9.21s / 4.21s / **5ms** | 1.2 / **0.8 MiB** |
| `nanofactory` | not attempted (private repo) | — | — | — | — | — | — |
| **North-Star** | **`<=10s` nanocode (`10-30x` LLVM)** | **`<=15-20s` nanocode (`5-10x` LLVM)** | **`<5ms` everywhere** | **`<25ms` body / `<100ms` any edit** | **`<10ms` everywhere** | **`<100ms` everywhere** | **LLVM parity** |

1. `nanograde`: Forge had `2` LLVM fallbacks in both debug and release; nanorust had `fallbacks=0` (`61` nanorust / `1` llvm).
2. `nanocode`: Forge had `2` fallbacks in debug and `3` fallbacks in release.
3. `nanocode`: nanorust had `fallbacks=0` in both debug (`198` nanorust / `0` llvm) and release (`226` nanorust / `0` llvm); stripped `nanocode-sim` release size is `375 MiB` vs LLVM `206 MiB` (`.text` `276.8 vs 123.5 MiB`, `.gcc_except_table` `30.8 vs 10.8 MiB`; `.rodata`/`.eh_frame`/`.rela.dyn` are already `<= LLVM`).
4. `libkrun`: nanorust had `fallbacks=0` in both debug (`196` nanorust / `4` llvm) and release (`202` nanorust / `4` llvm).

### Component Speed-of-Light Bounds (`nanocode`)

Note: `a6d81b3` ran with `--jobs 32`; `297c32a` ran with `jobs=default (96)`
(faster wall clock, higher summed per-process component time under 96-way contention).

| Component | Baseline (`16acc49`) | Previous (`a6d81b3`, j=32) | Current (`297c32a`, j=96) | Target / Bound | Status |
| --- | ---: | ---: | ---: | ---: | --- |
| `nanocode` cold-dbg `rustc-queries` | 26.23 s | 11.80 s | 11.79 s | 30 ms | bypass via own front end |
| `nanocode` cold-dbg `lowering` | 40.31 s | 30.06 s | 31.65 s | 383 ms | cross-crate mono dedup + front |
| `nanocode` cold-dbg `codegen` | 48.13 s | 35.18 s | 62.27 s | 717 ms | template/fncache + codegen speedup |
| `nanocode` cold-rel `codegen` | 139.59 s | 140.35 s | 202.56 s | 1.58 s | regalloc/lower speedup + premapped deps |
| `nanocode` cold-rel `optimize` | — | — | 2.10 s | — | fast |
| `nanocode` cold-dbg / rel `link` | — | — | 2.05 s / 1.33 s | `<150 ms` | parallelize cold link |
| `nanocode` worktree `worktree` | 38.55 s | 304.6 ms | 252 ms | `<100 ms` | cut 12k-input check & restore |
| `nanocode` comment `journal` | — | 5.08 ms | **6 ms** (total) | `<10 ms` | target met everywhere |
| `nanocode` rel binary size (15 bins) | — | 1882.2 MiB | 1729.0 MiB | 627.3 MiB (LLVM) | `--gc-sections` + ICF + code density |

### Generated-Code Release Runtime (`nanorust-bench runtime`, `297c32a`, median of 3 runs)

All three arms (LLVM `-O3`, Forge, nanorust) measured together on the same box
and commit. All 6/6 nanorust specs match LLVM `-O3` stdout FNV-1a hash
(`hash_match = yes`). 6-spec geomean: `1.466x` (`16acc49`) -> `1.320x`
(`f03118a`) -> `1.242x` (`01bb2f1`) -> `1.177x` (`d522991`) -> `1.163x`
(`a6d81b3`) -> **`1.151x`** (`297c32a`). Target: **`<= 1.00x` geomean**
(`<= 1.05x` worst-case spec).

| Repo | Spec | LLVM `-O3` | Forge | nanorust | nanorust / LLVM | `<= 1.05x` | Hash match |
| --- | --- | ---: | ---: | ---: | ---: | --- | --- |
| `harnesslang` | `hl sim --target cloudflare --seeds 0..200 examples/agent.hl` | 1223.7 ms | 1193.2 ms (0.98x) | **1355.7 ms** | 1.11x | FAIL | yes |
| `nanograde` | `nanograde-sim --seeds 64` | 3684.4 ms | 3488.8 ms (0.95x) | **4064.3 ms** | 1.10x | FAIL | yes |
| `nanoversion` | `nanoversion-sim --seeds 0..32` | 17996.8 ms | 23491.1 ms (1.31x) | **21429.0 ms** | 1.19x | FAIL | yes |
| `nanocode` | `nanocode-sim --seeds 0..16` | 954.8 ms | 998.9 ms (1.05x) | **1161.6 ms** | 1.22x | FAIL | yes |
| `nanocode` | `nanocode-sim --scenario turns --seeds 0..16` | 14.8 ms | 16.1 ms (1.09x) | **19.4 ms** | 1.31x | FAIL | yes |
| `nanocode` | `nanocode-sim --scenario executor --seeds 0..16` | 2992.9 ms | 3003.0 ms (1.00x) | **3003.0 ms** | **1.00x** | **PASS** | yes |

### JIT Microbenchmarks (`nanorust-jit bench`, `297c32a`)

| Benchmark | Measured (`297c32a`) | Detail |
| --- | ---: | --- |
| Cold lazy start (200 fns) | **19.02x** faster than AOT | `711.3 us` JIT vs `13.53 ms` AOT |
| Live hot-patch (100 patches) | **3.4 us** p50 | p95 `4.9 us` |
| Tier-up (template -> opt, 5M iters) | **5.91x** runtime speedup | auto background tier-up `5.84x` |
| In-memory ELF `.o` loader (200 fns) | **84.68x** faster than `cc` | `142.5 us` vs `12.07 ms` `cc` |
| Zero-link selective JIT test | **0.51 ms** vs `60.2 ms` | `rustc_std` test (`118x`); CLI unchanged `0.69 ms`, one test edited `3.99 ms` |

### Active Parallel Lanes

| Lane | Write Scope | Objective |
| --- | --- | --- |
| `front-cold-compiler` | `crates/front/**`, `crates/resolve/**`, `crates/syntax/**`, `bin/nanorust-front/**` | Cover edited bodies in `nanocode`, `libnanocode`, `libkrun`, and `nanoversion` (`<25ms` zero-rustc edit); expand zero-rustc `compile-crate` (dyn traits, closures, macros, iterators, extern crate metadata) |
| `jit-dev-runner` | `crates/jit/**`, `crates/template/**`, `bin/nanorust-jit/**` | End-to-end zero-link selective JIT test runner (load `.o`/`.nrm`/IR, reached-code-hash test selection, `<50ms` loop); template-tier code quality & differential JIT verification |
| `beat-llvm-opt-lto` | `crates/lto/**`, `crates/opt/**` | Push runtime geomean `1.163x -> <=1.05x` toward `<=1.00x` LLVM `-O3` (loop unrolling/peeling, SIMD auto-vectorization, DSE/load-forwarding, jump threading, TCO, cross-CGU thin-LTO); cut `optimize` wall-clock 3-5x |
| `x86_64-regalloc-simd` | `crates/codegen/**`, `crates/x86_64/**`, `crates/backend/**` | Live-range splitting around loops, move coalescing, shrink-wrapping, hot/cold block layout, vectorized memcpy/memset/memcmp, bit-ops & `cmov`; cut `nanocode` cold-rel `codegen` (`140s -> <50s`) |
| `cold-driver-item-store` | `bin/nanorust/**`, `crates/fncache/**`, `crates/export/**`, `crates/rustc_codegen_nanorust/**` | Cut `nanocode` (`418ms`) & `libkrun` (`530ms`) edit to `<25ms`, `nanocode` worktree (`310ms -> <50ms`); eliminate debug `optimize` overhead, cross-crate mono dedup, premapped dep bundles & cold-crate front dispatch |
| `parallel-linker-aarch64` | `crates/link/**`, `bin/nanorust-ld/**`, `crates/object/**`, `crates/aarch64/**` | Eliminate 3-5x release binary bloat (`--gc-sections`, ICF, `--strip-all`/`--strip-debug`, compact `.eh_frame`), `cdylib` live-patch for `libkrun`, `<150ms` parallel cold link, `aarch64` parity & self-hosting |

## Architecture Principles

1. **Std-only workspace:** zero third-party crate dependencies (only `crates/rustc_codegen_nanorust` links `rustc_private`).
2. **Deterministic output:** every byte of emitted objects, linked binaries, and cache artifacts is independent of thread count, scheduling order, wall clock, and checkout path.
3. **Simulation-first verification:** `bin/nanorust-sim` is the sole test suite; every bug class carries an armed canary that must fail differential checks when enabled.
4. **Measure on head:** every performance change reports before/after wall-clock numbers measured on the same rows and build against current head and the arithmetic speed-of-light bound.

## Verification & Benchmarking Commands

- Full repo check: `scripts/check` (format, clippy `-D warnings`, release build, `nanorust-sim` sweep, and canaries).
- Corpus build benchmark: `target/release/nanorust-bench build --corpus bench/corpus.txt --corpus-root /home/ubuntu/corpus --jobs 32 --markdown`
- Corpus runtime benchmark: `target/release/nanorust-bench runtime --corpus bench/corpus.txt --corpus-root /home/ubuntu/corpus --jobs 32 --runs 3`
- Component bounds: `target/release/nanorust-bench backend --ir <dir>`
