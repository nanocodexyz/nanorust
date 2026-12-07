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
   - No-op build `< 5 ms` everywhere (currently 1-4ms across all 7 measured repos).
   - Comment-only edit `< 10 ms` everywhere (currently 1-3ms on 5 repos, 35ms on `nanocode`, 441ms on `libkrun`).
   - Fresh worktree (warm store) `< 100 ms` everywhere (currently 2-7ms on 5 repos, 370ms on `nanocode`, 4.48s on `libkrun`).
   - `nanorust-ld` incremental patch `< 5 ms` (currently 1.65ms / 4.00ms) and parallel cold link `< 150 ms` on 660 MB `nanocode-sim`.
6. **Completeness, zero fallbacks, self-hosting, and aarch64:**
   - **0 LLVM fallbacks** across all **8/8 corpus repos** (including `libkrun` and `nanofactory`, and eliminating the 2 `toml_edit` regalloc fallbacks in `libnanocode` debug and the `libnanocode` release IR validation failure).
   - `nanorust` builds and tests itself on x86_64 Linux and aarch64 with 100% canary coverage.

## Measurement Integrity Rules

1. **Every attempted row counts:** errors, timeouts, refusals, OOMs, and LLVM fallbacks stay in the denominator and are reported explicitly.
2. **Never mix scoring and optimization changes:** changes to `bin/nanorust-bench`, `bench/corpus.txt`, or scoring logic land in separate commits with explicit impact notes.
3. **Full cell reruns only:** never rerun only failed rows and stitch them into an earlier run.
4. **Same-run arm comparisons:** LLVM, Forge, and nanorust arms are measured together on the same repos, reps, and machine; partial runs are labeled partial.
5. **No benchmark-specific hacks:** all optimizations are general compiler/build improvements.

## Live Scoreboard

Last measured at `d522991` on 96-core `c7i.metal-24xl` x86_64 Linux (`--jobs 32`,
`--runs 2` on small repos, `--runs 1` on heavy repos and `libkrun`, `--runs 3`
median on runtime sims). All three arms (LLVM, Forge, nanorust) were measured
together in the same run on the same box across 7/8 corpus repos (`nanofactory`
was not attempted due to private repository access).

### Build Wall-Clock vs Speed-of-Light Bounds (`d522991`, 7/8 repos attempted)

Format: `LLVM / Forge / nanorust (arithmetic bound)`.

| Repo | Cold debug | Cold release | No-op | Body edit | Comment edit | Fresh worktree |
| --- | --- | --- | --- | --- | --- | --- |
| `harnesslang` | 11.55s / 6.65s / **4.13s** (6.78s) | 19.28s / 9.31s / **5.38s** (7.63s) | 34ms / 15ms / **1ms** (76us) | 325ms / 389ms / **11ms** (50ms) | 215ms / 292ms / **2ms** (76us) | 11.60s / 757ms / **3ms** (3us) |
| `nanoevolve` | 4.53s / 3.65s / **3.51s** (1.28s) | 7.24s / 4.24s / **3.96s** (1.30s) | 29ms / 16ms / **1ms** (7us) | 190ms / 228ms / **5ms** (50ms) | 116ms / 149ms / **1ms** (7us) | 4.53s / 353ms / **2ms** (2us) |
| `nanograde` | 14.84s / 12.63s / **7.29s** (4.53s) | 22.96s / 14.95s / **9.20s** (5.45s) | 88ms / 68ms / **1ms** (5us) | 714ms / 1.47s / **14ms** (50ms) | 530ms / 688ms / **1ms** (5us) | 14.76s / 1.54s / **3ms** (3us) |
| `nanoversion` | 3.19s / 1.81s / 2.03s (640ms) | 5.89s / 2.77s / **2.57s** (670ms) | 36ms / 16ms / **1ms** (53us) | 945ms / 2.29s / **40ms** (50ms) | 539ms / 618ms / **1ms** (53us) | 3.16s / 223ms / **3ms** (14us) |
| `libnanocode` | 26.40s / 24.98s / 16.94s^1 (4.94s) | 173.08s / 39.44s / **FAIL 1/1**^2 (27.15s) | 139ms / 128ms / **3ms** (293us) | 1.90s / 4.96s / **53ms** (50ms) | 1.49s / 3.82s / **3ms** (293us) | 26.35s / 23.91s / **7ms** (5us) |
| `nanocode` | 113.00s / FAIL^3 / **90.63s** (33.30s) | 150.11s / FAIL^3 / **94.97s** (30.70s) | 238ms / - / **4ms** (2.31ms) | 8.89s / - / 464ms (50ms) | 8.32s / - / 35ms (2.31ms) | 99.90s / - / 370ms (43us) |
| `libkrun` | 9.22s / 8.07s / 9.06s^4 (1.92s) | 10.76s / 9.59s / **9.23s**^4 (2.24s) | 82ms / 68ms / **2ms** (102us) | 616ms / 1.76s / 502ms (50ms) | 582ms / 1.13s / 441ms (102us) | 9.21s / 4.76s / 4.48s (5us) |
| `nanofactory` | not attempted (private repo) | — | — | — | — | — |
| **North-Star** | **`<=10s` nanocode (`10-30x` LLVM)** | **`<=15-20s` nanocode (`5-10x` LLVM)** | **`<5ms` everywhere** | **`<25ms` body / `<100ms` any edit** | **`<10ms` everywhere** | **`<100ms` everywhere** |

1. `libnanocode` debug: `fallbacks=2` (`toml_edit` backend panic in `crates/codegen/src/regalloc.rs:394`: `vreg v62 is used without a definition on some path`), `nanorust_units=94`, `llvm_units=0`.
2. `libnanocode` release: failed at 27.15s on leaf crate `libnanocode` (`error: invalid IR: f8811 inst134: TypeMismatch { value: Value(9), expected: Ptr, found: I64 }`).
3. Forge failed `nanocode` debug/release build (`SIMD intrinsic simd_funnel_shr is not supported`).
4. `libkrun`: `fallbacks=0`, `nanorust_units=196/202`, `llvm_units=4` (build-script/proc-macro units).

### Component Speed-of-Light Bounds (`nanocode`)

| Component | Baseline (`16acc49`) | Previous (`01bb2f1`) | Current (`d522991`) | Speed-of-Light Bound | Gap | Status |
| --- | ---: | ---: | ---: | ---: | ---: | --- |
| `nanocode` cold-dbg `rustc-queries` | 26.23 s | 11.52 s | 12.15 s | 30 ms | 405x | bypass via own front end |
| `nanocode` cold-dbg `lowering` | 40.31 s | 29.87 s | 30.36 s | 383 ms | 79x | cross-crate mono dedup + front |
| `nanocode` cold-dbg `codegen` | 48.13 s | 35.41 s | 34.76 s | 717 ms | 48x | template/fncache dedup |
| `nanocode` cold-rel `codegen` | 139.59 s | 124.73 s | 129.49 s | 1.58 s | 82x | premapped dep images + LTO |
| `nanocode` worktree `worktree` | 38.55 s | 142 ms | 364 ms | 5.6 ms | 65x | regression vs `01bb2f1` — fix |
| `nanocode` comment `journal` | — | 6 ms | 33.9 ms | 0.76 ms | 45x | regression vs `01bb2f1` — fix |
| `nanocode-sim` (660 MB) `nanorust-ld` patch | 9.48 ms | **4.00 ms** | — | ~1.5 ms | 2.7x | target `<5ms` met |
| `nanocode-sim` (660 MB) `nanorust-ld` cold link | 639.2 ms | 486.1 ms | — | ~150 ms | 3.2x | target `<150ms` |

### Generated-Code Release Runtime (`nanorust-bench runtime`, `d522991`, median of 3 runs)

All three arms (LLVM `-O3`, Forge, nanorust) measured in the same `bench-w4`
run. All 6/6 nanorust specs match LLVM `-O3` stdout FNV-1a hash (`hash_match = yes`).
6-spec geomean: `1.466x` (`16acc49`) -> `1.320x` (`f03118a`) -> `1.242x` (`01bb2f1`) -> **`1.177x`** (`d522991`).
Target: **`<= 1.00x` geomean** (`<= 1.05x` worst-case spec).

| Repo | Spec | LLVM `-O3` | Forge | nanorust | nanorust / LLVM | `<= 1.05x` | Hash match |
| --- | --- | ---: | ---: | ---: | ---: | --- | --- |
| `harnesslang` | `hl sim --target cloudflare --seeds 0..200 examples/agent.hl` | 1224.0 ms | 1207.5 ms | **1377.2 ms** | 1.13x | FAIL | yes |
| `nanograde` | `nanograde-sim --seeds 64` | 3663.1 ms | 3498.0 ms | **4112.0 ms** | 1.12x | FAIL | yes |
| `nanoversion` | `nanoversion-sim --seeds 0..32` | 18028.1 ms | 23350.9 ms | **21866.8 ms** | 1.21x | FAIL | yes |
| `nanocode` | `nanocode-sim --seeds 0..16` | 958.7 ms | build_failed* | **1186.8 ms** | 1.24x | FAIL | yes |
| `nanocode` | `nanocode-sim --scenario turns --seeds 0..16` | 15.2 ms | build_failed* | **21.4 ms** | 1.41x | FAIL | yes |
| `nanocode` | `nanocode-sim --scenario executor --seeds 0..16` | 3003.1 ms | build_failed* | **3003.9 ms** | **1.00x** | **PASS** | yes |

*Forge failed `nanocode` release runtime build on `graviola` inline assembly.

### JIT Microbenchmarks (`nanorust-jit bench`, `d522991`)

| Benchmark | Measured (`d522991`) | Detail |
| --- | ---: | --- |
| Cold lazy start (200 fns) | **19.90x** faster than AOT | `751.2 us` JIT (6/201 compiled) vs `14.95 ms` AOT |
| Live hot-patch (100 patches) | **3.6 us** p50 | min `3.2 us`, p95 `4.5 us`, p99 `45.8 us` |
| Tier-up (template -> opt, 5M iters) | **5.26x** runtime speedup | `16.67 ms` -> `3.17 ms` (`214.0 us` tier-up compile) |

### Active Parallel Lanes

| Lane | Write Scope | Objective |
| --- | --- | --- |
| `front-cold-compiler` | `crates/front/**`, `crates/resolve/**`, `crates/syntax/**`, `bin/nanorust-front/**` | Cover `nanocode` edited function in `nanorust-front` (`<25ms` edit), add closure checking/lowering + generic derive synthesis + extern/core MIR loading for zero-rustc `compile-crate` |
| `jit-dev-runner` | `crates/jit/**`, `crates/template/**`, `bin/nanorust-jit/**` | Automatic heat-counter background tier-up worker, close remaining V128/atomic stencils, direct `.nrx`/`.nrm`/ELF `.o` loading for zero-link `nanorust test` |
| `beat-llvm-opt-lto` | `crates/lto/**`, `crates/opt/**` | Fix P0 `libnanocode` release IR `TypeMismatch` (`Ptr` vs `I64`); cross-CGU `ThinLocal` tuning, cross-merge GVN load forwarding, unrolling & auto-vectorization toward `<=1.00x` LLVM `-O3`; cut `optimize` compile time |
| `x86_64-regalloc-simd` | `crates/codegen/**`, `crates/x86_64/**`, `crates/backend/**` | Fix P0 `toml_edit` debug regalloc panic (`vreg used without def`, 0 fallbacks across 7/7 repos); 16-byte loop alignment, canonical `Iadd` store-to-load forwarding, live-range splitting |
| `cold-driver-item-store` | `bin/nanorust/**`, `crates/fncache/**`, `crates/export/**`, `crates/rustc_codegen_nanorust/**` | Fix `nanocode` worktree (`370ms`) & comment (`35ms`) regression vs `01bb2f1`; `libkrun` cdylib/comment/worktree fastpaths; `nanocode` edit `<25ms` & cold-crate front dispatch + premapped dep bundles |
| `parallel-linker-aarch64` | `crates/link/**`, `bin/nanorust-ld/**`, `crates/object/**`, `crates/aarch64/**` | Parallel `nanorust-ld` cold link `<150ms` on 660 MB `nanocode-sim`, `cdylib` (`.so`) live-patching for `libkrun`, `aarch64` hot-loop & NEON parity |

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

