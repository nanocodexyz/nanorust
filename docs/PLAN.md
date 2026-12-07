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
   - No-op build `< 5 ms` everywhere (currently 1-4ms).
   - Comment-only edit `< 10 ms` everywhere (currently 1-6ms).
   - Fresh worktree (warm store) `< 100 ms` everywhere (`nanocode` currently 148ms; all others 2-7ms).
   - `nanorust-ld` incremental patch `< 5 ms` (currently 1.65ms / 4.00ms) and parallel cold link `< 150 ms` on 660 MB `nanocode-sim` (currently 486ms).
6. **Completeness, zero fallbacks, self-hosting, and aarch64:**
   - **0 LLVM fallbacks** across all **8/8 corpus repos** (including `libkrun` and `nanofactory`, and eliminating the 2 remaining `libnanocode` debug SIMD/V128 fallbacks).
   - `nanorust` builds and tests itself on x86_64 Linux and aarch64 with 100% canary coverage.

## Measurement Integrity Rules

1. **Every attempted row counts:** errors, timeouts, refusals, OOMs, and LLVM fallbacks stay in the denominator and are reported explicitly.
2. **Never mix scoring and optimization changes:** changes to `bin/nanorust-bench`, `bench/corpus.txt`, or scoring logic land in separate commits with explicit impact notes.
3. **Full cell reruns only:** never rerun only failed rows and stitch them into an earlier run.
4. **Same-run arm comparisons:** LLVM, Forge, and nanorust arms are measured together on the same repos, reps, and machine; partial runs are labeled partial.
5. **No benchmark-specific hacks:** all optimizations are general compiler/build improvements.

## Live Scoreboard

Last measured at `01bb2f1` on 96-core `c7i.metal-24xl` x86_64 Linux (`--jobs 32`,
`--runs 2` on small repos, `--runs 1` on heavy repos, `--runs 3` median on
runtime sims).

> **Integrity note on `01bb2f1` table:** covers 6/8 corpus repos (`libkrun` and
> `nanofactory` were not attempted due to missing `libclang`/`musl` and
> `clang`/private repo setup). On heavy repos (`libnanocode`, `nanocode`), the
> `01bb2f1` nanorust build rows were compared against same-box LLVM/Forge rows
> from the earlier `bench-w1` run rather than re-running LLVM/Forge in the same
> `bench-w3` invocation. All subsequent milestone tables will run all three arms
> together in one invocation and report all 8/8 corpus repos explicitly.

### Build Wall-Clock vs Speed-of-Light Bounds (`01bb2f1`, 6/8 repos)

Format: `LLVM / Forge / nanorust (arithmetic bound)`.

| Repo | Cold debug | Cold release | No-op | Body edit | Comment edit | Fresh worktree |
| --- | --- | --- | --- | --- | --- | --- |
| `harnesslang` | 11.44s / 6.68s / 4.15s (6.70s) | 19.27s / 9.34s / 4.76s (7.61s) | 34ms / 15ms / **1ms** (75us) | 312ms / 388ms / **14ms** (50ms) | 200ms / 288ms / **2ms** (75us) | 11.55s / 778ms / **3ms** (2us) |
| `nanoevolve` | 4.50s / 3.64s / 3.24s (1.25s) | 7.22s / 4.32s / 3.49s (1.29s) | 28ms / 16ms / **1ms** (7us) | 180ms / 228ms / **8ms** (50ms) | 114ms / 146ms / **1ms** (7us) | 4.54s / 354ms / **2ms** (1us) |
| `nanograde` | 14.88s / 12.63s / 7.03s (4.53s) | 23.00s / 15.46s / 8.40s (5.49s) | 87ms / 68ms / **1ms** (5us) | 708ms / 1.48s / **18ms** (50ms) | 522ms / 696ms / **1ms** (5us) | 14.80s / 1.58s / **3ms** (1us) |
| `nanoversion` | 3.16s / 1.85s / 2.03s (630ms) | 5.87s / 2.76s / 2.22s (670ms) | 37ms / 16ms / **1ms** (52us) | 923ms / 2.22s / 1.02s (50ms) | 531ms / 607ms / **1ms** (52us) | 3.15s / 228ms / **2ms** (8us) |
| `libnanocode`* | 26.31s / 25.00s / 16.18s (4.81s) | 173.26s / 39.32s / 28.54s (4.39s) | 149ms / 126ms / **3ms** (292us) | 1.93s / 4.98s / 61ms (50ms) | 1.53s / 3.61s / **3ms** (292us) | 26.35s / 23.65s / **7ms** (3us) |
| `nanocode`* | 111.09s / 134.92s / 89.85s (32.82s) | 149.77s / 160.59s / 92.38s (30.17s) | 229ms / 217ms / **4ms** (2.3ms) | 8.77s / 45.44s / 367ms (50ms) | 8.21s / 10.62s / **6ms** (2.3ms) | 98.86s / 63.54s / 148ms (21us) |
| `libkrun` | not attempted (missing libclang/musl) | — | — | — | — | — |
| `nanofactory` | not attempted (missing clang/access) | — | — | — | — | — |
| **North-Star** | **`<=10s` nanocode (`10-30x` LLVM)** | **`<=15-20s` nanocode (`5-10x` LLVM)** | **`<5ms` everywhere** | **`<25ms` body / `<100ms` any edit** | **`<10ms` everywhere** | **`<100ms` everywhere** |

*LLVM/Forge columns on `libnanocode` and `nanocode` from earlier same-box `bench-w1` reference run; nanorust column measured at `01bb2f1`.

### Component Speed-of-Light Bounds (`nanocode`)

| Component | Baseline (`16acc49`) | Current (`01bb2f1`) | Speed-of-Light Bound | Gap | Status |
| --- | ---: | ---: | ---: | ---: | --- |
| `nanocode` cold-dbg `rustc-queries` | 26.23 s | 11.52 s | 30 ms | 380.2x | bypass via own front end |
| `nanocode` cold-dbg `lowering` | 40.31 s | 29.87 s | 383 ms | 78.0x | cross-crate mono dedup + front |
| `nanocode` cold-dbg `codegen` | 48.13 s | 35.41 s | 717 ms | 49.4x | template/fncache dedup |
| `nanocode` cold-rel `codegen` | 139.59 s | 124.73 s | 1.58 s | 79.1x | premapped dep images + LTO |
| `nanocode` worktree `worktree` | 38.55 s | 142 ms | 5.6 ms | 25.3x | target `<100ms` (toward `<50ms`) |
| `nanocode-sim` (660 MB) `nanorust-ld` patch | 9.48 ms | **4.00 ms** | ~1.5 ms | 2.7x | target `<5ms` met |
| `nanocode-sim` (660 MB) `nanorust-ld` cold link | 639.2 ms | 486.1 ms | ~150 ms | 3.2x | target `<150ms` |
| `nanoversion-sim` (12.8 MB) `nanorust-ld` patch | 3.83 ms | **1.65 ms** | ~0.5 ms | 3.3x | target `<5ms` met |
| `nanoversion-sim` (12.8 MB) `nanorust-ld` cold link | 30.72 ms | 21.89 ms | ~8 ms | 2.7x | parallelizing |

### Generated-Code Release Runtime (`nanorust-bench runtime`, `01bb2f1`, median of 3 runs)

All three arms (LLVM `-O3`, Forge, nanorust) measured in the same `bench-w3`
run. All 6/6 specs match LLVM `-O3` stdout FNV-1a hash (`hash_match = yes`).
4-repo geomean: `1.466x` (`16acc49`) -> `1.320x` (`f03118a`) -> `1.242x` (`01bb2f1`).
Target: **`<= 1.00x` geomean** (`<= 1.05x` worst-case spec).

| Repo | Spec | LLVM `-O3` | Forge | nanorust | nanorust / LLVM | `<= 1.05x` | Hash match |
| --- | --- | ---: | ---: | ---: | ---: | --- | --- |
| `harnesslang` | `hl sim --target cloudflare --seeds 0..200 examples/agent.hl` | 1227.6 ms | 1208.5 ms | 1457.4 ms | 1.19x | FAIL | yes |
| `nanograde` | `nanograde-sim --seeds 64` | 3677.5 ms | 3537.0 ms | 4540.2 ms | 1.23x | FAIL | yes |
| `nanoversion` | `nanoversion-sim --seeds 0..32` | 17976.3 ms | 23840.9 ms | 23105.7 ms | 1.29x | FAIL | yes |
| `nanocode` | `nanocode-sim --seeds 0..16` | 956.3 ms | 987.6 ms | 1206.9 ms | 1.26x | FAIL | yes |
| `nanocode` | `nanocode-sim --scenario turns --seeds 0..16` | 15.6 ms | 17.0 ms | 22.2 ms | 1.42x | FAIL | yes |
| `nanocode` | `nanocode-sim --scenario executor --seeds 0..16` | 2994.0 ms | 2994.6 ms | 3004.0 ms | **1.00x** | **PASS** | yes |

### Active Parallel Lanes

| Lane | Write Scope | Objective |
| --- | --- | --- |
| `front-cold-compiler` | `crates/front/**`, `crates/resolve/**`, `crates/syntax/**`, `bin/nanorust-front/**` | Fix `nanoversion` cross-binary `Cs<crate>` suffix mismatch; extend front end beyond body-only edits; build whole-crate cold compilation (`compile-crate`) without `rustc` |
| `jit-dev-runner` | `crates/jit/**`, `crates/template/**` | Build zero-link std-only lazy copy-and-patch JIT engine with RW->RX arena, per-function slot trampolines, `<1ms` hot-patching, and background tier-up to optimizing backend |
| `beat-llvm-opt-lto` | `crates/lto/**`, `crates/opt/**` | Cross-CGU/cross-crate thin-LTO inlining on stdlib/`Vec`/`BTreeMap` hot paths, SROA/GVN/LICM/unrolling/vectorization/devirt/escape analysis toward `<=1.00x` LLVM `-O3` |
| `x86_64-regalloc-simd` | `crates/codegen/**`, `crates/x86_64/**`, `crates/backend/**` | Eliminate remaining 2 `libnanocode` debug SIMD/V128 regalloc fallbacks; live-range splitting, register coalescing, LEA/fused memory operands, shrink-wrapping |
| `cold-driver-item-store` | `bin/nanorust/**`, `crates/fncache/**`, `crates/export/**`, `crates/rustc_codegen_nanorust/**` | Cut `nanocode` body edit `367ms -> <25ms` & worktree `148ms -> <50ms`; cross-crate monomorphization deduplication, premapped dep bundles, cold-crate front-end dispatch |
| `parallel-linker-aarch64` | `crates/link/**`, `bin/nanorust-ld/**`, `crates/object/**`, `crates/aarch64/**` | Parallelize `nanorust-ld` cold link (`486ms -> <150ms` on 660 MB `nanocode-sim`) and harden `aarch64` parity & SIMD coverage |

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

