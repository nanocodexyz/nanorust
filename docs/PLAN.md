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

Last measured at `a6d81b3` on 96-core `c7i.metal-24xl` x86_64 Linux (`--jobs 32`,
`--runs 2` on small repos, `--runs 1` on heavy repos and `libkrun`, `--runs 3`
median on runtime sims). All three arms (LLVM, Forge, nanorust) were measured
together in the same run on the same box across 7/8 corpus repos (`nanofactory`
was not attempted due to private repository access). **Zero nanorust failures
and zero LLVM fallbacks across all 7/7 repos in both debug and release.**

### Build Wall-Clock vs Speed-of-Light Bounds (`a6d81b3`, 7/8 repos attempted)

Format: `LLVM / Forge / nanorust (arithmetic bound)`.

| Repo | Cold debug | Cold release | No-op | Body edit | Comment edit | Fresh worktree |
| --- | --- | --- | --- | --- | --- | --- |
| `harnesslang` | 11.41s / 6.67s / **4.13s** (6.68s) | 19.18s / 9.26s / **5.91s** (7.59s) | 35ms / 14ms / **1ms** (78us) | 325ms / 388ms / **10ms** (50ms) | 213ms / 291ms / **1ms** (78us) | 11.53s / 757ms / **2ms** (3us) |
| `nanoevolve` | 4.50s / 3.63s / **3.63s** (1.25s) | 7.23s / 4.25s / **4.07s** (1.29s) | 29ms / 16ms / **1ms** (7us) | 185ms / 229ms / **6ms** (50ms) | 114ms / 146ms / **1ms** (7us) | 4.47s / 353ms / **1ms** (3us) |
| `nanograde` | 14.75s / 12.58s / **7.37s** (4.45s) | 23.00s / 14.87s / **9.52s** (5.45s) | 87ms / 65ms / **1ms** (5us) | 710ms / 1.46s / **15ms** (50ms) | 526ms / 689ms / **1ms** (5us) | 14.74s / 1.56s / **2ms** (3us) |
| `nanoversion` | 3.15s / 1.81s / 2.04s (640ms) | 5.88s / 2.76s / **2.58s** (670ms) | 37ms / 15ms / **1ms** (55us) | 940ms / 2.23s / **50ms** (50ms) | 542ms / 620ms / **1ms** (55us) | 3.22s / 223ms / **2ms** (13us) |
| `libnanocode` | 26.22s / 24.90s / **15.22s**^1 (4.79s) | 172.88s / 39.33s / **29.67s**^1 (4.38s) | 138ms / 125ms / **4ms** (300us) | 1.89s / 4.87s / **47ms** (50ms) | 1.48s / 3.70s / **2ms** (300us) | 26.24s / 23.84s / **7ms** (5us) |
| `nanocode` | 112.31s / FAIL^2 / **90.96s**^3 (33.22s) | 150.27s / FAIL^2 / **94.31s**^3 (30.45s) | 239ms / - / **5ms** (2.34ms) | 8.83s / - / 418ms (50ms) | 8.15s / - / **6ms** (2.34ms) | 100.11s / - / 310ms (43us) |
| `libkrun` | 9.19s / 8.02s / 9.32s^4 (1.92s) | 10.51s / 9.80s / **9.37s**^4 (2.28s) | 80ms / 67ms / **2ms** (102us) | 610ms / 1.75s / 530ms (50ms) | 580ms / 1.13s / **2ms** (102us) | 9.23s / 4.75s / **4ms** (5us) |
| `nanofactory` | not attempted (private repo) | — | — | — | — | — |
| **North-Star** | **`<=10s` nanocode (`10-30x` LLVM)** | **`<=15-20s` nanocode (`5-10x` LLVM)** | **`<5ms` everywhere** | **`<25ms` body / `<100ms` any edit** | **`<10ms` everywhere** | **`<100ms` everywhere** |

1. `libnanocode`: `fallbacks=0` in both debug (`297` nanorust / `4` llvm proc-macro/build-script) and release (`298` nanorust / `4` llvm); release is `5.83x` faster than LLVM `172.88s` and beats Forge `39.33s`.
2. Forge failed `nanocode` debug/release build (`SIMD intrinsic simd_funnel_shr is not supported`); subsequent `nanocode` Forge scenarios were skipped.
3. `nanocode`: `fallbacks=0` in both debug (`198` nanorust / `0` llvm) and release (`226` nanorust / `0` llvm).
4. `libkrun`: `fallbacks=0` in both debug (`196` nanorust / `4` llvm) and release (`202` nanorust / `4` llvm); comment edit dropped `441ms -> 2ms` (`220x`) and fresh worktree dropped `4.48s -> 4ms` (`1,120x`).

### Component Speed-of-Light Bounds (`nanocode`)

| Component | Baseline (`16acc49`) | Previous (`d522991`) | Current (`a6d81b3`) | Speed-of-Light Bound | Gap | Status |
| --- | ---: | ---: | ---: | ---: | ---: | --- |
| `nanocode` cold-dbg `rustc-queries` | 26.23 s | 12.15 s | 11.80 s | 30 ms | 393x | bypass via own front end |
| `nanocode` cold-dbg `lowering` | 40.31 s | 30.36 s | 30.06 s | 383 ms | 78x | cross-crate mono dedup + front |
| `nanocode` cold-dbg `codegen` | 48.13 s | 34.76 s | 35.18 s | 717 ms | 49x | template/fncache dedup |
| `nanocode` cold-rel `codegen` | 139.59 s | 129.49 s | 140.35 s | 1.58 s | 89x | regalloc/lower speedup + premapped deps |
| `nanocode` worktree `worktree` | 38.55 s | 364 ms | 304.6 ms | 5.6 ms | 54x | cut 12k-input check & 3 GiB restore |
| `nanocode` comment `journal` | — | 33.9 ms | **5.08 ms** | 0.76 ms | 6.7x | target `<10ms` met everywhere |
| `nanocode` rel binary size | — | — | 1882.2 MiB | 627.3 MiB (LLVM) | 3.0x | `--gc-sections` + ICF + strip |
| `nanocode-sim` (660 MB) `nanorust-ld` patch | 9.48 ms | 4.00 ms (`01bb2f1`) | — | ~1.5 ms | 2.7x | target `<5ms` met |
| `nanocode-sim` (660 MB) `nanorust-ld` cold link | 639.2 ms | 486.1 ms (`01bb2f1`) | — | ~150 ms | 3.2x | target `<150ms` |

### Generated-Code Release Runtime (`nanorust-bench runtime`, `a6d81b3`, median of 3 runs)

All three arms (LLVM `-O3`, Forge, nanorust) measured in the same run on the
same box. All 6/6 nanorust specs match LLVM `-O3` stdout FNV-1a hash
(`hash_match = yes`). 6-spec geomean: `1.466x` (`16acc49`) -> `1.320x`
(`f03118a`) -> `1.242x` (`01bb2f1`) -> `1.177x` (`d522991`) -> **`1.163x`**
(`a6d81b3`). Target: **`<= 1.00x` geomean** (`<= 1.05x` worst-case spec).

| Repo | Spec | LLVM `-O3` | Forge | nanorust | nanorust / LLVM | `<= 1.05x` | Hash match |
| --- | --- | ---: | ---: | ---: | ---: | --- | --- |
| `harnesslang` | `hl sim --target cloudflare --seeds 0..200 examples/agent.hl` | 1227.0 ms | 1210.4 ms | **1363.6 ms** | 1.11x | FAIL | yes |
| `nanograde` | `nanograde-sim --seeds 64` | 3661.5 ms | 3497.3 ms | **4079.0 ms** | 1.11x | FAIL | yes |
| `nanoversion` | `nanoversion-sim --seeds 0..32` | 17970.2 ms | 23319.1 ms | **21489.6 ms** | 1.20x | FAIL | yes |
| `nanocode` | `nanocode-sim --seeds 0..16` | 958.5 ms | build_failed* | **1169.1 ms** | 1.22x | FAIL | yes |
| `nanocode` | `nanocode-sim --scenario turns --seeds 0..16` | 15.4 ms | build_failed* | **21.0 ms** | 1.36x | FAIL | yes |
| `nanocode` | `nanocode-sim --scenario executor --seeds 0..16` | 2993.1 ms | build_failed* | **3003.6 ms** | **1.00x** | **PASS** | yes |

*Forge failed `nanocode` release runtime build on `graviola` inline assembly (`Error: junk 'b' after expression`).

### JIT Microbenchmarks (`nanorust-jit bench`, `a6d81b3`)

| Benchmark | Measured (`a6d81b3`) | Detail |
| --- | ---: | --- |
| Cold lazy start (200 fns) | **19.71x** faster than AOT | `743.2 us` JIT (6/201 compiled) vs `14.65 ms` AOT |
| Live hot-patch (100 patches) | **3.5 us** p50 | min `3.2 us`, p95 `5.0 us`, p99 `40.4 us` |
| Tier-up (template -> opt, 5M iters) | **5.85x** runtime speedup | `18.505 ms` -> `3.162 ms` (`178.2 us` tier-up compile) |
| Auto background tier-up (threshold 32) | **5.93x** runtime speedup | `32.9 us` caller trigger, `354.4 us` bg ready |
| In-memory ELF `.o` loader (200 fns, 206 relocs) | **89.08x** faster than `cc` | `147.9 us` vs `13.18 ms` `cc` |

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
