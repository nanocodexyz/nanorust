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
simulation against `rustc`+LLVM, built with static/arena-reused allocation
and information-theoretically minimal work at every stage. Every target below
is measured wall-clock on the pinned corpus (`bench/corpus.txt`) against stock
`rustc` (LLVM) and Forge in the same run on the same bare-metal x86_64 Linux
box:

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
   - No-op build `< 5 ms` everywhere (met: 1-4ms across all 7 measured repos).
   - Comment-only edit `< 10 ms` everywhere (met: 1-6ms across all 7 measured repos).
   - Fresh worktree (warm store) `< 100 ms` everywhere (met on 5/7 repos at 1-5ms; fix `libnanocode` intermittent cache miss and cut `nanocode` from 266ms).
   - `nanorust-ld` incremental patch `< 5 ms` and parallel cold link `< 150 ms` on `nanocode-sim`, plus binary size parity with LLVM (`nanocode-sim` met at `194.7 MiB` / `0.946x` LLVM; shrink remaining `libnanocode` and multi-binary `nanocode` release totals).
6. **Completeness, zero fallbacks, self-hosting, and aarch64:**
   - **0 LLVM fallbacks** across all **8/8 corpus repos** (met on all 7/7 public repos in both debug and release; `nanofactory` private).
   - `nanorust` builds and tests itself on x86_64 Linux (met: `29/29` crates, `0` fallbacks, stage-1 `nanorust-jit verify` pass) and aarch64 with 100% canary coverage.

## Measurement Integrity Rules

1. **Every attempted row counts:** errors, timeouts, refusals, OOMs, and LLVM fallbacks stay in the denominator and are reported explicitly.
2. **Never mix scoring and optimization changes:** changes to `bin/nanorust-bench`, `bench/corpus.txt`, or scoring logic land in separate commits with explicit impact notes.
3. **Full cell reruns only:** never rerun only failed rows and stitch them into an earlier run.
4. **Same-run arm comparisons:** LLVM, Forge, and nanorust arms are measured together on the same repos, reps, and machine; partial runs are labeled partial.
5. **No benchmark-specific hacks:** all optimizations are general compiler/build improvements.

## Live Scoreboard

Last measured on 96-core `c7i.metal-24xl` x86_64 Linux (`jobs=default (96)`,
`rustc 1.102.0-nightly (8eb778d04 2026-11-12)`) at `bb92d67b`:
- **Core debug (`bb92d67b`, `--runs 2`):** all 5 measured core repos passed with **`0` nanorust fallbacks**. `libnanocode` body edit dropped from `9.40 s` to **`56 ms`** (`33.7x` faster than LLVM `1.88 s`), `harnesslang` **`16 ms`**, `nanograde` **`20 ms`**, `nanoversion` **`40 ms`**, `nanocode` **`930 ms`** (`9.4x` faster than LLVM `8.76 s`).
- **Ecosystem debug (`bb92d67b`, `--runs 1`):** `alloy`, `alloy-core`, `foundry`, `nanoevolve`, and `tempo` all passed with **`0` nanorust fallbacks** (`reth` failed only on missing system `m4` for `gmp-mpfr-sys`, `0` fallbacks across `409/414` crates).
- **Release runtime (`bb92d67b`, `--runs 3` median):** **`1.121x`** 6-spec geomean with **6/6** deterministic stdout hash match (`hash_match = yes`, `0` fallbacks; `nanocode` executor `1.00x`, `nanograde` `1.04x`, `harnesslang` `1.07x`, `nanoversion` `1.08x`).
- **Release test (`bb92d67b`):** `harnesslang`, `libnanocode`, `nanograde`, and `nanoversion` passed 100% (`0` failures, `0` crashes, `0` fallbacks, `same_as_llvm=yes`).

Active targets on head (`bb92d67b` -> Cycle 4):
1. **Release runtime `<= 1.00x` geomean:** widen SIMD lowering to 256/512-bit chunked V128 ops, tune `OptProfile::Size` / ThinLTO cross-CGU `nocapture`/`readonly`/`nounwind` summaries, and eliminate x86_64 instruction-density and spill gaps on `nanocode` default (`1.25x`) and `turns` (`1.33x`).
2. **Sub-100ms edits everywhere:** fix the `FastHasher` 4-lane vs 1-lane mismatch in `fastpath.rs` and `crates/front/src/patch.rs`, fix macro/fn name collisions in `crates/front/src/import.rs`, and cut `rustc-delta` cache invalidation and cold-link latency.
3. **Cold build speed:** cut front-end/lowering overhead and MIR/SSA compilation time on heavy workspaces (`nanocode` `94.12 s` debug / `91.50 s` release, `foundry` `78.69 s`, `tempo` `109.07 s`).
4. **JIT test runner soundness:** defer the `Running` status banner until JIT exits cleanly (avoiding duplicate banners on cargo fallback) and force main-thread execution for JIT modules with local `TPOFF`/`GOTTPOFF` TLS relocations.

### Build Wall-Clock & Artifact Sizes (`bb92d67b`, core debug `--runs 2` / release `--runs 1`, `LLVM / nanorust`)

All measured core repos passed with **`0` nanorust fallbacks**.

| Repo | Cold debug | Cold release | No-op | Body edit | Comment edit | Debug size | Rel size |
| --- | --- | --- | --- | --- | --- | --- | --- |
| `harnesslang` | 11.46s / **6.03s** | 19.17s / **7.28s** | 34ms / **1ms** | 324ms / **16ms** | 216ms / **1ms** | 92.6 / **20.6 MiB** | 47.7 / **7.4 MB** |
| `nanograde` | 14.37s / **8.47s** | 23.03s / **10.87s** | 88ms / **2ms** | 712ms / **20ms** | 532ms / **1ms** | 137.2 / **4.4 MiB** | 2.4 / **1.5 MB** |
| `nanoversion` | 3.07s / **2.52s** | 5.90s / **2.69s** | 34ms / **1ms** | 941ms / **40ms** | 556ms / **1ms** | 125.6 / **27.8 MiB** | 67.1 / **7.8 MB** |
| `libnanocode` | 26.28s / **21.76s** | not in this sweep | 137ms / **3ms** | 1.88s / **56ms** | 1.47s / **2ms** | 563.3 / 695.7 MiB | — |
| `nanocode` | 108.25s / **94.12s** | 146.50s / **91.50s** | 229ms / **3ms** | 8.76s / **930ms** | 8.15s / **5ms** | 1711.6 / 2385.3 MiB | 658 / 1315 MB |
| **North-Star** | **`<=10s` nanocode (`10-30x` LLVM)** | **`<=15-20s` nanocode (`5-10x` LLVM)** | **`<5ms` everywhere** | **`<25ms` body / `<100ms` any edit** | **`<10ms` everywhere** | **LLVM parity** | **LLVM parity** |

### Expanded Ecosystem Corpus (`bb92d67b`, `--runs 1`, debug nanorust)

All 5/5 buildable ecosystem repos passed end-to-end with **`0` nanorust fallbacks**.

| Repo | Cold debug | Body edit | Status / Notes |
| --- | --- | --- | --- |
| `nanoevolve` | **3.97s** | **137ms** | PASS (`0` fallbacks) |
| `alloy-core` | **7.06s** | 1.78s | PASS (`0` fallbacks) |
| `alloy` | **17.58s** | **868ms** | PASS (`0` fallbacks) |
| `foundry` | **78.69s** | **591ms** | PASS (`0` fallbacks) |
| `tempo` | **109.07s** | **678ms** | PASS (`0` fallbacks) |
| `reth` | blocked (missing host `m4`) | — | `0` fallbacks across `409/414` crates (`gmp-mpfr-sys` requires `m4`) |

### Generated-Code Release Runtime (`nanorust-bench runtime`, `bb92d67b`, median of 3 runs)

Both arms (LLVM `-O3` and nanorust `bb92d67b`) measured together in the same
run on the same box and commit. All **6/6** specs ran and matched LLVM `-O3`
stdout FNV-1a hash (`hash_match = yes`). 6-spec geomean: **`1.121x`**
(4/6 specs `<= 1.08x`; 2/6 pass `<= 1.05x`). Target: **`<= 1.00x` geomean**
(`<= 1.05x` worst-case spec).

| Repo | Spec | LLVM `-O3` | nanorust `bb92d67b` | nanorust / LLVM | `<= 1.05x` | Hash match |
| --- | --- | ---: | ---: | ---: | --- | --- |
| `harnesslang` | `hl sim --target cloudflare --seeds 0..200 examples/agent.hl` | 1226.0 ms | **1305.9 ms** | **1.07x** | FAIL | yes |
| `nanograde` | `nanograde-sim --seeds 64` | 3658.7 ms | **3802.8 ms** | **1.04x** | PASS | yes |
| `nanoversion` | `nanoversion-sim --seeds 0..32` | 17972.7 ms | **19383.4 ms** | **1.08x** | FAIL | yes |
| `nanocode` | `nanocode-sim --seeds 0..16` | 951.3 ms | **1188.7 ms** | **1.25x** | FAIL | yes |
| `nanocode` | `nanocode-sim --scenario turns --seeds 0..16` | 15.6 ms | **20.7 ms** | **1.33x** | FAIL | yes |
| `nanocode` | `nanocode-sim --scenario executor --seeds 0..16` | 3004.0 ms | **2994.2 ms** | **1.00x** | PASS | yes |

### JIT Microbenchmarks (`nanorust-jit bench`, `dd36597`)

| Benchmark | Measured (`dd36597`) | Detail |
| --- | ---: | --- |
| Template throughput (x86_64 / aarch64) | **350.8 MB/s** / **576.7 MB/s** | `6.72x` up from `52.2 MB/s` on x86_64 |
| Cold lazy start (200 fns) | **298.2 us** | `TEST_BENCH_COLD`; `TEST_BENCH_CLI` `1.49 ms` cold / `0.59 ms` unchanged / `1.40 ms` 1-test-edited |
| Live hot-patch (100 patches) | **0.2 us** p50 | `BENCH_HOTPATCH` |
| In-memory ELF `.o` loader (200 fns) | **152.53x** faster than `cc` | `BENCH_ELF_LOAD` |

## Architecture Principles

1. **Std-only workspace:** zero third-party crate dependencies (only `crates/rustc_codegen_nanorust` links `rustc_private`).
2. **Deterministic output:** every byte of emitted objects, linked binaries, and cache artifacts is independent of thread count, scheduling order, wall clock, and checkout path.
3. **Static allocation & arena reuse:** pre-allocate and reuse scratch buffers, flat dense tables, and fixed arenas across functions, blocks, and passes instead of per-instruction/per-block heap churn.
4. **Simulation-first verification:** `bin/nanorust-sim` is the sole test suite; every bug class carries an armed canary that must fail differential checks when enabled.
5. **Measure on head:** every performance change reports before/after wall-clock numbers measured on the same rows and build against current head and the arithmetic speed-of-light bound.

## Verification & Benchmarking Commands

- Full repo check: `scripts/check` (format, clippy `-D warnings`, release build, `nanorust-sim` sweep, and canaries).
- Corpus build benchmark: `target/release/nanorust-bench build --corpus bench/corpus.txt --corpus-root /home/ubuntu/corpus --jobs 32 --markdown`
- Corpus runtime benchmark: `target/release/nanorust-bench runtime --corpus bench/corpus.txt --corpus-root /home/ubuntu/corpus --jobs 32 --runs 3`
- Component bounds: `target/release/nanorust-bench backend --ir <dir>`
