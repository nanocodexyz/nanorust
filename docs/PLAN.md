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
`rustc 1.102.0-nightly (8eb778d04 2026-11-12)`) at `8127818`:
- **Core builds & ecosystem debug (`8127818`, `--runs 1`):** all **10/10** measured repos (6/6 core + 4/4 ecosystem) passed end-to-end with **`0` nanorust fallbacks everywhere** (including `foundry` `978` nr / `0` fallbacks in `75.94 s` and `tempo` `1,065` nr / `0` fallbacks in `94.36 s`). `nanocode` body edit dropped from `43.23 s` to **`791 ms`** (`11.1x` faster than LLVM `8.82 s`).
- **Release runtime (`8127818`, `--runs 2` median):** **`1.115x`** 6-spec geomean (6/6 stdout hash match; 4/6 specs `<= 1.07x`; `harnesslang` `1.05x` and `nanocode` executor `1.00x` pass `<= 1.05x`).

Active targets on head (`8127818`):
1. **`opt-level = "s"` / `"z"` & binary size parity:** `OptLevel` currently maps `"s"`/`"z"` straight to `OptLevel::Speed` (`-O3`), inflating 40+ `opt-level = "s"` crates in `nanocode` and all of `libnanocode` (`1.92x` L1I misses on `turns`, `1.27 / 0.63 GiB` release total, `136.8 / 91.9 MiB` `libnanocode`). Implement dedicated `OptLevel::Size`/`SizeMin` and verify `-C strip=symbols` in `nanorust-ld`.
2. **Release runtime `<= 1.00x` geomean:** hardware counters show nanorust already matches/beats LLVM on L1D misses (`0.90x-1.02x`) while losing on dynamic instructions (`1.10x-1.77x`), branches (`1.09x-1.24x`), and L1I misses (`1.06x-1.92x`). Fix `nanocode-turns` `1.28x -> 1.33x` regression, prevent inliner frame-spill blowups (`decode_symbols`, `select_content`), inline tiny hot helpers/drop glue, and cut x86_64 dead `setcc`+redundant `xor/lea/mov`+spills.
3. **Sub-100ms edits everywhere:** fix `libnanocode` mixed `staticlib`+`cdylib` edit (`9.40 s` vs `1.87 s`), add `.rmeta`/interface-hash early cutoff for library body edits (`alloy-core` `2.11 s`, `alloy` `1.07 s`), and cut `rustc-delta` live-patch overhead (`nanocode` `791 ms`, `foundry` `583 ms`, `tempo` `660 ms` -> `< 150 ms`).
4. **Cold build speed on heavy workspaces:** `nanocode` `91.57 s` debug / `91.17 s` release (`60.7 s` build scripts, `35.7 s` critical-path bound), `foundry` `75.94 s`, `tempo` `94.36 s`, `libnanocode` release `34.81 s` (`52.9 s` summed optimize).

### Build Wall-Clock & Artifact Sizes (`8127818`, `--runs 1`, `LLVM / nanorust`)

All 6/6 measured core repos passed both debug and release with **`0` nanorust fallbacks**.

| Repo | Cold debug | Cold release | No-op | Body edit | Comment edit | Fresh worktree | Debug size | Rel size |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| `harnesslang` | 11.48s / **6.78s** | 19.23s / **7.33s** | 33ms / **1ms** | 330ms / **16ms** | 217ms / **1ms** | 11.55s / **2ms** | 92.7 / **20.8 MiB** | 45.5 / **7.1 MiB** |
| `nanoevolve` | 4.55s / **3.93s** | 7.26s / **4.07s** | 28ms / **1ms** | 185ms / **137ms** | 116ms / **1ms** | 4.57s / **1ms** | 23.3 / **6.4 MiB** | 14.3 / **2.0 MiB** |
| `nanograde` | 14.81s / **10.16s** | 22.99s / **10.84s** | 88ms / **2ms** | 716ms / **19ms** | 530ms / **1ms** | 14.80s / **3ms** | 137.2 / **4.6 MiB** | 2.3 / **1.5 MiB** |
| `nanoversion` | 3.22s / **2.43s** | 5.86s / **2.73s** | 34ms / **1ms** | 943ms / **42ms** | 553ms / **1ms** | 3.16s / **2ms** | 125.6 / **33.2 MiB** | 64.0 / **7.7 MiB** |
| `libnanocode` | 26.49s / **16.80s** | 173.64s / **34.81s** | 137ms / **2ms** | 1.87s / 9.40s | 1.47s / **2ms** | 26.59s / **7ms** | 563.6 / 679.5 MiB | 91.9 / 136.8 MiB |
| `nanocode` | 106.13s / **91.57s** | 146.97s / **91.17s** | 228ms / **3ms** | 8.82s / **791ms** | 8.17s / **5ms** | 99.53s / **168ms** | 1711.6 / 2362.6 MiB | 627.3 / 1266.6 MiB |
| `libkrun` | not in this sweep | — | — | — | — | — | — | — |
| `nanofactory` | not attempted (private repo) | — | — | — | — | — | — | — |
| **North-Star** | **`<=10s` nanocode (`10-30x` LLVM)** | **`<=15-20s` nanocode (`5-10x` LLVM)** | **`<5ms` everywhere** | **`<25ms` body / `<100ms` any edit** | **`<10ms` everywhere** | **`<100ms` everywhere** | **LLVM parity** | **LLVM parity** |

### Expanded Ecosystem Corpus (`8127818`, `--runs 1`, debug `LLVM / nanorust`)

All 4/4 attempted ecosystem repos passed end-to-end with **`0` nanorust fallbacks** and beat LLVM on cold debug, no-op, comment, fresh worktree, and binary size.

| Repo | Cold debug | No-op | Body edit | Comment edit | Fresh worktree | Debug size | Status / Notes |
| --- | --- | --- | --- | --- | --- | --- | --- |
| `alloy-core` | 7.99s / **7.01s** | 106ms / **2ms** | 1.22s / 2.11s | 989ms / **2ms** | 7.99s / **3ms** | 29.5 / **6.4 MiB** | PASS (`0` fallbacks; `2,663x` worktree) |
| `alloy` | 22.63s / **17.54s** | 250ms / **3ms** | 1.16s / **1.07s** | 954ms / **2ms** | 23.43s / **8ms** | 11.9 / **3.0 MiB** | PASS (`0` fallbacks; `2,929x` worktree) |
| `foundry` | 108.11s / **75.94s** | 608ms / **4ms** | 2.55s / **583ms** | 2.44s / **3ms** | 108.21s / **10ms** | 587.9 / **354.5 MiB** | PASS (`0` fallbacks, `978` nr; `1.42x` cold, `4.4x` edit, `10,821x` worktree) |
| `tempo` | 162.01s / **94.36s** | 821ms / **4ms** | 2.82s / **660ms** | 2.71s / **4ms** | 163.72s / **13ms** | 777.1 / **388.9 MiB** | PASS (`0` fallbacks, `1,065` nr; `1.72x` cold, `4.3x` edit, `12,594x` worktree) |
| `reth` | not attempted | — | — | — | — | — | not attempted in this run |

### Generated-Code Release Runtime (`nanorust-bench runtime`, `8127818`, median of 2 runs)

Both arms (LLVM `-O3` and nanorust `8127818`) measured together in the same
run on the same box and commit. All **6/6** specs ran and matched LLVM `-O3`
stdout FNV-1a hash (`hash_match = yes`). 6-spec geomean: **`1.115x`**
(4/6 specs `<= 1.07x`; 2/6 pass `<= 1.05x`). Target: **`<= 1.00x` geomean**
(`<= 1.05x` worst-case spec).

| Repo | Spec | LLVM `-O3` | nanorust `8127818` | nanorust / LLVM | `<= 1.05x` | Hash match |
| --- | --- | ---: | ---: | ---: | --- | --- |
| `harnesslang` | `hl sim --target cloudflare --seeds 0..200 examples/agent.hl` | 1226.8 ms | **1283.0 ms** | **1.05x** | PASS | yes |
| `nanograde` | `nanograde-sim --seeds 64` | 3679.1 ms | **3916.9 ms** | **1.06x** | FAIL | yes |
| `nanoversion` | `nanoversion-sim --seeds 0..32` | 17986.5 ms | **19226.4 ms** | **1.07x** | FAIL | yes |
| `nanocode` | `nanocode-sim --seeds 0..16` | 954.6 ms | **1153.6 ms** | **1.21x** | FAIL | yes |
| `nanocode` | `nanocode-sim --scenario turns --seeds 0..16` | 15.3 ms | **20.4 ms** | **1.33x** | FAIL | yes |
| `nanocode` | `nanocode-sim --scenario executor --seeds 0..16` | 2993.2 ms | **3003.7 ms** | **1.00x** | PASS | yes |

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
