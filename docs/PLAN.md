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

Last measured at `dd36597` on 96-core `c7i.metal-24xl` x86_64 Linux
(`jobs=default (96)`, `--runs 3` median on the 7 original public repos plus
`--runs 1` debug comparison on the 5 newly added ecosystem repos
`alloy-core`, `alloy`, `foundry`, `reth`, and `tempo`; `nanofactory`
was not attempted due to private repository access). All arms were measured
together on the same bare-metal box.
- **Verification & canaries (`dd36597`):** `SWEEP_SEEDS=100 ./scripts/check` passed `rc=0` in `130 s` with **`canaries: 135 caught, 0 survived`**; self-hosting passed `rc=0` in `63 s`.
- **Cold front end (verified post-`dd36597` on `4fea1a0`):** **0 cold front-end refusals** under `NANORUST_FRONT_STRICT=1` across **`28/28` workspace crates**, **`3,463/3,463` `harnesslang` bodies** (`332.8 ms`), and **`9/9` `nanoversion` crates**.

Active targets on head:
1. **Ecosystem `once_cell` `E0463`:** `foundry`, `reth`, and `tempo` all failed nanorust cold debug on `error[E0463]: can't find crate for once_cell` (and `reth` LLVM arm requires `llvm-config` for `evm2-jit-llvm`).
2. **`alloy` cold debug:** `126.29 s` vs LLVM `22.59 s` (`fallbacks=2`, `475` nanorust / `6` LLVM units), despite `8 ms` fresh worktree (`2,886x` faster than LLVM `23.09 s`) and `3.0 MiB` debug size (`3.9x` smaller than LLVM `11.8 MiB`).
3. **Heavy repo cold & edit:** `nanocode` cold debug `~86.6 s` / edit `~6.8 s` and `libnanocode` edit `~8.4 s` (wire the zero-refusal cold front end into default debug builds and extend incremental patching).
4. **Release runtime geomean:** `1.153x` across 6 specs (improved from `1.189x` at `f29c5ef`; `nanoversion` `1.39x -> 1.19x`, beating Forge `1.28x`; target `<= 1.00x` geomean).

### Build Wall-Clock & Artifact Sizes (`dd36597`, `--runs 3` on original 7 repos)

Format: `LLVM / Forge / nanorust`. All 5 small/medium repos passed `ok=3/3` on all arms with `0` nanorust fallbacks. (`heavy.txt` summary table was truncated in the `dd36597` log capture; live round readings are noted below and full medians will be refreshed on the next run.)

| Repo | Cold debug | Cold release | No-op | Body edit | Comment edit | Fresh worktree | Rel size (LLVM / Forge / nanorust) |
| --- | --- | --- | --- | --- | --- | --- | --- |
| `harnesslang` | 11.61s / 4.83s / **4.18s** | 19.14s / 6.86s / **6.19s** | 34ms / 15ms / **1ms** | 324ms / 238ms / **21ms** | 215ms / 152ms / **1ms** | 11.52s / 782ms / **2ms** | 45.4 / 12.8 / **6.9 MiB** |
| `nanoevolve` | 4.50s / 2.94s / **3.33s** | 7.25s / 3.61s / **3.76s** | 29ms / 17ms / **1ms** | 186ms / 180ms / **9ms** | 117ms / 105ms / **1ms** | 4.53s / 364ms / **1ms** | 14.3 / 6.6 / **1.9 MiB** |
| `nanograde` | 14.76s / 9.45s / **7.11s** | 22.98s / 12.11s / **9.36s** | 89ms / 70ms / **1ms** | 714ms / 1.09s / **18ms** | 533ms / 531ms / **1ms** | 14.73s / 1.60s / **3ms** | 2.3 / 1.3 / **1.4 MiB** |
| `nanoversion` | 3.16s / 1.58s / **2.10s** | 5.88s / 2.64s / **2.55s** | 37ms / 16ms / **1ms** | 937ms / 1.85s / **42ms** | 549ms / 554ms / **1ms** | 3.19s / 231ms / **2ms** | 63.9 / 30.0 / **7.4 MiB** |
| `libkrun` | 9.23s / 6.66s / 31.49s | 10.22s / 9.46s / **7.19s** | 80ms / 72ms / **2ms** | 601ms / 1.56s / **5ms** | 580ms / 1.14s / **1ms** | 9.18s / 4.23s / **5ms** | 1.2 / 0.9 / **0.7 MiB** |
| `libnanocode`^1 | — / — / **14.62s** | — / — / **26.52s** | — / — / **3ms** | — / — / 8.36s | — / — / **2ms** | — / — / **6ms** | (log truncated; next run) |
| `nanocode`^1 | — / — / **86.57s** | (log truncated) | — / — / **3ms** | — / — / 6.82s | — / — / **5ms** | — / — / 235ms | (log truncated; next run) |
| `nanofactory` | not attempted (private repo) | — | — | — | — | — | — |
| **North-Star** | **`<=10s` nanocode (`10-30x` LLVM)** | **`<=15-20s` nanocode (`5-10x` LLVM)** | **`<5ms` everywhere** | **`<25ms` body / `<100ms` any edit** | **`<10ms` everywhere** | **`<100ms` everywhere** | **LLVM parity** |

1. Observed live round values from `dd36597` (`libnanocode` round 0, `nanocode` round 1); full 3-run medians were truncated in log capture.

### Expanded Ecosystem Corpus (`dd36597`, `--runs 1`, debug `LLVM / nanorust`)

| Repo | Cold debug | No-op | Body edit | Fresh worktree | Debug size | Status / Notes |
| --- | --- | --- | --- | --- | --- | --- |
| `alloy-core` | 8.02s / **6.32s** | 106ms / **1ms** | 1.21s / 1.70s | 8.00s / **2ms** | — | PASS (`4,000x` worktree, faster cold debug than LLVM) |
| `alloy` | 22.59s / 126.29s | 252ms / **3ms** | 1.17s / **1.11s** | 23.09s / **8ms** | 11.8 / **3.0 MiB** | PASS (`fallbacks=2`, `475` nanorust / `6` LLVM units) |
| `foundry` | 107.71s / FAIL | — | — | — | 587.8 MiB / — | FAIL on nanorust (`34.3s`, `fallbacks=5`): `E0463: can't find crate for once_cell` |
| `reth` | FAIL^1 / FAIL | — | — | — | — | LLVM failed (`evm2-jit-llvm` needs `llvm-config`); nanorust failed (`21.9s`, `fallbacks=4`): `E0463: once_cell` |
| `tempo` | 167.88s / FAIL | — | — | — | 777.0 MiB / — | FAIL on nanorust (`6.5s`, `fallbacks=2`): `E0463: can't find crate for once_cell` |

1. `reth` LLVM arm requires `llvm-config` for `evm2-jit-llvm v1.0.0`.

### Generated-Code Release Runtime (`nanorust-bench runtime`, `dd36597`, median of 3 runs)

All three arms (LLVM `-O3`, Forge `v0.1.8`, nanorust `dd36597`) measured
together in the same run on the same box and commit. All **6/6** specs ran and
matched LLVM `-O3` stdout FNV-1a hash (`hash_match = yes`). 6-spec geomean:
**`1.153x`** (improved from `1.189x` at `f29c5ef`, down from `1.466x` at
`16acc49`). Target: **`<= 1.00x` geomean** (`<= 1.05x` worst-case spec).

| Repo | Spec | LLVM `-O3` | Forge `v0.1.8` | nanorust `dd36597` | nanorust / LLVM | `<= 1.05x` | Hash match |
| --- | --- | ---: | ---: | ---: | ---: | --- | --- |
| `harnesslang` | `hl sim --target cloudflare --seeds 0..200 examples/agent.hl` | 1230.7 ms | — | **1304.5 ms** | **1.06x** | FAIL | yes |
| `nanograde` | `nanograde-sim --seeds 64` | 3669.4 ms | — | **3926.3 ms** | **1.07x** | FAIL | yes |
| `nanoversion` | `nanoversion-sim --seeds 0..32` | 17929.5 ms | 1.28x | **21336.1 ms** | **1.19x** | FAIL | yes |
| `nanocode` | `nanocode-sim --seeds 0..16` | 950.7 ms | — | **1178.9 ms** | **1.24x** | FAIL | yes |
| `nanocode` | `nanocode-sim --scenario turns --seeds 0..16` | 15.0 ms | — | **21.2 ms** | **1.41x** | FAIL | yes |
| `nanocode` | `nanocode-sim --scenario executor --seeds 0..16` | 2993.4 ms | — | **2993.4 ms** | **1.00x** | PASS | yes |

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
