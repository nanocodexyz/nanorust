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

Last measured at `685086a` on 96-core `c7i.metal-24xl` x86_64 Linux
(`jobs=default (96)`, `rustc 1.102.0-nightly (8eb778d04 2026-11-12)`):
`--runs 1` core build sweep on 6 public repos (`harnesslang`, `nanoevolve`,
`nanograde`, `nanoversion`, `libnanocode`, `nanocode`; `libkrun` not in
this sweep, `nanofactory` private), `--runs 2` release runtime across all 6
specs, and a partial `--runs 1` ecosystem debug sweep (`alloy-core`,
`alloy`, `foundry`, and `tempo` cold + edit; `tempo` worktree cut off
before box expiry, `reth` not attempted in this run). All arms were measured
together on the same bare-metal box.
- **Verification & canaries:** `SWEEP_SEEDS=100 ./scripts/check` passed `rc=0` with **`canaries: 135 caught, 0 survived`**; `NANORUST_FRONT_STRICT=1` passes with 0 refusals across workspace, `harnesslang`, and `nanoversion`; `nanorust doctor` `10/10 pass` on `685086a`.

Active targets on head (`685086a`):
1. **`foundry` debug failures (correctness + native C):** `email-address-parser` fails with a `#[derive(Parser)]` (`pest_derive`) proc-macro panic (`index out of bounds: the len is 1 but the index is 1` — debug codegen miscompile) and `secp256k1-sys` fails background native C compilation (`precomputed_ecmult_gen.o.nanorust-failed`).
2. **Body-edit fastpath regression:** core body edits regressed from `9-42 ms` at `dd36597` to `166 ms - 1.58 s` (`libnanocode` `5.73 s`, `nanocode` `9.13 s`) because edits fell back to `direct.rs` single-unit rebuilds instead of `fastpath::try_live_patch`.
3. **Ecosystem `>120 s` backend timeouts, fallbacks & cacheability:** `alloy_signer_trezor` (causing `alloy` cold `134.27 s`) and `tempo` bin edit (`122.7 s`) hit the `120 s` backend timeout; `tempo` cold passed in `2m 06s` cargo / `159.55 s` wall (beating LLVM `2m 46s`) with 2 fallbacks (`crc_fast` `llvm.x86.avx512.permvar.di.512` and `commonware_cryptography` `.macro LOAD_STATE` inline asm) and `344 not cacheable`; `nanocode` worktree missed cache on 6/198 crates (`63.08 s`).
4. **Release runtime geomean:** `1.132x` across 6 specs (improved from `1.153x` at `dd36597`, slight regression vs `bf63ab2`'s `1.117x`; `nanocode` `1.26x`, `turns` `1.31x`, `nanoversion` `1.12x`; target `<= 1.00x` geomean).
5. **Heavy workspace binary size:** `harnesslang`/`nanoevolve`/`nanograde`/`nanoversion` are `2-4x` smaller than LLVM in debug & release, while `libnanocode` (`816.3 / 563.3 MiB` debug, `147.0 / 92.0 MiB` rel) and `nanocode` (`3187.5 / 1711.6 MiB` debug, `1935.7 / 627.3 MiB` rel) remain `1.5-3.1x` larger.

### Build Wall-Clock & Artifact Sizes (`685086a`, `--runs 1`, `LLVM / nanorust`)

All 6/6 measured core repos passed both debug and release with **`0` nanorust fallbacks**.

| Repo | Cold debug | Cold release | No-op | Body edit | Comment edit | Fresh worktree | Debug size | Rel size |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| `harnesslang` | 11.53s / **7.18s** | 19.21s / **7.17s** | 34ms / **1ms** | 320ms / 368ms | 214ms / **1ms** | 11.42s / **2ms** | 92.6 / **39.8 MiB** | 45.4 / **12.4 MiB** |
| `nanoevolve` | 4.54s / **3.93s** | 7.21s / **4.02s** | 28ms / **1ms** | 187ms / **166ms** | 115ms / **1ms** | 4.58s / **1ms** | 23.2 / **13.4 MiB** | 14.3 / **6.2 MiB** |
| `nanograde` | 14.80s / **10.51s** | 22.91s / **10.74s** | 89ms / **2ms** | 717ms / 789ms | 542ms / **1ms** | 14.74s / **2ms** | 137.2 / **33.4 MiB** | 2.3 / **2.3 MiB** |
| `nanoversion` | 3.24s / **2.38s** | 5.98s / **2.68s** | 37ms / **1ms** | 964ms / 1.58s | 548ms / **1ms** | 3.29s / **2ms** | 125.6 / **60.4 MiB** | 63.9 / **28.9 MiB** |
| `libnanocode` | 26.32s / **17.06s** | 173.00s / **34.46s** | 137ms / **3ms** | 1.86s / 5.73s | 1.58s / **2ms** | 26.34s / **7ms** | 563.3 / 816.3 MiB | 92.0 / 147.0 MiB |
| `nanocode` | 107.16s / **91.77s** | 146.86s / **90.97s** | 235ms / **3ms** | 8.82s / 9.13s | 8.20s / **5ms** | 98.99s / 63.08s | 1711.6 / 3187.5 MiB | 627.3 / 1935.7 MiB |
| `libkrun` | not in this sweep | — | — | — | — | — | — | — |
| `nanofactory` | not attempted (private repo) | — | — | — | — | — | — | — |
| **North-Star** | **`<=10s` nanocode (`10-30x` LLVM)** | **`<=15-20s` nanocode (`5-10x` LLVM)** | **`<5ms` everywhere** | **`<25ms` body / `<100ms` any edit** | **`<10ms` everywhere** | **`<100ms` everywhere** | **LLVM parity** | **LLVM parity** |

### Expanded Ecosystem Corpus (`685086a`, `--runs 1`, partial debug `LLVM / nanorust`)

| Repo | Cold debug | Body edit | Fresh worktree | Status / Notes |
| --- | --- | --- | --- | --- |
| `alloy-core` | 7.99s / **6.95s** | 1.19s / 2.14s | 7.97s / **2.1ms** | PASS (`0` fallbacks, `78` nanorust / `1` LLVM unit; `3,795x` worktree) |
| `alloy` | 22.47s / 134.27s | 1.13s / **1.12s** | 23.46s / **6.6ms** | PASS (`1` fallback: `alloy_signer_trezor` `>120s` timeout; `476` nr / `5` LLVM; `3,555x` worktree) |
| `foundry` | 108s / FAIL | — | — | FAIL at `28.78s` (`567` nr / `4` LLVM, `2 failed`): `email-address-parser` (`pest_derive` panic) + `secp256k1-sys` native C failure |
| `tempo` | 166s / **159.55s** | — / 122.7s | cut off^1 | COLD PASS (`2m 06s` cargo vs `2m 46s` LLVM; `342/344` nr; `2` fallbacks: `crc_fast` avx512 permvar + `commonware_cryptography` `.macro`; `344 not cacheable`; edit hit `>120s` timeout) |
| `reth` | not attempted | — | — | not attempted in this run |

1. `tempo` worktree missed cache (`344 not cacheable`) and was still rebuilding when the benchmark box approached expiry.

### Generated-Code Release Runtime (`nanorust-bench runtime`, `685086a`, median of 2 runs)

Both arms (LLVM `-O3` and nanorust `685086a`) measured together in the same
run on the same box and commit. All **6/6** specs ran and matched LLVM `-O3`
stdout FNV-1a hash (`hash_match = yes`). 6-spec geomean: **`1.132x`**
(improved from `1.153x` at `dd36597`, down from `1.466x` at `16acc49`).
Target: **`<= 1.00x` geomean** (`<= 1.05x` worst-case spec).

| Repo | Spec | LLVM `-O3` | nanorust `685086a` | nanorust / LLVM | `<= 1.05x` | Hash match |
| --- | --- | ---: | ---: | ---: | --- | --- |
| `harnesslang` | `hl sim --target cloudflare --seeds 0..200 examples/agent.hl` | 1226.5 ms | **1295.0 ms** | **1.06x** | FAIL | yes |
| `nanograde` | `nanograde-sim --seeds 64` | 3666.3 ms | **3957.7 ms** | **1.08x** | FAIL | yes |
| `nanoversion` | `nanoversion-sim --seeds 0..32` | 18006.4 ms | **20204.5 ms** | **1.12x** | FAIL | yes |
| `nanocode` | `nanocode-sim --seeds 0..16` | 955.4 ms | **1199.1 ms** | **1.26x** | FAIL | yes |
| `nanocode` | `nanocode-sim --scenario turns --seeds 0..16` | 15.9 ms | **20.9 ms** | **1.31x** | FAIL | yes |
| `nanocode` | `nanocode-sim --scenario executor --seeds 0..16` | 3004.0 ms | **3003.2 ms** | **1.00x** | PASS | yes |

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
