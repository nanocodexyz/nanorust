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
`rustc 1.102.0-nightly (8eb778d04 2026-11-12)`):
- **Core builds & ecosystem debug (`c763667`, `--runs 1`):** all 6/6 measured core repos (`harnesslang`, `nanoevolve`, `nanograde`, `nanoversion`, `libnanocode`, `nanocode`; `libkrun` not in this sweep, `nanofactory` private) and all 4/4 measured ecosystem repos (`alloy-core`, `alloy`, `foundry`, `tempo`; `reth` not attempted) passed end-to-end.
- **Release runtime (`9932b76`, `--runs 2` median):** **`1.108x`** 6-spec geomean (down from `1.132x` at `685086a` and `1.153x` at `dd36597`; 4/6 specs pass `<=1.10x`, 6/6 stdout hash match).
- **Post-`9932b76` verified wins on head (`6f5e7ea`):** `dd85965` EVEX/AVX-512 inline asm (`tempo` `commonware-cryptography` 0 fallbacks; full 1,095-crate `tempo --bin tempo` cold debug `99.65 s` vs LLVM `158.47 s` at `eb82600`), `eb82600` x86-64 GD/IE/LD->LE TLS relaxation & ELF ICF size cuts (`nanocode-sim` release `197 MiB` = exact LLVM parity, `1.176x` default / `1.270x` turns), `d9bf4d0` ThinLTO/drop_glue/cold-block outlining (`-5.6%` to `-9.0%` `.text`, `-3.0%` CPU), `5c50a49` (#33 jump-threading & parallel inliner panic-unwind fix), and `6f5e7ea` (skip cold-front on large incremental units in `direct.rs` & delta remap/session fixes). Full 96-core re-sweep at head pending.

Active targets on head (`6f5e7ea`):
1. **Release runtime `<= 1.00x` geomean:** currently `1.108x` at `9932b76` (`nanocode` `1.21x` -> `1.176x` at `eb82600`, `turns` `1.28x` -> `1.27x`; `d9bf4d0` ThinLTO/cold-layout pending full 6-spec measurement). Next levers: dynamic instruction count, branch count, and ThinLTO cross-CGU hot inlining.
2. **Cold build speed on heavy workspaces:** `nanocode` cold debug `92.61 s` / release `91.88 s`, `foundry` `96.37 s`, `tempo` `99.65 s` — target `<= 10-20 s` via faster lowering/codegen and cold front-end coverage.
3. **Heavy workspace body edits & binary size:** verify `6f5e7ea` cuts `nanocode` / `libnanocode` body edit latency toward `< 100 ms`; close remaining multi-binary workspace size gap on `nanocode` (`2.44 / 1.71 GiB` debug, `1.28 / 0.63 GiB` release) and `libnanocode`.
4. **Remaining ecosystem fallbacks:** verify `0` fallbacks across `tempo` (post-`dd85965`), clear remaining 2 fallbacks on `foundry`, and bring `reth` into the regular sweep.

### Build Wall-Clock & Artifact Sizes (`c763667`, `--runs 1`, `LLVM / nanorust`)

All 6/6 measured core repos passed both debug and release with **`0` nanorust fallbacks**.

| Repo | Cold debug | Cold release | No-op | Body edit | Comment edit | Fresh worktree | Debug size | Rel size |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| `harnesslang` | 11.48s / **5.85s** | 19.27s / **7.22s** | 36ms / **1ms** | 332ms / **16ms** | 217ms / **1ms** | 11.72s / **2ms** | 92.7 / **23.1 MiB** | 45.5 / **7.5 MiB** |
| `nanoevolve` | 4.57s / **3.90s** | 7.26s / **4.02s** | 28ms / **1ms** | 199ms / **19ms** | 114ms / **1ms** | 4.56s / **1ms** | 23.3 / **6.7 MiB** | 14.3 / **2.0 MiB** |
| `nanograde` | 14.87s / **10.13s** | 22.96s / **10.82s** | 87ms / **2ms** | 724ms / **19ms** | 542ms / **1ms** | 14.79s / **2ms** | 137.2 / **4.8 MiB** | 2.3 / **1.5 MiB** |
| `nanoversion` | 3.32s / **2.46s** | 5.98s / **2.71s** | 36ms / **1ms** | 947ms / **41ms** | 543ms / **1ms** | 3.21s / **2ms** | 125.6 / **34.1 MiB** | 64.0 / **8.2 MiB** |
| `libnanocode` | 26.45s / **16.72s** | 173.80s / **34.72s** | 137ms / **3ms** | 1.91s / 6.76s | 1.50s / **2ms** | 26.42s / **7ms** | 563.4 / 695.5 MiB | 92.0 / 142.7 MiB |
| `nanocode` | 106.88s / **92.61s** | 146.85s / **91.88s** | 234ms / **3ms** | 8.82s / 43.23s^1 | 8.24s / **5ms** | 100.47s / **187ms** | 1711.6 / 2439.8 MiB | 627.3 / 1282.8 MiB |
| `libkrun` | not in this sweep | — | — | — | — | — | — | — |
| `nanofactory` | not attempted (private repo) | — | — | — | — | — | — | — |
| **North-Star** | **`<=10s` nanocode (`10-30x` LLVM)** | **`<=15-20s` nanocode (`5-10x` LLVM)** | **`<5ms` everywhere** | **`<25ms` body / `<100ms` any edit** | **`<10ms` everywhere** | **`<100ms` everywhere** | **LLVM parity** | **LLVM parity** |

1. Caused by `direct.rs` running cold-front on large incremental units; addressed in `6f5e7ea` (awaiting 96-core re-measurement).

### Expanded Ecosystem Corpus (`c763667`, `--runs 1`, debug `LLVM / nanorust`)

All 4/4 attempted ecosystem repos passed end-to-end and beat LLVM on cold debug, no-op, comment, fresh worktree, and binary size.

| Repo | Cold debug | No-op | Body edit | Comment edit | Fresh worktree | Debug size | Status / Notes |
| --- | --- | --- | --- | --- | --- | --- | --- |
| `alloy-core` | 7.98s / **7.01s** | 106ms / **1ms** | 1.21s / 2.10s | 999ms / **1ms** | 8.00s / **3ms** | 29.5 / **6.9 MiB** | PASS (`0` fallbacks, `78` nr / `1` LLVM; `2,667x` worktree) |
| `alloy` | 22.63s / **17.88s** | 251ms / **4ms** | 1.17s / **1.09s** | 960ms / **2ms** | 22.64s / **8ms** | 11.9 / **3.1 MiB** | PASS (`0` fallbacks, `477` nr / `4` LLVM; `2,830x` worktree; down from `134.27s`) |
| `foundry` | 108.37s / **96.37s** | 598ms / **4ms** | 2.56s / **557ms** | 2.49s / **4ms** | 108.08s / **10ms** | 587.9 / **406.2 MiB** | PASS (`2` fallbacks, `104` nr / `1` LLVM; `4.6x` edit, `10,808x` worktree) |
| `tempo` | 158.47s / **132.89s**^1 | 534ms / **4ms** | 2.88s / **662ms** | 2.71s / **4ms** | 163.89s / **13ms** | 777.1 / **463.3 MiB** | PASS (`2` fallbacks at `c763667`^1; `4.4x` edit, `12,607x` worktree) |
| `reth` | not attempted | — | — | — | — | — | not attempted in this run |

1. At `eb82600` (post-`dd85965` EVEX), `commonware-cryptography` compiled with `NANORUST_NO_FALLBACK=1` and full 1,095-crate `tempo --bin tempo` cold debug completed in `99.65 s` (`1,090/1,095` nanorust, `1,091/1,095` cacheable).

### Generated-Code Release Runtime (`nanorust-bench runtime`, `9932b76`, median of 2 runs)

Both arms (LLVM `-O3` and nanorust `9932b76`) measured together in the same
run on the same box and commit. All **6/6** specs ran and matched LLVM `-O3`
stdout FNV-1a hash (`hash_match = yes`). 6-spec geomean: **`1.108x`**
(down from `1.132x` at `685086a`, `1.153x` at `dd36597`, and `1.466x` at
`16acc49`; 4/6 pass `<= 1.10x`). Target: **`<= 1.00x` geomean** (`<= 1.05x`
worst-case spec).

| Repo | Spec | LLVM `-O3` | nanorust `9932b76` | nanorust / LLVM | `<= 1.05x` | Hash match |
| --- | --- | ---: | ---: | ---: | --- | --- |
| `harnesslang` | `hl sim --target cloudflare --seeds 0..200 examples/agent.hl` | 1227.0 ms | **1301.9 ms** | **1.06x** | FAIL | yes |
| `nanograde` | `nanograde-sim --seeds 64` | 3665.2 ms | **3893.6 ms** | **1.06x** | FAIL | yes |
| `nanoversion` | `nanoversion-sim --seeds 0..32` | 17986.5 ms | **19245.4 ms** | **1.07x** | FAIL | yes |
| `nanocode` | `nanocode-sim --seeds 0..16` | 951.7 ms | **1147.2 ms** | **1.21x** | FAIL | yes |
| `nanocode` | `nanocode-sim --scenario turns --seeds 0..16` | 15.9 ms | **20.3 ms** | **1.28x** | FAIL | yes |
| `nanocode` | `nanocode-sim --scenario executor --seeds 0..16` | 3003.6 ms | **3003.7 ms** | **1.00x** | PASS | yes |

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
