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

Last measured at `f29c5ef` on 96-core `c7i.metal-24xl` x86_64 Linux
(`jobs=default (96)`, `--runs 3` median across all 7 public repos; `nanofactory`
was not attempted due to private repository access). All three arms (LLVM
`rustc 1.102.0-nightly 8eb778d04`, Forge `v0.1.8 971009de`, nanorust `f29c5ef`)
were measured together on the same bare-metal box. All **7/7** public repos
built `ok=3/3` in both debug and release on nanorust with **0 LLVM fallbacks**.
Self-hosting built **`29/29`** workspace crates natively in **`22.37 s`** wall
with **0 LLVM fallbacks** and stage-1 `nanorust-jit verify` passed 100%.

Open regressions measured on `f29c5ef` (active targets for the next cycle):
1. `SWEEP_SEEDS=100 ./scripts/check` failed with `10` `nanorust-sim` failures: `9` x86_64 `EncodingMismatch` (`Pxor` emitted as `xorps` and label displacement shifts on `Jmp`/`Jcc`) and `1` `FncacheThreads` multi-thread determinism mismatch (`seed=98`).
2. Release runtime 6-spec geomean regressed from `1.127x` (`689decc`) to `1.189x` (`nanoversion` `1.17x -> 1.39x`, `nanocode-sim` `1.18x -> 1.28x`, `nanocode turns` `1.23x -> 1.38x`).
3. Debug `edit` regressed to `286.89 s` on `libkrun` (only `14 ms` in codegen+lowering+queries), `8.45 s` on `libnanocode`, `6.63 s` on `nanocode` (`189 ms` in codegen+lowering+queries+link), and `53 ms` on `harnesslang`; `libnanocode` `worktree` had an intermittent cache miss (`7 ms` min, `10.88 s` median).
4. `libnanocode` release artifact total jumped from `110.7 MiB` to `314.0 MiB` (vs LLVM `91.9 MiB`), even though `nanocode-sim` release shrank to **`194.7 MiB`** (`0.946x` LLVM `206.0 MiB`, smaller than both LLVM and Forge).

### Build Wall-Clock & Artifact Sizes (`f29c5ef`, 7/8 repos attempted, `--runs 3`)

Format: `LLVM / Forge / nanorust`. All 7/7 attempted repos passed `ok=3/3` on all arms.

| Repo | Cold debug | Cold release | No-op | Body edit | Comment edit | Fresh worktree | Rel size (LLVM / Forge / nanorust) |
| --- | --- | --- | --- | --- | --- | --- | --- |
| `harnesslang` | 11.56s / 4.82s / **4.02s** | 19.21s / 6.88s / **6.01s** | 34ms / 15ms / **1ms** | 324ms / 238ms / **53ms** | 215ms / 152ms / **1ms** | 11.52s / 782ms / **2ms** | 45.4 / 12.8 / **7.0 MiB** |
| `nanoevolve` | 4.53s / 2.89s / **3.23s** | 7.25s / 3.61s / **3.63s** | 29ms / 17ms / **1ms** | 186ms / 180ms / **10ms** | 117ms / 105ms / **1ms** | 4.53s / 364ms / **1ms** | 14.3 / 6.6 / **2.0 MiB** |
| `nanograde` | 14.83s / 9.48s^1 / **6.99s** | 22.94s / 12.15s^1 / **9.16s** | 89ms / 70ms / **1ms** | 714ms / 1.09s / **20ms** | 533ms / 531ms / **1ms** | 14.73s / 1.60s / **3ms** | 2.3 / 1.3 / **1.4 MiB** |
| `nanoversion` | 3.25s / 1.67s / **1.97s** | 5.88s / 2.64s / **2.42s** | 37ms / 16ms / **1ms** | 937ms / 1.85s / **38ms** | 549ms / 554ms / **1ms** | 3.19s / 231ms / **2ms** | 63.9 / 30.0 / **7.5 MiB** |
| `libkrun` | 9.19s / 6.60s / **6.63s** | 10.28s / 9.48s / **7.15s** | 80ms / 72ms / **2ms** | 601ms / 1.56s / **286.89s** | 580ms / 1.14s / **3ms** | 9.18s / 4.23s / **5ms** | 1.2 / 0.9 / **0.7 MiB** |
| `libnanocode` | 26.47s / 25.44s / **14.42s** | 173.77s / 38.14s / **26.38s** | 138ms / 125ms / **3ms** | 1.87s / 2.47s / **8.45s** | 1.47s / 1.72s / **2ms** | 26.46s / 15.40s / **10.88s** | 91.9 / 208.0 / **314.0 MiB** |
| `nanocode` | 107.16s / 118.87s^2 / **86.91s** | 147.44s / 126.49s^2 / **90.33s** | 244ms / 266ms / **4ms** | 8.84s / 38.75s / **6.63s** | 8.21s / 7.99s / **6ms** | 99.69s / 59.04s / **266ms** | 627.3 / 637.0 / **1260.0 MiB** |
| `nanofactory` | not attempted (private repo) | — | — | — | — | — | — |
| **North-Star** | **`<=10s` nanocode (`10-30x` LLVM)** | **`<=15-20s` nanocode (`5-10x` LLVM)** | **`<5ms` everywhere** | **`<25ms` body / `<100ms` any edit** | **`<10ms` everywhere** | **`<100ms` everywhere** | **LLVM parity** |

1. `nanograde`: Forge had `2` LLVM fallbacks in both debug and release; nanorust had `fallbacks=0`.
2. `nanocode`: Forge had `2` LLVM fallbacks in debug and `3` in release; nanorust had `fallbacks=0`.

### Component Speed-of-Light Bounds (`nanocode`)

| Component | Baseline (`16acc49`) | Previous (`689decc`, j=96) | Current (`f29c5ef`, j=96) | Target / Bound | Status |
| --- | ---: | ---: | ---: | ---: | --- |
| `nanocode` cold-dbg `rustc-queries` | 26.23 s | 20.37 s | **14.42 s** | 30 ms | bypass via own front end |
| `nanocode` cold-dbg `lowering` | 40.31 s | 25.70 s | 32.22 s | 370 ms | cross-crate mono dedup + front |
| `nanocode` cold-dbg `codegen` | 48.13 s | 65.89 s | 76.30 s | 687 ms | static arenas + template/fncache |
| `nanocode` cold-rel `codegen` | 139.59 s | 168.67 s | 184.57 s | 1.50 s | regalloc/lower speedup + premapped deps |
| `nanocode` cold-rel `optimize` | — | 2.53 s | **2.16 s** | — | fast |
| `nanocode` cold-dbg / rel `link` | — | 2.09 s / 1.51 s | **1.97 s / 1.35 s** | `<150 ms` | parallelize cold link |
| `nanocode` worktree `worktree` | 38.55 s | 208 ms (264 ms total) | 220 ms (266 ms total) | `<100 ms` | parallel staging + cut metadata scan |
| `nanocode` comment `journal` | — | 5 ms (total) | 6 ms (total) | `<10 ms` | target met everywhere |
| `nanocode-sim` rel binary size | — | 228.8 MiB | **194.7 MiB** | 206.0 MiB (LLVM) | **`0.946x` LLVM** (`.text` `129.3` vs `123.5 MiB`) |

### Generated-Code Release Runtime (`nanorust-bench runtime`, `f29c5ef`, median of 3 runs)

All three arms (LLVM `-O3`, Forge `v0.1.8`, nanorust `f29c5ef`) measured
together in the same run on the same box and commit. All **6/6** specs ran and
matched LLVM `-O3` stdout FNV-1a hash (`hash_match = yes`). 6-spec geomean:
**`1.189x`** (regressed from `1.127x` at `689decc`, down from `1.466x` at
`16acc49`). Target: **`<= 1.00x` geomean** (`<= 1.05x` worst-case spec).

| Repo | Spec | LLVM `-O3` | Forge `v0.1.8` | nanorust `f29c5ef` | nanorust / LLVM | `<= 1.05x` | Hash match |
| --- | --- | ---: | ---: | ---: | ---: | --- | --- |
| `harnesslang` | `hl sim --target cloudflare --seeds 0..200 examples/agent.hl` | 1227.1 ms | 1196.4 ms (0.98x) | **1315.4 ms** | **1.07x** | FAIL | yes |
| `nanograde` | `nanograde-sim --seeds 64` | 3675.2 ms | 3491.3 ms (0.95x) | **3953.8 ms** | **1.08x** | FAIL | yes |
| `nanoversion` | `nanoversion-sim --seeds 0..32` | 17992.0 ms | 23091.1 ms (1.28x) | **25047.8 ms** | **1.39x** | FAIL | yes |
| `nanocode` | `nanocode-sim --seeds 0..16` | 955.9 ms | 970.6 ms (1.02x) | **1220.4 ms** | **1.28x** | FAIL | yes |
| `nanocode` | `nanocode-sim --scenario turns --seeds 0..16` | 15.5 ms | 16.5 ms (1.06x) | **21.4 ms** | **1.38x** | FAIL | yes |
| `nanocode` | `nanocode-sim --scenario executor --seeds 0..16` | 3003.4 ms | 2993.3 ms (1.00x) | **3003.6 ms** | **1.00x** | PASS | yes |

### JIT Microbenchmarks (`nanorust-jit bench`, `f29c5ef`)

| Benchmark | Measured (`f29c5ef`) | Detail |
| --- | ---: | --- |
| Cold lazy start (200 fns) | **18.52x** faster than AOT | `753.2 us` vs `13948.7 us`; `VERIFY_OK` 82 cases, 1435 calls, 311/311 template hits (100%), 0 fallbacks |
| Live hot-patch (100 patches) | **0.8 us** p50 | `p95=1.0 us`, `p99=8.9 us`; ELF real-world hotpatch `0.7 us` |
| In-memory ELF `.o` loader (200 fns) | **123.63x** faster than `cc` | `99.0 us` vs `12234.2 us`; `ELF_LOADER_OK` |
| Zero-link selective JIT test | **0.10-0.11 ms** vs `59.7-59.9 ms` | `rustc_std` 2 tests (`~550-600x` faster than `rustc`); 50-test hotpatch `5.1-5.5 us` |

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
