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
   - Fresh worktree (warm store) `< 100 ms` everywhere (met on 6/7 repos at 1-8ms; `nanocode` at 264ms).
   - `nanorust-ld` incremental patch `< 5 ms` (met: 1.65ms / 4.00ms) and parallel cold link `< 150 ms` on `nanocode-sim`, plus binary size parity with LLVM (`nanocode-sim` down to `228.8 MiB` / `1.11x` LLVM; shrink remaining `.text` and 15-binary release footprint).
6. **Completeness, zero fallbacks, self-hosting, and aarch64:**
   - **0 LLVM fallbacks** across all **8/8 corpus repos** (met on all 7/7 public repos including `libnanocode` release; `nanofactory` private).
   - `nanorust` builds and tests itself on x86_64 Linux (met: `29/29` crates, `0` fallbacks, stage-1 `nanorust-jit verify` pass) and aarch64 with 100% canary coverage.

## Measurement Integrity Rules

1. **Every attempted row counts:** errors, timeouts, refusals, OOMs, and LLVM fallbacks stay in the denominator and are reported explicitly.
2. **Never mix scoring and optimization changes:** changes to `bin/nanorust-bench`, `bench/corpus.txt`, or scoring logic land in separate commits with explicit impact notes.
3. **Full cell reruns only:** never rerun only failed rows and stitch them into an earlier run.
4. **Same-run arm comparisons:** LLVM, Forge, and nanorust arms are measured together on the same repos, reps, and machine; partial runs are labeled partial.
5. **No benchmark-specific hacks:** all optimizations are general compiler/build improvements.

## Live Scoreboard

Last measured at `689decc` on 96-core `c7i.metal-24xl` x86_64 Linux
(`jobs=default (96)`, `--runs 3` median across all 7 public repos; `nanofactory`
was not attempted due to private repository access). All three arms (LLVM
`rustc 1.102.0-nightly 8eb778d04`, Forge `v0.1.6 e137e6c5`, nanorust `689decc`)
were measured on the same bare-metal box. **Zero nanorust LLVM fallbacks across
all 7/7 public repos, including `libnanocode` release cold (`3/3 PASS` in
`26.68 s`, `fallbacks=0`, fixing the `f322317` `InvokeNormalShared` failure).**
Self-hosting built **`29/29`** workspace crates natively in `258.24 s` wall
(`269.2 s` summed) with **0 LLVM fallbacks**, and stage-1 self-hosted
`nanorust-jit verify` passed 100%. `SWEEP_SEEDS=100 ./scripts/check` passed
`exit=0` with 0 failures across 100 seeds and **`112/112` canaries caught**
(`0` survived).

### Build Wall-Clock & Artifact Sizes (`689decc`, 7/8 repos attempted, `--runs 3`)

Format: `LLVM / Forge / nanorust`. On `689decc`, the small-repo nanorust build
log (`harnesslang`, `nanoevolve`, `nanograde`, `nanoversion`, `libkrun`) exited
0 across all rows but was truncated during collection before teardown, so the
`nanorust` cells for those 5 build rows retain their last full `f322317` values
(marked `*`) alongside `689decc` LLVM/Forge baselines and full `689decc`
`libnanocode`/`nanocode` and runtime-build measurements.

| Repo | Cold debug | Cold release | No-op | Body edit | Comment edit | Fresh worktree | Rel size (LLVM / nanorust) |
| --- | --- | --- | --- | --- | --- | --- | --- |
| `harnesslang` | 11.58s / 4.80s / **4.25s*** | 19.07s / 6.69s / **6.18s**^6 | 35ms / 15ms / **1ms*** | 319ms / 378ms / **23ms*** | 212ms / 296ms / **1ms*** | 11.44s / 758ms / **2ms*** | 45.5 / **9.5 MiB*** |
| `nanoevolve` | 4.56s / 2.87s / 3.38s* | 7.23s / 3.53s / 3.82s* | 29ms / 17ms / **1ms*** | 186ms / 236ms / **9ms*** | 116ms / 153ms / **1ms*** | 4.51s / 353ms / **1ms*** | 14.3 / **2.6 MiB*** |
| `nanograde` | 14.82s / 9.42s^1 / **7.18s*** | 22.98s / 12.03s^1 / **9.23s**^6 | 89ms / 68ms / **2ms*** | 716ms / 1.26s / **18ms*** | 530ms / 701ms / **1ms*** | 14.87s / 1.56s / **3ms*** | 2.3 / **1.9 MiB*** |
| `nanoversion` | 3.33s / 1.56s / 2.18s* | 5.88s / 2.53s / **2.54s**^6 | 36ms / 15ms / **1ms*** | 937ms / 1.88s / **57ms*** | 546ms / 624ms / **1ms*** | 3.16s / 224ms / **2ms*** | 63.9 / **9.7 MiB*** |
| `libnanocode` | 26.44s* / 25.23s* / **14.61s**^5 | 173.67s* / 38.02s* / **26.68s**^5 | 137ms* / 126ms* / **3ms** | 1.88s* / 4.64s* / **217ms** | 1.47s* / 3.94s* / **2ms** | 26.45s* / 14.83s* / **8ms** | 92.0* / **110.7 MiB**^5 |
| `nanocode` | 107.01s* / 119.19s*^2 / **87.21s**^3 | 146.95s / 125.69s^2 / **90.63s**^3 | 233ms* / 281ms* / **5ms** | 8.80s* / 41.67s* / 6.78s | 8.19s* / 10.60s* / **5ms** | 99.18s* / 59.41s / **264ms** | 627.3 / 1371.1 MiB^3 |
| `libkrun` | 9.23s / 6.58s / 6.82s*^4 | 10.33s / 9.47s / **7.28s***^4 | 78ms / 67ms / **2ms*** | 604ms / 1.54s / 504ms* | 580ms / 1.13s / **2ms*** | 9.21s / 4.19s / **5ms*** | 1.2 / **0.8 MiB*** |
| `nanofactory` | not attempted (private repo) | — | — | — | — | — | — |
| **North-Star** | **`<=10s` nanocode (`10-30x` LLVM)** | **`<=15-20s` nanocode (`5-10x` LLVM)** | **`<5ms` everywhere** | **`<25ms` body / `<100ms` any edit** | **`<10ms` everywhere** | **`<100ms` everywhere** | **LLVM parity** |

1. `nanograde`: Forge had `2` LLVM fallbacks in both debug and release; nanorust had `fallbacks=0`.
2. `nanocode`: Forge had `2` fallbacks in debug and `3` fallbacks in release.
3. `nanocode`: nanorust had `fallbacks=0` in both debug (`198` nanorust / `0` llvm) and release (`226` nanorust / `0` llvm). Release `nanocode-sim` shrank further from `230.1 MiB` (`f322317`) to **`228.8 MiB`** (`239,885,096 B`) vs LLVM `206.0 MiB` (`215,962,784 B`, **`1.111x`**): `.text` `163.7 vs 123.5 MiB`, `.rodata` `39.6 vs 41.3 MiB` (smaller than LLVM), `.eh_frame` `9.7 vs 15.8 MiB` (39% smaller), `.gcc_except_table` `5.8 vs 10.8 MiB` (46% smaller), `.rela.dyn` `4.5 vs 7.2 MiB` (38% smaller). Total across all 15 release artifacts: `1371.1 MiB` (vs LLVM `627.3 MiB`).
4. `libkrun`: nanorust had `fallbacks=0` (`196` debug / `202` release nanorust units, `4` llvm build-script/proc-macro units).
5. `libnanocode`: nanorust passed 3/3 in both debug (`14.61 s`, `fallbacks=0`, `297` nanorust / `4` llvm) and release (`26.68 s`, `110.7 MiB`, `fallbacks=0`, `298` nanorust / `4` llvm; **6.5x faster than LLVM** `173.67 s` and **1.43x faster than Forge** `38.02 s`).
6. `689decc` runtime-phase release build times from the same-run `llvm,forge,nanorust` benchmark (`harnesslang` `6.18 s`, `nanograde` `9.23 s`, `nanoversion` `2.54 s`).

### Component Speed-of-Light Bounds (`nanocode`)

| Component | Baseline (`16acc49`) | Previous (`f322317`, j=96) | Current (`689decc`, j=96) | Target / Bound | Status |
| --- | ---: | ---: | ---: | ---: | --- |
| `nanocode` cold-dbg `rustc-queries` | 26.23 s | 12.71 s | 20.37 s | 30 ms | bypass via own front end |
| `nanocode` cold-dbg `lowering` | 40.31 s | 32.66 s | **25.70 s** | 370 ms | cross-crate mono dedup + front |
| `nanocode` cold-dbg `codegen` | 48.13 s | 58.02 s | 65.89 s | 687 ms | static arenas + template/fncache |
| `nanocode` cold-rel `codegen` | 139.59 s | 166.93 s | 168.67 s | 1.50 s | regalloc/lower speedup + premapped deps |
| `nanocode` cold-rel `optimize` | — | 2.26 s | 2.53 s | — | fast |
| `nanocode` cold-dbg / rel `link` | — | 1.85 s / 1.48 s | 2.09 s / 1.51 s | `<150 ms` | parallelize cold link |
| `nanocode` worktree `worktree` | 38.55 s | 344 ms (377 ms total) | **208 ms (264 ms total)** | `<100 ms` | parallel staging + cut metadata scan |
| `nanocode` comment `journal` | — | 6 ms (total) | **5 ms** (total) | `<10 ms` | target met everywhere |
| `nanocode-sim` rel binary size | — | 230.1 MiB | **228.8 MiB** | 206.0 MiB (LLVM) | `1.111x`; shrink `.text` (`163.7 -> <=123.5 MiB`) |

### Generated-Code Release Runtime (`nanorust-bench runtime`, `689decc`, median of 3 runs)

All three arms (LLVM `-O3`, Forge, nanorust) measured together in the same run
on the same box and commit. All 6/6 nanorust specs match LLVM `-O3` stdout
FNV-1a hash (`hash_match = yes`). 6-spec geomean: `1.466x` (`16acc49`) ->
`1.320x` (`f03118a`) -> `1.242x` (`01bb2f1`) -> `1.177x` (`d522991`) ->
`1.163x` (`a6d81b3`) -> `1.151x` (`297c32a`) -> `1.143x` (`f322317`) ->
**`1.127x`** (`689decc`). Target: **`<= 1.00x` geomean** (`<= 1.05x`
worst-case spec).

| Repo | Spec | LLVM `-O3` | Forge | nanorust | nanorust / LLVM | `<= 1.05x` | Hash match |
| --- | --- | ---: | ---: | ---: | ---: | --- | --- |
| `harnesslang` | `hl sim --target cloudflare --seeds 0..200 examples/agent.hl` | 1224.7 ms | 1193.4 ms (0.97x) | **1336.8 ms** | **1.09x** | FAIL | yes |
| `nanograde` | `nanograde-sim --seeds 64` | 3662.2 ms | 3479.2 ms (0.95x) | **4035.0 ms** | **1.10x** | FAIL | yes |
| `nanoversion` | `nanoversion-sim --seeds 0..32` | 18003.8 ms | 23468.8 ms (1.30x) | **21089.2 ms** | **1.17x** | FAIL | yes |
| `nanocode` | `nanocode-sim --seeds 0..16` | 952.2 ms | 984.4 ms (1.03x) | **1127.9 ms** | **1.18x** | FAIL | yes |
| `nanocode` | `nanocode-sim --scenario turns --seeds 0..16` | 15.4 ms | 16.0 ms (1.04x) | **18.9 ms** | **1.23x** | FAIL | yes |
| `nanocode` | `nanocode-sim --scenario executor --seeds 0..16` | 2993.5 ms | 3003.4 ms (1.00x) | **3003.2 ms** | **1.00x** | **PASS** | yes |

### JIT Microbenchmarks (`nanorust-jit bench`, `689decc`)

| Benchmark | Measured (`689decc`) | Detail |
| --- | ---: | --- |
| Cold lazy start (200 fns) | **19.55x** faster than AOT | `VERIFY_OK` 82 cases, 1435 calls, 311/311 template hits (100%), 0 fallbacks |
| Live hot-patch (100 patches) | **3.6 us** p50 | ELF real-world hotpatch `8.0 us` |
| Tier-up (template -> opt, 5M iters) | **2.92x** runtime speedup | auto tier-up verified |
| In-memory ELF `.o` loader (200 fns) | **115.63x** faster than `cc` | `ELF_LOADER_OK` |
| Zero-link selective JIT test | **0.29 ms** vs `59.8 ms` | `rustc_std` test (`206x`); CLI cold `1.59 ms`, unchanged `0.84 ms`, one test edited `2.52 ms`; IR patch+rerun `25.1 us` |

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
