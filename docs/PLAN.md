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
   - Fresh worktree (warm store) `< 100 ms` everywhere (met on 6/7 repos at 1-8ms; `nanocode` at 377ms).
   - `nanorust-ld` incremental patch `< 5 ms` (met: 1.65ms / 4.00ms) and parallel cold link `< 150 ms` on `nanocode-sim`, plus binary size parity with LLVM (`nanocode-sim` down to `230.1 MiB` / `1.12x` LLVM; shrink remaining `.text` and 15-binary release footprint).
6. **Completeness, zero fallbacks, self-hosting, and aarch64:**
   - **0 LLVM fallbacks** across all **8/8 corpus repos** (0 fallbacks on all succeeding builds; fix `libnanocode` release `InvokeNormalShared` IR verifier failure; `nanofactory` private).
   - `nanorust` builds and tests itself on x86_64 Linux (met: `29/29` crates, `0` fallbacks, stage-1 `nanorust-jit verify` pass) and aarch64 with 100% canary coverage.

## Measurement Integrity Rules

1. **Every attempted row counts:** errors, timeouts, refusals, OOMs, and LLVM fallbacks stay in the denominator and are reported explicitly.
2. **Never mix scoring and optimization changes:** changes to `bin/nanorust-bench`, `bench/corpus.txt`, or scoring logic land in separate commits with explicit impact notes.
3. **Full cell reruns only:** never rerun only failed rows and stitch them into an earlier run.
4. **Same-run arm comparisons:** LLVM, Forge, and nanorust arms are measured together on the same repos, reps, and machine; partial runs are labeled partial.
5. **No benchmark-specific hacks:** all optimizations are general compiler/build improvements.

## Live Scoreboard

Last measured at `f322317` on 96-core `c7i.metal-24xl` x86_64 Linux
(`jobs=default (96)`, `--runs 3` median across all 7 public repos; `nanofactory`
was not attempted due to private repository access). All three arms (LLVM
`rustc 1.102.0-nightly 8eb778d04`, Forge `v0.1.6 e137e6c5`, nanorust `f322317`)
were measured together on the same box and run. **Zero nanorust LLVM fallbacks
across all succeeding builds; `libnanocode` release cold failed 0/3 with
`error: invalid IR: f160 inst72: InvokeNormalShared { block: Block(4) }` after
301/302 crates succeeded (tracked P0 fix).** Self-hosting built **`29/29`**
workspace crates natively in `219.2 s` with **0 LLVM fallbacks** (up from
`28/29` at `297c32a`), and stage-1 self-hosted `nanorust-jit verify` passed
100%. `SWEEP_SEEDS=100 ./scripts/check` passed all simulation sweeps
(`reducer,ir,opt,encodings,objects,keys,fncache`, `native`, `rust`, `crates`,
`incr`, `syntax`, `export`, `front`) with 0 failures, then exited 1 in
`incr-corpus` on `nanoversion-http` (`webpki-roots` missing from offline cargo
cache) before reaching `--canaries`.

### Build Wall-Clock & Artifact Sizes (`f322317`, 7/8 repos attempted, `--runs 3`)

Format: `LLVM / Forge / nanorust`. Body edit improved 7-27x on 5/7 repos
(`harnesslang` `155->23ms`, `nanoevolve` `119->9ms`, `nanograde` `463->18ms`,
`nanoversion` `1040->57ms`, `libnanocode` `5010->184ms`); `nanocode`
(`6.43s`) and `libkrun` (`504ms`, `cdylib`) remain primary edit targets.

| Repo | Cold debug | Cold release | No-op | Body edit | Comment edit | Fresh worktree | Rel size (LLVM / nanorust) |
| --- | --- | --- | --- | --- | --- | --- | --- |
| `harnesslang` | 11.51s / 4.74s / **4.25s** | 19.20s / 6.71s / **6.31s** | 35ms / 14ms / **1ms** | 330ms / 377ms / **23ms** | 215ms / 296ms / **1ms** | 11.50s / 759ms / **2ms** | 45.5 / **9.5 MiB** |
| `nanoevolve` | 4.54s / 2.88s / 3.38s | 7.25s / 3.54s / 3.82s | 29ms / 17ms / **1ms** | 187ms / 232ms / **9ms** | 120ms / 153ms / **1ms** | 4.51s / 354ms / **1ms** | 14.3 / **2.6 MiB** |
| `nanograde` | 14.82s / 9.42s^1 / **7.18s** | 22.98s / 11.92s^1 / **9.43s** | 89ms / 69ms / **2ms** | 719ms / 1.26s / **18ms** | 536ms / 705ms / **1ms** | 14.84s / 1.56s / **3ms** | 2.3 / **1.9 MiB** |
| `nanoversion` | 3.21s / 1.61s / 2.18s | 5.91s / 2.58s / 2.66s | 35ms / 16ms / **1ms** | 944ms / 1.87s / **57ms** | 545ms / 628ms / **1ms** | 3.20s / 224ms / **2ms** | 63.9 / **9.7 MiB** |
| `libnanocode` | 26.44s / 25.23s / **14.31s** | 173.67s / 38.02s / **FAIL (0/3)**^5 | 137ms / 126ms / **3ms** | 1.88s / 4.64s / **184ms** | 1.47s / 3.94s / **2ms** | 26.45s / 14.83s / **8ms** | 92.0 / FAIL^5 |
| `nanocode` | 107.01s / 119.19s^2 / **87.38s**^3 | 147.17s / 125.04s^2 / **90.66s**^3 | 233ms / 281ms / **4ms** | 8.80s / 41.67s / 6.43s | 8.19s / 10.60s / **6ms** | 99.18s / 59.33s / 377ms | 627.3 / 1373.8 MiB^3 |
| `libkrun` | 9.22s / 6.58s / 6.82s^4 | 10.23s / 9.35s / **7.28s**^4 | 78ms / 67ms / **2ms** | 600ms / 1.55s / 504ms | 578ms / 1.12s / **2ms** | 9.18s / 4.20s / **5ms** | 1.2 / **0.8 MiB** |
| `nanofactory` | not attempted (private repo) | — | — | — | — | — | — |
| **North-Star** | **`<=10s` nanocode (`10-30x` LLVM)** | **`<=15-20s` nanocode (`5-10x` LLVM)** | **`<5ms` everywhere** | **`<25ms` body / `<100ms` any edit** | **`<10ms` everywhere** | **`<100ms` everywhere** | **LLVM parity** |

1. `nanograde`: Forge had `2` LLVM fallbacks in both debug and release; nanorust had `fallbacks=0` (`61` nanorust / `1` llvm).
2. `nanocode`: Forge had `2` fallbacks in debug and `3` fallbacks in release.
3. `nanocode`: nanorust had `fallbacks=0` in both debug (`198` nanorust / `0` llvm) and release (`226` nanorust / `0` llvm). Release `nanocode-sim` shrank from `375 MiB` (`297c32a`) to **`230.1 MiB`** vs LLVM `206.0 MiB` (**`1.12x`**): `.text` `165.4 vs 123.5 MiB`, `.rodata` `39.6 vs 41.3 MiB` (smaller than LLVM), `.eh_frame` `9.7 vs 15.8 MiB` (39% smaller), `.gcc_except_table` `5.5 vs 10.8 MiB` (49% smaller), `.rela.dyn` `4.5 vs 7.2 MiB` (38% smaller). Total across all 15 release artifacts dropped `1729.0 -> 1373.8 MiB` (vs LLVM `627.3 MiB`).
4. `libkrun`: nanorust had `fallbacks=0` in both debug (`196` nanorust / `4` llvm) and release (`202` nanorust / `4` llvm).
5. `libnanocode` release cold failed 0/3 on the final crate (`libnanocode` lib, after 301/302 crates succeeded at `24.53s`): `error: invalid IR: f160 inst72: InvokeNormalShared { block: Block(4) }`.

### Component Speed-of-Light Bounds (`nanocode`)

| Component | Baseline (`16acc49`) | Previous (`297c32a`, j=96) | Current (`f322317`, j=96) | Target / Bound | Status |
| --- | ---: | ---: | ---: | ---: | --- |
| `nanocode` cold-dbg `rustc-queries` | 26.23 s | 11.79 s | 12.71 s | 30 ms | bypass via own front end |
| `nanocode` cold-dbg `lowering` | 40.31 s | 31.65 s | 32.66 s | 383 ms | cross-crate mono dedup + front |
| `nanocode` cold-dbg `codegen` | 48.13 s | 62.27 s | 58.02 s | 717 ms | static arenas + template/fncache |
| `nanocode` cold-rel `codegen` | 139.59 s | 202.56 s | 166.93 s | 1.58 s | regalloc/lower speedup + premapped deps |
| `nanocode` cold-rel `optimize` | — | 2.10 s | 2.26 s | — | fast |
| `nanocode` cold-dbg / rel `link` | — | 2.05 s / 1.33 s | 1.85 s / 1.48 s | `<150 ms` | parallelize cold link |
| `nanocode` worktree `worktree` | 38.55 s | 252 ms | 344 ms (377 ms total) | `<100 ms` | parallel staging + cut metadata scan |
| `nanocode` comment `journal` | — | 6 ms | **6 ms** (total) | `<10 ms` | target met everywhere |
| `nanocode-sim` rel binary size | — | 375.0 MiB | **230.1 MiB** | 206.0 MiB (LLVM) | `1.12x`; shrink `.text` (`165.4 -> <=123.5 MiB`) |

### Generated-Code Release Runtime (`nanorust-bench runtime`, `f322317`, median of 3 runs)

All three arms (LLVM `-O3`, Forge, nanorust) measured together on the same box
and commit. All 6/6 nanorust specs match LLVM `-O3` stdout FNV-1a hash
(`hash_match = yes`). 6-spec geomean: `1.466x` (`16acc49`) -> `1.320x`
(`f03118a`) -> `1.242x` (`01bb2f1`) -> `1.177x` (`d522991`) -> `1.163x`
(`a6d81b3`) -> `1.151x` (`297c32a`) -> **`1.143x`** (`f322317`). Target:
**`<= 1.00x` geomean** (`<= 1.05x` worst-case spec).

| Repo | Spec | LLVM `-O3` | Forge | nanorust | nanorust / LLVM | `<= 1.05x` | Hash match |
| --- | --- | ---: | ---: | ---: | ---: | --- | --- |
| `harnesslang` | `hl sim --target cloudflare --seeds 0..200 examples/agent.hl` | 1223.3 ms | 1193.6 ms (0.98x) | **1340.4 ms** | 1.10x | FAIL | yes |
| `nanograde` | `nanograde-sim --seeds 64` | 3693.1 ms | 3505.2 ms (0.95x) | **4103.9 ms** | 1.11x | FAIL | yes |
| `nanoversion` | `nanoversion-sim --seeds 0..32` | 18012.7 ms | 23505.6 ms (1.30x) | **21272.1 ms** | 1.18x | FAIL | yes |
| `nanocode` | `nanocode-sim --seeds 0..16` | 966.4 ms | 996.6 ms (1.03x) | **1149.6 ms** | 1.19x | FAIL | yes |
| `nanocode` | `nanocode-sim --scenario turns --seeds 0..16` | 14.5 ms | 16.2 ms (1.12x) | **18.9 ms** | 1.30x | FAIL | yes |
| `nanocode` | `nanocode-sim --scenario executor --seeds 0..16` | 3002.8 ms | 3003.4 ms (1.00x) | **3002.9 ms** | **1.00x** | **PASS** | yes |

### JIT Microbenchmarks (`nanorust-jit bench`, `f322317`)

| Benchmark | Measured (`f322317`) | Detail |
| --- | ---: | --- |
| Cold lazy start (200 fns) | **23.45x** faster than AOT | `662.0 us` JIT vs `15.52 ms` AOT |
| Live hot-patch (100 patches) | **3.3 us** p50 | p95 `4.9 us` |
| Tier-up (template -> opt, 5M iters) | **4.62x** runtime speedup | `14.61 ms -> 3.16 ms` (compile `193.4 us`); auto tier-up `4.65x` |
| In-memory ELF `.o` loader (200 fns) | **115.01x** faster than `cc` | `120.9 us` vs `13.90 ms` `cc` |
| Zero-link selective JIT test | **0.38 ms** vs `59.1 ms` | `rustc_std` test (`155x`); CLI cold `2.12 ms`, unchanged `0.71 ms`, one test edited `2.22 ms` |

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
