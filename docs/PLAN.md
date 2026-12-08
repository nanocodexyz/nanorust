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

Last measured at `ee5ebdf` on 96-core `c7i.metal-24xl` x86_64 Linux
(`jobs=default (96)`, `--runs 3` median across all 7 public repos; `nanofactory`
was not attempted due to private repository access). All three arms (LLVM
`rustc 1.102.0-nightly 8eb778d04`, Forge `v0.1.6 e137e6c5`, nanorust `ee5ebdf`)
were measured together on the same bare-metal box. Self-hosting built
**`29/29`** workspace crates natively in **`20.72 s`** wall with **0 LLVM
fallbacks** and stage-1 `nanorust-jit verify` passed 100%.

On `ee5ebdf`, three regressions caused `libkrun`, `libnanocode`, and
`nanocode` builds to fail (`ok=0/3`) and `nanorust-sim --seeds 0..100 --check
native` to catch a `seed=36` miscompilation: (1) template `Udiv`/`Urem`
power-of-two `prepare()`/`emit()` divergence, (2) `cfgopt`/`licm` treating
`NoAlias` params as unconditionally dereferenceable without `NonNull` (plus
`alias::compute_readonly` skipping non-returning blocks), and (3) parallel
`div_ceil` chunk start OOB in `crates/link/src/merge.rs` on 96-core hosts. All
three bugs are fixed on `master` after `ee5ebdf` (next bare-metal sweep in
progress).

### Build Wall-Clock & Artifact Sizes (`ee5ebdf`, 7/8 repos attempted, `--runs 3`)

Format: `LLVM / Forge / nanorust`. Rows that failed on `ee5ebdf` are reported
explicitly as `FAIL (0/3)` alongside the last passing `689decc` baseline in
parentheses.

| Repo | Cold debug | Cold release | No-op | Body edit | Comment edit | Fresh worktree | Rel size (LLVM / nanorust) |
| --- | --- | --- | --- | --- | --- | --- | --- |
| `harnesslang` | 11.62s / 4.86s / **4.06s** | 19.34s / 6.76s / **6.10s** | 35ms / 15ms / **1ms** | 319ms / 378ms / **30ms** | 212ms / 296ms / **1ms** | 11.44s / 758ms / **2ms** | 47.70 / **7.90 MiB** |
| `nanoevolve` | 4.56s / 2.87s / **3.30s** | 7.28s / 3.53s / **3.69s** | 29ms / 17ms / **1ms** | 186ms / 236ms / **10ms** | 116ms / 153ms / **1ms** | 4.51s / 353ms / **1ms** | 15.00 / **2.23 MiB** |
| `nanograde` | 14.84s / 9.42s^1 / **7.03s** | 22.95s / 11.99s^1 / **9.29s** | 89ms / 68ms / **1ms** | 716ms / 1.26s / **20ms** | 530ms / 701ms / **1ms** | 14.87s / 1.56s / **2ms** | 2.42 / **1.67 MiB** |
| `nanoversion` | 3.33s / 1.56s / **2.01s** | 5.89s / 2.21s / **2.51s** | 36ms / 15ms / **1ms** | 937ms / 1.88s / **40ms** | 546ms / 624ms / **1ms** | 3.16s / 224ms / **2ms** | 67.08 / **8.72 MiB** |
| `libnanocode` | FAIL (0/3)^3 (prev 14.61s) | FAIL (0/3)^3 (prev 26.68s) | — | — | — | — | prev 92.0 / 110.7 MiB |
| `nanocode` | FAIL (0/3)^3 (prev 87.21s) | 144.09s / 124.38s^2 / FAIL (0/3)^3 (prev 90.63s) | — | — | — | — | prev 627.3 / 1371.1 MiB |
| `libkrun` | FAIL (0/3)^3 (prev 6.82s) | FAIL (0/3)^3 (prev 7.28s) | — | — | — | — | prev 1.2 / 0.8 MiB |
| `nanofactory` | not attempted (private repo) | — | — | — | — | — | — |
| **North-Star** | **`<=10s` nanocode (`10-30x` LLVM)** | **`<=15-20s` nanocode (`5-10x` LLVM)** | **`<5ms` everywhere** | **`<25ms` body / `<100ms` any edit** | **`<10ms` everywhere** | **`<100ms` everywhere** | **LLVM parity** |

1. `nanograde`: Forge had `2` LLVM fallbacks in both debug and release; nanorust had `fallbacks=0`.
2. `nanocode`: Forge had `2` fallbacks in debug and `3` fallbacks in release.
3. `libkrun`, `libnanocode`, `nanocode` failed on `ee5ebdf` due to the three bugs documented above (all fixed on `master` after `ee5ebdf`). On `689decc` all 7/7 public repos passed with `fallbacks=0` (`nanocode-sim` release `228.8 MiB` / `1.111x` LLVM `206.0 MiB`).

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

### Generated-Code Release Runtime (`nanorust-bench runtime`, `ee5ebdf`, median of 3 runs)

All three arms (LLVM `-O3`, Forge, nanorust) measured together in the same run
on the same box and commit. On `ee5ebdf`, 3/6 specs ran and matched LLVM `-O3`
stdout FNV-1a hash (`hash_match = yes`), while the 3 `nanocode` specs failed
to build due to the bugs fixed on `master` after `ee5ebdf`. Last full 6-spec
geomean (`689decc`): **`1.127x`** (down from `1.466x` at `16acc49`). On
`ee5ebdf`, `harnesslang` improved `1.09x -> 1.07x` and `nanograde` improved
`1.10x -> 1.08x`. Target: **`<= 1.00x` geomean** (`<= 1.05x` worst-case spec).

| Repo | Spec | LLVM `-O3` | Forge | nanorust | nanorust / LLVM | `<= 1.05x` | Hash match |
| --- | --- | ---: | ---: | ---: | ---: | --- | --- |
| `harnesslang` | `hl sim --target cloudflare --seeds 0..200 examples/agent.hl` | 1224.5 ms | 1194.0 ms (0.98x) | **1304.2 ms** | **1.07x** | FAIL | yes |
| `nanograde` | `nanograde-sim --seeds 64` | 3661.2 ms | 3476.6 ms (0.95x) | **3944.1 ms** | **1.08x** | FAIL | yes |
| `nanoversion` | `nanoversion-sim --seeds 0..32` | 17986.7 ms | 23468.3 ms (1.30x) | **20985.2 ms** | **1.17x** | FAIL | yes |
| `nanocode` | `nanocode-sim --seeds 0..16` | 949.7 ms | 984.2 ms (1.04x) | FAIL (build_failed; prev 1.18x) | — | FAIL | — |
| `nanocode` | `nanocode-sim --scenario turns --seeds 0..16` | 15.9 ms | 15.5 ms (0.98x) | FAIL (build_failed; prev 1.23x) | — | FAIL | — |
| `nanocode` | `nanocode-sim --scenario executor --seeds 0..16` | 2992.9 ms | 2993.3 ms (1.00x) | FAIL (build_failed; prev 1.00x) | — | FAIL | — |

### JIT Microbenchmarks (`nanorust-jit bench`, `ee5ebdf`)

| Benchmark | Measured (`ee5ebdf`) | Detail |
| --- | ---: | --- |
| Cold lazy start (200 fns) | **20.34x** faster than AOT | `713.4 us` vs `14514.6 us`; `VERIFY_OK` 82 cases, 1435 calls, 311/311 template hits (100%), 0 fallbacks |
| Live hot-patch (100 patches) | **0.9 us** p50 | ELF real-world hotpatch verified |
| In-memory ELF `.o` loader (200 fns) | **139.20x** faster than `cc` | `89.0 us` vs `12383.6 us`; `ELF_LOADER_OK` |
| Zero-link selective JIT test | **0.11-0.12 ms** vs `60.0-60.6 ms` | `rustc_std` 2 tests (`~500x` faster than `rustc`) |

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
