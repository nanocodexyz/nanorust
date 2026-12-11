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
and information-theoretically minimal work at every stage. We aim to win
**every column simultaneously** — beating LLVM `-O3` on runtime & binary size,
beating every incremental compiler on mega-repo edit/test latency with zero
patches and `< 1 GB` RSS, and owning `10-20x` faster cold empty-store builds.
Every target below is measured wall-clock on the pinned corpus
(`bench/corpus.txt`) against stock `rustc` (LLVM) in the same run on the same
bare-metal x86_64 Linux box:

1. **Beat LLVM `-O3` on release runtime & binary size:**
   - **`<= 0.85x` geomean** vs LLVM `-O3` across all corpus simulator specs (`<= 0.95x` worst-case spec), with 100% deterministic stdout hash match (intermediate gate: `<= 1.00x` geomean, `<= 1.05x` worst).
   - **`<= 0.75x` LLVM release binary size** everywhere (including multi-binary `nanocode`, `libnanocode`, `reth`, and `tempo`).
   - Self-host `nanorust` in `< 3 s` and compile `rustc` itself with `0 MB libLLVM` in `< 45 s`.
2. **Sub-25ms mega-repo edits & sub-20ms agent edit-check-test-run loop:**
   - One-line function body edit: `< 15 ms` on `harnesslang`/`nanograde`/`ripgrep`/`helix`, `< 25 ms` on `nanocode`, `alloy`, `foundry`, `tempo`, `reth`, `bevy` (`300-1000x` LLVM), with **0 repo patches** and `< 1 GB` peak incremental RSS.
   - Deep signature / trait / core-crate edit: `< 100 ms` end-to-end check + affected tests.
   - Agent inner loop: `nanorust check` `< 10 ms` (sound borrowck + JSON diagnostics), affected-only lazy JIT `nanorust test` `< 25 ms`, `nanorust run --live` hot-patch `< 5 ms`, and structured item/call-graph `nanorust query`.
3. **Own the cold-build moat (`10-20x` faster cold, empty-store builds — zero `rustc`):**
   - Cold debug: `<= 5 s` on `nanocode` (`20x` LLVM), `<= 15 s` on `reth`/`tempo`/`foundry` (`10-20x` LLVM), `<= 1 s` on `harnesslang`/`nanoversion`/`ripgrep`.
   - Cold release: `<= 12 s` on `nanocode` (`12x` LLVM), `<= 25 s` on `reth`/`tempo`/`foundry`/`uv` (`10-18x` LLVM).
   - Scale `crates/syntax` + `crates/resolve` + `crates/front` (`NANORUST_NO_RUSTC=1`) from pure-Rust crates and `nanorust` self-hosting to full workspaces with full borrowck parity.
4. **No-op, comment edit, swarm/worktree CAS, and parallel linker:**
   - No-op build `< 5 ms` and comment-only edit `< 10 ms` everywhere (met: 1-5ms across all measured repos).
   - Fresh worktree / 100-agent swarm remote CAS restore: `< 50 ms` clean tree, `< 150 ms` arbitrary 10-file diff, byte-for-byte deterministic across machines.
   - `nanorust-ld` incremental patch `< 5 ms` and parallel cold link `< 150 ms` on `nanocode-sim`.
5. **Undeniable drop-in completeness, zero fallbacks, stable Rust, and aarch64:**
   - **0 LLVM fallbacks, 0 repo patches, 100% test pass** across our core/ecosystem stack (`nanocode`, `libnanocode`, `reth`, `tempo`, `foundry`, `alloy`, `alloy-core`, `evm2`, `solar`) plus marquee open-source benchmarks (`ripgrep`, `helix`, `nushell`, `bevy`, `uv`, `zed`, `rustc`).
   - Tier-1 Linux x86_64/arm64 + macOS Apple Silicon, drop-in stable Rust support, and 100% canary coverage in `nanorust-sim`.

## Measurement Integrity Rules

1. **Every attempted row counts:** errors, timeouts, refusals, OOMs, and LLVM fallbacks stay in the denominator and are reported explicitly.
2. **Never mix scoring and optimization changes:** changes to `bin/nanorust-bench`, `bench/corpus.txt`, or scoring logic land in separate commits with explicit impact notes.
3. **Full cell reruns only:** never rerun only failed rows and stitch them into an earlier run.
4. **Same-run arm comparisons:** LLVM, Forge, and nanorust arms are measured together on the same repos, reps, and machine; partial runs are labeled partial.
5. **No benchmark-specific hacks:** all optimizations are general compiler/build improvements.

## Live Scoreboard

Last measured on 96-core `c7i.metal-24xl` x86_64 Linux (`jobs=default (96)`,
`rustc 1.102.0-nightly (8eb778d04 2026-11-12)`) at `fd917cc3`:
- **Core debug & release (`fd917cc3`, debug `--runs 2` / release `--runs 1`):** all 5 core repos passed with **`0` nanorust fallbacks**. `libnanocode` worktree **`5 ms`** (`5,279x` LLVM `26.34 s`), `libnanocode` cold release **`36.49 s`** (`4.74x` LLVM `172.94 s`), `nanocode-sim` single release binary **`215.55 MB` vs LLVM `215.96 MB` (`1.00x`)**, `harnesslang` release **`0.16x`**, `nanoversion` **`0.12x`**, `nanograde` **`0.63x`**.
- **Ecosystem debug (`fd917cc3`, `--runs 1`):** `alloy-core` **`7.02 s`** (worktree **`3 ms`**, bin **`0.22x`**), `alloy` **`17.49 s`** (edit **`884 ms`**, worktree **`7 ms`**, bin **`0.26x`**), `foundry` **`77.39 s`** (edit **`544 ms`**, worktree **`11 ms`** = **`9,800x`**, bin **`0.59x`**), `tempo` **`97.73 s`** (edit **`506 ms`**, worktree **`13 ms`** = **`12,499x`**, bin **`0.49x`**) — all 4/4 built end-to-end with **`0` fallbacks** (`reth` skipped only because `m4` was missing for `gmp-mpfr-sys`).
- **Release runtime (`fd917cc3`, `--runs 3` median):** **`1.083x`** 6-spec geomean with **6/6** deterministic stdout hash match (`hash_match = yes`, `0` fallbacks); `nanocode` executor **`1.00x`**, `nanograde` **`1.04x`**, `harnesslang` **`1.07x`**, `nanoversion` **`1.07x`**, `nanocode` turns **`1.09x`** (down from `1.12x`), `nanocode` default **`1.25x`**.
- **Release test (`fd917cc3`):** `nanocode` release tests passed **`51/54`** with **`0` fallbacks** and 3/3 `run` specs `same_as_llvm = yes` (the 3 `nc_build` JIT SIGSEGVs were root-caused to TLS relocations writing through the RX mapping under W^X and fixed in Cycle 8).

Landed in Cycle 8 (pending 96-core re-measure):
1. **Issue `#38` root-cause & fix (`crates/opt/src/unroll.rs`):** `plan_loop` skipped header successor exit checks when `latch_exit.is_some()` on a `Switch`-header loop (`serde_json = "=1.0.157"` ThinLTO), rewriting outside early-exit uses to non-dominating last-iteration values and triggering `compact.rs:131`. Both `force_stack_overflow` and `serde_json` ThinLTO now compile with `0` fallbacks.
2. **Issue `#39` NEON integer intrinsics & u128 logical folding (`crates/aarch64`, `crates/ir`, `crates/rustc_codegen_nanorust`):** lowered `umaxv`/`smaxv`/`uminv`/`sminv`/`uaddlv`/`saddlv`/`uabd`/`sabd`/`uhadd`/`shadd`/`umaxp`/`smaxp`/`uminp`/`sminp`/`sqdmulh`/`rbit`/`clz`/`fsqrt`/`fmla`/`shrn`/`sli`/`uqxtn` plus aarch64 `u128` logical folding.
3. **JIT W^X TLS fix (`crates/jit`):** write TLS relocations through the RW slab mapping in dual-slab mode, resolving the `nc_build` JIT SIGSEGVs.
4. **Release size & incremental parallelism (`crates/link`, `bin/nanorust`):** default `gc_sections = true` in `nanorust-ld` (targeting multi-binary `nanocode` 15-artifact release size) and lowered upstream shard parallelism threshold `8 -> 2`.
5. **x86_64 codegen (`crates/codegen`, `crates/x86_64`):** tuned regalloc loop weights and extended emit peepholes.

Active targets for Cycle 9:
1. **Mega-repo sub-25ms body edits & sub-15ms worktree restore:** route single-fn body edits through `crates/front`, parallelize 12k-file input `stat()` in `bin/nanorust` (`167 ms -> <15 ms`), and eliminate `alloy-core`'s 9-unit edit cascade.
2. **Release runtime `1.083x -> <= 1.00x -> <= 0.85x` geomean:** profile & optimize `nanocode` default (`1.25x`), `nanoversion` (`1.07x`), `harnesslang` (`1.07x`), plus Issue `#39` remaining items (fixed-length byte loop vectorization, aarch64 `u128` mul-acc/bitmask immediates, 32B `swap_nonoverlapping`).
3. **Multi-binary release size `<= 0.75x` LLVM & `reth` full green:** verify `gc_sections = true` across all 15 `nanocode` artifacts and measure `reth` end-to-end with `m4` installed (`0` fallbacks).
4. **Cold backend & zero-`rustc` speed:** scale `crates/front` (`NANORUST_NO_RUSTC=1`) and 100-agent monorepo swarm CAS throughput.

### Build Wall-Clock & Artifact Sizes (`fd917cc3`, core debug `--runs 2` / release `--runs 1`, `LLVM / nanorust`)

All measured core repos passed with **`0` nanorust fallbacks**.

| Repo | Cold debug | Cold release | No-op | Body edit | Comment edit | Worktree | Rel size (MB) |
| --- | --- | --- | --- | --- | --- | --- | --- |
| `harnesslang` | 11.53s / **5.93s** | 19.19s / **7.38s** | 34ms / **1ms** | 318ms / **16ms** | 210ms / **1ms** | 11.49s / **3ms** | 47.70 / **7.72 MB** (`0.16x`) |
| `nanograde` | 14.76s / **8.52s** | 22.95s / **10.83s** | 85ms / **1ms** | 712ms / **19ms** | 530ms / **1ms** | 14.80s / **2ms** | 2.42 / **1.52 MB** (`0.63x`) |
| `nanoversion` | 3.16s / **2.42s** | 5.87s / **2.64s** | 35ms / **1ms** | 943ms / **46ms** | 536ms / **1ms** | 3.23s / **2ms** | 67.08 / **7.96 MB** (`0.12x`) |
| `libnanocode` | 26.34s / **21.26s** | 172.94s / **36.49s** | 138ms / **2ms** | 1.89s / **53ms** | 1.48s / **3ms** | 26.39s / **5ms** | 96.50 / 120.39 MB (`1.25x`) |
| `nanocode` | 106.82s / **92.80s** | 145.92s / **91.80s** | 237ms / **3ms** | 8.84s / **804ms** | 8.18s / **5ms** | 98.86s / **167ms** | 657.82 / 1345.90 MB (`2.05x`; `nanocode-sim` **215.96 / 215.55 MB = 1.00x**) |
| **North-Star** | **`<=5s` nanocode (`20x` LLVM)** | **`<=12s` nanocode (`12x` LLVM)** | **`<5ms` everywhere** | **`<15-25ms` body / `<100ms` deep** | **`<10ms` everywhere** | **`<50ms` swarm CAS** | **`<=0.75x` LLVM** |

### Expanded Ecosystem Corpus (`fd917cc3`, `--runs 1`, debug `LLVM / nanorust`)

All 4/4 built ecosystem repos passed end-to-end with **`0` nanorust fallbacks**.

| Repo | Crates | Cold debug | Body edit | Worktree | Debug bin (MB) | Status / Notes |
| --- | ---: | --- | --- | --- | --- | --- |
| `alloy-core` | 79 | 8.02s / **7.02s** | 1209ms / 1431ms | 7.99s / **3ms** | 30.90 / **6.66 MB** (`0.22x`) | PASS (`0` fallbacks; 9 units on edit) |
| `alloy` | 481 | 22.49s / **17.49s** | 1158ms / **884ms** | 22.72s / **7ms** | 12.46 / **3.24 MB** (`0.26x`) | PASS (`0` fallbacks) |
| `foundry` | 982 | 108.69s / **77.39s** | 2531ms / **544ms** | 107.80s / **11ms** (`9,800x`) | 616.46 / **364.76 MB** (`0.59x`) | PASS (`0` fallbacks) |
| `tempo` | 1,070 | 166.81s / **97.73s** | 2839ms / **506ms** | 162.49s / **13ms** (`12,499x`) | 814.83 / **402.78 MB** (`0.49x`) | PASS (`0` fallbacks) |
| `reth` | — | pending re-measure | — | — | — | Skipped in `fd917cc3` run (missing `m4` for `gmp-mpfr-sys`); re-measuring in Cycle 8 |

### Generated-Code Release Runtime (`nanorust-bench runtime`, `fd917cc3`, median of 3 runs)

Both arms (LLVM `-O3` and nanorust `fd917cc3`) measured together in the same
run on the same box and commit. All **6/6** specs ran and matched LLVM `-O3`
stdout FNV-1a hash (`hash_match = yes`). 6-spec geomean: **`1.083x`**
(`nanocode` turns improved `1.12x -> 1.09x`; 5/6 specs `<= 1.10x`). Target:
**`<= 0.85x` geomean** (`<= 0.95x` worst-case spec; intermediate gate `<= 1.00x`).

| Repo | Spec | LLVM `-O3` | nanorust `fd917cc3` | nanorust / LLVM | `<= 1.10x` | Hash match |
| --- | --- | ---: | ---: | ---: | --- | --- |
| `harnesslang` | `hl sim --target cloudflare --seeds 0..200 examples/agent.hl` | 1226.8 ms | **1309.2 ms** | **1.07x** | PASS | yes |
| `nanograde` | `nanograde-sim --seeds 64` | 3684.1 ms | **3846.5 ms** | **1.04x** | PASS | yes |
| `nanoversion` | `nanoversion-sim --seeds 0..32` | 17988.7 ms | **19304.8 ms** | **1.07x** | PASS | yes |
| `nanocode` | `nanocode-sim --seeds 0..16` | 951.4 ms | **1193.5 ms** | **1.25x** | FAIL | yes |
| `nanocode` | `nanocode-sim --scenario turns --seeds 0..16` | 15.6 ms | **17.0 ms** | **1.09x** | PASS | yes |
| `nanocode` | `nanocode-sim --scenario executor --seeds 0..16` | 2993.5 ms | **2993.9 ms** | **1.00x** | PASS | yes |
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
