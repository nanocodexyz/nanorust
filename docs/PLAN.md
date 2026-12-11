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
`rustc 1.102.0-nightly (8eb778d04 2026-11-12)`) at `065efa22`:
- **Core debug & release (`065efa22`, debug `--runs 2` / release `--runs 1`):** all 5 core repos passed with **`0` nanorust fallbacks**. `libnanocode` worktree stabilized at **`6-8 ms`** (`3,300x` LLVM `26.5 s`, eliminating the `5.47 s` outlier); `harnesslang` edit **`16 ms`**, `nanograde` **`18 ms`**, `nanoversion` **`43 ms`**, `libnanocode` **`51 ms`**, `nanocode` **`826 ms`**.
- **Ecosystem debug (`065efa22`, `--runs 1`):** `tempo` cold debug dropped to **`100.39 s`** (edit **`512 ms`**), `foundry` **`77.44 s`** (edit **`546 ms`**), `nanoevolve` **`3.84 s`** (edit **`19 ms`**), `alloy-core` **`7.02 s`** (edit `1.42 s`), `alloy` **`17.67 s`** (edit `865 ms`) — all 5 passed with **`0` fallbacks**. `reth` compiled 891/897 crates with nanorust (1 fallback: `reth_evm_ethereum`) and hit a final `nanorust-ld` undefined-symbol error on `aws_lc_0_45_0_*` archive resolution.
- **Release runtime (`065efa22`, `--runs 3` median):** new record **`1.085x`** 6-spec geomean (down from `1.121x` -> `1.100x` -> **`1.085x`**) with **6/6** deterministic stdout hash match (`hash_match = yes`, `0` fallbacks; `nanocode` default dropped `1.28x -> 1.24x`, `turns` dropped `1.33x -> 1.15x -> 1.10x`).
- **Release test (`065efa22`):** `harnesslang`, `libnanocode`, `nanograde`, and `nanoversion` passed 100% (`0` failures, `0` crashes, `0` fallbacks); `nanocode` regressions dropped `31 -> 2` (`0` crashes; 2 remaining JIT SIGSEGV tests in `nc-build`).

Active targets on head (`065efa22` -> Cycle 6/7):
1. **Gigantic monorepo swarm compilation:** scale concurrent multi-agent compilation of different parts of 500+ crate monorepos (`worktree` `posix_fadvise` + parallel staging, anti-thundering-herd `flight`/`meet` jitter, 2048-conn `serve`, sound early-cutoff for shared library crates).
2. **`reth` linker & `nc-build` JIT correctness:** fix `nanorust-ld` `aws_lc_0_45_0_*` native-archive symbol resolution + `reth_evm_ethereum` fallback so `reth` passes 100% with `0` fallbacks, and fix the 2 remaining `nc-build` JIT SIGSEGVs.
3. **Release runtime `1.085x -> <= 1.00x -> <= 0.85x` geomean:** higher Speed/ThinLTO inlining, GVN/DSE/LICM/SROA/unroll/x86_64 budgets + deeper alias/devirt/regalloc wins.
4. **Binary size `<= 0.75x` LLVM & sub-500ms parallel link:** expand safe-ICF for panic formatting stubs & vtables, and shrink multi-binary `nanocode` release (`1274 MiB` vs LLVM `627 MiB`).
5. **Cold backend & zero-`rustc` speed:** share `needs_drop`/`type_flags`/`has_meta` across CGUs in `SharedQueryCache` and slash `rustc-queries`/`lowering`/`codegen` overhead.

### Build Wall-Clock & Artifact Sizes (`065efa22`, core debug `--runs 2` / release `--runs 1`, `LLVM / nanorust`)

All measured core repos passed with **`0` nanorust fallbacks**.

| Repo | Cold debug | Cold release | No-op | Body edit | Comment edit | Worktree | Debug size | Rel size |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| `harnesslang` | 11.45s / **5.95s** | 19.21s / **7.26s** | 34ms / **1ms** | 325ms / **16ms** | 213ms / **1ms** | 11.49s / **4ms** | 92.6 / **19.7 MiB** | 45.4 / **7.0 MiB** |
| `nanograde` | 14.87s / **8.49s** | 22.98s / **10.87s** | 87ms / **2ms** | 717ms / **18ms** | 534ms / **1ms** | 14.80s / **2ms** | 137.2 / **4.2 MiB** | 2.3 / **1.4 MiB** |
| `nanoversion` | 3.18s / **2.41s** | 5.89s / **2.61s** | 35ms / **1ms** | 938ms / **43ms** | 536ms / **1ms** | 3.18s / **2ms** | 125.6 / **26.0 MiB** | 63.9 / **7.4 MiB** |
| `libnanocode` | 26.35s / **21.35s** | 173.78s / **36.25s** | 138ms / **3ms** | 1.87s / **51ms** | 1.48s / **2ms** | 26.46s / **6ms** | 563.4 / 674.0 MiB | 92.0 / 114.3 MiB |
| `nanocode` | 107.10s / **93.15s** | 146.67s / **90.78s** | 237ms / **3ms** | 8.76s / **826ms** | 8.18s / **4ms** | 98.99s / **167ms** | 1711.6 / 2327.5 MiB | 627.3 / 1273.6 MiB |
| **North-Star** | **`<=5s` nanocode (`20x` LLVM)** | **`<=12s` nanocode (`12x` LLVM)** | **`<5ms` everywhere** | **`<15-25ms` body / `<100ms` deep** | **`<10ms` everywhere** | **`<50ms` swarm CAS** | **`<=0.85x` LLVM** | **`<=0.75x` LLVM** |

### Expanded Ecosystem Corpus (`065efa22`, `--runs 1`, debug nanorust)

All 5/5 non-`reth` ecosystem repos passed end-to-end with **`0` nanorust fallbacks**.

| Repo | Cold debug | Body edit | Status / Notes |
| --- | --- | --- | --- |
| `nanoevolve` | **3.84s** | **19ms** | PASS (`0` fallbacks) |
| `alloy-core` | **7.02s** | 1.42s | PASS (`0` fallbacks) |
| `alloy` | **17.67s** | **865ms** | PASS (`0` fallbacks) |
| `foundry` | **77.44s** | **546ms** | PASS (`0` fallbacks) |
| `tempo` | **100.39s** | **512ms** | PASS (`0` fallbacks) |
| `reth` | failed at final link (104.9s) | — | 891/897 nanorust (1 fallback: `reth_evm_ethereum`); `nanorust-ld` undefined `aws_lc_0_45_0_*` |

### Generated-Code Release Runtime (`nanorust-bench runtime`, `065efa22`, median of 3 runs)

Both arms (LLVM `-O3` and nanorust `065efa22`) measured together in the same
run on the same box and commit. All **6/6** specs ran and matched LLVM `-O3`
stdout FNV-1a hash (`hash_match = yes`). 6-spec geomean: **`1.085x`**
(down from `1.121x` -> `1.100x` -> `1.085x`; 5/6 specs `<= 1.10x`; 2/6 pass `<= 1.05x`). Target:
**`<= 0.85x` geomean** (`<= 0.95x` worst-case spec; intermediate gate `<= 1.00x`).

| Repo | Spec | LLVM `-O3` | nanorust `065efa22` | nanorust / LLVM | `<= 1.05x` | Hash match |
| --- | --- | ---: | ---: | ---: | --- | --- |
| `harnesslang` | `hl sim --target cloudflare --seeds 0..200 examples/agent.hl` | 1226.5 ms | **1305.5 ms** | **1.06x** | FAIL | yes |
| `nanograde` | `nanograde-sim --seeds 64` | 3667.3 ms | **3840.0 ms** | **1.05x** | PASS | yes |
| `nanoversion` | `nanoversion-sim --seeds 0..32` | 17986.2 ms | **19323.5 ms** | **1.07x** | FAIL | yes |
| `nanocode` | `nanocode-sim --seeds 0..16` | 951.4 ms | **1179.6 ms** | **1.24x** | FAIL | yes |
| `nanocode` | `nanocode-sim --scenario turns --seeds 0..16` | 15.3 ms | **16.8 ms** | **1.10x** | FAIL | yes |
| `nanocode` | `nanocode-sim --scenario executor --seeds 0..16` | 3002.7 ms | **3003.4 ms** | **1.00x** | PASS | yes |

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
