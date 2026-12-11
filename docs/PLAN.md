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
`rustc 1.102.0-nightly (8eb778d04 2026-11-12)`) at `f069e85c`:
- **Core debug & release (`f069e85c`, debug `--runs 2` / release `--runs 1`):** all 5 core repos passed with **`0` nanorust fallbacks**. `libnanocode` worktree **`6 ms`** (`4,400x` LLVM `26.50 s`), `libnanocode` cold release **`36.50 s`** (`4.74x` LLVM `173.06 s`), `nanocode-sim` single release binary **`206 MB` vs LLVM `206 MB` (`1.00x`)** (smaller `.rodata` `38.1 MiB` vs `41.3 MiB` and `.data.rel.ro` `3.1 MiB` vs `3.5 MiB`), `harnesslang` release **`0.16x`**, `nanoversion` **`0.12x`**, `nanograde` **`0.63x`**.
- **Ecosystem debug (`f069e85c`, `--runs 1`):** `nanoevolve` **`3.86 s`** (edit **`19 ms`**), `alloy-core` **`7.06 s`** (edit `1.61 s`), `alloy` **`17.83 s`** (edit **`872 ms`**), `foundry` **`77.50 s`** (edit **`541 ms`**), `tempo` **`103.10 s`** (edit **`517 ms`**) — all 5/5 passed with **`0` fallbacks**.
- **Release runtime (`f069e85c`, `--runs 3` median):** **`1.086x`** 6-spec geomean with **6/6** deterministic stdout hash match (`hash_match = yes`, `0` fallbacks); `nanograde` hit a new record **`1.04x`** (`3825.6 ms` vs LLVM `3667.8 ms`), `nanocode` executor **`1.00x`**, `harnesslang` **`1.06x`**, `nanoversion` **`1.07x`**.
- **Release test (`065efa22`):** `harnesslang`, `libnanocode`, `nanograde`, and `nanoversion` passed 100% (`0` failures, `0` crashes, `0` fallbacks); `nanocode` had 2 remaining JIT SIGSEGV tests in `nc-build`.

Active targets on head (`f069e85c` -> Cycle 7/8):
1. **Correctness & open issues (`#38` / `#39`):** volatile/`black_box`/`compiler_fence`/empty-`asm!` memory-barrier semantics, `compact.rs` alias-chain fix (`serde_json` ThinLTO), `-Zthreads=8` `monoprelower` deadlock fix, nested-archive `.a`-in-`.rlib` linker resolution (for `reth` `aws_lc_0_45_0_*`), NEON float/reduction intrinsics, and constant-arg inlining (`sha512`/`keccak`/`revm`).
2. **Gigantic monorepo swarm compilation:** concurrent N-agent monorepo simulation benchmark (`nanorust-sim --check keys`), sound multi-file body-only early-cutoff in `direct.rs`, and sub-25ms mega-repo edits (`nanocode`, `alloy`, `foundry`, `tempo`, `reth`).
3. **Release runtime `1.086x -> <= 1.00x -> <= 0.85x` geomean:** `nanocode` default (`1.24x`) & turns (`1.12x`), `nanoversion` (`1.07x`), `harnesslang` (`1.06x`), aarch64 `u128`/byte-loop/32B-swap & NEON integer codegen.
4. **Multi-binary release size `<= 0.75x` LLVM & `nc-build` JIT:** inspect per-artifact `nanocode` 15-binary size (`1345.9 MB` vs LLVM `657.8 MB` despite `nanocode-sim` at `1.00x`) and resolve the 2 remaining `nc-build` JIT SIGSEGVs + `reth_evm_ethereum` fallback.
5. **Cold backend & zero-`rustc` speed:** scale `crates/front` (`NANORUST_NO_RUSTC=1`) and slash `rustc-queries`/lowering/codegen overhead.

### Build Wall-Clock & Artifact Sizes (`f069e85c`, core debug `--runs 2` / release `--runs 1`, `LLVM / nanorust`)

All measured core repos passed with **`0` nanorust fallbacks**.

| Repo | Cold debug | Cold release | No-op | Body edit | Comment edit | Worktree | Rel size (MB) |
| --- | --- | --- | --- | --- | --- | --- | --- |
| `harnesslang` | 11.52s / **5.96s** | 19.31s / **7.49s** | 34ms / **1ms** | 323ms / **16ms** | 213ms / **1ms** | 11.54s / **4ms** | 47.70 / **7.72 MB** (`0.16x`) |
| `nanograde` | 14.84s / **8.54s** | 22.97s / **10.91s** | 87ms / **2ms** | 717ms / **19ms** | 534ms / **1ms** | 14.84s / **2ms** | 2.42 / **1.53 MB** (`0.63x`) |
| `nanoversion` | 3.16s / **2.42s** | 5.86s / **2.66s** | 35ms / **1ms** | 943ms / **46ms** | 536ms / **1ms** | 3.19s / **2ms** | 67.08 / **7.96 MB** (`0.12x`) |
| `libnanocode` | 26.34s / **21.30s** | 173.06s / **36.50s** | 138ms / **3ms** | 1.87s / **51ms** | 1.48s / **2ms** | 26.50s / **6ms** | 96.5 / 120.4 MB (`1.25x`) |
| `nanocode` | 106.69s / **92.68s** | 146.55s / **90.92s** | 237ms / **3ms** | 8.82s / **817ms** | 8.18s / **4ms** | 99.46s / **169ms** | 657.8 / 1345.9 MB (`2.05x`; `nanocode-sim` **206 / 206 MB = 1.00x**) |
| **North-Star** | **`<=5s` nanocode (`20x` LLVM)** | **`<=12s` nanocode (`12x` LLVM)** | **`<5ms` everywhere** | **`<15-25ms` body / `<100ms` deep** | **`<10ms` everywhere** | **`<50ms` swarm CAS** | **`<=0.75x` LLVM** |

### Expanded Ecosystem Corpus (`f069e85c`, `--runs 1`, debug nanorust)

All 5/5 measured ecosystem repos passed end-to-end with **`0` nanorust fallbacks**.

| Repo | Cold debug | Body edit | Status / Notes |
| --- | --- | --- | --- |
| `nanoevolve` | **3.86s** | **19ms** | PASS (`0` fallbacks) |
| `alloy-core` | **7.06s** | 1.61s | PASS (`0` fallbacks) |
| `alloy` | **17.83s** | **872ms** | PASS (`0` fallbacks) |
| `foundry` | **77.50s** | **541ms** | PASS (`0` fallbacks) |
| `tempo` | **103.10s** | **517ms** | PASS (`0` fallbacks) |
| `reth` | pending re-measure | — | Previously failed at final link on `aws_lc_0_45_0_*` (`891/897` nanorust, 1 fallback: `reth_evm_ethereum`) |

### Generated-Code Release Runtime (`nanorust-bench runtime`, `f069e85c`, median of 3 runs)

Both arms (LLVM `-O3` and nanorust `f069e85c`) measured together in the same
run on the same box and commit. All **6/6** specs ran and matched LLVM `-O3`
stdout FNV-1a hash (`hash_match = yes`). 6-spec geomean: **`1.086x`**
(`nanograde` new record **`1.04x`**; 4/6 specs `<= 1.07x`). Target:
**`<= 0.85x` geomean** (`<= 0.95x` worst-case spec; intermediate gate `<= 1.00x`).

| Repo | Spec | LLVM `-O3` | nanorust `f069e85c` | nanorust / LLVM | `<= 1.05x` | Hash match |
| --- | --- | ---: | ---: | ---: | --- | --- |
| `harnesslang` | `hl sim --target cloudflare --seeds 0..200 examples/agent.hl` | 1226.7 ms | **1294.3 ms** | **1.06x** | FAIL | yes |
| `nanograde` | `nanograde-sim --seeds 64` | 3667.8 ms | **3825.6 ms** | **1.04x** | PASS | yes |
| `nanoversion` | `nanoversion-sim --seeds 0..32` | 18004.0 ms | **19328.8 ms** | **1.07x** | FAIL | yes |
| `nanocode` | `nanocode-sim --seeds 0..16` | 952.1 ms | **1184.7 ms** | **1.24x** | FAIL | yes |
| `nanocode` | `nanocode-sim --scenario turns --seeds 0..16` | 15.3 ms | **17.1 ms** | **1.12x** | FAIL | yes |
| `nanocode` | `nanocode-sim --scenario executor --seeds 0..16` | 2992.9 ms | **3003.1 ms** | **1.00x** | PASS | yes |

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
