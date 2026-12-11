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
`rustc 1.102.0-nightly (8eb778d04 2026-11-12)`) at `f506be42`:
- **Core debug & release (`f506be42`, debug `--runs 2` / release `--runs 1`):** all 5 core repos passed with **`0` nanorust fallbacks**. Edits improved across the board (`harnesslang` **`15 ms`**, `nanograde` **`19 ms`**, `nanoversion` **`44 ms`**, `libnanocode` **`50 ms`**, `nanocode` **`821 ms`**), and `libnanocode` cold release reached **`34.25 s`** (`5.0x` LLVM `173.28 s`).
- **Ecosystem debug (`f506be42`, `--runs 1`):** `nanoevolve` edit dropped from `137 ms` to **`19 ms`** (`0` fallbacks); `alloy-core` (`7.00 s` / `1.44 s`), `alloy` (`17.62 s` / `880 ms`), `foundry` (`76.98 s` / `552 ms`), and `tempo` (`104.78 s` / `519 ms`) all passed with **`0` nanorust fallbacks** (`reth` failed only on missing host `llvm-23-dev` for `evm2-jit-llvm`, `0` fallbacks across `413` crates).
- **Release runtime (`f506be42`, `--runs 3` median):** **`1.100x`** 6-spec geomean (down from `1.121x`) with **6/6** deterministic stdout hash match (`hash_match = yes`, `0` fallbacks; `nanocode` turns dropped from `1.33x` to **`1.15x`**).
- **Release test (`f506be42`):** `harnesslang`, `libnanocode`, `nanograde`, and `nanoversion` passed 100% (`0` failures, `0` crashes, `0` fallbacks, `same_as_llvm=yes`); `nanocode` had `0` crashed binaries and 2 JIT SIGSEGV failures in `nc-build` plus hyphen/underscore test-name mismatch (fixing in Cycle 5).

Active targets on head (`f506be42` -> Cycle 5):
1. **JIT test runner soundness:** fix the 2 `nc-build` JIT SIGSEGV failures and normalize test binary banner naming (`-` -> `_`) for `0` regressions on `nanocode` `release-test`.
2. **Release runtime `<= 1.00x` -> `<= 0.85x` geomean:** fix `OptProfile::Size` over-throttling (`nanocode` default `1.28x`) and expand middle-end SSA / ThinLTO / x86_64 optimizations.
3. **Sub-25ms mega-repo edits & worktree speed:** fix `libnanocode` worktree `5.47 s` restore outlier, cut `nanocode` worktree (`165 ms -> < 50 ms`), expand `crates/front` splice coverage for `nanocode`/`foundry`/`tempo`, and fix early-cutoff on `alloy`/`alloy-core`.
4. **Binary size parity (`<= 0.75x` LLVM) & link speed:** shrink multi-binary `nanocode` release (`1257 MiB` vs LLVM `627 MiB`) and debug (`2331 MiB` vs `1712 MiB`), and speed up parallel cold links.
5. **Cold backend & zero-`rustc` speed:** slash `rustc-queries` (`310-510x` bound), `lowering` (`63-139x` bound), and `codegen` (`41-150x` bound) across `nanocode`/`foundry`/`tempo`.

### Build Wall-Clock & Artifact Sizes (`f506be42`, core debug `--runs 2` / release `--runs 1`, `LLVM / nanorust`)

All measured core repos passed with **`0` nanorust fallbacks**.

| Repo | Cold debug | Cold release | No-op | Body edit | Comment edit | Debug size | Rel size |
| --- | --- | --- | --- | --- | --- | --- | --- |
| `harnesslang` | 11.59s / **5.85s** | 19.19s / **7.22s** | 35ms / **1ms** | 325ms / **15ms** | 211ms / **1ms** | 92.6 / **19.9 MiB** | 45.4 / **7.0 MiB** |
| `nanograde` | 14.75s / **8.50s** | 23.01s / **10.77s** | 86ms / **1ms** | 719ms / **19ms** | 536ms / **1ms** | 137.2 / **4.3 MiB** | 2.3 / **1.4 MiB** |
| `nanoversion` | 3.16s / **2.42s** | 5.94s / **2.61s** | 36ms / **1ms** | 935ms / **44ms** | 539ms / **1ms** | 125.6 / **27.1 MiB** | 63.9 / **7.4 MiB** |
| `libnanocode` | 26.27s / **21.42s** | 173.28s / **34.25s** | 137ms / **3ms** | 1.87s / **50ms** | 1.48s / **2ms** | 563.5 / 674.4 MiB | 91.9 / 106.8 MiB |
| `nanocode` | 107.04s / **92.69s** | 146.79s / **90.69s** | 246ms / **3ms** | 8.79s / **821ms** | 8.22s / **5ms** | 1711.6 / 2330.7 MiB | 627.3 / 1257.2 MiB |
| **North-Star** | **`<=5s` nanocode (`20x` LLVM)** | **`<=12s` nanocode (`12x` LLVM)** | **`<5ms` everywhere** | **`<15-25ms` body / `<100ms` deep** | **`<10ms` everywhere** | **`<=0.85x` LLVM** | **`<=0.75x` LLVM** |

### Expanded Ecosystem Corpus (`f506be42`, `--runs 1`, debug nanorust)

All 5/5 buildable ecosystem repos passed end-to-end with **`0` nanorust fallbacks**.

| Repo | Cold debug | Body edit | Status / Notes |
| --- | --- | --- | --- |
| `nanoevolve` | **3.85s** | **19ms** | PASS (`0` fallbacks) |
| `alloy-core` | **7.00s** | 1.44s | PASS (`0` fallbacks) |
| `alloy` | **17.62s** | **880ms** | PASS (`0` fallbacks) |
| `foundry` | **76.98s** | **552ms** | PASS (`0` fallbacks) |
| `tempo` | **104.78s** | **519ms** | PASS (`0` fallbacks) |
| `reth` | blocked (missing host `llvm-23-dev`) | — | `0` fallbacks across `413` crates (`evm2-jit-llvm` requires host `llvm-config-23`) |

### Generated-Code Release Runtime (`nanorust-bench runtime`, `f506be42`, median of 3 runs)

Both arms (LLVM `-O3` and nanorust `f506be42`) measured together in the same
run on the same box and commit. All **6/6** specs ran and matched LLVM `-O3`
stdout FNV-1a hash (`hash_match = yes`). 6-spec geomean: **`1.100x`**
(down from `1.121x`; 4/6 specs `<= 1.07x`; 2/6 pass `<= 1.05x`). Target:
**`<= 0.85x` geomean** (`<= 0.95x` worst-case spec; intermediate gate `<= 1.00x`).

| Repo | Spec | LLVM `-O3` | nanorust `f506be42` | nanorust / LLVM | `<= 1.05x` | Hash match |
| --- | --- | ---: | ---: | ---: | --- | --- |
| `harnesslang` | `hl sim --target cloudflare --seeds 0..200 examples/agent.hl` | 1225.2 ms | **1304.2 ms** | **1.06x** | FAIL | yes |
| `nanograde` | `nanograde-sim --seeds 64` | 3643.9 ms | **3822.1 ms** | **1.05x** | PASS | yes |
| `nanoversion` | `nanoversion-sim --seeds 0..32` | 17996.4 ms | **19320.5 ms** | **1.07x** | FAIL | yes |
| `nanocode` | `nanocode-sim --seeds 0..16` | 946.1 ms | **1213.4 ms** | **1.28x** | FAIL | yes |
| `nanocode` | `nanocode-sim --scenario turns --seeds 0..16` | 15.0 ms | **17.3 ms** | **1.15x** | FAIL | yes |
| `nanocode` | `nanocode-sim --scenario executor --seeds 0..16` | 2992.8 ms | **2993.4 ms** | **1.00x** | PASS | yes |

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
