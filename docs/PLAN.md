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
`rustc 1.102.0-nightly (8eb778d04 2026-11-12)`) at `144c844d`:
- **Core debug & release (`144c844d`, debug `--runs 2` / release `--runs 1`):** all 5 core repos passed with **`0` nanorust fallbacks**. `libnanocode` worktree **`6 ms`** (`4,390x` LLVM), `libnanocode` cold release **`36.41 s`** (`4.76x` LLVM `173.22 s`), `nanocode-sim` stripped release binary **`215.65 MB` vs LLVM `215.96 MB` (`0.999x`)**, `harnesslang` release **`0.16x`**, `nanoversion` **`0.12x`**, `nanograde` **`0.63x`**.
- **Ecosystem debug (`144c844d`, `--runs 1`):** `alloy-core` **`7.12 s`** (worktree **`3 ms`** = **`2,677x`**), `alloy` **`17.60 s`** (edit **`886 ms`**, worktree **`7 ms`** = **`3,227x`**), `foundry` **`77.22 s`** (edit **`557 ms`** = **`4.6x`**, worktree **`13 ms`** = **`8,266x`**), `tempo` **`104.27 s`** (edit **`514 ms`** = **`5.7x`**, worktree **`13 ms`** = **`12,936x`**) — all 4/4 built end-to-end with **`0` fallbacks** (`reth` failed on both arms because `evm2-jit-llvm v1.0.0` / `llvm-sys v231.0.1` requires LLVM 23 via `LLVM_SYS_231_PREFIX`).
- **Concurrent monorepo swarm CAS (`144c844d`, `alloy-core` shared `NANORUST_STORE`, `0` failures):** `N=8` **`8.0 ms`** wall (`p50=4.3 ms`, `max=4.7 ms`), `N=16` **`9.9 ms`** wall (`p50=4.4 ms`, `max=5.2 ms`), `N=32` **`16.0 ms`** wall (`p50=5.3 ms`, `p95=7.4 ms`, `max=8.9 ms`).
- **Release runtime (`144c844d`, `--runs 3` median):** **`1.076x`** 6-spec geomean (down from `1.083x`) with **6/6** deterministic stdout hash match (`hash_match = yes`, `0` fallbacks, **5/6 PASS `<=1.10x`**); `nanocode` executor **`1.00x`**, `nanograde` **`1.04x`**, `nanocode` turns **`1.05x`** (down from `1.12x`), `nanoversion` **`1.07x`**, `harnesslang` **`1.08x`**, `nanocode` default **`1.23x`** (down from `1.25x`).
- **Release test (`144c844d`):** `nanocode` release tests reached **`crashed_binaries = 0`** (all JIT SIGSEGVs resolved), `50/54` passed with `0` fallbacks (4 deterministic non-crash failures in `nc_build::cli::tests`).
- **Issue `#38` verified & closed:** `serde_json = "=1.0.157"` ThinLTO compiles `9/9` nanorust, `0` fallbacks, `1.47 s` wall.

Landed in Cycle 9 (pending 96-core re-measure):
1. **Swarm CAS hardening & sub-25ms body-edit fastpath (`bin/nanorust`):** lock-free `O_CREAT|O_EXCL` + `hard_link`/`EEXIST` CAS commits preserving inodes, Linux `ParentFdCache` + zero-alloc `getdents64` directory hashing, parallel `noop::record`, worktree key normalization (excluding `NANORUST_HOME`/`NANORUST_STORE`), 8.2x faster `FastDiff` cutting 12.5k-file body edits `32.3 ms -> 22.2 ms`, and multi-unit `E0460` early-cutoff fix.
2. **Issue `#39` Item 5 + x86_64/opt hot-loop wins (`crates/opt`, `crates/x86_64`):** widened fixed-length early-exit byte loops (`as_offset` `0.99 ns` vs LLVM `1.31 ns` = `0.75x` LLVM; `all_zero_24` 6 branchless insns vs LLVM 12), boolean/range condition folding, `bsr` fusion, 8-bit ALU ops, and 16B loop alignment.
3. **Issue `#39` Items 2, 6, 7 on aarch64 (`crates/aarch64`, `crates/ir`, `crates/rustc_codegen_nanorust`):** `k256 5x52` `148 -> 120` insns (`28 -> 3` mov, `0 mov #0`, `1.06x` LLVM), `u128` 52-bit mask+trunc `5 -> 2` insns (`1.00x` LLVM), 32B `mem::swap` `17 -> 5` insns (`ldp q`/`stp q`), plus `vqtbl4q`/`vqtbx4q`/`vqmovn`/`vld2q`/`vst2q`/`vmaxnmvq_f32` NEON intrinsics (1,848/1,848 encodings verified against `llvm-mc`).
4. **Release size & regalloc allocation churn (`crates/link`, `crates/codegen`):** cross-pool anonymous `.rodata` substring deduplication (preserving direct-object `state.placed` in incremental patch mode), expanded Safe ICF for `_RNS*` shims + panic/drop/fmt glue stripping dead `.eh_frame` FDEs, and spill-compaction buffer reuse cutting regalloc allocations `-75.5%` (`24.51 -> 6.00` allocs/fn).
5. **Issue `#39` Item 7 on x86_64 + `crates/front` scaling (`crates/rustc_codegen_nanorust`, `crates/front`):** inline small `swap_nonoverlapping` (`swap_u64x4` = 8 `movups` + `retq` `29 B` matching LLVM; `swap_u64x2` `13 B` vs LLVM `29 B`), workspace `crates/front` coverage `20/20` (`19/19` non-rustc crates `sig_err=0 refused=0`), and `bin/` `9/9` `100% --strict` (`1,883/1,883` bodies in `645 ms`).

Active targets for Cycle 10:
1. **Close Issue `#39` completely:** wire remaining `simd_*` aarch64 NEON intrinsics through `crates/rustc_codegen_nanorust/src/simd.rs` (`vclzq_u32`, `vrbitq_u8`, `vfmaq_f64`, `vsqrtq_f32`, `vshrn_n_u16`, `vmovn_u16`, `vmovl_u8`, `vcombine_u8`, `vget_high_u8`).
2. **Fix 4 remaining `nc_build::cli::tests` failures:** bring `nanocode` release test suite to `54/54` (`0` crashes, `0` failures).
3. **Break `<= 1.00x` release runtime geomean:** profile & optimize `nanocode` default (`1.23x`), `harnesslang` (`1.08x`), and `nanoversion` (`1.07x`) hot loops in `crates/opt` + `crates/x86_64`.
4. **Mega-repo body edits `< 25 ms` & multi-binary release size `<= 0.75x`:** cut `nanocode`/`alloy-core`/`foundry`/`tempo` body-edit rebuild cascades (`514-1431 ms -> < 25 ms`) and crush 15-artifact `nanocode` release size (`.text` density + unstripped auxiliary artifacts).
5. **Scale `crates/front` (`NANORUST_NO_RUSTC=1`) & 100-agent swarm CAS:** compile real external crates without `rustc` and benchmark 64/100-agent concurrent monorepo edits + restores.

### Build Wall-Clock & Artifact Sizes (`144c844d`, core debug `--runs 2` / release `--runs 1`, `LLVM / nanorust`)

All measured core repos passed with **`0` nanorust fallbacks**.

| Repo | Cold debug | Cold release | No-op | Body edit | Comment edit | Worktree | Rel size (MB) |
| --- | --- | --- | --- | --- | --- | --- | --- |
| `harnesslang` | 11.53s / **5.93s** | 19.09s / **7.39s** | 34ms / **1ms** | 326ms / **16ms** | 210ms / **1ms** | 11.45s / **3ms** | 47.70 / **7.72 MB** (`0.16x`) |
| `nanograde` | 14.76s / **8.52s** | 22.95s / **10.83s** | 85ms / **1ms** | 718ms / **19ms** | 530ms / **1ms** | 14.78s / **2ms** | 2.42 / **1.53 MB** (`0.63x`) |
| `nanoversion` | 3.16s / **2.42s** | 5.87s / **2.64s** | 35ms / **1ms** | 943ms / **46ms** | 536ms / **1ms** | 3.18s / **2ms** | 67.08 / **7.96 MB** (`0.12x`) |
| `libnanocode` | 26.34s / **21.26s** | 173.22s / **36.41s** | 138ms / **2ms** | 1.88s / **51ms** | 1.48s / **3ms** | 26.34s / **6ms** | 96.58 / 120.56 MB (`1.25x`) |
| `nanocode` | 106.82s / **92.80s** | 147.54s / **90.55s** | 237ms / **3ms** | 8.85s / **819ms** | 8.18s / **5ms** | 99.01s / **181ms** | 657.82 / 1350.59 MB (`2.05x`; `nanocode-sim` **215.96 / 215.65 MB = 0.999x**) |
| **North-Star** | **`<=5s` nanocode (`20x` LLVM)** | **`<=12s` nanocode (`12x` LLVM)** | **`<5ms` everywhere** | **`<15-25ms` body / `<100ms` deep** | **`<10ms` everywhere** | **`<50ms` swarm CAS** | **`<=0.75x` LLVM** |

### Expanded Ecosystem Corpus (`144c844d`, `--runs 1`, debug `LLVM / nanorust`)

All 4/4 built ecosystem repos passed end-to-end with **`0` nanorust fallbacks**.

| Repo | Crates | Cold debug | Body edit | Worktree | Status / Notes |
| --- | ---: | --- | --- | --- | --- |
| `alloy-core` | 79 | 8.00s / **7.12s** | 1211ms / 1431ms | 8.03s / **3ms** (`2,677x`) | PASS (`0` fallbacks; 32-agent CAS `16.0 ms` wall / `5.3 ms` p50) |
| `alloy` | 481 | 22.50s / **17.60s** | 1166ms / **886ms** | 22.59s / **7ms** (`3,227x`) | PASS (`0` fallbacks) |
| `foundry` | 982 | 108.29s / **77.22s** | 2560ms / **557ms** (`4.6x`) | 107.46s / **13ms** (`8,266x`) | PASS (`0` fallbacks) |
| `tempo` | 1,070 | 165.64s / **104.27s** | 2926ms / **514ms** (`5.7x`) | 168.17s / **13ms** (`12,936x`) | PASS (`0` fallbacks) |
| `reth` | — | blocked (host LLVM 23) | — | — | Both arms need `LLVM_SYS_231_PREFIX` for `evm2-jit-llvm v1.0.0` |

### Generated-Code Release Runtime (`nanorust-bench runtime`, `144c844d`, median of 3 runs)

Both arms (LLVM `-O3` and nanorust `144c844d`) measured together in the same
run on the same box and commit. All **6/6** specs ran and matched LLVM `-O3`
stdout FNV-1a hash (`hash_match = yes`). 6-spec geomean: **`1.076x`**
(`nanocode` turns improved `1.09x -> 1.05x`; `nanocode` default `1.25x -> 1.23x`;
5/6 specs `<= 1.10x`). Target: **`<= 0.85x` geomean** (`<= 0.95x` worst-case
spec; intermediate gate `<= 1.00x`).

| Repo | Spec | LLVM `-O3` | nanorust `144c844d` | nanorust / LLVM | `<= 1.10x` | Hash match |
| --- | --- | ---: | ---: | ---: | --- | --- |
| `harnesslang` | `hl sim --target cloudflare --seeds 0..200 examples/agent.hl` | 1226.5 ms | **1320.4 ms** | **1.08x** | PASS | yes |
| `nanograde` | `nanograde-sim --seeds 64` | 3684.2 ms | **3817.8 ms** | **1.04x** | PASS | yes |
| `nanoversion` | `nanoversion-sim --seeds 0..32` | 17959.5 ms | **19269.5 ms** | **1.07x** | PASS | yes |
| `nanocode` | `nanocode-sim --seeds 0..16` | 946.8 ms | **1167.5 ms** | **1.23x** | FAIL | yes |
| `nanocode` | `nanocode-sim --scenario turns --seeds 0..16` | 16.1 ms | **16.9 ms** | **1.05x** | PASS | yes |
| `nanocode` | `nanocode-sim --scenario executor --seeds 0..16` | 2993.6 ms | **3003.7 ms** | **1.00x** | PASS | yes |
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
