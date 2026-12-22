# Nanorust Goals (Immutable Contract)

> **DO NOT WEAKEN, EDIT, OR DELETE TARGETS IN THIS FILE.**
> Every swarm wave is audited directly against these exact targets on current HEAD.
> No reward hacking: no synthetic-only shortcuts, no hidden `rustc` or `cargo` fallbacks, no silent downgrading of optimization or correctness checks.

---

## Foundation — Zero `rustc`, Zero Extra Flags, One Unified Mode

1. **Zero `rustc`-related code in the repository:**
   - `crates/rustc_codegen_nanorust/` is deleted.
   - All `rustc` and `cargo` wrapper/fallback code in `bin/nanorust/` is deleted.
   - Zero `rustc_private`, zero `rustc` invocations, zero `cargo` invocations, zero LLVM fallbacks.
   - `scripts/ui` and `scripts/check` run 100% through native `nanorust` tools.
   - Hard verification gate: every build, test, and benchmark runs with `PATH=/usr/bin:/bin` (no `rustc` or `cargo` on `PATH`).

2. **Zero mode/feature flags — one mode that always rips:**
   - Delete `--native`, `--cold-front`, `--lazy`, `--no-store`, and the debug-vs-`--release` split (`--release` accepted at most as a silent no-op for external CLI compatibility).
   - `nanorust build`, `nanorust run`, `nanorust test`, and `nanorust check` are pure-native by default with ALL capabilities wired and enabled automatically:
     - Parallel lazy demand-driven whole-workspace compilation from `main()`/`#[test]`/roots.
     - Native manifest, workspace, `Cargo.lock`, `[patch]`, `cfg(...)`, feature unification, and native `build.rs` execution.
     - Built-in native derives and macro expansion (zero proc-macro `.so` builds on target repos).
     - Auto-tiered per-function optimization: cold/glue/setup functions compile via a `>500 MB/s` single-pass emitter while hot loops, kernels, dispatchers, and inlined paths automatically receive full aggressive `-O3` + whole-program Thin-LTO + AVX-512/BMI2/IFMA/TCO specialization.
     - Async content-addressed store + function-level in-place incremental ELF patching in `nanorust-ld`.

---

## Goal 1 — Cold Build Speed vs `cargo` (`rustc + LLVM 23`) on Real Repos

All measurements on the 5-core x86-64 Zen-5 host (`-j 4`, `PATH=/usr/bin:/bin`, ONE unified always-ripping mode). Every target must compile, link, and pass its own CLI/unit test suite with exact output parity against LLVM 23:

| Repository & Target | Cold `cargo` (`rustc + LLVM 23`, baseline) | `nanorust` Cold Target (`-j 4`, unified mode) | Speedup vs `cargo` | Incremental Edit -> Run |
|---|---|---|---|---|
| **`nanocodexyz/nanorust` self-host** (29 crates) | ~120s (`--release -j 2`) | **`<0.4s`** | **`~300x`** | **`<15ms`** |
| **`nanocodexyz/nanocode` (`--bin nanocode`)** (124 workspace / 200 pkgs, 2.49M SLOC) | 1,331.9s (`--release -j 1`, ~400s `-j 4`); 258.8s debug (`-j 1`) | **`<2.5s`** | **`>150x` vs release / `>30x` vs debug** | **`<30ms`** |
| **`tempoxyz/tempo`** (`tempo-precompiles` / `--bin tempo`, 927 pkgs) | 639.6s (`tempo-precompiles --release -j 1`, ~200s `-j 4`); >1,000s full bin | **`<2.5s`** (`precompiles`) / **`<6.0s`** (`--bin tempo`) | **`>70x-150x`** | **`<35ms`** |
| **`paradigmxyz/reth`** (`reth-trie`, `reth-evm-ethereum` / `--bin reth`, 750-1,092 pkgs) | 508.1s (`reth-trie --release -j 1`, ~150s `-j 4`); 97.5s (`evm` debug `-j 2`); >1,000s full bin | **`<2.5s`** (`trie`/`evm`) / **`<6.0s`** (`--bin reth`) | **`>60x-150x`** | **`<35ms`** |

Deterministic self-hosting gate: `nanorust bootstrap --verify --jobs 4` must pass bit-identically at `-j 1`, `-j 2`, and `-j 4`.

---

## Goal 2 — Zig+ Architecture Throughput (Always On, Zero Flags)

1. **Parallel lazy demand-driven frontend:** Concurrent whole-workspace interning + parallel wave BFS from `main()`/`#[test]` — never parse/typecheck/lower unreachable bodies; **`>=4x` faster than eager** on every binary.
2. **Zero proc-macro `.so` builds** on `nanocode`, `tempo`, and `reth`: built-in native expansion for `serde`, `thiserror`, `bitflags`, `include!(OUT_DIR)`, `derive_more`, `clap`, `strum`, and `alloy_*` (zero `syn` compilation).
3. **Auto-tiered always-ripping backend (no `--release` split):**
   - Fast tier (cold/glue/straight-line code): **`>500 MB/s`** single-pass direct x86-64 emission (`<100ms` across 29 crates, zero VReg/liveness allocation).
   - Hot tier (loops, inner kernels, dispatchers, `#[inline]` hot paths): automatic full `-O3` + whole-program Thin-LTO + SIMD/AVX-512/BMI2/IFMA in parallel across all cores.
4. **In-place incremental ELF patching (`nanorust-ld` + wired async store):** Function-granularity dirty graph patching directly into existing ELF binaries in **`<30ms`** on 100 MB+ binaries.

---

## Goal 3 — Crush LLVM 23 `-O3` by `1.8x-2.2x+` on Real Production Workloads

Measured via quiet interleaved A/B against `rustc + LLVM 23 -O3` on the same host, with bit-identical outputs (SHA-256 / exact root / exact hash parity), compiled using the SAME unified always-ripping `nanorust build` command:

| Real-World Benchmark | Target vs LLVM 23 `-O3` | Required Speedup | Key Technical Mechanisms |
|---|---|---|---|
| **`djs-core` JS VM** (`build_script_build` & `djs-base`) | **`<=0.50x`** | **`>=2.0x` faster than LLVM 23** | Whole-program register-pinned threaded/TCO bytecode dispatch, CFG cold-call partial live-range splitting, IR StackSlot lifetime coloring (`440B -> <180B`), whole-program slice bounds-check elimination, AVX-512 64B/cycle string/JSON/deflate kernels |
| **`keccak_p::<u64, 24>`** & **`reth-trie Proof/V2`** | **`<=0.45x`** (`keccak_p`) / **`<=0.55x`** (`Proof/V2`) | **`>=2.2x`** (`keccak_p`) / **`>=1.8x`** (`Proof/V2`) | 25-lane scalar promotion + AVX-512 `vpternlogq`/`vprolq`, zero-spill regalloc + red-zone frames, 4x/8x multi-buffer ZMM batched Keccak across MPT branch nodes, whole-program RLP/MPT specialization |
| **`tempo-precompiles`** (`tip20_*`, `p256_verify`) & **`evm2` (`--cfg tco`)** | **`<=0.50x`** | **`>=2.0x` faster than LLVM 23** | Whole-program `evm2` register-pinned TCO dispatch, `mulx`/`adcx`/`adox` + AVX-512 IFMA (`vpmadd52*`) 256-bit & P-256 Montgomery arithmetic, whole-program TIP-20 dispatch specialization |

---

## Goal 4 — Nextest-Class & Faster `nanorust test` Runner (Queued — Do Not Start Yet)

Once Goals 1-3 are met, build a pure-native `nanorust test` runner that beats `cargo nextest` by 10x+ end-to-end:
- Lazy demand-driven compilation of only functions reachable from matching `#[test]` roots.
- Global work-stealing per-test scheduler across all workspace crates simultaneously (zero per-crate barrier), streaming live pass/fail/timing output, substring/filter matching, per-test timeouts, retries, and clean failure diagnostics.
- Sub-millisecond isolated test execution via pre-warmed JIT / `fork()` worker pool instead of spawning fresh binaries per test.

---

## Anti-Reward-Hacking Rules

1. Every claim must be backed by fresh measurements on current HEAD, never extrapolated or copied from an earlier commit.
2. Correctness is absolute: bit-identical output hashes, full test suites passing, `nanorust-sim` (encodings + SMT) 0 failures, and `nanorust bootstrap --verify` bit-identical fixed point.
3. Never weaken, reinterpret, or edit `GOALS.md`. If a target is not yet met, report the exact gap and launch the next swarm wave until every target is met.
