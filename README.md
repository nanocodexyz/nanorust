# nanorust

A pure-native Rust compiler, incremental linker, JIT test runner, and build driver with no LLVM, no `rustc`, and no `cargo`: our own lexer/parser/macro expander, type checker, borrow checker, SSA IR, optimizer, auto-tiered x86-64 and AArch64 code generators, ELF/Mach-O object writers, in-place incremental linker, and content-addressed store. Written in Rust (`std` only), TigerStyle, verified by deterministic simulation against LLVM 23 (`nanorust-sim`), bit-identical multi-stage self-hosting, and [lit UI tests](tests/ui/README.md).

Goal: build every repository under `github.com/nanocodexyz` (plus `tempoxyz/tempo` and `paradigmxyz/reth`) correctly, and faster than LLVM. See [GOALS.md](GOALS.md), [docs/DESIGN.md](docs/DESIGN.md), and [AGENTS.md](AGENTS.md).

---

## Current Status & Verified Numbers

All measurements below were collected on a 5-core x86-64 Linux host (AMD EPYC 9554, AVX-512F/VL/BW/DQ/IFMA, BMI1/2, ADX) in isolated `env -i PATH=/usr/bin:/bin` environments (zero `rustc`, zero `cargo`) on commit `6b9b0857` (with kernel A/B measurements from `47d53ebf` and syntax/linker microbenchmarks from `d7b88fe4` / `7dfdcf4d`).

### 1. Three-Stage Bit-Identical Self-Hosting (`scripts/selfhost.py --jobs 4`)

All **7/7** workspace binaries compile, link, and execute natively without `rustc` or `cargo`, reaching a **Stage 2 == Stage 3 SHA-256 bit-identical fixed point** (`SELFHOST_FIXED_POINT_OK binaries=7 stage2==stage3`):

| Binary | Size (bytes) | Stage 0 -> 1 | Stage 1 -> 2 | Stage 2 -> 3 | Stage 2 == Stage 3 SHA-256 (prefix) |
| --- | ---: | ---: | ---: | ---: | --- |
| `nanorust` | 56,521,456 | 4,121.0 ms | 56,661.2 ms | 56,887.8 ms | `067da5d65169886d...` |
| `nanorust-front` | 55,423,032 | 857.4 ms | 9,824.9 ms | 9,200.1 ms | `d53928cae89a168e...` |
| `nanorust-ld` | 6,850,440 | 640.3 ms | 2,811.3 ms | 2,523.9 ms | `568f9a5372a074dd...` |
| `nanorust-export` | 961,696 | 338.5 ms | 844.1 ms | 859.4 ms | `bc6b74298a8b2970...` |
| `nanorust-jit` | 28,043,648 | 1,019.6 ms | 11,398.6 ms | 11,272.3 ms | `f41fd166c151bcab...` |
| `nanorust-ir` | 24,327,480 | 495.7 ms | 3,725.8 ms | 3,734.0 ms | `26c6bfec65c51e98...` |
| `nanorust-syntax` | 3,927,184 | 354.4 ms | 1,262.2 ms | 1,324.8 ms | `edf6552aad745cae...` |
| **Total (7/7)** | **176.1 MB** | **8.08 s** | **86.76 s** | **86.01 s** | **7/7 bit-identical** |

- Combined 7-binary workspace build (`-j 4`): **5.07 s** cold, **44.2 ms** warm no-op, **369.1 ms** single-file incremental rebuild, **7/7** binaries execute cleanly.
- Deterministic parallel bootstrap (`nanorust bootstrap --verify`): **66/66** artifacts bit-identical at `-j 1` (7.93 s), `-j 2` (5.74 s), and `-j 4` (5.57 s); Stage-1 `bootstrap --verify --jobs 4` also passes `66/66` (`33/33` crates, `sig_err=0`).

### 2. Real-World 6-Repository E2E Scorecard (`scripts/e2e_scorecard.py`, `env -i`, `-j 4`)

**8/20** targets currently pass end-to-end (compile, link, and execute/verify with zero `rustc` / zero `cargo`), including full deterministic simulation parity vs LLVM on `nanocloud-dst` (100/100 seeds, byte-identical stdout/stderr) and pure-native compilation of `nanocode-code-mode-engine` (including native execution of `djs-core/build.rs` and `code-mode-engine/build.rs`):

| Repo | Target | Pkgs | Cold (ms) | Warm (ms) | Status | Current Frontier / Notes |
| --- | --- | ---: | ---: | ---: | --- | --- |
| `nanorust` | `bootstrap --verify --jobs 1/2/4` | 33 | 7,926 / 5,742 / 5,566 | — | **PASS** | `T=1 == T=2 == T=4` SHA-256 fixed point (66 files) |
| `nanorust` | `build` (7 workspace bins) | 30 | 5,067.2 | 44.2 | **PASS** | 369.1 ms incremental; 7/7 binaries link & execute |
| `nanocloud` | `--bin nanocloud-dst` | 21 | 4,384.3 | 393.9 | **PASS** | Exact parity vs LLVM (`rc=0`, byte-identical stdout/stderr, 100/100 seeds, `T=1 == T=4`) |
| `nanocode` | `--bin nanocode-cua-driver` | 25 | 270.7 | 17.3 | **PASS** | Compiles, links, and executes natively |
| `nanocode` | `--bin nc-build` | 8 | 1,582.4 | 258.1 | **PASS** | 7/7 crates + 2 build scripts; links & executes natively |
| `nanocode` | `-p nanocode-code-mode-engine --lib` | 24 | 79,318.6 | 381.5 | **PASS** | Library compiles cleanly (all 4 build scripts incl. `djs` VM snapshot) |
| `nanocode` | `--bin nc-board` | 40 | 4,250.8 | — | Frontier | Past `nanocode_schema`; `nanocode_log_query` (0 refusals, 1 unres: `slice::concat`) |
| `nanomanaged` | `--bin nanomanaged-dst` | 94 | 81,227.7 | — | Frontier | Past `durability_core` & `turnlog`; `nanocode_image` (0 refusals, 4 unres) |
| `nanocloud` / `nanomanaged` | `--bin *-tui` | 29 / 33 | 2,685 / 3,230 | — | Frontier | `nanocode_tui`: 0 refusals, 13–14 unresolved externs |
| `nanomanaged` | `--bin nm` | 94 | 82,060.9 | — | Frontier | `nanocode_tls`: 20 refusals, 2 unresolved externs |
| `nanocloud` | `--bin nanocloud` | 107 | 65,840.1 | — | Frontier | Past `psh_engine` & `psh_pattern`; IR builder panic in `stdlib_iter_fmt` |
| `nanocode` | `--bin nanocode` | 141 | 63,135.8 | — | Frontier | Past `pkg_config` & `vcpkg`; `cc` (5 refusals, 25 unres) |
| `tempo` | `-p tempo-precompiles` / `--bin tempo` | 1,050 / 1,293 | 2,508 / 2,834 | — | Frontier | Past `pkg_config` & `jobserver`; `cc` (5 refusals, 24–25 unres) |
| `reth` | `-p reth-trie-common --lib` | 517 | 2,363.6 | — | Frontier | Past `autocfg` & `version_check`; `zeroize` (13 refusals, 1 unres) |
| `reth` | `-p reth-evm-ethereum --lib` | 770 | 1,012.2 | — | Frontier | `cc` (2 refusals, 18 unres) |
| `reth` | `--bin reth` | 1,049 | 1,154.5 | — | Frontier | `glob` (0 refusals, 12 unres) |

### 3. Codegen (`-O3` vs LLVM 23), Throughput & Verification

- **Goal 3 Hot Kernels vs `rustc` + LLVM 23.1.8 `-C opt-level=3 -C target-cpu=native`** (5-round interleaved A/B, bit-identical output hashes):
  - `p256_batch8_schoolbook` (AVX-512 IFMA): **`0.085x`** (`0 %rsp` ops)
  - `keccak_p24_batch8` (8-way ZMM): **`0.106x`**
  - `p256_radix52_mac_dyn` (AVX-512 IFMA): **`0.193x`**
  - `keccak_p24` (scalar 25-lane): **`0.395x`** (281 insts, `0 %rsp` vs LLVM 297 insts, `114 %rsp` — beats `<=0.45x` target)
  - `vm_run_hot_bc` (1024B non-periodic bytecode): **`0.420x`** (beats `<=0.50x` target; periodic 9-byte pattern hits `0.576x` min)
  - `u256_mul_wide` (`mulx`/`adcx`/`adox`): **`0.620x`** vs LLVM lib / **`0.705x`** vs LLVM staticlib (73 insts, `0 %rsp` vs LLVM 119 insts)
  - Native pure-Rust AArch64 `u256` kernel bodies (`crates/kernel-bodies`, `crates/kernels`) landed for `add`/`sub`/`mul`/`div_rem`/`addmod`/`mulmod`/`exp`.
- **Fast Tier & Incremental Linker:**
  - Compact single-pass x86-64 fast emitter: **-15.3%** O0 code size, **-36.3%** O0-T4 codegen time, **-53.6%** T4 Auto-Tier Stage-4 time.
  - `nanorust-ld` in-place incremental ELF patching on 108 MB binaries: **0.32 ms** (PIE) / **0.35 ms** (`ET_EXEC`).
  - Lock-free parallel frontend pool: **2.98x** 4-core scaling with `T=1 == T=2 == T=4` bit-identical output.
- **Ecosystem Syntax Parity:** **53,006 / 53,006** valid `.rs` files across all 6 workspaces and Cargo registry/git checkouts parse with **0 errors** at **1,130–1,233 MB/s** lex and **1,119 MB/s** parse (108,503 macro expansions verified).
- **Correctness & Test Suites:**
  - Pure-native UI suite (`python3 scripts/ui -j 4`): **581 / 581 supported tests passing (0 failures**; 3 AArch64-only kernel tests marked unsupported on x86-64).
  - Deterministic simulation (`nanorust-sim --check ir,opt,native,encodings --llvm-mc`): **60/60 seeds** (600 IR modules, 17,562 IR calls, 52,572 native calls, 18,590 `llvm-mc`-verified encodings, **0 failures**).
  - Pure-native zero-`rustc` sysroot exporter (`bin/nanorust-front/src/sysroot.rs`) auto-generates `~/.nanorust/sysroot-export/*.nrx` on fresh machines from `rust-src` and sysroot `lib*.rlib` archives.

---

## Current Limitations

1. **Real-world workspace completeness:** While `nanorust` self-hosts bit-identically and `nanocloud-dst`, `nanocode-code-mode-engine`, `nc-build`, and `nanocode-cua-driver` build natively, larger workspaces still hit specific frontend and stdlib gaps:
   - `cc` (5 refusals, 24–25 unresolved externs) is now the shared gatekeeper across `--bin nanocode`, `tempo-precompiles`, `--bin tempo`, and `reth-evm-ethereum`.
   - `nc-board` (`nanocode_log_query`: 1 unres), `nanomanaged-dst` (`nanocode_image`: 4 unres), `*-tui` (`nanocode_tui`: 13–14 unres), `nm` (`nanocode_tls`: 20 refusals, 2 unres), `reth-trie-common` (`zeroize`: 13 refusals, 1 unres), `--bin reth` (`glob`: 12 unres), and `--bin nanocloud` (IR builder panic in `stdlib_iter_fmt`) are the remaining E2E frontiers.
   - `code-mode-engine/build.rs` runs the full `djs` JS VM natively, taking ~58 s on cold builds because build-script dependencies currently compile with default fast-tier codegen rather than promoting the VM dispatch loop early.
2. **Cold build speed & Stage-1 runtime vs `GOALS.md`:**
   - Stage-0 -> Stage-1 builds all 7 `nanorust` binaries in **5.07 s** cold (target: `<0.4 s` self-host).
   - Stage-1 -> Stage-2 takes **86.8 s** because Stage-1 binaries are currently built in the default Auto-Tier profile where most compiler passes run at fast-tier codegen; optimizing Auto-Tier hot-function promotion for self-hosted compiler passes and lazy whole-workspace BFS is the main speed lever ahead.
3. **Production multi-crate `-O3` A/B parity:** The `0.085x–0.705x` numbers above are measured on extracted/standalone hot kernels; end-to-end multi-crate production binary runtime A/B benchmarks against LLVM 23 on `djs-core`, `reth-trie`, and `tempo-precompiles` are still ahead once those workspaces link completely.
4. **Sysroot `.rlib` dependency:** `nanorust` never invokes `rustc` or `cargo`, but its pure-native sysroot exporter currently reads `rust-src` signatures and links against prebuilt `libcore`/`liballoc`/`libstd` `.rlib` archives (with niche-ABI adapters where `libstd`'s internal layout differs from nanorust's layout). Compiling `core`/`alloc`/`std` bodies natively is future work.

---

## Roadmap & Progress

Tracked against the immutable contract in [GOALS.md](GOALS.md):

- **Foundation (Zero `rustc`, Zero `cargo`, One Unified Mode):** **Done.** `rustc_codegen_nanorust` and all `rustc`/`cargo` fallbacks deleted; pure-native sysroot `.nrx` exporter auto-bootstraps fresh machines; `build.rs` `cargo:rerun-if-changed` / `OUT_DIR` caching and standalone execution verified byte-identical to Cargo.
- **Self-Hosting Fixed Point:** **Done.** 7/7 binaries pass Stage 0 -> Stage 1 -> Stage 2 -> Stage 3 SHA-256 bit-identical self-hosting and `bootstrap --verify` across `-j 1/2/4`.
- **Goal 1 — Real-World E2E & Cold Build Speed (In Progress):**
  - **Done:** `nanocloud-dst` (19/19 crates, exact LLVM parity on 100/100 seeds, `T=1 == T=4`) and `nanocode-code-mode-engine --lib` (24 packages, all build scripts native) now pass end-to-end (**8/20** scorecard targets passing; **581/581** supported pure-native UI tests passing).
  - *Next:* Clear `cc` (unlocks `--bin nanocode`, `tempo-precompiles`, `--bin tempo`, and `reth-evm-ethereum`), `nanocode_log_query` (`nc-board`), `nanocode_image` (`nanomanaged-dst`), `nanocode_tui` (`*-tui`), `nanocode_tls` (`nm`), `zeroize` (`reth-trie-common`), and the `stdlib_iter_fmt` IR builder panic (`--bin nanocloud`).
  - *Next:* Drive cold builds toward `GOALS.md` targets (`<0.4 s` self-host, `<2.5 s` `--bin nanocode` / `tempo-precompiles` / `reth-trie`) via whole-workspace lazy demand-driven BFS and faster Stage-1 Auto-Tier promotion.
- **Goal 2 — Zig+ Architecture Throughput (In Progress):** Lock-free frontend pool (`2.98x` 4-core), compact fast-tier emitter, native derives, and `0.32 ms` in-place ELF patching are landed; next is wiring function-level dirty-graph patching end-to-end in `nanorust build` and completing native `clap`/`strum`/`alloy_*` derives.
- **Goal 3 — Beat LLVM 23 `-O3` by `1.8x–2.2x+` (In Progress):** Scalar `keccak_p24` (`0.395x`), 8-way batched Keccak (`0.106x`), AVX-512 IFMA P-256 (`0.085x–0.193x`), and 1024B bytecode VM (`0.420x`) already beat LLVM 23; next is extending whole-program TCO/register pinning and multi-buffer Keccak/RLP/MPT specialization to full `djs-core`, `reth-trie`, and `tempo-precompiles` binaries.
- **Goal 4 — Nextest-Class `nanorust test` Runner (Queued):** Starts after Goals 1–3 are met (lazy per-test BFS, global work-stealing scheduler, pre-warmed JIT / `fork()` worker execution).

---

## Reproducing Measurements

```bash
# Build nanorust (bootstrap host compiler)
cargo build --release --workspace

# 3-stage bit-identical self-hosting (zero rustc / zero cargo)
python3 scripts/selfhost.py --jobs 4

# Isolated 6-repository E2E scorecard
python3 scripts/e2e_scorecard.py --nanorust ./target/release/nanorust --repos all

# Pure-native UI test suite
python3 scripts/ui -j 4

# Deterministic simulation & encoding verification against llvm-mc
./target/release/nanorust-sim --check ir,opt,native,encodings --seeds 0..60 --jobs 4 --llvm-mc /usr/lib/llvm-23/bin/llvm-mc
```

Licensed under MIT or Apache-2.0.
