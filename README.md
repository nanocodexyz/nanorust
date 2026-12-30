# nanorust

A pure-native Rust compiler, incremental linker, JIT test runner, and build driver with no LLVM, no `rustc`, and no `cargo`: our own lexer/parser/macro expander, type checker, borrow checker, SSA IR, optimizer, auto-tiered x86-64 and AArch64 code generators, ELF/Mach-O object writers, in-place incremental linker, and content-addressed store. Written in Rust (`std` only), TigerStyle, verified by deterministic simulation against LLVM 23 (`nanorust-sim`), bit-identical multi-stage self-hosting, and [lit UI tests](tests/ui/README.md).

Goal: build every repository under `github.com/nanocodexyz` (plus `tempoxyz/tempo` and `paradigmxyz/reth`) correctly, and faster than LLVM. See [GOALS.md](GOALS.md), [docs/DESIGN.md](docs/DESIGN.md), and [AGENTS.md](AGENTS.md).

---

## Current Status & Verified Numbers

All measurements below were collected on a 5-core x86-64 Linux host (AMD EPYC 9554, AVX-512F/VL/BW/DQ/IFMA, BMI1/2, ADX) in isolated `env -i PATH=/usr/bin:/bin` environments (zero `rustc`, zero `cargo`) on commit `c7fec5b7` (with kernel A/B measurements from `47d53ebf` and syntax/linker microbenchmarks from `d7b88fe4` / `7dfdcf4d`).

### 1. Three-Stage Bit-Identical Self-Hosting (`scripts/selfhost.py --jobs 4`)

All **7/7** workspace binaries compile, link, and execute natively without `rustc` or `cargo`, reaching a **Stage 2 == Stage 3 SHA-256 bit-identical fixed point** (`SELFHOST_FIXED_POINT_OK binaries=7 stage2==stage3`):

| Binary | Size (bytes) | Stage 0 -> 1 | Stage 1 -> 2 | Stage 2 -> 3 | Stage 2 == Stage 3 SHA-256 (prefix) |
| --- | ---: | ---: | ---: | ---: | --- |
| `nanorust` | 56,926,800 | 4,215.0 ms | 61,346.5 ms | 58,936.0 ms | `c00450a5091a8e9a...` |
| `nanorust-front` | 55,828,376 | 797.1 ms | 9,682.6 ms | 9,479.7 ms | `e8e5a697bb6d3205...` |
| `nanorust-ld` | 6,850,440 | 557.7 ms | 2,657.7 ms | 2,784.2 ms | `8229e93718394810...` |
| `nanorust-export` | 961,696 | 322.4 ms | 1,004.5 ms | 866.9 ms | `bc6b74298a8b2970...` |
| `nanorust-jit` | 28,043,648 | 899.4 ms | 11,493.7 ms | 11,328.6 ms | `8069e44775ee3186...` |
| `nanorust-ir` | 24,327,480 | 440.5 ms | 3,752.3 ms | 3,759.9 ms | `1d1442d6c4b007d5...` |
| `nanorust-syntax` | 3,927,184 | 370.3 ms | 1,343.8 ms | 1,335.6 ms | `e03282fd8ed91a23...` |
| **Total (7/7)** | **176.9 MB** | **7.82 s** | **91.50 s** | **88.69 s** | **7/7 bit-identical** |

- Combined 7-binary workspace build (`-j 4`): **5.44 s** cold, **48.2 ms** warm no-op, **311.5 ms** single-file incremental rebuild, **7/7** binaries execute cleanly.
- Deterministic parallel bootstrap (`nanorust bootstrap --verify`): **66/66** artifacts bit-identical at `-j 1` (9.07 s), `-j 2` (6.67 s), and `-j 4` (6.12 s); Stage-1 `bootstrap --verify --jobs 4` also passes `66/66` (`33/33` crates, `sig_err=0`, `13,642` bodies, `25,392` funcs).

### 2. Real-World 6-Repository E2E Scorecard (`scripts/e2e_scorecard.py`, `env -i`, `-j 4`)

**8/20** targets currently pass end-to-end (compile, link, and execute/verify with zero `rustc` / zero `cargo`), including full deterministic simulation parity vs LLVM on `nanocloud-dst` (100/100 seeds, byte-identical stdout/stderr) and pure-native compilation of `nanocode-code-mode-engine` (including native execution of `djs-core/build.rs` and `code-mode-engine/build.rs`). All 12 remaining targets advanced past their earlier gatekeepers (`nanocode_tls`, `nanocode_tui`, `nanocode_image`, `nanocode_schema`, `nanocode_log_query`, `nanomanaged_wg`, `cc`, `cmake`, `zeroize`, `subtle`, `glob`, `memchr`, `minimal-lexical`, and `regex_syntax` now compile cleanly):

| Repo | Target | Pkgs | Cold (ms) | Warm (ms) | Status | Current Frontier / Notes |
| --- | --- | ---: | ---: | ---: | --- | --- |
| `nanorust` | `bootstrap --verify --jobs 1/2/4` | 33 | 9,071 / 6,674 / 6,116 | — | **PASS** | `T=1 == T=2 == T=4` SHA-256 fixed point (66 files) |
| `nanorust` | `build` (7 workspace bins) | 30 | 5,440.4 | 48.2 | **PASS** | 311.5 ms incremental; 7/7 binaries link & execute |
| `nanocloud` | `--bin nanocloud-dst` | 21 | 4,593.6 | 344.3 | **PASS** | Exact parity vs LLVM (`rc=0`, byte-identical stdout/stderr, 100/100 seeds, `T=1 == T=4`) |
| `nanocode` | `--bin nanocode-cua-driver` | 25 | 297.4 | 24.6 | **PASS** | Compiles, links, and executes natively |
| `nanocode` | `--bin nc-build` | 8 | 1,546.0 | 237.1 | **PASS** | 7/7 crates + 2 build scripts; links & executes natively |
| `nanocode` | `-p nanocode-code-mode-engine --lib` | 24 | 80,880.1 | 357.8 | **PASS** | Library compiles cleanly (all 4 build scripts incl. `djs` VM snapshot) |
| `nanocode` | `--bin nc-board` | 40 | 4,809.0 | — | Frontier | Past `nanocode_log_query` & `nanocode_tls`; `nanocode_board_fold` (0 refusals, 11 `serde` macro-forwarded `Deserializer` externs) |
| `nanocloud` / `nanomanaged` | `--bin nanocloud-tui`, `nanomanaged-tui`, `nanomanaged-dst`, `nm` | 29–94 | 3,537–82,756 | — | Frontier | Past `nanocode_tls`, `nanocode_tui`, `nanocode_image`, & `nanomanaged_wg`; all 4 converge on `nanocode_http` (`sig_err=1`, 39 refusals, 4 unres) |
| `nanocloud` | `--bin nanocloud` | 107 | 84,000.4 | — | Frontier | Past `nanocode_tls` & `nanocode_schema`; `psh_utils` (`sig_err=4`, 262 refusals, 86 unres) |
| `nanocode` | `--bin nanocode` | 141 | 62,899.8 | — | Frontier | Workspace `cc` version: 2 refusals, 4 unres |
| `tempo` | `-p tempo-precompiles --lib` | 1,041 | 3,140.2 | — | Frontier | Past `cc` & `cmake`; `aws-lc-sys` `build.rs` (1 refusal: `Metadata::permissions`) |
| `tempo` / `reth` | `--bin tempo` / `-p reth-evm-ethereum --lib` | 1,293 / 770 | 3,840 / 1,174 | — | Frontier | Past `cc` compile & `Path::components()` check; `cc-rs` pipe fd layout in `blake3` / `secp256k1-sys` `build.rs` |
| `reth` | `-p reth-trie-common --lib` | 517 | 2,142.7 | — | Frontier | Past `zeroize` & `subtle`; `typenum` (const-generic literal args) |
| `reth` | `--bin reth` | 1,049 | 2,922.2 | — | Frontier | Past `glob`, `memchr`, `minimal-lexical`, & `regex_syntax`; `zerocopy` (const-generic args + body items) |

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
  - Pure-native UI suite (`python3 scripts/ui -j 4`): **594 / 594 supported tests passing (0 failures**; 3 AArch64-only kernel tests marked unsupported on x86-64).
  - Deterministic simulation (`nanorust-sim --check ir,opt,native,encodings --llvm-mc`): **60/60 seeds** (600 IR modules, 17,562 IR calls, 52,572 native calls, 18,590 `llvm-mc`-verified encodings, **0 failures**).
  - Pure-native zero-`rustc` sysroot exporter (`bin/nanorust-front/src/sysroot.rs`) auto-generates `~/.nanorust/sysroot-export/*.nrx` on fresh machines from `rust-src` and sysroot `lib*.rlib` archives.

---

## Current Limitations

1. **Real-world workspace completeness:** While `nanorust` self-hosts bit-identically and `nanocloud-dst`, `nanocode-code-mode-engine`, `nc-build`, and `nanocode-cua-driver` build natively, larger workspaces still hit specific frontend, macro, and runtime layout gaps:
   - `nanocode_http` (`sig_err=1`, 39 refusals, 4 unres) is now the shared gatekeeper across four targets (`--bin nanocloud-tui`, `--bin nanomanaged-tui`, `--bin nanomanaged-dst`, and `--bin nm`).
   - `nc-board` (`nanocode_board_fold`: 0 refusals, 11 `serde::forward_to_deserialize_any!` macro-reexport externs), `tempo-precompiles` (`aws-lc-sys` `build.rs`: 1 refusal), `--bin tempo` / `reth-evm-ethereum` (`cc-rs` pipe fd layout in `build.rs`), `reth-trie-common` (`typenum` const-generic literals), `--bin reth` (`zerocopy` const-generic args & body items), and `--bin nanocloud` (`psh_utils`) are the remaining E2E frontiers.
   - `code-mode-engine/build.rs` runs the full `djs` JS VM natively, taking ~58 s on cold builds because build-script dependencies currently compile with default fast-tier codegen rather than promoting the VM dispatch loop early.
2. **Cold build speed & Stage-1 runtime vs `GOALS.md`:**
   - Stage-0 -> Stage-1 builds all 7 `nanorust` binaries in **5.44 s** cold (target: `<0.4 s` self-host).
   - Stage-1 -> Stage-2 takes **91.5 s** because Stage-1 binaries are currently built in the default Auto-Tier profile where most compiler passes run at fast-tier codegen; optimizing Auto-Tier hot-function promotion for self-hosted compiler passes and lazy whole-workspace BFS is the main speed lever ahead.
3. **Production multi-crate `-O3` A/B parity:** The `0.085x–0.705x` numbers above are measured on extracted/standalone hot kernels; end-to-end multi-crate production binary runtime A/B benchmarks against LLVM 23 on `djs-core`, `reth-trie`, and `tempo-precompiles` are still ahead once those workspaces link completely.
4. **Sysroot `.rlib` dependency:** `nanorust` never invokes `rustc` or `cargo`, but its pure-native sysroot exporter currently reads `rust-src` signatures and links against prebuilt `libcore`/`liballoc`/`libstd` `.rlib` archives (with niche-ABI adapters where `libstd`'s internal layout differs from nanorust's layout). Compiling `core`/`alloc`/`std` bodies natively is future work.

---

## Roadmap & Progress

Tracked against the immutable contract in [GOALS.md](GOALS.md):

- **Foundation (Zero `rustc`, Zero `cargo`, One Unified Mode):** **Done.** `rustc_codegen_nanorust` and all `rustc`/`cargo` fallbacks deleted; pure-native sysroot `.nrx` exporter auto-bootstraps fresh machines; `build.rs` `cargo:rerun-if-changed` / `OUT_DIR` caching and standalone execution verified byte-identical to Cargo.
- **Self-Hosting Fixed Point:** **Done.** 7/7 binaries pass Stage 0 -> Stage 1 -> Stage 2 -> Stage 3 SHA-256 bit-identical self-hosting and `bootstrap --verify` across `-j 1/2/4`.
- **Goal 1 — Real-World E2E & Cold Build Speed (In Progress):**
  - **Done:** `nanocloud-dst` (19/19 crates, exact LLVM parity on 100/100 seeds, `T=1 == T=4`) and `nanocode-code-mode-engine --lib` (24 packages, all build scripts native) pass end-to-end (**8/20** scorecard targets passing; **594/594** supported pure-native UI tests passing); `nanocode_tls`, `nanocode_tui`, `nanocode_image`, `nanocode_schema`, `nanocode_log_query`, `nanomanaged_wg`, `cc`, `cmake`, `zeroize`, `subtle`, `glob`, `memchr`, `minimal-lexical`, and `regex_syntax` now compile cleanly.
  - *Next:* Clear `nanocode_http` (unlocks 4 targets: `nanocloud-tui`, `nanomanaged-tui`, `nanomanaged-dst`, `nm`), `serde::forward_to_deserialize_any!` macro re-export (`nc-board`), `cc-rs` pipe fd layout & `aws-lc-sys` `Metadata::permissions` (`tempo` / `reth-evm-ethereum`), and const-generic literal arguments (`typenum` / `zerocopy`).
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
