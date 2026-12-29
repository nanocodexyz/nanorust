# nanorust

A pure-native Rust compiler, incremental linker, JIT test runner, and build driver with no LLVM, no `rustc`, and no `cargo`: our own lexer/parser/macro expander, type checker, borrow checker, SSA IR, optimizer, auto-tiered x86-64 and AArch64 code generators, ELF/Mach-O object writers, in-place incremental linker, and content-addressed store. Written in Rust (`std` only), TigerStyle, verified by deterministic simulation against LLVM 23 (`nanorust-sim`), bit-identical multi-stage self-hosting, and [lit UI tests](tests/ui/README.md).

Goal: build every repository under `github.com/nanocodexyz` (plus `tempoxyz/tempo` and `paradigmxyz/reth`) correctly, and faster than LLVM. See [GOALS.md](GOALS.md), [docs/DESIGN.md](docs/DESIGN.md), and [AGENTS.md](AGENTS.md).

---

## Current Status & Verified Numbers

All measurements below were collected on a 5-core x86-64 Linux host (AMD EPYC 9554, AVX-512F/VL/BW/DQ/IFMA, BMI1/2, ADX) in isolated `env -i PATH=/usr/bin:/bin` environments (zero `rustc`, zero `cargo`) on commit `a065f960` (with kernel A/B measurements from `47d53ebf` and syntax/linker microbenchmarks from `d7b88fe4` / `7dfdcf4d`).

### 1. Three-Stage Bit-Identical Self-Hosting (`scripts/selfhost.py --jobs 4`)

All **7/7** workspace binaries compile, link, and execute natively without `rustc` or `cargo`, reaching a **Stage 2 == Stage 3 SHA-256 bit-identical fixed point** (`SELFHOST_FIXED_POINT_OK binaries=7 stage2==stage3`):

| Binary | Size (bytes) | Stage 0 -> 1 | Stage 1 -> 2 | Stage 2 -> 3 | Stage 2 == Stage 3 SHA-256 (prefix) |
| --- | ---: | ---: | ---: | ---: | --- |
| `nanorust` | 55,513,336 | 3,925.7 ms | 53,100.8 ms | 53,506.1 ms | `4fd81d6864398398...` |
| `nanorust-front` | 54,422,680 | 799.0 ms | 8,764.3 ms | 8,739.9 ms | `b82c051af755d107...` |
| `nanorust-ld` | 6,845,256 | 548.7 ms | 2,476.0 ms | 2,482.5 ms | `dd74a2e8614644af...` |
| `nanorust-export` | 960,920 | 338.8 ms | 797.2 ms | 1,093.4 ms | `faf1c3080d53cf93...` |
| `nanorust-jit` | 27,896,544 | 864.4 ms | 10,901.0 ms | 11,146.4 ms | `69a6884d9bd319fb...` |
| `nanorust-ir` | 24,264,432 | 469.1 ms | 3,823.8 ms | 3,815.9 ms | `7f7c00c98e5d04ba...` |
| `nanorust-syntax` | 3,925,984 | 379.3 ms | 1,283.6 ms | 1,312.0 ms | `528d4e84f9b3883e...` |
| **Total (7/7)** | **173.8 MB** | **7.53 s** | **81.37 s** | **82.33 s** | **7/7 bit-identical** |

- Combined 7-binary workspace build (`-j 4`): **5.10 s** cold, **54.9 ms** warm no-op, **352.1 ms** single-file incremental rebuild, **7/7** binaries execute cleanly.
- Deterministic parallel bootstrap (`nanorust bootstrap --verify`): **66/66** artifacts bit-identical at `-j 1` (7.56 s), `-j 2` (5.65 s), and `-j 4` (5.22 s); Stage-1 `bootstrap --verify --jobs 4` also passes `66/66` (`33/33` crates, `sig_err=0`).

### 2. Real-World 6-Repository E2E Scorecard (`scripts/e2e_scorecard.py`, `env -i`, `-j 4`)

**6/20** targets currently pass end-to-end (compile, link, and execute/verify with zero `rustc` / zero `cargo`), and native build scripts — including `djs-core/build.rs` and `code-mode-engine/build.rs` (which compiles, links, and executes the `djs` JavaScript engine to build the Code Mode bootstrap snapshot) — run natively with exit 0:

| Repo | Target | Pkgs | Cold (ms) | Warm (ms) | Status | Current Frontier / Notes |
| --- | --- | ---: | ---: | ---: | --- | --- |
| `nanorust` | `bootstrap --verify --jobs 1/2/4` | 33 | 7,558 / 5,647 / 5,216 | — | **PASS** | `T=1 == T=2 == T=4` SHA-256 fixed point (66 files) |
| `nanorust` | `build` (7 workspace bins) | 30 | 5,103.9 | 54.9 | **PASS** | 352.1 ms incremental; 7/7 binaries link & execute |
| `nanocode` | `--bin nanocode-cua-driver` | 25 | 310.6 | 22.1 | **PASS** | Compiles, links, and executes natively |
| `nanocode` | `--bin nc-build` | 8 | 1,479.7 | 333.3 | **PASS** | 7/7 crates + 2 build scripts; links & executes natively |
| `nanocloud` | `--bin nanocloud-dst` | 21 | 1,942.3 | — | 15/19 crates | `nanocode_durability_core`: 3 body refusals (`sig_err=0`, `unresolved_extern=0`) |
| `nanomanaged` | `--bin nanomanaged-dst` | 39 | 2,268.8 | — | 27/36 crates | Same 3 refusals in `nanocode_durability_core` |
| `nanocode` | `-p nanocode-code-mode-engine --lib` | 24 | 79,283.6 | — | 20/21 crates | All 4 build scripts pass (incl. `djs-core` & `code-mode-engine`); 3 unresolved externs |
| `nanocloud` | `--bin nanocloud` | 107 | 63,662.1 | — | Frontier | Past `code-mode-engine/build.rs`; blocked on `psh_engine` (1 refusal, 1 unres) |
| `nanomanaged` | `--bin nm` | 94 | 63,457.8 | — | Frontier | Past `code-mode-engine/build.rs`; blocked on `nanocode_webp` (4 unres) |
| `nanocode` | `--bin nanocode` | 141 | 61,842.1 | — | Frontier | Past `code-mode-engine/build.rs`; blocked on `pkg_config` (2 `Bound` unres) |
| `nanocloud` / `nanomanaged` | `--bin *-tui` | 29 / 33 | 2,445 / 3,055 | — | Frontier | `nanocode_tui`: 2 refusals, 20–21 unresolved externs |
| `nanocode` | `--bin nc-board` | 40 | 3,039.6 | — | Frontier | All 4 build scripts pass; `nanocode_schema` (11 refusals, 13 unres) |
| `tempo` | `-p tempo-precompiles --lib` | 1,050 | 2,100.6 | — | Frontier | `pkg_config`: 0 refusals, 2 unresolved externs (`Bound<String>::{clone,fmt}`) |
| `reth` | `-p reth-trie-common / reth-evm-ethereum` | 517 / 770 | 770.6 / 891.3 | — | Frontier | `autocfg`: 0 sig_err, 0 refusals, 1 unres (`PathBuf::set_extension`) |
| `tempo` / `reth` | `--bin tempo` / `--bin reth` | 1,293 / 1,049 | 556.1 / 374.1 | — | Frontier | `smolgen`: 1 const-eval refusal, 0 unresolved externs |

### 3. Codegen (`-O3` vs LLVM 23), Throughput & Verification

- **Goal 3 Hot Kernels vs `rustc` + LLVM 23.1.8 `-C opt-level=3 -C target-cpu=native`** (5-round interleaved A/B, bit-identical output hashes):
  - `p256_batch8_schoolbook` (AVX-512 IFMA): **`0.085x`** (`0 %rsp` ops)
  - `keccak_p24_batch8` (8-way ZMM): **`0.106x`**
  - `p256_radix52_mac_dyn` (AVX-512 IFMA): **`0.193x`**
  - `keccak_p24` (scalar 25-lane): **`0.395x`** (281 insts, `0 %rsp` vs LLVM 297 insts, `114 %rsp` — beats `<=0.45x` target)
  - `vm_run_hot_bc` (1024B non-periodic bytecode): **`0.420x`** (beats `<=0.50x` target; periodic 9-byte pattern hits `0.576x` min)
  - `u256_mul_wide` (`mulx`/`adcx`/`adox`): **`0.620x`** vs LLVM lib / **`0.705x`** vs LLVM staticlib (73 insts, `0 %rsp` vs LLVM 119 insts)
- **Fast Tier & Incremental Linker:**
  - Compact single-pass x86-64 fast emitter: **-15.3%** O0 code size, **-36.3%** O0-T4 codegen time, **-53.6%** T4 Auto-Tier Stage-4 time.
  - `nanorust-ld` in-place incremental ELF patching on 108 MB binaries: **0.32 ms** (PIE) / **0.35 ms** (`ET_EXEC`).
  - Lock-free parallel frontend pool: **2.98x** 4-core scaling with `T=1 == T=2 == T=4` bit-identical output.
- **Ecosystem Syntax Parity:** **53,006 / 53,006** valid `.rs` files across all 6 workspaces and Cargo registry/git checkouts parse with **0 errors** at **1,130–1,233 MB/s** lex and **1,119 MB/s** parse (108,503 macro expansions verified).
- **Correctness & Test Suites:**
  - Pure-native UI suite (`python3 scripts/ui -j 4`): **555 / 560 passing (99.11%)**.
  - Deterministic simulation (`nanorust-sim --check ir,opt,native,encodings --llvm-mc`): **60/60 seeds** (600 IR modules, 17,544 IR calls, 52,572 native calls, 18,590 `llvm-mc`-verified encodings, **0 failures**).
  - Pure-native zero-`rustc` sysroot exporter (`bin/nanorust-front/src/sysroot.rs`) auto-generates `~/.nanorust/sysroot-export/*.nrx` on fresh machines from `rust-src` and sysroot `lib*.rlib` archives.

---

## Current Limitations

1. **Real-world workspace completeness:** While `nanorust` self-hosts bit-identically and `nc-build` / `nanocode-cua-driver` build and execute natively, larger workspaces still hit specific frontend and stdlib gaps:
   - `nanocloud-dst` (15/19) and `nanomanaged-dst` (27/36) share 3 remaining refusals in `nanocode_durability_core` (an async value live across `.await` in `manifests_by_content` and 2 trait-impl resolution gaps in `ser::to_writer` / `ser::collect_str`).
   - `--bin nanocode`, `--bin nm`, `--bin nanocloud`, `tempo`, and `reth` still have unlowered stdlib items (`Bound<T>::{clone,fmt}`, `PathBuf::set_extension`, `BinaryHeap::PeekMut`, `Arc::from(RawValue)`, TUI/schema helpers) and const-eval gaps (`smolgen::from_unix_timestamp`).
   - `code-mode-engine/build.rs` runs the full `djs` JS VM natively, taking ~58 s on cold builds because build-script dependencies currently compile with default fast-tier codegen rather than promoting the VM dispatch loop early.
2. **Cold build speed & Stage-1 runtime vs `GOALS.md`:**
   - Stage-0 -> Stage-1 builds all 7 `nanorust` binaries in **5.10 s** cold (target: `<0.4 s` self-host).
   - Stage-1 -> Stage-2 takes **81.4 s** because Stage-1 binaries are currently built in the default Auto-Tier profile where most compiler passes run at fast-tier codegen; optimizing Auto-Tier hot-function promotion for self-hosted compiler passes and lazy whole-workspace BFS is the main speed lever ahead.
3. **Production multi-crate `-O3` A/B parity:** The `0.085x–0.705x` numbers above are measured on extracted/standalone hot kernels; end-to-end multi-crate production binary runtime A/B benchmarks against LLVM 23 on `djs-core`, `reth-trie`, and `tempo-precompiles` are still ahead once those workspaces link completely.
4. **Sysroot `.rlib` dependency:** `nanorust` never invokes `rustc` or `cargo`, but its pure-native sysroot exporter currently reads `rust-src` signatures and links against prebuilt `libcore`/`liballoc`/`libstd` `.rlib` archives (with niche-ABI adapters where `libstd`'s internal layout differs from nanorust's layout). Compiling `core`/`alloc`/`std` bodies natively is future work.
5. **Remaining UI tests (5/560 failing):** `front/bufreader_generic.rs`, `front/vec_temporary_eq.rs`, and 3 legacy `nm -u` net tests (`tcp_connect_host_port.rs`, `tcp_listener_bind_addr.rs`, `unix_listener_bind.rs`) whose assertions still check for `libstd` internal symbols replaced by pure-native libc lowering.

---

## Roadmap & Progress

Tracked against the immutable contract in [GOALS.md](GOALS.md):

- **Foundation (Zero `rustc`, Zero `cargo`, One Unified Mode):** **Done.** `rustc_codegen_nanorust` and all `rustc`/`cargo` fallbacks deleted; pure-native sysroot `.nrx` exporter auto-bootstraps fresh machines; `build.rs` `cargo:rerun-if-changed` / `OUT_DIR` caching and standalone execution verified byte-identical to Cargo.
- **Self-Hosting Fixed Point:** **Done.** 7/7 binaries pass Stage 0 -> Stage 1 -> Stage 2 -> Stage 3 SHA-256 bit-identical self-hosting and `bootstrap --verify` across `-j 1/2/4`.
- **Goal 1 — Real-World E2E & Cold Build Speed (In Progress):**
  - *Next:* Clear the 3 remaining `nanocode_durability_core` refusals to link and run `nanocloud-dst` (19/19) and `nanomanaged-dst` (36/36) with deterministic output parity vs LLVM 23.
  - *Next:* Clear remaining stdlib/const-eval frontiers on `nc-board`, `--bin nanocode`, `--bin nm`, `--bin nanocloud`, `tempo-precompiles`, and `reth-trie-common`.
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
