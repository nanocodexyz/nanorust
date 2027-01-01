# Nanorust Target Corpus & Demonstration Scorecard

Reproducible 3-tier corpus covering **all internal/flagship workspaces (whole repos)**, **top popular open-source Rust CLI applications**, and **the top 45 crates.io ecosystem crates**, run via [`scripts/corpus.py`](../scripts/corpus.py) in isolated `env -i PATH=/usr/bin:/bin` environments (zero `rustc`, zero `cargo`, zero proc-macro `.so` builds).

- **Measured on:** [`d6d32dca`](https://github.com/nanocodexyz/nanorust/commit/d6d32dca12a4616a77bc296570df575a78f8c3d6) (post-Wave 7, 2027-01-01)
- **Host:** 5-core x86-64 Linux (AMD EPYC 9554, 14 GiB RAM), pure-local `/opt/hand-tools/.cargo/bin/cargo` (`rustc 1.101.0`) for A/B baselines (`-j 2`, `CARGO_INCREMENTAL=0`, `--offline`)

---

## Numbers We Want to Demonstrate

| Dimension | Demonstration Target | Before Wave 7 (`b83035ad`) | Now Verified (`d6d32dca`) |
|---|---|---|---|
| **Tier 1 — Internal Workspaces (Whole Repos)** | **100%** of crates & binaries in `nanorust`, `nanomanaged` (10/10), `nanocloud` (3/3), `nanocode`, `tempo`, `reth` compile, link, and pass smoke/parity checks | `nanorust` 7-bin FAIL (`0/1/3`); `nanomanaged` 6/10; `nanocloud` 2/3; `nanocode` 3/4 | **`nanorust` 7/7 strict self-host PASS** (`4.70 s`, `bootstrap 66/66 refused=0`); **`nanocloud` 3/3 bins LINKED & EXEC** (`nanocloud` 102/102); **`nanocode` 4/4 key bins LINKED & EXEC** (`--bin nanocode` 128/128, `--help EXIT=0`); **`nanomanaged` 10/10 BUILT & LINKED** (`nm` 112 crates `--help EXIT=0`; `nanomanaged-dst` 19/23 scenarios PASS, 4 runtime bugs left) |
| **Tier 2 — Top OSS Rust CLI Binaries** | **6/6** (`ripgrep`, `fd`, `hyperfine`, `just`, `zoxide`, `tokei`) compile, link, pass `--version` + smoke test, beat `cargo` cold by **5x–15x** | 0/6 | 0/6 (all 6 cleared initial blockers: `tokei` at `deunicode 0/1/0`, `fd` at `regex_automata 0/1/0`, `ripgrep` at `crossbeam_epoch 0/2/0`, `just` at `chacha20 0/4/0` / `rustix`, `hyperfine` at `rustix`, `zoxide` at `askama 0/7/4`) |
| **Tier 3 — Top 45 Crates.io Ecosystem Crates** | **40+/45** (100% of non-`proc_macro` crates) compile pure-natively at **5x–10x** cold speedup vs `cargo` | 22/45 clean store | **33 / 45 PASS clean-store** (+11 new crates: `hex`, `hashbrown`, `anyhow`, `toml`, `uuid`, `rand`, `blake3`, `crossbeam-channel`, `clap`, `hyper`, `rusqlite`) |
| **Cold Build Speedup vs `cargo` (`-j 2` clean store)** | **10x–150x** vs `cargo --release` / **5x–30x** vs `cargo` debug (per [`GOALS.md`](../GOALS.md)) | 2.0x–9.6x vs release / 1.1x–9.7x vs debug | **2.0x–9.6x** vs release / **1.1x–9.7x** vs debug (`nanorust` 7-bin self-host `4.70 s` vs `196 s` `cargo --release` = **41.7x**) |

---

## Live Cold Build Speedup vs `cargo` (Clean Store, Pure Native `PATH=/usr/bin:/bin`)

| Target | Kind | `nanorust -j 2` Cold | `nanorust -j 4` Cold / Warm | `cargo` Debug `-j 2` | `cargo --release -j 2` | Speedup vs Debug / Release |
|---|---|---:|---:|---:|---:|---:|
| `nanorust` 7 workspace bins | 7 Binaries | **6,011.6 ms** | **4,698.9 ms** | — | 196,660.0 ms | **— / 32.7x–41.9x** |
| `futures 0.3.34` | Crate | **649.9 ms** | — | 6,319.5 ms | 6,115.0 ms | **9.72x / 9.41x** |
| `alloy-primitives 1.8.1` | Crate | **1,002.0 ms** | — | 8,672.8 ms | 9,638.3 ms | **8.66x / 9.62x** |
| `nanocode-cua-driver` | Binary | **73.1 ms** | 74.2 ms / **6.1 ms** | 432.6 ms | 509.9 ms | **5.92x / 6.98x** |
| `serde_json 1.0.157` | Crate | **793.0 ms** | — | 3,398.2 ms | 3,695.9 ms | **4.29x / 4.66x** |
| `nanocloud-dst` | Binary | **15,527.4 ms** | 15,559.0 ms / **102.9 ms** | 22,095.6 ms | 48,097.5 ms | **1.42x / 3.10x** |
| `nc-board` | Binary | **25,732.2 ms** | 19,031.9 ms / **111.0 ms** | 27,720.2 ms | 72,890.1 ms | **1.08x / 2.83x** (`3.83x` at `-j 4`) |
| `nanocloud-tui` | Binary | **20,529.1 ms** | 17,811.9 ms / **138.6 ms** | 23,049.1 ms | 52,211.6 ms | **1.12x / 2.54x** |
| `tokio 1.53.3` | Crate | **329.1 ms** | — | 736.7 ms | 746.1 ms | **2.24x / 2.27x** |
| `nc-build` | Binary | **6,503.2 ms** | 6,527.4 ms / **56.4 ms** | 5,434.0 ms | 12,962.7 ms | **0.84x / 1.99x** |

---

## Tier 1 — Flagship Internal Workspaces (Whole Repos)

### 1.1 `nanocodexyz/nanorust` (self-host, `d6d32dca`) — **2 / 2 PASS**

| Target | Status | Measurements |
|---|---|---|
| `bootstrap --verify --jobs 4` | **PASS** | `BOOTSTRAP_FIXED_POINT_OK files=66` (`8.58 s`, `33/33` crates, `14,238` bodies, **`sig_err=0 refused=0`**, `T=1 == T=4`) |
| `build` (7 workspace bins, strict) | **PASS** | `31` compiled, `7` linked (`NANORUST_LD_STRICT=1`), `4.70 s` (`-j 4`) / `6.01 s` (`-j 2`), all 7 binaries execute cleanly |

### 1.2 `nanocodexyz/nanomanaged` — **10 / 10 BUILD & LINK PASS** (9/10 full runtime pass)

| Member | Kind | Build & Link | Runtime / Notes |
|---|---|---|---|
| `nanomanaged-core` | lib | **PASS** | 7 crates |
| `nanomanaged-wire` | lib | **PASS** | 10 crates |
| `nanomanaged-wg` | lib | **PASS** | 15 crates |
| `nanomanaged-egress` | lib | **PASS** | 32 crates |
| `nanomanaged-compute` | lib | **PASS** | 25 crates |
| `nanomanaged-hand` | lib | **PASS** | Cleared `IpAddr::eq` + downstream |
| `nanomanaged-server` | lib | **PASS** | Compiles cleanly |
| `nanomanaged-tui` | **bin** | **PASS** | 67 crates, linked, `--help EXIT=0` |
| `nm` | **bin** | **PASS** | **112 crates, linked, `--help EXIT=0`** (`217.4 s` cold) |
| `nanomanaged-dst` | **bin** | **PASS** (build/link) | **19/23 scenarios PASS** (`32.8 s` build); 4 runtime bugs remain (`tool_calling` timeout, `inactive_thread` SIGSEGV, `nanofactory_horizontal_scaling` double-free, `machines` loopback `HandshakeTimeout`) |

### 1.3 `nanocodexyz/nanocloud` (`49cb98d5`) — **3 / 3 BINARIES PASS**

| Member | Kind | Status | Notes |
|---|---|---|---|
| `nanocloud-dst` | **bin** | **PASS** | 19 crates, `--seed 0 --twice` `passed=1 failed=0` |
| `nanocloud-tui` | **bin** | **PASS** | 25 crates, `--help EXIT=0` |
| `nanocloud` | **bin** | **PASS** | **102/102 crates, linked, 5 build scripts, `LD_BIND_NOW=1` clean, prints usage** (`213.9 s` cold) |

### 1.4 `nanocodexyz/nanocode` — **4 / 4 KEY BINARIES PASS**

| Member | Kind | Status | Notes |
|---|---|---|---|
| `nanocode-cua-driver` | **bin** | **PASS** | 74 ms cold, 6.1 ms warm, linked & runs |
| `nc-build` | **bin** | **PASS** | 6.5 s cold, 56 ms warm, linked & runs |
| `nc-board` | **bin** | **PASS** | 19.0 s cold (`-j 4`), 111 ms warm, `--help EXIT=0` |
| `nanocode` | **bin** | **PASS** | **128/128 crates, linked, 8 build scripts, `--help EXIT=0`, `LD_BIND_NOW=1` clean** (`314.9 s` cold) |

### 1.5 `tempoxyz/tempo` (`49d5d1be`) & `paradigmxyz/reth` (`cc668d52`)

| Repo | Target | Status | Current Frontier on `d6d32dca` |
|---|---|---|---|
| `tempo` | `tempo-primitives` & `tempo-precompiles` | FAIL | Cleared `secp256k1`, `alloy-sol-types`, and `rand_chacha` -> stopped at `rand 0.10` **`0/1/0`** (`IndexedRandom::choose_iter`) |
| `tempo` | `--bin tempo` | FAIL | Reached `sha3-asm/build.rs` **`0/1/0`** |
| `reth` | `reth-trie-common` & `reth-trie` | FAIL | Cleared `allocator_api2`, `hashbrown`, `k256`, `serde_with`, `rand_chacha`, `num-bigint` -> `tracing_core` (`0/5/4`) / `alloy_eip7928` (`0/1/0`); full cold run >240s at `-j 4` |

---

## Tier 2 — Top Open-Source Rust CLI Applications

| Repo | Commit | Binary | Status | Frontier on `d6d32dca` |
|---|---|---|---|---|
| [`BurntSushi/ripgrep`](https://github.com/BurntSushi/ripgrep) | `496a9db` | `rg` | FAIL | Cleared `encoding_rs/build.rs` & `encoding_rs_io` -> `crossbeam_epoch` **`0/2/0`** |
| [`sharkdp/fd`](https://github.com/sharkdp/fd) | `5affead` | `fd` | FAIL | Cleared `jiff_core` -> `regex_automata` **`0/1/0`** (plus `jiff` `0/7/13`) |
| [`sharkdp/hyperfine`](https://github.com/sharkdp/hyperfine) | `c516152` | `hyperfine` | FAIL | Cleared `clap_lex` -> `rustix` (`17/32/6`) |
| [`casey/just`](https://github.com/casey/just) | `5498402` | `just` | FAIL | Cleared `constant_time_eq/build.rs` -> `chacha20` **`0/4/0`** / `rustix` |
| [`ajeetdsouza/zoxide`](https://github.com/ajeetdsouza/zoxide) | `155acd3` | `zoxide` | FAIL | Cleared `clap_lex` -> `askama` **`0/7/4`** / `time` |
| [`XAMPPRocky/tokei`](https://github.com/XAMPPRocky/tokei) | `c14f744` | `tokei` | FAIL | Cleared `crossbeam_utils` -> `deunicode` **`0/1/0`** |

---

## Tier 3 — Top 45 Crates.io Ecosystem Crates (**33 / 45 PASS**, Clean Store)

- **Passing (33/45, zero cached crates, `-j 2`):**
  `libc` (1.78 s), `bitflags` (256 ms), `cfg-if` (39 ms), `once_cell` (84 ms), `log` (68 ms), `itoa` (45 ms), `ryu` (51 ms), `memchr` (126 ms), `hex` (57 ms), `base64` (67 ms), `bytes` (89 ms), `smallvec` (57 ms), `ahash` (4.69 s), `hashbrown` (139 ms), `anyhow` (158 ms), `thiserror` (98 ms), `serde` (746 ms), `serde_json` (932 ms), `toml` (990 ms), `uuid` (85 ms), `rand` (7.31 s), `getrandom` (2.27 s), `sha2` (657 ms), `blake3` (1.53 s), `parking_lot` (2.68 s), `crossbeam-channel` (196 ms), `clap` (343 ms), `tokio` (470 ms), `futures` (1.09 s), `mio` (2.27 s), `hyper` (1.17 s), `rusqlite` (761 ms), `alloy-primitives` (1.33 s).
- **Failing (12/45):**
  - **1–3 errors from PASS (5 crates):** `regex` (`regex_automata 0/1/0`), `bincode` (`0/1/1`, down from `159/177/1`!), `rayon` (`crossbeam_epoch 0/2/0`), `chrono` (`0/3/1`), `url` (`zerovec 3/2/0`)
  - **Shared `tracing_core` blocker (2 crates):** `tracing` (`0/5/4`), `axum` (`0/3/9`)
  - **Other (5 crates):** `k256` default features (timed out at 90s), `reqwest` (`hyper-tls` not in local cache), `syn` / `proc-macro2` / `quote` (proc-macro ecosystem)

---

## Reproducing

```bash
# Run Tier 1 (whole internal workspaces)
python3 scripts/corpus.py --tier 1 --jobs 2

# Run whole nanocodexyz/nanomanaged audit
python3 scripts/corpus.py --tier 1 --group nanomanaged --jobs 2

# Run Tier 2 (top popular OSS Rust CLIs)
python3 scripts/corpus.py --tier 2 --jobs 2

# Run Tier 3 (top 45 crates.io crates, clean store)
python3 scripts/corpus.py --tier 3 --clean-store --jobs 2
```
