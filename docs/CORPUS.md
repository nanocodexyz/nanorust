# Nanorust Target Corpus & Demonstration Scorecard

Reproducible 3-tier corpus covering **all internal/flagship workspaces (whole repos)**, **top popular open-source Rust CLI applications**, and **the top 45 crates.io ecosystem crates**, run via [`scripts/corpus.py`](../scripts/corpus.py) in isolated `env -i PATH=/usr/bin:/bin` environments (zero `rustc`, zero `cargo`, zero proc-macro `.so` builds).

- **Measured on:** [`b83035ad`](https://github.com/nanocodexyz/nanorust/commit/b83035ad2456e2dd976f21af565ac9b47e40cbe1) (2027-01-01)
- **Host:** 5-core x86-64 Linux (AMD EPYC 9554, 14 GiB RAM), pure-local `/opt/hand-tools/.cargo/bin/cargo` (`rustc 1.101.0`) for A/B baselines (`-j 2`, `CARGO_INCREMENTAL=0`, `--offline`)

---

## Numbers We Want to Demonstrate

| Dimension | Demonstration Target | Current Verified (`b83035ad`) |
|---|---|---|
| **Tier 1 — Internal Workspaces (Whole Repos)** | **100%** of crates & binaries in `nanorust`, `nanomanaged` (10/10), `nanocloud` (3/3), `nanocode`, `tempo`, `reth` compile, link, and pass smoke/parity checks | `nanomanaged` **6/10** (`core`, `wire`, `wg`, `egress`, `compute`, `nanomanaged-tui`); `nanocloud` **2/3** (`dst`, `tui`, `nanocloud` at link); `nanocode` **3/4** key bins (`cua-driver`, `nc-build`, `nc-board`, `nanocode` at `nanocode_cli 0/0/7`); `nanorust` bootstrap `66/66` (`refused=1`) |
| **Tier 2 — Top OSS Rust CLI Binaries** | **6/6** (`ripgrep`, `fd`, `hyperfine`, `just`, `zoxide`, `tokei`) compile, link, pass `--version` + functional smoke test, and beat `cargo` cold by **5x–15x** | **0/6** (blocked by small leaf issues: `OsStr::from_encoded_bytes_unchecked`, `Atomic::fetch_nand`, 2 build.rs macro calls, `jiff_core 0/2/1`) |
| **Tier 3 — Top 45 Crates.io Ecosystem Crates** | **40+/45** (100% of non-`proc_macro` crates) compile pure-natively with **5x–10x** cold speedup vs `cargo` | **22/45** clean-store (**23/45** with cached `allocator_api2`); passing crates already beat `cargo` by **2.2x–9.7x** |
| **Cold Build Speedup vs `cargo` (`-j 2` clean store)** | **10x–150x** vs `cargo --release` / **5x–30x** vs `cargo` debug (per [`GOALS.md`](../GOALS.md)) | **2.0x–9.6x** vs `cargo --release` and **1.1x–9.7x** vs `cargo` debug across passing crates & binaries today |
| **Warm No-Op / Incremental Rebuild** | **<50 ms** warm no-op, **<35 ms** single-file edit -> linked binary | **6.1 ms–269 ms** warm no-op on passing binaries |

---

## Live Cold Build Speedup vs `cargo` (`b83035ad`, `-j 2`, Clean Store)

| Target | Kind | `nanorust -j 2` Cold | `nanorust -j 4` Cold / Warm | `cargo` Debug `-j 2` | `cargo --release -j 2` | Speedup vs Debug / Release |
|---|---|---:|---:|---:|---:|---:|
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

### 1.1 `nanocodexyz/nanomanaged` (`5e3f89cc`) — **6 / 10** workspace members passing

| Member | Kind | Status | Cold/Warm (`-j 4`) | Current Blocker / Notes |
|---|---|---|---:|---|
| `nanomanaged-core` | lib | **PASS** | 2.4 s | 7 crates |
| `nanomanaged-wire` | lib | **PASS** | 3.1 s | 10 crates |
| `nanomanaged-wg` | lib | **PASS** | 3.2 s | 15 crates |
| `nanomanaged-egress` | lib | **PASS** | 8.4 s | 32 crates |
| `nanomanaged-compute` | lib | **PASS** | 2.6 s | 25 crates |
| `nanomanaged-tui` | **bin** | **PASS** | 97.5 s clean / 13.2 s cached / 269 ms warm | 67 crates, linked, `--help` `EXIT=0` |
| `nanomanaged-hand` | lib | FAIL | — | `nanomanaged_hand` **`0/0/1`**: `core::net::ip_addr::::eq()` |
| `nanomanaged-server` | lib | FAIL | — | Blocked on `nanomanaged_hand 0/0/1` |
| `nanomanaged-dst` | **bin** | FAIL | — | Blocked on `nanomanaged_hand 0/0/1` |
| `nm` | **bin** | FAIL | — | Blocked on `nanomanaged_hand 0/0/1` |

### 1.2 `nanocodexyz/nanocloud` (`49cb98d5`) — **2 / 3** binaries passing

| Member | Kind | Status | Cold (`-j 4`) | Current Blocker / Notes |
|---|---|---|---:|---|
| `nanocloud-dst` | **bin** | **PASS** | 15.6 s clean / 2.6 s cached | 19 crates, `--seed 0 --twice` `passed=1 failed=0` |
| `nanocloud-tui` | **bin** | **PASS** | 17.8 s clean / 9.9 s cached | 25 crates, `--help` `EXIT=0` |
| `nanocloud` | **bin** | FAIL (link) | — | **100% frontend passed (`nanocloud.bin.o` emitted)**; `nanorust-ld` undefined cross-crate `__async_poll` / `__nr_oc_*` exports |

### 1.3 `nanocodexyz/nanocode` (`ab28d3d3`) — **3 / 4** key binaries passing + all 5 LLM backends `EXIT=0`

| Member | Kind | Status | Notes / Blocker |
|---|---|---|---|
| `nanocode-cua-driver` | **bin** | **PASS** | 74 ms cold, 6.1 ms warm, linked & runs |
| `nc-build` | **bin** | **PASS** | 6.5 s cold, 56 ms warm, linked & runs |
| `nc-board` | **bin** | **PASS** | 19.0 s cold (`-j 4`), 111 ms warm, `--help` `EXIT=0` |
| `nanocode` | **bin** | FAIL | All ~100+ deps pass (incl. all 5 backends & `log-query-runtime`); final binary crate `nanocode_cli` **`0/0/7`** (`BufWriter::flush`, `ToUppercase::fmt`, `StdinLock::consume`, `TcpListener::bind`) |

### 1.4 `nanocodexyz/nanorust` (self-host, `b83035ad`)

| Target | Status | Notes / Blocker |
|---|---|---|
| `bootstrap --verify --jobs 4` | **PASS** | `BOOTSTRAP_FIXED_POINT_OK files=66` (`8.86 s`, `33/33` crates, `14,212` bodies, `sig_err=0`, `refused=1`, `T=1 == T=4`) |
| `build` (7 workspace bins, strict) | FAIL (regression) | `nanorust_front` **`0/1/3`** introduced in Wave 6: `lower_body_ty` `..self.tycx` move + `ToLowercase::fmt` + `checked_ilog` — **Priority 0 fix** |

### 1.5 `tempoxyz/tempo` (`49d5d1be`) & `paradigmxyz/reth` (`cc668d52`)

| Repo | Target | Status | Current Blocker |
|---|---|---|---|
| `tempo` | `tempo-primitives` & `tempo-precompiles` | FAIL | Both cleared `futures-util` & `sha3`; stopped at `secp256k1` **`0/2/1`** (2 static initializers + `ExactSizeIterator::len`) |
| `reth` | `reth-trie-common` & `reth-trie` | FAIL | Cleared `k256` & `serde_with`, but Wave 6 regressed `allocator_api2` **`0/2/0`** (`*mut [P0; N]` -> `*mut [P0]` raw-ptr unsizing) |

---

## Tier 2 — Top Open-Source Rust CLI Applications

Cloned into `/home/hand/pyramid-workspace/corpus` (pinned commits, `cargo fetch --locked`, built pure-natively with `env -i PATH=/usr/bin:/bin`):

| Repo | Commit | Binary | Status | First Blocker on `b83035ad` |
|---|---|---|---|---|
| [`BurntSushi/ripgrep`](https://github.com/BurntSushi/ripgrep) | `496a9db` | `rg` | FAIL | `encoding_rs/build.rs` **`0/1/0`** (1 macro call in `main`) |
| [`sharkdp/fd`](https://github.com/sharkdp/fd) | `5affead` | `fd` | FAIL | Cleared `clap`/`regex`/`ignore` -> `jiff_core` **`0/2/1`** |
| [`sharkdp/hyperfine`](https://github.com/sharkdp/hyperfine) | `c516152` | `hyperfine` | FAIL | `clap_lex` **`0/0/3`**: `OsStr::from_encoded_bytes_unchecked` |
| [`casey/just`](https://github.com/casey/just) | `5498402` | `just` | FAIL | `constant_time_eq/build.rs` **`0/1/0`** (1 macro call in `main`) |
| [`ajeetdsouza/zoxide`](https://github.com/ajeetdsouza/zoxide) | `155acd3` | `zoxide` | FAIL | `clap_lex` **`0/0/3`**: `OsStr::from_encoded_bytes_unchecked` |
| [`XAMPPRocky/tokei`](https://github.com/XAMPPRocky/tokei) | `c14f744` | `tokei` | FAIL | `crossbeam_utils` **`0/0/1`**: `Atomic::fetch_nand` |

---

## Tier 3 — Top 45 Crates.io Ecosystem Crates

Measured pure-natively via `scripts/corpus.py --tier 3`:

- **Passing (22 clean-store; 23 with cached `allocator_api2`):**
  `libc` (435 ms), `bitflags` (84 ms), `cfg-if` (26 ms), `once_cell` (42 ms), `log` (60 ms), `itoa` (39 ms), `ryu` (45 ms), `memchr` (39 ms), `base64` (55 ms), `bytes` (78 ms), `smallvec` (43 ms), `ahash` (3.1 s), `thiserror` (26 ms), `serde` (480 ms), `serde_json` (583 ms), `getrandom` (647 ms), `sha2` (572 ms), `parking_lot` (1.0 s), `tokio` (342 ms), `futures` (565 ms), `mio` (697 ms), `alloy-primitives` (899 ms), plus `rusqlite` (480 ms once `allocator_api2` regression is fixed).
- **Failing (22 crates) — grouped by root cause:**
  - **Shared 1-line stdlib / regression blockers (unlock 8+ crates & 4 repos at once):**
    - `allocator_api2` (`0/2/0`, `*mut [P0; N] -> *mut [P0]`): unlocks `hashbrown`, `rusqlite`, `reth-trie-common`, `reth-trie`
    - `OsStr::from_encoded_bytes_unchecked`: unlocks `clap` (`0/0/2`), `hyperfine`, `zoxide`
    - `Atomic::fetch_nand`: unlocks `crossbeam-channel` (`0/0/1`), `tokei`
    - `<f32/f64 as Rem>::rem`: unlocks `num_traits` (`0/0/2`) -> `chrono`
    - `rand_chacha` arithmetic through trait (`0/1/0`): unlocks `rand` and advances `reth-trie`
  - **Small isolated crate blockers (1–3 errors each):**
    - `hex` (`0/1/0`), `url` / `litemap` (`0/1/0`), `uuid` (`0/2/0`), `k256` default features (`0/2/0`), `rayon` / `either` (`0/3/0`), `regex` / `aho_corasick` (`0/3/0`), `anyhow` (`0/1/3`), `toml` (`0/1/3`), `blake3` (`1/2/0`), `axum` / `httparse/build.rs` (`0/0/1`), `hyper` / `http` (`0/1/9`), `tracing` / `tracing_core` (`0/11/4`)
  - **Larger / special targets:**
    - `bincode` (`159/177/1`), `proc-macro2` / `quote` / `syn` (`37/256/3` — proc-macro ecosystem), `reqwest` (`hyper-tls` not in local cache yet)

---

## Highest-Leverage Next Wave (Wave 7 Unlock Map)

| Track | Fix | Immediate Unlocks |
|---|---|---|
| **W7-A (Self-host + `nanomanaged` 10/10)** | Fix `nanorust_front 0/1/3` (`lower_body_ty` + `ToLowercase`/`ToUppercase` + `checked_ilog`) AND `IpAddr::eq` (`0/0/1`) + any remaining `nanomanaged-server`/`dst`/`nm` tail | **100% `nanorust` 7/7 self-host** + **10/10 whole `nanomanaged` repo** (`nm`, `nanomanaged-dst`, `nanomanaged-server`, `nanomanaged-hand`) |
| **W7-B (`nanocode` & `nanocloud` binaries)** | Clear `nanocode_cli 0/0/7` (`BufWriter::flush`, `StdinLock::consume`, `TcpListener::bind`, `ToUppercase`) + cross-crate `__async_poll`/`__nr_oc_*` symbol export in `nanorust-ld` | **Linked & runnable `--bin nanocode` and `--bin nanocloud`** |
| **W7-C (Top OSS CLIs: `ripgrep`, `hyperfine`, `zoxide`, `just`, `tokei`, `fd`)** | `OsStr::from_encoded_bytes_unchecked`, `Atomic::fetch_nand`, `encoding_rs`/`constant_time_eq` `build.rs` macro calls, `jiff_core 0/2/1` | **`clap`, `crossbeam-channel`, `ripgrep`, `hyperfine`, `zoxide`, `just`, `tokei`, `fd`** |
| **W7-D (Reth + `hashbrown`/`rusqlite`/`rand`)** | Fix `allocator_api2` raw-ptr unsizing regression (`0/2/0`) + `rand_chacha` (`0/1/0`) + `num_bigint` (`0/2/1`) | **`hashbrown`, `rusqlite`, `rand`, `reth-trie-common`, `reth-trie`** |
| **W7-E (Tempo + `secp256k1` + `alloy-sol-types`)** | `secp256k1` (`0/2/1`) + `alloy-sol-types` (`0/18/1`) | **`tempo-primitives`, `tempo-precompiles`, `alloy-sol-types`** |
| **W7-F (Top Crates.io Sweep -> 35+/45)** | `hex`, `litemap`/`url`, `uuid`, `num_traits`/`chrono`, `either`/`rayon`, `aho_corasick`/`regex`, `anyhow`, `toml`, `k256` default | **35+/45 Top Crates.io crates compiling pure-natively** |

---

## Reproducing

```bash
# Run Tier 1 (whole internal workspaces)
python3 scripts/corpus.py --tier 1 --jobs 4

# Run whole nanocodexyz/nanomanaged audit
python3 scripts/corpus.py --tier 1 --group nanomanaged --jobs 4

# Clone & run Tier 2 (top popular OSS Rust CLIs) with cargo A/B speedup
python3 scripts/corpus.py --tier 2 --clone-oss --clean-store --compare-cargo --jobs 2

# Run Tier 3 (top 45 crates.io crates)
python3 scripts/corpus.py --tier 3 --jobs 4
```
