# nanorust

A pure-native Rust compiler for agent swarms with zero `rustc`, zero `cargo`, and zero LLVM dependencies. Everything from lexing, parsing, macro expansion, built-in derives, name/type/trait resolution, MIR/SSA IR lowering, auto-tiered optimization, x86-64 and AArch64 machine code generation, ELF/Mach-O linking (`nanorust-ld`), in-process JIT execution (`nanorust-jit`), and content-addressed caching (`store`) is implemented natively in this workspace. `nanorust build`, `nanorust run`, `nanorust test`, `nanorust check`, and `nanorust bootstrap` run 100% natively in one unified mode with no mode flags required.

## Goal

Compile every Rust repository of github.com/nanocodexyz, tempoxyz/tempo, and paradigmxyz/reth natively, correctly, and orders of magnitude faster than `cargo` / `rustc` + LLVM, while producing faster binaries. See `GOALS.md` for immutable targets.

## Code

- Rust, std only. Zero external crates, zero `rustc_private`, zero `rustc`/`cargo` wrapper or fallback code. We write our own parser, frontend, IR, optimizer, register allocator, encoders, linker, object writers, hashing, and content-addressed store.
- Follow TigerStyle as nanocode applies it (https://github.com/nanocodexyz/nanocode/blob/master/TIGER_STYLE.md): assert invariants, return typed errors for outside input, name every bound with its unit last, iterate deterministically (`BTreeMap`, sorted `Vec`) wherever order reaches bytes or a decision.
- Output is a pure function of input: the same sources and target give identical bytes on every run, thread count (`T=1 == T=N`), and machine. No HashMap iteration, addresses, clocks, or environment reach emitted bytes.
- Every crate under `crates/` reads no clock, randomness, environment, network, or disk.
- No code comments, doc comments, or unit tests in `crates/` or `bin/`. Use the simulator (`bin/nanorust-sim`) and lit UI tests (`tests/ui/`).
- Use `IndexVec<I, T>` from `crates/index` for every collection indexed by an entity `I` (`Value`, `Inst`, `Block`, ...); a repeated `x.index()` signals the wrong collection. Audit an `IndexVec` for sentinel entries, and use a `FastMap<I, T>` only when measured occupancy shows sentinels dominate. A `FastMap` keyed by a dense entity is an `IndexVec`.
- Never use `Vec<bool>`: use the bitsets in `crates/index` (`DenseBitSet`, `GrowableBitSet`, `BitMatrix`), or a `FastSet` for sparse domains. Iterate them with their iterators, never by probing `0..domain_size`.
- Use map entry APIs instead of a lookup followed by an insert.

## Simulator

- `bin/nanorust-sim` is deterministic: every run is a seed, and a failure replays with `--seed N`. It checks IR interpretation, optimization passes, native machine code execution, instruction encodings (via `llvm-mc`), SMT proofs, and content-addressed store invariants.
- A new invariant comes with a `Canary` (a planted bug switched on by `--canary NAME`) that `--canaries` shows the simulator catches.

## UI tests

- Run `scripts/ui` to build the native tools and run pure-native lit UI tests. Filter by path with `scripts/ui --filter 'driver/'`.
- Put tests under `tests/ui/driver/`, `tests/ui/front/`, `tests/ui/middle-end/`, `tests/ui/codegen/`, or `tests/ui/store/` according to the layer they check. Keep FileCheck patterns focused on the behavior under test.

## Checks

- `scripts/check` runs `cargo fmt --all --check`, `cargo clippy --release --workspace --all-targets -- -D warnings`, `cargo build --release --workspace`, `scripts/ui`, `nanorust bootstrap --verify`, and a `nanorust-sim` sweep.
- Back performance claims with fresh measurements on the current HEAD and put them in the commit message.

## Git and swarms

- Master only. Push each change straight to master in small commits that keep `scripts/check` passing.
- Take a write scope no other agent holds, rebase on origin/master before every push, and never force-push or rewrite someone else's commit.
- Commit messages are `type(scope): summary`, then why, with the commands and measurements behind it. This repository is public: no internal links or private details.
