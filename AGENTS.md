# nanorust

A Rust compiler for agent swarms: rustc's front end (parse, types, traits, borrow check, MIR, monomorphization) and everything after it ours. MIR is lowered to our own SSA IR, optimized, selected into x86-64 and AArch64 machine code, encoded and written as ELF and Mach-O objects, with no LLVM. The `nanorust` driver wraps cargo, compiles every crate through the backend and shares results in a content-addressed store. docs/DESIGN.md is the system. This file is how to work here.

## Goal

Compile every Rust repository of github.com/nanocodexyz, and the crates they depend on, correctly and faster than rustc with LLVM. Correct means the program behaves exactly as the LLVM build does: same output, same exit status, same panics. Fast is measured with `bin/nanorust-bench` on the current head.

## Code

- Rust, std only. No dependencies outside this workspace except rustc's own crates, which only `crates/rustc_codegen_nanorust` links (through `rustc_private`). We write our own IR, register allocator, encoders, object writers, hashing and store. A dependency needs its cost in the commit message and why std does not do.
- Follow TigerStyle as nanocode applies it (https://github.com/nanocodexyz/nanocode/blob/master/TIGER_STYLE.md): assert our invariants, return typed errors for outside input, name every bound with its unit last, iterate deterministically (BTreeMap, sorted Vec) wherever order reaches bytes or a decision.
- Output is a pure function of input: the same IR and target give the same object bytes on every run, thread count and machine. No HashMap iteration, addresses, clocks or environment reach emitted bytes.
- Every crate except the plugin, the driver and the binaries under `bin/` reads no clock, randomness, environment, network or disk.
- A construct the backend cannot compile yet is a typed `Unsupported` naming it, never a miscompile. The driver then builds that crate with LLVM and says so in one line.
- No code comments, doc comments or unit tests. Use the simulator and lit UI tests.
- Use `IndexVec<I, T>` from `crates/index` for every collection indexed by an entity `I` (`Value`, `Inst`, `Block`, ...); a repeated `x.index()` signals the wrong collection. Audit an `IndexVec` for sentinel entries, and use a `FastMap<I, T>` only when measured occupancy shows sentinels dominate. A `FastMap` keyed by a dense entity is an `IndexVec`.
- Never use `Vec<bool>`: use the bitsets in `crates/index` (`DenseBitSet`, `GrowableBitSet`, `BitMatrix`), or a `FastSet` for sparse domains. Iterate them with their iterators, never by probing `0..domain_size`.
- Use map entry APIs instead of a lookup followed by an insert.

## Simulator

- `bin/nanorust-sim` is deterministic: every run is a seed, and a failure replays with `--seed N`. It generates IR modules and whole Rust programs from the seed and checks that every way of running them agrees: the IR interpreter, our machine code, rustc with LLVM (debug and release) and Forge (github.com/0xtlt/forge) when installed.
- A new invariant comes with a `Canary` (a planted bug placed where the code it guards lives, switched on by `--canary NAME`) that `--canaries` shows the simulator catches.

## UI tests

- Run `scripts/ui` to build the test tools and run lit. Filter by directory with `scripts/ui --filter 'middle-end/'`.
- Put tests under `tests/ui/frontend/`, `tests/ui/middle-end/` or `tests/ui/codegen/` according to the layer they check. Keep FileCheck patterns focused on the behavior under test. See [tests/ui/README.md](tests/ui/README.md).

## Checks

- `scripts/check` runs fmt, clippy with warnings denied, a release build, the lit UI suite, a sim sweep and every canary.
- Back performance claims with `bin/nanorust-bench` numbers measured on the current head, and put them in the commit message.

## Git and swarms

- Master only. Push each change straight to master in small commits that keep `scripts/check` passing: no pull requests and no other branches.
- Many agents push at once. Take a write scope no other agent holds, rebase on origin/master before every push, and never force-push or rewrite someone else's commit.
- Commit messages are `type(scope): summary`, then why, with the commands and measurements behind it. This repository is public: no internal links or private details.
- End every session with `git status` clean and nothing ahead of origin/master.
