# bench

`bin/nanorust-bench` builds the repositories in `corpus.txt` with rustc+LLVM, Forge and nanorust and reports wall time, CPU time and artifact size.

## Run

```sh
cargo build --release -p nanorust-bench
target/release/nanorust-bench build --markdown                 # timing: cold, noop, edit, worktree
target/release/nanorust-bench test                             # cargo test with each compiler, diffed against LLVM per test
target/release/nanorust-bench census --markdown                # MIR feature census of every crate the corpus compiles
```

Flags: `--repos a,b`, `--compilers llvm,forge,nanorust`, `--profiles debug,release`, `--scenarios cold,noop,edit,worktree`, `--runs N` (default 3), `--work DIR` (default `target/nanorust-bench`), `--toolchain` (default `nightly-2026-11-13`, used for every compiler so the front end is the same), `--forge PATH`, `--forge-home DIR`, `--nanorust PATH` (the `bin/nanorust` driver, default `target/release/nanorust` when it exists, or `librustc_codegen_nanorust.so`, which runs cargo with `-Zcodegen-backend`), `--timeout-seconds N`, `--jobs N` (cargo, Forge and test-harness parallelism, for shared machines).

A compiler that is not installed is skipped with a `skip compiler=` line. Forge installs with `curl -fsSL https://raw.githubusercontent.com/0xtlt/forge/main/install.sh | sh`. libkrun needs `rustup target add --toolchain nightly-2026-11-13 x86_64-unknown-linux-musl` and libclang, nanofactory needs clang; a repository whose `needs` are missing is skipped with what is missing.

## Corpus

One line per repository: `repo name= url= commit= access=public|private edit= build= test= [sibling=dir@url@commit] [needs=target:T,program:P,library:L] [run=args]...`. `build` and `test` are comma-separated cargo arguments, `edit` is the file that gets one appended line in the edit scenario, a `sibling` is a second checkout placed next to the repository for its path dependencies, and each `run` is a `cargo run` argument list (usually a simulator with fixed seeds) whose output every compiler must reproduce. Sources are cloned into the work dir at the pinned commit; nothing is vendored here. A private repository that cannot be cloned is skipped with a `skip repo=` line.

## Scenarios

Each round runs every compiler and profile in turn, rotating the order each round, and for each one:

- `cold`: empty target dir, empty store (`FORGE_STORE`, `NANORUST_STORE`), empty Forge native cache, empty `XDG_CACHE_HOME`.
- `noop`: the same build again.
- `edit`: one line appended to the corpus `edit` file, then reverted.
- `worktree`: a second git worktree of the same commit with an empty target dir and the store the cold build filled.

Registry sources are fetched before timing. Every command runs with `RUSTC_WRAPPER`, `RUSTC_WORKSPACE_WRAPPER` and `CARGO_BUILD_RUSTC_WRAPPER` set empty (overriding wrappers in `.cargo/config.toml`), and without `RUSTFLAGS`, `CARGO_INCREMENTAL`, `SCCACHE*`, `*SHIPPY*`, `FORGE_*`, `NANORUST_*`, `CARGO_BUILD_*`, `CARGO_TARGET_*` or `CARGO_PROFILE_*`; the `env removed=` line names what was dropped. CPU time is user plus system time of every waited-for descendant (`getrusage(RUSAGE_CHILDREN)`). Size is the sum of the executables and `.so`/`.a` files in `target/<profile>/`.

## Output

stderr gets one `sample` line per build. stdout gets, sorted by repo, profile, scenario and compiler, one `result` line per cell with the median, min and max of the successful runs (`wall_ms`, `cpu_ms`) and, for `cold`, `artifacts`, `artifact_bytes` and `fallbacks` (lines in which Forge or nanorust says it handed a crate to LLVM). `--markdown` adds tables of median (min–max). Logs are in `<work>/logs/<repo>/`.

`test` prints a `test` line per repository and compiler (passed, failed, ignored, test binaries that crashed, compile errors), a `regression` line for each test that passes with LLVM but not with that compiler, a `fallback` line for each distinct fallback message, and a `run` line per `run` spec with the exit status, stdout size and its FNV-1a hash after durations (a number followed by ns, us, µs, ms, s or m) are masked. LLVM runs each spec twice and says whether its own output repeats (`llvm_repeatable`); other compilers say whether they match it (`same_as_llvm`).

`census` builds each repository with LLVM in debug with `--all-targets`, with `nanorust-bench` as `RUSTC_WRAPPER`: after each successful rustc invocation it runs the same invocation again with `-Zunpretty=mir` and counts MIR lines per feature (128-bit integers, floats, checked arithmetic, casts, transmutes, atomics, SIMD and `core::arch`, inline asm, thread locals, `dyn` and calls through vtables and function pointers, closures, async bodies, `catch_unwind`, cleanup blocks, `should_panic` tests, bit and memory intrinsics, `extern "C"`, statics). It counts the MIR of the crate's own definitions; generic and inline code from other crates is counted where it is defined. It prints a `census` line per repository (units by kind: lib, bin, test, proc macro, build script), a `census_feature` line per feature with the crates that use it most, and `census_corpus` lines across the corpus.
