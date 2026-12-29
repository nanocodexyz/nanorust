# bench

`bin/nanorust-bench` builds the repositories in `corpus.txt` with rustc+LLVM and nanorust and reports wall time, CPU time and artifact size.

## Run

```sh
cargo build --release -p nanorust-bench
target/release/nanorust-bench build --markdown                 # timing: cold, noop, edit, worktree
target/release/nanorust-bench test                             # cargo test with each compiler, diffed against LLVM per test
target/release/nanorust-bench census --markdown                # MIR feature census of every crate the corpus compiles
target/release/nanorust-bench runtime --runs 2                 # run= binaries and bench= criterion targets, release, against LLVM
target/release/nanorust-bench compare base.out new.out          # merge gate between two saved outputs of the modes above
scripts/measure OUT_DIR --corpus-root DIR                       # everything below, for evm2 and alloy-payload, into OUT_DIR
python3 bench/ecosystem_bench.py --repos ripgrep,harnesslang,nanoversion  # cold-front and native --no-rustc ecosystem coverage
```

Flags: `--repos a,b`, `--compilers llvm,nanorust`, `--profiles debug,release`, `--scenarios cold,noop,edit,comment,worktree` (debug), `--release-scenarios cold` (release, default cold only), `--runs N` (default 3), `--work DIR` (default `target/nanorust-bench`), `--toolchain` (default `nightly-2026-11-13`, used for every compiler so the front end is the same), `--nanorust PATH` (the `bin/nanorust` driver, default `target/release/nanorust` when it exists, or `librustc_codegen_nanorust.so` (`.dylib` on macOS), which runs cargo with `-Zcodegen-backend`), `--timeout-seconds N`, `--jobs N` (cargo and test-harness parallelism, for shared machines), `--env NAME=VALUE` (set after the environment is cleaned, for every compiler, e.g. a component's report switch).

A compiler that is not installed is skipped with a `skip compiler=` line. The nanorust column must be built by the nanorust backend: before any build the bench runs `nanorust doctor` with the bench's environment and skips the column unless its `backend` check passes; `NANORUST_HOME` and `NANORUST_BACKEND` are kept from the caller's environment (or `--nanorust-backend PATH`), `NANORUST_REMOTE` is set to `off` so a shared store cannot warm a cold build, and every nanorust cold or edit build whose driver summary shows no crate compiled by nanorust (`compiled: N llvm` only, or no summary) is recorded as `exit=llvm-only` and left out of the medians. Cold `result` lines carry `nanorust_units` and `llvm_units` from that summary. libkrun needs `rustup target add --toolchain nightly-2026-11-13 x86_64-unknown-linux-musl` and libclang, nanofactory needs clang; a repository whose `needs` are missing is skipped with what is missing.

## Corpus

One line per repository: `repo name= url= commit= access=public|private edit= build= test= [sibling=dir@url@commit] [needs=target:T,program:P,library:L] [env=NAME=VALUE]... [run=args]... [bench=args]...`. `build` and `test` are comma-separated cargo arguments, `edit` is the file that gets one appended line in the edit scenario, a `sibling` is a second checkout placed next to the repository for its path dependencies, and each `run` is a `cargo run` argument list (usually a simulator with fixed seeds) whose output every compiler must reproduce. alloy-payload builds alloy's whole workspace at another commit than `alloy` and benches `payload_deser` of `alloy-rpc-types-engine`. Each `env` is set for every cargo command and benchmark run of the repository, before the `--env` values. Each `bench` is a `cargo build` argument list that names one criterion target with `--bench`, optionally followed by `--` and arguments for the bench executable, usually a filter. evm2 appears twice, once per interpreter dispatch backend (`packed`, and `tco`, which needs `preserve_none`). Sources are cloned into the work dir at the pinned commit; nothing is vendored here. A private repository that cannot be cloned is skipped with a `skip repo=` line.

## Scenarios

Each round runs every compiler and profile in turn, rotating the order each round, and for each one:

- `cold`: empty target dir, empty store (`NANORUST_STORE`), empty `XDG_CACHE_HOME`.
- `noop`: the same build again.
- `edit`: one statement (`let _nanorust_bench_edit = 1u64;`) inserted at the top of the first single-line `fn` body of the corpus `edit` file, then reverted: a body edit, not an interface change.
- `comment`: a comment line appended at the end of the corpus `edit` file (no span moves), after an untimed rebuild that undoes the edit scenario, then reverted.
- `worktree`: a second git worktree of the same commit with an empty target dir and the store the cold build filled.

Registry sources are fetched before timing. Every command runs with `RUSTC_WRAPPER`, `RUSTC_WORKSPACE_WRAPPER` and `CARGO_BUILD_RUSTC_WRAPPER` set empty (overriding wrappers in `.cargo/config.toml`), and without `RUSTFLAGS`, `CARGO_INCREMENTAL`, `SCCACHE*`, `NANORUST_*`, `CARGO_BUILD_*`, `CARGO_TARGET_*` or `CARGO_PROFILE_*`; the `env removed=` line names what was dropped. CPU time is user plus system time of every waited-for descendant (`getrusage(RUSAGE_CHILDREN)`). Size is the sum of the executables and `.so`/`.a` files in `target/<profile>/`.

## Bounds

Every scenario has a floor, the least it could cost, measured on the LLVM cold build of the same round (the minimum over rounds is kept):

- `noop`: one `stat` of every input the build read (the union of the dep-info files in `target/<profile>`), timed.
- `worktree`: one hardlink per final output (executables, `.so`, `.a`, `.rlib` in `target/<profile>`), timed.
- `edit`: 50 ms, the target floor for checking, lowering, generating and patching one body.
- `comment`: the no-op bound, since nothing but a comment changed.
- `cold`: max(sum of every unit's front end / jobs, the largest unit's front end), from the `frontend` sections of `cargo build --timings` (only the LLVM cold build gets `--timings`).

`--markdown` prints one row per repository and scenario with LLVM, nanorust, the bound, nanorust / bound, LLVM / nanorust and whether nanorust is 10x faster than LLVM; `bound` lines give each floor in microseconds with its basis.

## Component bounds

A component reports its own time and floor by printing, anywhere in the build's output, one line per piece of work:

```
nanorust-component name=<frontend|lowering|codegen|link|store> wall_us=<time spent> bound_us=<its floor for that work>
```

For nanorust the bench sets `NANORUST_COMPONENTS=1` (backend lowering, optimize, codegen, object, lto-*; driver journal, worktree, store) and `NANORUST_LD_COMPONENT_LOG` to a side file it reads with the build log (rustc hides linker output on success, so nanorust-ld writes the link line there). The bench sums those lines per component in each build's log, takes the median over rounds and prints a `component` line (and with `--markdown` a table) with wall, bound and wall / bound per repository, scenario and compiler.

## Output

stderr gets one `sample` line per build. stdout gets, sorted by repo, profile, scenario and compiler, one `result` line per cell with the median, min and max of the successful runs (`wall_ms`, `cpu_ms`) and, for `cold`, `artifacts`, `artifact_bytes` and `fallbacks` (lines in which nanorust says it handed a crate to LLVM). `--markdown` adds tables of median (min–max). Logs are in `<work>/logs/<repo>/`.

`runtime` builds each `run` and `bench` spec once per compiler in the release profile. A `run` spec is timed as a whole process and prints a `runtime` line per compiler with its ratio to LLVM, whether stdout matches LLVM's, and `text_bytes`, the size of the binary's executable sections (Mach-O sections with instruction attributes, ELF sections that are allocated and executable). A `bench` spec prints a `bench_build` line per compiler (wall and CPU time, fallback count, `text_bytes` of the bench executable) with a `fallback` line per distinct fallback message, then runs the criterion executable `--runs` times with `--bench --noplot`, rotating the compiler order each round, with `CRITERION_HOME` in the work dir. It reads each case's median from criterion's `estimates.json`, keeps the lowest over rounds, and prints a `bench` line per case and compiler in nanoseconds with its ratio to LLVM, and a `bench_geomean` line per compiler with the geometric mean, the worst case and whether the geomean is within 1.10x of LLVM.

`compare BASE NEW` reads two saved outputs (stdout of `build`, `runtime` or both concatenated) and prints a `gate` line per metric and key. It fails, with exit status 1, when a fallback count rises, when a `bench_geomean` ratio to LLVM grows by more than `--runtime-percent` (default 1), or when the CPU time of a successful nanorust build relative to LLVM's in the same output grows by more than `--compile-percent` (default 2); a key present in BASE and missing in NEW also fails. Single cases that got worse by more than the runtime threshold are listed as `worse` without failing the gate, since one criterion case moves more between runs than a geomean. `text_bytes` changes above the runtime threshold are listed the same way.

`scripts/measure OUT_DIR [flags]` builds the driver, backend and bench, runs `build` (cold debug and release) and `runtime` for `MEASURE_REPOS` (default `evm2-packed,evm2-tco,alloy-payload`; `all` runs every corpus repo that is checked out, nanorust's own specs included) with LLVM and nanorust, `MEASURE_RUNS` times (default 2), and writes `meta.txt` (head, dirty files, host), each mode's output, `all.out` and `summary.txt` to OUT_DIR. Extra flags go to both bench modes, e.g. `--corpus-root DIR --work DIR --jobs N`. With `MEASURE_BASE` set to an earlier OUT_DIR it also runs `compare` and writes `gate.out`.

`test` prints a `test` line per repository and compiler (passed, failed, ignored, test binaries that crashed, compile errors), a `regression` line for each test that passes with LLVM but not with that compiler, a `fallback` line for each distinct fallback message, and a `run` line per `run` spec with the exit status, stdout size and its FNV-1a hash after durations (a number followed by ns, us, µs, ms, s or m) are masked. LLVM runs each spec twice and says whether its own output repeats (`llvm_repeatable`); nanorust says whether it matches it (`same_as_llvm`).

`census` builds each repository with LLVM in debug with `--all-targets`, with `nanorust-bench` as `RUSTC_WRAPPER`: after each successful rustc invocation it runs the same invocation again with `-Zunpretty=mir` and counts MIR lines per feature (128-bit integers, floats, checked arithmetic, casts, transmutes, atomics, SIMD and `core::arch`, inline asm, thread locals, `dyn` and calls through vtables and function pointers, closures, async bodies, `catch_unwind`, cleanup blocks, `should_panic` tests, bit and memory intrinsics, `extern "C"`, statics). It counts the MIR of the crate's own definitions; generic and inline code from other crates is counted where it is defined. It prints a `census` line per repository (units by kind: lib, bin, test, proc macro, build script), a `census_feature` line per feature with the crates that use it most, and `census_corpus` lines across the corpus.
## Kernels

`bench/kernels/run.sh RUINT_DIR NANORUST_DIR [WORK_DIR]` builds four isolated release configurations of a patched ruint 1.21.1 checkout (LLVM and NanoRust, each with the `nanorust-kernels` feature off and on), runs the loop benchmark in `bench/kernels/bench.rs`, and requires matching result checksums across all four. Kernel calls are lowered only on AArch64 today; see `docs/DESIGN.md` for the x86-64 TODO.

Baseline on Apple Silicon (`aarch64-apple-darwin`) with `KERNEL_BENCH_ITERATIONS=100000` (ns per operation, matching checksum `e45da9ede3a961e5`):

| configuration | add | sub | mul | shift | cmp | divrem | addmod | mulmod | exp |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| LLVM, kernels off | 0.77 | 1.38 | 6.39 | 6.40 | 1.83 | 15.90 | 25.82 | 69.92 | 979.37 |
| LLVM, kernels on | 0.65 | 1.21 | 6.44 | 4.54 | 1.16 | 20.80 | 37.89 | 573.98 | 525.57 |
| NanoRust, kernels off | 28.87 | 28.23 | 20.01 | 124.23 | 22.08 | 174.00 | 218.36 | 349.80 | 22268.16 |
| NanoRust, kernels on | 21.90 | 25.27 | 26.48 | 53.42 | 7.17 | 77.40 | 65.30 | 602.33 | 971.53 |

The out-of-line `addmod`, `mulmod` and `exp` kernel bodies are IR built by `crates/kernel-bodies` and called from AArch64 code.
