# Compiler UI tests

Run `scripts/ui` from the repository root. The runner builds the pinned rustc
backend, `nanorust` driver and `nanorust-ir` CLI, then runs LLVM lit. Put Python 3, `lit` (or
`llvm-lit`), `FileCheck`, and `llvm-objdump` on `PATH`. The full
`scripts/check` gate also runs this suite.

```sh
scripts/ui
scripts/ui --filter 'frontend/mir/'
scripts/ui --filter 'middle-end/fold/'
scripts/ui --filter 'codegen/x86_64/'
scripts/ui --show-tests
```

Use `// RUN:` in Rust fixtures and `; RUN:` in text IR fixtures. Use
`%FileCheck "%s"` to match the relevant output, `"%t"` as the base path for
per-test artifacts, and lit's `not` for commands that should fail. Put input
files shared by tests in an `Inputs/` directory.

| Directory | Tool and output |
| --- | --- |
| `frontend/cache/` | Rebuild edited sources with `%rustc %backend` or `%nanorust build`. Keep the target, home and store under per-test temporary paths. |
| `frontend/mir/` | `%rustc --emit=mir` prints rustc's MIR to a file. |
| `frontend/diagnostics/` | `%rustc` reports diagnostics for Rust source. |
| `frontend/mir-to-nir/` | `%rustc %backend` with `NANORUST_DUMP_IR` and `NANORUST_LOWER_ONLY=1` dumps and verifies the backend's lowered IR. |
| `middle-end/<pass>/` | `%nanorust-ir opt --pass PASS "%s"` verifies, runs a named pass, and prints verified IR. |
| `middle-end/pipeline/` | `%nanorust-ir opt "%s"` runs the optimizer pipeline. |
| `middle-end/validation/` | `%nanorust-ir opt "%s"` reports errors in invalid IR. |
| `codegen/<architecture>/` | `%nanorust-ir codegen TARGET "%s" "%t.o"` selects instructions and writes an object, which `%llvm-objdump` disassembles. |

The codegen fixtures take text IR as input and run instruction selection with
the middle-end optimizer disabled. They can emit x86-64 Linux ELF, AArch64
Linux ELF, and AArch64 Darwin Mach-O on any supported host.
