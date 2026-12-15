# nanorust

A Rust compiler backend and cargo driver with no LLVM: our own SSA IR, optimizer, x86-64 and AArch64 code generators, ELF/Mach-O object writers, incremental linker, in-process front end, JIT test runner, and content-addressed store. Rust, std only, TigerStyle, tested by deterministic simulation against rustc with LLVM and by [lit UI tests](tests/ui/README.md).

Goal: build every repository of github.com/nanocodexyz correctly, and faster than LLVM.

See [docs/DESIGN.md](docs/DESIGN.md) and [AGENTS.md](AGENTS.md).

Licensed under MIT or Apache-2.0.
