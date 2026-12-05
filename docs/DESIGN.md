# nanorust design

## Pipeline

```
rustc front end: parse, resolve, typeck, borrowck, MIR, MIR opts, monomorphization, CGU partitioning
  │  MIR of each mono item, FnAbi of each call
  ▼
crates/rustc_codegen_nanorust   MIR → nanorust IR (-Zcodegen-backend plugin, the only crate on rustc_private)
  ▼
crates/backend                  verify → optimize → select → allocate → encode → object, one CGU per worker
  ├─ crates/ir                  SSA IR with block parameters, flat Vec storage, u32 handles, builder, verifier, text form
  ├─ crates/interp              reference interpreter of the IR, the simulator's oracle
  ├─ crates/opt                 passes MIR cannot do: mem2reg after inlining, GVN on addresses, LICM, bounds checks
  ├─ crates/codegen             target-independent machine layer: TargetIsa, legalization, register allocation
  ├─ crates/x86_64              System V selection, frames and the encoder
  ├─ crates/aarch64             AAPCS64 and Darwin selection, frames and the encoder
  └─ crates/object              ELF and Mach-O relocatable writers
  ▼
.o files → rustc's linker invocation
```

Upstream crates from the sysroot (core, alloc, std) keep the object code they shipped with, so every call across that boundary follows rustc's `FnAbi` exactly. The first target is `x86_64-unknown-linux-gnu`, then `aarch64-apple-darwin` and `aarch64-unknown-linux-gnu`.

## Driver

`bin/nanorust` runs the real cargo with nanorust as the codegen backend. Like shippy (github.com/tempoxyz/shippy), each crate's result is stored under a hash of every input the compiler read, so a second checkout, worktree or machine reuses it. A crate the backend refuses is compiled with LLVM, and the driver names it and the construct.

## Simulator

`bin/nanorust-sim` turns a seed into IR modules and Rust programs and runs each every way it can: interpreter, our code, LLVM debug and release, Forge. Any disagreement in output, exit status or panic message is a failure that replays from its seed. Canaries plant a bug next to the code they guard and prove the simulator catches it.

## Bench

`bin/nanorust-bench` builds the nanocodexyz repositories with LLVM, Forge and nanorust, cold and warm, and reports wall time, CPU time and binary size as interleaved medians.
