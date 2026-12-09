# nanorust design

The plan toward 10x and its bounds per scenario are in [PLAN.md](PLAN.md).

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

## Single flight

Agents sharing a store compile each action once. A miss takes a lease, a flock on `leases/aa/<key>` under the store root, keyed for rustc by the pre-key and the token hashes of the workspace sources the crate reads and for a build-script run by its pre-key; the lease is held through the detached record and dropped once the manifest is stored. Another agent missing the same key polls the lease (2 ms backoff up to 50 ms) and restores the stored result when it frees, logging `coalesced`; if it finds no matching manifest it takes the lease itself. The kernel drops a flock when its holder dies, so crashes free a lease at once; a lease held past 30 minutes is treated as hung and its file is unlinked, and no agent waits more than 10 minutes in all. Compiles and build scripts run under a held lease never wait on another, so holders cannot deadlock, and a waiter holds its cargo job slot, so it never asks cargo for more. `NANORUST_SINGLE_FLIGHT=0` turns it off. The decisions are `nanorust::flight`, which `nanorust-sim --check keys` drives with crashes, hangs, clock jumps and nested builds.

## Front end

rustc's front end is most of a nanorust compile: in cold debug builds of the corpus it is about 78% of rustc CPU. The split is typeck 17%, trait solving 10%, borrowck 10%, MIR optimization 8%, monomorphization 7%, expansion, resolution and HIR 7%, MIR building 5%. Our backend and lowering are 18% and linking is 3%. nanorust uses rustc's front end unchanged and makes it cheaper in three ways:

- Parallelism: the driver passes `-Zthreads=min(8, cores)` to nanorust crates (`NANORUST_THREADS` overrides). Output bytes do not depend on the thread count.
- Pipelining: cargo starts dependents on a crate's rmeta while its code is still being generated. A failed attempt is redone by rustc's LLVM backend under the same command line (`NANORUST_DELEGATE_LLVM=1`), so its SVH, and the dependents already built against it, stay valid. `NANORUST_PIPELINE=0` buffers attempts instead.
- Incremental state that moves between worktrees: workspace crates are remapped with `-Zremap-cwd-prefix`. rustc then tracks no absolute path in the hash that guards incremental state, so a session made in one worktree is valid in another. On a store miss the driver copies the newest session for the crate's lineage (toolchain, backend, flags and normalized arguments, but no source digests) into an empty incremental directory, and after a compile of a second or more it hard-links the new session aside and a detached `nanorust __incremental-snapshot` process stores it as blobs, off the build's critical path. The store keeps one session per lineage, the newest; `store gc` counts sessions with actions in its least-recently-used eviction and drops sessions unused for 3 days, and the snapshot process runs it at most every 15 minutes (`NANORUST_STORE_MAX_SIZE`, default 20G). `NANORUST_INCREMENTAL_STORE=0` turns seeding and snapshots off. rustc revalidates every reused query by fingerprint, so a stale session costs time and never correctness. rustc's incremental hash also tracks the `-Zcodegen-backend` string, so the driver installs the backend into the toolchain's `lib/rustlib/<host>/codegen-backends` under a content name and passes `-Zcodegen-backend=nanorust_<digest>`: sessions then carry from one machine to another, and a rebuilt backend never reuses objects of the old one.
- Token-neutral edits skip rustc: for crates in the workspace the driver builds the crates/syntax crate table and keys each module file by the hash of its tokens with their lines and character columns instead of its bytes, so a comment or whitespace edit that moves no token restores the previous outputs from the store. Targets of literal include_str!/include_bytes!/include! keep byte digests (NANORUST_NEUTRAL_EDITS=0 turns it off).
- Edit classes: the driver keeps the crate table of the last build of each crate under store tables/<pre-key> and, on a miss, classifies the edit as unchanged, functions:N (only function bodies or layouts changed; other items at most moved, impl/trait/mod/type headers at most re-laid-out) or other:N, reported in the store's event detail as edit=. functions:N is the entry condition of the edit-loop fast path below.
- Edit-loop fast path (being built with the dependency-interface exporter, the workspace front end, the function cache and the patching linker): for a functions:N edit the changed bodies are type-checked and lowered by our own front end against the interface record the previous rustc session exported, compiled through the function cache and patched into the previous output by the linker, and rustc runs the same compile in the background. When rustc finishes, the canonical IR identities of the changed instances must equal the fast path's, or rustc's outputs replace the fast path's and the disagreement is reported. Only rustc-confirmed results enter the store.
- Mono items cached across sessions: rustc recollects and repartitions every mono item of a crate after any edit (2.2s of a 8s nanocode-sim rebuild). The plugin's partition provider writes the result (items in rustc's own type encoding with definitions as DefPathHashes, CGUs with linkage, visibility and sizes, and per item a fingerprint of the items its body uses and mentions) to nanorust-mono.bin in the incremental session, beside a hash per HIR owner: the full HIR hash and span-free interface and body hashes. The next session reuses the partition only when the owner set and upstream crates are unchanged, every changed owner changed spans only or is a function whose interface (signature, generics, predicates, visibility, attributes) is unchanged, and every instance of an edited function uses and mentions the same items as before; otherwise rustc's partition runs and the cache is refilled. The simulator's incremental oracle checks it, with the canary mono-cache-skips-uses. NANORUST_MONO_CACHE=0 turns it off.
- Codegen units sized for incremental reuse: in incremental builds the plugin splits each codegen unit rustc makes with 4096 or more root items into buckets, keyed by the module of the first local type an item mentions. rustc's "fallback" unit holds every drop glue and shim of a crate, and any edit turns it red; split, an edit recompiles the bucket of the edited module's shims.
- Interface records (crates/export, written by the plugin's export.rs under `NANORUST_EXPORT=<dir>`): one columnar record per crate, `<crate>-<stable crate id>.nrx`. It holds every item keyed by DefPathHash, hash-consed types, regions, consts and predicates (each with a structural 128-bit hash), generics with defaults, ADTs, traits with vtable entries and dispatch flags, impls sorted by trait and simplified self type, module children with re-exports, lang items, evaluated consts, item bounds, layouts (drop/copy/freeze/unpin flags included), mono items with symbol, FnAbi and IR signature, and the optimized MIR of every generic or inlinable body as a flat u32 code stream with allocations and pre-resolved caller locations. Fixed-width sections, 16-byte aligned, u32 ids, CSR lists: `Record::parse` validates bounds once and then reads in place, `Universe` resolves across records, and `mir` decodes bodies without copying. Dependencies are exported from rmeta (`NANORUST_EXPORT_EXTERN=1|missing|names`). A crate whose SVH and exporter key match its existing record keeps it. Crates.io dependencies (no `CARGO_PRIMARY_PACKAGE`) export only their exported symbols as monos. Bytes are a pure function of the crate and do not depend on `-Zthreads`. `NANORUST_EXPORT_CHECK=1` compares every field with rustc's own answers (a second printer over rustc's types, clauses and MIR, fresh layout_of and fn_abi_of_instance); the simulator runs it on generated programs (`--check export`, with an extern-crate split, a thread-count determinism check and a reuse oracle) and on whole corpus repos (`--export-corpus`).
