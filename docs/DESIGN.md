# nanorust design

## Pipeline

```
rustc front end: parse, resolve, typeck, borrowck, MIR, MIR opts, monomorphization, CGU partitioning
  │  MIR of each mono item, FnAbi of each call
  ▼
crates/rustc_codegen_nanorust   MIR → nanorust IR (-Zcodegen-backend plugin, the only crate on rustc_private)
  │                             also exports columnar interface records (.nrx) and caches mono partitions
  ▼
crates/backend                  verify → optimize → select → allocate → encode → object, one CGU per worker
  ├─ crates/ir                  SSA IR with block parameters, flat Vec storage, u32 handles, builder, verifier, text form
  ├─ crates/interp              reference interpreter of the IR, the simulator's oracle
  ├─ crates/kernels             reference bodies of the kernels, the crate programs call
  ├─ crates/kernel-bodies      IR bodies of the kernels lowered to calls
  ├─ crates/opt                 passes MIR cannot do: mem2reg after inlining, GVN on addresses, LICM, bounds checks
  ├─ crates/template            O0 template lowering and fast compilation path
  ├─ crates/codegen             target-independent machine layer: TargetIsa, legalization, register allocation
  ├─ crates/x86_64              System V selection, frames and the encoder
  ├─ crates/aarch64             AAPCS64 and Darwin selection, frames and the encoder
  ├─ crates/asm                 inline assembly lowering
  ├─ crates/lto                 cross-crate IR link-time optimization
  └─ crates/object              ELF and Mach-O relocatable writers
  ▼
.o files → crates/link (bin/nanorust-ld) or rustc's linker invocation

In-process front end & execution (no rustc on supported crates and body edits):
  ├─ crates/syntax              lexer, parser, crate table, span-free item identity
  ├─ crates/resolve             name and module resolution
  ├─ crates/export              columnar .nrx interface records and Universe resolver
  ├─ crates/front               type checker, MIR-free lowering to nanorust IR, cold-crate & body-edit splice
  ├─ crates/fncache             per-function canonical IR and object cache
  └─ crates/jit                 in-process ELF/object JIT runner (bin/nanorust-jit)
```

Upstream crates from the sysroot (core, alloc, std) keep the object code they shipped with, so every call across that boundary follows rustc's `FnAbi` exactly. Targets are `x86_64-unknown-linux-gnu`, `aarch64-apple-darwin` and `aarch64-unknown-linux-gnu`.

## Driver

`bin/nanorust` runs cargo with nanorust as the codegen backend (`RUSTC_WRAPPER`). Each crate's result is stored under a content-addressed hash of every input the compiler read, so a second checkout, worktree or machine reuses it. Paths under a root (workspace, target, cargo home, sysroot, and for build-script runs the driver's home and `OUT_DIR`) are keyed as placeholders; text that already holds a placeholder is keyed whole behind `<<ABSOLUTE>>`, so two texts never share a key. A crate the backend refuses is compiled with LLVM, and the driver names it and the construct.

For eligible debug crates, `--cold-front` (`NANORUST_COLD_FRONT=1`) compiles directly in-process via `crates/front` without invoking rustc (`--no-rustc` fails loudly if any crate still requires rustc; `--trace-rustc` logs each crate that falls back to rustc). For `test`, `--jit` (`NANORUST_TEST_JIT=1`) executes cached test objects through `bin/nanorust-jit` without invoking cargo or the linker.

## Swarms

Hundreds of agents building in parallel share one cache through `nanorust store serve`. Four pieces keep that cheap:

- Batches: a store miss is two requests on one keep-alive connection, whatever the crate's output count. Each wrapper is its own process, so its connection lives for one compile: the second request saves a handshake, not the first. A tier on the same host (below) is the long-lived process that keeps up to 64 upstream connections open across compiles. `GET /v1/batch/lookup/<pre-key>` answers every manifest under the pre-key with its action inline (newest first, at most 2048); `POST /v1/batch/fetch/<family>` answers a list of objects in order. A frame is binary (`nrb1`/`nrw1`, a u32 count, per record a kind tag, digest(s), a status and a u64 length), at most 4096 records and 64 MiB inline, with no record over 32 MiB inline: the server marks an object over budget `deferred` (ask again) and one over 32 MiB `large` (fetch it alone with the object route). Uploads ask `POST /v1/batch/missing/<family>` which objects the server lacks and send them in `POST /v1/batch/upload/<family>` frames, blobs first and the manifest last, so a manifest never lands before what it names. The server checks every record as it checks a single upload, refuses the whole frame on one bad record and writes the rest with temporary names and renames, so several `serve` processes may share one store directory (give one of them `--max-size`: gc is not coordinated).
- Shards: `NANORUST_REMOTE=http://a:7878,http://b:7878` routes each compile to one server by rendezvous hashing (the highest sha256 of server and key wins), so the order of the list does not matter and a new server takes only the keys it now owns. Everything one compile reads and writes (manifests, action and output blobs) routes by its pre-key, and an incremental session and its blobs by its lineage: a miss stays two requests to one server, and each shard holds complete entries, so its own `gc` keeps what its actions reference.
- Tiers: `store serve --upstream URL[,URL]` serves its own store and fills misses from the upstream servers, one request per object no matter how many clients ask at once (concurrent misses for an object wait on the first fetch), and checks every upstream object before storing it. Lookups go upstream at most once per pre-key every 10 s. Upstream requests reuse a pool of at most 64 idle keep-alive connections. Uploads are stored locally and forwarded upstream by one background thread through a queue of at most 4096 frames; a full queue drops and counts. `GET /v1/stats` reports requests, connections, hits, misses, coalesced waits, upstream traffic and the forward queue.
- Node tier: every driver ensures a tier on its own machine before cargo runs, one per user and remote list, on a unix socket under `~/.nanorust/node/<set>/`, and every wrapper routes through it, so N agents on a host make one set of upstream connections and one fetch per object instead of N. A daemon is used only when its `/v1/stats` names the caller's driver stamp; starting one is a flock-serialized probe, spawn and readiness wait bounded at 3.2 s, after which the build goes direct and the node backs off 60 s. A replacement binds a fresh socket and renames it over the old one; the old daemon, no longer current, exits after 5 s idle. A daemon idle past its bound exits only with no client connected and no forward queued. The decisions are `nanorust::node` (the starter state machine, routing and the exit rule); the binary only does the I/O.

The simulator checks the frame codec (round trip, truncation, bounds, trailing bytes, unknown tags), the packing plan, routing (determinism, order independence, spread, minimal movement) and the tier's coalescing (one fetch in flight per object, nothing unchecked stored, answers equal the good bytes) under `--check keys`, with a canary for each. The node tier runs there too: up to 24 racing starters with spawn failures, slow and exiting daemons, crashes, wedges, hung lock holders, binary upgrades and slow forwards, checking one daemon per binary at a time, no client ever routed to a silent or stale daemon, a dead or stale daemon replaced, every start bounded and no exit with a forward pending.

The LLVM fallback reruns the same rustc command with the plugin in delegate mode (`NANORUST_DELEGATE_LLVM=1`), so cargo may already have started the crate's dependents against the metadata of the first attempt. That works only if the crate hash does not depend on the backend. rustc records ABI target features in the metadata, and the crate hash covers them, so `target_config` must report the same features as LLVM (on aarch64 macOS the Apple M1 defaults and `fp-armv8`). The simulator's crates check compares the crate hash of its generated library under both, built in the same directory (the hash covers source paths) with the incremental directory removed between them (otherwise the second run reuses the features the first one recorded and hides the difference) (canary `target-config-drops-features`). On x86_64 rustc records no default feature, so today only aarch64 can hit this; the check also runs for the aarch64 cross target when the simulator has it.

## Kernels

Hot domain code (256-bit arithmetic first) goes through kernels: functions in `crates/kernels` (`nanorust-kernels`, no_std, no dependencies) that programs call directly. Each kernel is declared in the crate with a tool attribute, `#[nanorust::kernel = "u256.add"]`. The plugin takes a declaration only from the `u256.rs` it was built with: the defining file's source hash, which rustc records for every file including those of upstream crates, must match `KERNEL_SOURCE`, so a crate that copies the name, the path or the attribute compiles as ordinary code, with a warning. It also checks the signature, whose parts are `[u64; N]` limb arrays, `u64` or `usize` scalars and a `bool` result, and lowers the call to one `kernel` instruction whose operands and results are those limbs and scalars. The instruction reads and writes no memory and never unwinds. `Kernel::info` in `crates/ir` is the table: limb types, and per target the instruction count and CPU features of its expansion. Instruction selection expands it on virtual registers, so the register allocator sees through it; the interpreter runs the reference body, so the simulator checks the expansion against it. Besides kernels in generated modules, each native seed runs every kernel result on edge inputs: carries and borrows through all limbs, equal and nearly equal words, sign bits, and shift amounts around 64, 128 and 256. The plugin also overrides `cross_crate_inlinable` for kernels on targets with an expansion, so rustc's MIR inliner leaves the call in place. Where a target has no expansion, the call stays an ordinary, inlinable call to the reference body.

The aarch64 expansions cover `u256` add, sub, mul, lt, eq, is_zero, shl, shr and sar. Shifts take the amount as a `u64` and return zero (or the sign fill for sar) from 256 on, as the EVM does, with no branches: two `csel` stages move whole limbs and a final `tst` selects the wide case. lt, eq and is_zero end in a compare; when their `bool` feeds only the next instruction's `brif` or `select`, the branch or `csel` reads the flags and no `cset` is emitted.

Kernels too large to expand, such as `u256::div_rem`, are lowered to a call instead: `Kernel::info` names a body function, and aarch64 calls it with the C convention, operands and results in x0-x7. `crates/kernel-bodies` builds each body in IR with the function builder, weak, hidden and never inlined, and appends it to any module whose instructions use the kernel: the plugin does it per codegen unit, `nanorust-ir codegen` and the simulator per module. The linker keeps one copy, and LTO pruning keeps a body while a kernel instruction uses it. The interpreter still runs the Rust reference, so the simulator checks the IR body against it like an expansion. The `div_rem` body takes fast paths for a zero divisor, a smaller dividend, a power of two and 64-bit operands, divides by one limb with Möller and Granlund's 2-by-1 step, and by two to four limbs with Knuth's algorithm D built on their 3-by-2 step, unrolled per divisor size and entered past the dividend's zero limbs. The reciprocal comes from one small `udiv` and four multiply steps (Möller and Granlund, algorithm 3), and the rare second correction of each step sits in a cold block.

`proofs/` is a lake project on core Lean. Each expansion has a model in Lean and a theorem that it equals the kernel's spec over `BitVec`, proved with `bv_decide`. `scripts/proofs` builds it and rejects any axiom beyond Lean's three and `bv_decide`'s own. The 256-bit mul has no proof yet: SAT on bit-blasted multipliers does not scale to that width, so it rests on the simulator, its native kernel workload and its canary.

## Simulator

`bin/nanorust-sim` turns a seed into IR modules and Rust programs and runs each every way it can: interpreter, our code, and rustc with LLVM (debug and release). Any disagreement in output, exit status or panic message is a failure that replays from its seed. Canaries plant a bug next to the code they guard and prove the simulator catches it.

`--check smt` proves rewrites of the fold pass for every input, with the bitwuzla solver when it is on PATH and one skipped line when it is not. The simulator builds a body, runs the pass, turns the body before and after into QF_BV terms and asks the solver for an input where they differ. A division by a constant at 32 or 64 bits is proved as a chain of ring lemmas joined by substitution and the SMT-LIB definition of division. The same check proves the algebraic rewrites of `Fold::binary`, `Fold::icmp` and `Fold::overflow`, confirming every body's bit-vector terms agree with the interpreter on sample tuples before checking equivalence.

## Bench

`bin/nanorust-bench` builds the nanocodexyz repositories with LLVM and nanorust, cold and warm, and reports wall time, CPU time and binary size as interleaved medians.

`runtime` mode also runs criterion benches (evm2 in both dispatch modes, alloy), and `compare` gates a change on two saved outputs: no new fallback, runtime geomean within 1% and compile CPU against LLVM within 2%. `scripts/measure OUT_DIR` runs all of it in one go.

## Single flight

Agents sharing a store compile each action once. A miss takes a lease, a flock on `leases/aa/<key>` under the store root, keyed for rustc by the pre-key and the token hashes of the workspace sources the crate reads and for a build-script run by its pre-key; the lease is held through the detached record and dropped once the manifest is stored. Another agent missing the same key polls the lease (2 ms backoff up to 50 ms) and restores the stored result when it frees, logging `coalesced`; if it finds no matching manifest it takes the lease itself. The kernel drops a flock when its holder dies, so crashes free a lease at once; a lease held past 30 minutes is treated as hung and its file is unlinked, and no agent waits more than 10 minutes in all. Compiles and build scripts run under a held lease never wait on another, so holders cannot deadlock, and a waiter holds its cargo job slot, so it never asks cargo for more. `NANORUST_SINGLE_FLIGHT=0` turns it off. The decisions are `nanorust::flight`, which `nanorust-sim --check keys` drives with crashes, hangs, clock jumps and nested builds.

With a remote store the flight spans machines: the local lease winner claims the key at the server it uploads to (`POST /v1/lease/<pre-key>/<key>`). The server grants one holder at a time with a 30 s TTL the holder renews every 10 s and hands an expired or 30-minute-old lease to the next claimer; a tier forwards claims upstream and drains the holder's forwarded uploads before forwarding its release. Holders upload before they release, so a waiter that sees the release (polling 20 ms to 250 ms, at most 10 minutes) restores the stored result and logs `coalesced` `remote waited=<ms>`; if nothing restores (the result pins another checkout, or the holder died) it releases and compiles unleased, so waiters never serialize behind each other. A read-only server or refused connection means no remote flight, never a wait. The decisions are `nanorust::meet`; `nanorust-sim --check keys` drives them across machines, direct and tiered, with crashes, hangs, clock jumps and unreachable servers.

## Front end & edit fast path

When rustc runs, its front end dominates compile time. nanorust minimizes front-end cost across cold and warm builds:

- Parallelism: the driver passes `-Zthreads=min(8, cores)` to nanorust crates (`NANORUST_THREADS` overrides). Output bytes do not depend on the thread count.
- Pipelining: cargo starts dependents on a crate's rmeta while its code is still being generated. A failed attempt is redone by rustc's LLVM backend under the same command line (`NANORUST_DELEGATE_LLVM=1`), so its SVH, and the dependents already built against it, stay valid. `NANORUST_PIPELINE=0` buffers attempts instead.
- Incremental state across worktrees: workspace crates are remapped with `-Zremap-cwd-prefix`, so an incremental session made in one worktree is valid in another. On a store miss the driver seeds the newest session for the crate's lineage and snapshots updated sessions off the critical path (`nanorust __incremental-snapshot`). `NANORUST_INCREMENTAL_STORE=0` turns seeding and snapshots off. The backend is installed under a content-addressed name (`-Zcodegen-backend=nanorust_<digest>`) so sessions carry across machines and never reuse stale backend objects.
- Token-neutral edits skip rustc: for workspace crates the driver keys each module file by the hash of its tokens with their lines and character columns instead of raw bytes, so a comment or whitespace edit restores previous outputs from the store. Targets of literal `include_str!`/`include_bytes!`/`include!` keep byte digests (`NANORUST_NEUTRAL_EDITS=0` turns it off).
- Body-edit live patching (`fastpath.rs` + `crates/front` + `crates/link`): when the journal detects a `functions:N` edit (only function bodies changed), the driver skips cargo, type-checks and lowers only the edited bodies against the exported `.nrx` interface records, compiles a delta object, and patches the existing ELF binaries and `.rlib`/`.a` archives in place (falling back to rustc delta compilation or direct unit rebuild when an edit touches unsupported constructs).
- Mono items cached across sessions: the plugin writes `nanorust-mono.bin` beside per-owner HIR interface and body hashes and reuses the partition when owner sets, upstream crates, interfaces and item uses are unchanged (`NANORUST_MONO_CACHE=0` turns it off).
- Codegen units sized for incremental reuse: in incremental builds the plugin splits codegen units with 4096 or more root items into per-module buckets so edits recompile only the affected module's shims.
- Interface records (`crates/export`, written under `NANORUST_EXPORT=<dir>`): one columnar `.nrx` record per crate holding items keyed by `DefPathHash`, hash-consed types/consts/predicates, ADTs, traits, impls, layouts, mono items with `FnAbi`, and optimized MIR as a flat `u32` code stream. Fixed-width 16-byte-aligned sections validate once and read in place (`Record::parse`, `Universe`). Bytes are a pure function of the crate and independent of `-Zthreads`.
