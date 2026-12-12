# nanorust Plan

nanorust is a fast, deterministic, std-only Rust compiler and build engine:
a custom rustc codegen backend (`rustc_codegen_nanorust`), our own Rust front
end (`crates/syntax`, `crates/resolve`, `crates/front`), a two-tier IR +
copy-and-patch template/JIT tier + x86_64/aarch64 native optimizing backend
(`crates/opt`, `crates/lto`, `crates/codegen`, `crates/x86_64`,
`crates/aarch64`), a parallel + incremental-patching ELF linker
(`nanorust-ld`), a content-addressed build driver (`nanorust`), and a
differential simulation test suite (`nanorust-sim`).

## North-Star Goals

Our mission is a **100% independent, zero-LLVM, zero-rustc, std-only,
deterministic Rust compiler and build engine** verified by differential
simulation against `rustc`+LLVM, built with static/arena-reused allocation
and information-theoretically minimal work at every stage. We aim to win
**every column simultaneously** — beating LLVM `-O3` on runtime & binary size,
beating every incremental compiler on mega-repo edit/test latency with zero
patches and `< 1 GB` RSS, and owning `10-20x` faster cold empty-store builds.
Every target below is measured wall-clock on the pinned corpus
(`bench/corpus.txt`) against stock `rustc` (LLVM) in the same run on the same
bare-metal x86_64 Linux box:

1. **Beat LLVM `-O3` on release runtime & binary size:**
   - **`<= 0.85x` geomean** vs LLVM `-O3` across all corpus simulator specs (`<= 0.95x` worst-case spec), with 100% deterministic stdout hash match (intermediate gate: `<= 1.00x` geomean, `<= 1.05x` worst).
   - **`<= 0.75x` LLVM release binary size** everywhere (including multi-binary `nanocode`, `libnanocode`, `reth`, and `tempo`).
   - Self-host `nanorust` in `< 3 s` and compile `rustc` itself with `0 MB libLLVM` in `< 45 s`.
2. **Sub-25ms mega-repo edits & sub-20ms edit-check-test-run loop:**
   - One-line function body edit: `< 15 ms` on `harnesslang`/`nanograde`/`ripgrep`/`helix`, `< 25 ms` on `nanocode`, `alloy`, `foundry`, `tempo`, `reth`, `bevy` (`300-1000x` LLVM), with **0 repo patches** and `< 1 GB` peak incremental RSS.
   - Deep signature / trait / core-crate edit: `< 100 ms` end-to-end check + affected tests.
   - Inner loop: `nanorust check` `< 10 ms` (sound borrowck + JSON diagnostics), affected-only lazy JIT `nanorust test` `< 25 ms`, `nanorust run --live` hot-patch `< 5 ms`, and structured item/call-graph `nanorust query`.
3. **Own the cold-build moat (`10-20x` faster cold, empty-store builds — zero `rustc`):**
   - Cold debug: `<= 5 s` on `nanocode` (`20x` LLVM), `<= 15 s` on `reth`/`tempo`/`foundry` (`10-20x` LLVM), `<= 1 s` on `harnesslang`/`nanoversion`/`ripgrep`.
   - Cold release: `<= 12 s` on `nanocode` (`12x` LLVM), `<= 25 s` on `reth`/`tempo`/`foundry`/`uv` (`10-18x` LLVM).
   - Scale `crates/syntax` + `crates/resolve` + `crates/front` (`NANORUST_NO_RUSTC=1`) from pure-Rust crates and `nanorust` self-hosting to full workspaces with full borrowck parity.
4. **No-op, comment edit, multi-worker worktree CAS, and parallel linker:**
   - No-op build `< 5 ms` and comment-only edit `< 10 ms` everywhere (met: 1-6ms across all measured repos).
   - Fresh worktree / 100-worker remote CAS restore: `< 50 ms` clean tree, `< 150 ms` arbitrary 10-file diff, byte-for-byte deterministic across machines.
   - `nanorust-ld` incremental patch `< 5 ms` and parallel cold link `< 150 ms` on `nanocode-sim`.
5. **Undeniable drop-in completeness, zero fallbacks, stable Rust, and aarch64:**
   - **0 LLVM fallbacks, 0 repo patches, 100% test pass** across our core/ecosystem stack (`nanocode`, `libnanocode`, `reth`, `tempo`, `foundry`, `alloy`, `alloy-core`, `evm2`, `solar`) plus marquee open-source benchmarks (`ripgrep`, `helix`, `nushell`, `bevy`, `uv`, `zed`, `rustc`).
   - Tier-1 Linux x86_64/arm64 + macOS Apple Silicon, drop-in stable Rust support, and 100% canary coverage in `nanorust-sim`.

## Measurement Integrity Rules

1. **Every attempted row counts:** errors, timeouts, refusals, OOMs, and LLVM fallbacks stay in the denominator and are reported explicitly.
2. **Never mix scoring and optimization changes:** changes to `bin/nanorust-bench`, `bench/corpus.txt`, or scoring logic land in separate commits with explicit impact notes.
3. **Full cell reruns only:** never rerun only failed rows and stitch them into an earlier run.
4. **Same-run arm comparisons:** LLVM, Forge, and nanorust arms are measured together on the same repos, reps, and machine; partial runs are labeled partial.
5. **No benchmark-specific hacks:** all optimizations are general compiler/build improvements.

## Live Scoreboard

Last measured on 96-core `c7i.metal-24xl` x86_64 Linux (`jobs=default (96)`,
`rustc 1.102.0-nightly (8eb778d04 2026-11-12)`) at `0a18f7e`:
- **Core & ecosystem builds (`0a18f7e`, `--runs 2`):** all **10/10** built repos (`harnesslang`, `nanoevolve`, `nanograde`, `nanoversion`, `libnanocode`, `nanocode`, `alloy-core`, `alloy`, `foundry`, `tempo`) passed end-to-end with **`0` nanorust fallbacks** (`reth` failed on both arms because `evm2-jit-llvm v1.0.0` / `llvm-sys v231.0.1` requires LLVM 23 via `LLVM_SYS_231_PREFIX`).
- **Release artifact size drops (`0a18f7e` vs `144c844d`):** `nanocode` 15-file release dropped **`-60.7 MiB`** (`1350.6 -> 1289.9 MiB`; `nanocode-sim` **`215.89 MB` vs LLVM `215.96 MB` = `1.00x`**), `libnanocode` dropped **`-5.5 MiB`** (`120.6 -> 115.1 MiB`), `foundry` **`0.98x`** (`141.7 vs 144.6 MiB`), `tempo` **`0.88x`** (`126.3 vs 143.9 MiB`), `alloy-core` **`0.47x`**, `alloy` **`0.52x`**, `harnesslang` **`0.16x`**, `nanoevolve` **`0.15x`**, `nanoversion` **`0.12x`**.
- **Concurrent monorepo CAS (`0a18f7e`, shared `NANORUST_STORE`):**
  - `alloy-core` (79 crates, `0` failures): `N=8` **`8.3 ms`** wall (`p50=4.5 ms`), `N=16` **`9.8 ms`** wall (`p50=4.6 ms`), `N=32` **`15.9 ms`** wall (`p50=5.3 ms`, `p95=7.0 ms`), **`N=64` `26.1 ms` wall (`p50=5.7 ms`, `p95=7.4 ms`, `max=8.7 ms`)**.
  - `foundry` (982 crates, `--workspace`): `seed` passed (`81.0 s`), but concurrent `N=8/16/32` restores hit `1 not cacheable`, bypassed the `11 ms` worktree fastpath, fell back to concurrent `cargo build --workspace`, and failed under lock contention (Priority #1 CAS fix in Cycle 11).
- **Release runtime (`0a18f7e`, `--runs 3` median):** **`1.076x`** 6-spec geomean with **6/6** deterministic stdout hash match (`hash_match = yes`, `0` fallbacks, **5/6 PASS `<= 1.10x`**); `harnesslang` improved `1.08x -> 1.06x`, `nanoversion` improved `1.07x -> 1.06x`, `nanocode` executor **`1.00x`**, `nanograde` **`1.05x`**, `nanocode` turns **`1.07x`**, `nanocode` default **`1.24x`**.
  - `perf stat` on `nanocode-sim --seeds 0..16` (`1.24x` gap): nanorust beats LLVM on branch-misses (**`-18%`**, `17.51M vs 21.35M`) and L1-dcache misses (**`-10%`**, `70.59M vs 78.60M`), but retires **`+28.4%` more instructions** (`8.84B vs 6.88B`), **`+31.8%` more dynamic branches** (`1.83B vs 1.39B`), and **`+31.1%` more L1-icache misses** (`184.3M vs 140.6M`, matching `+13.6%` `.text`).
- **Test suite (`0a18f7e`):** `nanocode` tests reported `binaries=5, crashed_binaries=0, passed=50, failed=4, fallbacks=0` (4 deterministic failures in debug `nc_build::cli::tests`, all passing 31/31 in release; minimal repro: `State::from_json(&state.to_json())`).

Landed in Cycle 10 (pending 96-core re-measure):
1. **AArch64 NEON intrinsics (`crates/rustc_codegen_nanorust/src/{neon.rs,simd.rs}`):** native lowering for `vclzq_u32` (`clz` 8/16/32-bit, 64/128-bit), `vsqrtq_f32`/`f64` (`fsqrt`), `vfmaq_f32`/`f64` (`fmla`), `vrbitq_u8` (`rbit` v8i8/v16i8), plus ELF & Mach-O FileCheck verification for `tbl.16b`, `shrn.8b`, `fmaxnmv`, `fminnmv`.
2. **Issue `#39` inlining & large stack-slot coalescing (`crates/opt/src/{inline.rs,sroa.rs,lib.rs}`):** bypass `CALLER_INSTS_MAX` for small non-looping callees (`cost<=100`, `hot<=48`) inside hot loops or with slot/sret args and thin sret wrappers (`hot<=200`); new `coalesce_large_copy_slots` pass eliminates duplicate `>=256B` stack slots when memcpy source is dead (`BlobTransactionSidecar`).
3. **Middle-end & x86_64 codegen (`crates/opt/src/fold.rs`, `crates/x86_64/src/lower_int.rs`):** provably non-overflowing unsigned `icmp(a + k1, k)` folding (including constant-folding `k < k1`) and multiply-by-constant strength reduction (`x*{6,7,10,12,15,24,40}`).
4. **Early body-only cutoff & ICF convergence (`bin/nanorust/src/direct.rs`, `crates/link/src/icf.rs`):** pre-compute `body_only_units` for `root_dirty` rlib-only units before scheduling; raise `REFINE_ROUNDS_MAX` `12 -> 16`.
5. **Lock-free CAS primitives & `crates/front` coverage (`bin/nanorust/src/{store.rs,shard.rs}`, `crates/fncache/src/compile.rs`):** Linux `DirFd + statx` lock-free `has_blob`, `owners_batch` & `group_by_owner`, `RecordStore::get_batch`/`put_batch`, and 3 end-to-end `c10_front_*` UI tests.

Landed in Cycle 11 (pending 96-core re-measure):
1. **AArch64 NEON narrowing/widening/shuffle fast paths (`crates/rustc_codegen_nanorust/src/simd.rs`):** V128 fast paths in `simd_cast` and `simd_shuffle` for narrowing (`vmovn_u16`/`vmovn_u32` -> `uzp1`), unsigned widening (`vmovl_u8`/`vmovl_u16` -> vector `tbl`/`orr`), `vcombine_u8`, `vget_high_u8`/`vget_low_u8`, and general 128->128 shuffles, with bounds-safe sub-8B loads/stores and ELF & Mach-O FileCheck coverage.
2. **Const-arg aware multi-site inlining (`crates/opt/src/inline.rs`):** `site_hot_insts()` folds reachable hot instructions under constant call arguments and applies `eff_hot` across multi-site caps, big-caller bypasses, Speed-profile bonus, and caller growth caps so `sha512`/`keccak` round helpers and constant-length slice helpers inline across 80+ sites.
3. **Linker release size reductions (`crates/link/src/image.rs`):** auto-enable `ICF=Safe` (with LSDA dedup) for non-incremental `gc_sections` builds without explicit `--icf`, and strip unexported non-function global data symbols from `.symtab` in non-incremental builds.
4. **Concurrent CAS hardening, batch fncache I/O, and `crates/front` labeled blocks (`bin/nanorust/src/store.rs`, `crates/fncache/src/compile.rs`, `crates/front/src/{check.rs,lower.rs}`):** retry `create_dir_all` on `ENOENT` races in `create_temp_file`/`commit_immutable`, prefetch/flush function-cache groups via `get_batch`/`put_batch`, and support labeled block expressions (`'label: { break 'label v }`) with `continue` rejection.

Landed in Cycle 12 (pending 96-core re-measure):
1. **Revert unsound `coalesce_large_copy_slots` (`crates/opt/src/{sroa.rs,lib.rs}`):** Cycle 10's `coalesce_large_copy_slots` clobbered live `>= 256B` destination stack slots and misclassified `&self`/`&mut self` arg 0 as `sret`, causing proc-macro (`async_trait`, `serde_derive`, `rustpython_derive`) and release (`harnesslang`, `nanograde`) memory corruption; reverted cleanly until a liveness- and `ParamKind::Sret`-verified replacement lands.
2. **Release runtime code density & branch reduction (`crates/opt/src/cfgopt.rs`, `crates/x86_64/src/emit.rs`):** flatten multi-value diamond CFGs (up to 4 merge params) into branchless `Select`/`cmov` sequences and eliminate redundant `test r, r` instructions immediately following flag-setting ALU instructions (`and`/`or`/`xor`/`add`/`sub`).
3. **Mega-repo body-edit fastpath & concurrent CAS hardening (`bin/nanorust/src/{direct.rs,fastpath.rs,store.rs,worktree.rs,driver.rs}`):** fast-classify dependent units without full invocation parsing, prune unoptimized intermediate rlibs from `live_dirty` before `try_live_patch`, retry `AlreadyExists` rename races during concurrent worktree restores, and support `NANORUST_CONCURRENT_FALLBACK=1`.
4. **AArch64 NEON horizontal reductions (`crates/rustc_codegen_nanorust/src/simd.rs`):** lower all 15 NEON reduction intrinsics (`addv`/`umaxv`/`smaxv`/`uminv`/`sminv` across `u8`/`i8`/`u16`/`i16`/`u32`/`i32`) to single native AArch64 instructions, with a 43-intrinsic ELF & Mach-O FileCheck test suite.
5. **Linker `.rodata` dedup & `crates/front` trait defaults (`crates/link/src/{merge.rs,image.rs}`, `crates/front/src/check.rs`):** extend anonymous `.rodata` deduplication to `local.`/`const.`/`switch.table.` symbols, deduplicate `.eh_frame` CIEs in final images, and resolve default trait methods in `crates/front`.

Measured at `b4781118` (96-core `c7i.metal-24xl` x86_64 Linux, core + eco + runtime + tests + Swarm CAS):
- **`nanocode` test suite:** **54/54 passed, 0 failed, 0 crashed, 0 fallbacks** in **29.19s** vs LLVM 40.23s (eliminated all 4 prior debug `nc_build::cli::tests` failures).
- **Core & ecosystem builds (`--runs 2`, `0` nanorust fallbacks):** `libnanocode` cold debug improved `23.82s -> 21.58s` (`36.34s` release vs LLVM `172.69s`, `4.75x`), `nanoversion` body edit improved `44ms -> 38ms`, `harnesslang`/`nanoevolve`/`nanograde` body edits stay `16-19ms`, `alloy-core` worktree **3ms** (rel `0.47x`), `alloy` worktree **7ms** (rel `0.52x`), `foundry` worktree **12ms** (cold rel `111.7s` vs `153.5s`, body `544ms`, rel `149.9 MB` vs `151.7 MB` = `0.99x`), `tempo` worktree **13ms** (cold rel `131.9s` vs `150.2s`, body `514ms`, rel `133.6 MB` vs `151.0 MB` = `0.88x`); `nanocode` (`815ms`) and `alloy-core` (`1452ms` vs LLVM `1211ms`) body edits remained above target.
- **Concurrent Swarm CAS (`b4781118`):** `alloy-core` (79 crates, `0` failures, `0 not cacheable`): `N=8` **7ms**, `N=16` **9ms**, `N=32` **11ms**, `N=64` **52ms**. `foundry --workspace` (1,090 crates) seed trace isolated two root causes: (1) a `regex_syntax` backend panic at `crates/opt/src/sroa.rs:777` from stale thread-local `SROA_PRE_SCRATCH.sel_derived` (fixed in Cycle 14), and (2) `1 not cacheable` from `eyre/build.rs` invoking a build-script `rustc` probe without `--emit=dep-info` (intentionally uncacheable).
- **Release runtime (`--runs 3` median):** 6/6 hash match, but geomean regressed `1.076x -> 1.121x` (`nanoversion` `1.06x -> 1.19x`, `nanocode` `1.24x -> 1.29x`, `nanocode turns` `1.07x -> 1.11x`, `harnesslang` `1.06x -> 1.09x`, `nanograde` `1.05x -> 1.07x`, `nanocode executor` `1.00x`).

Landed in Cycle 13 (pending 96-core re-measure):
1. **Provably sound large-slot & sret coalescing (`crates/opt/src/{sroa.rs,lib.rs}`):** rebuilt `coalesce_large_copy_slots` with full CFG backward/forward liveness partition (`S \ {B} <= bwd \ fwd`, `D \ {B} <= fwd \ bwd`), loop-carried memcpy rejection, memory/effect use tracking, strict escape analysis across all instructions and `Invoke` block arguments, exact `ParamKind::Sret` callee verification, caller-sret alignment and cleanup-path guards, full `StackAddr` removal/alias normalization, 8 positive/negative 1 KiB UI tests, and 32-seed `nanorust-sim` verification (0 failures).
2. **Cold panic/OOM/overflow symbol outlining (`crates/opt/src/cfgopt.rs`):** extend `is_cold_symbol` with 15 panic, arithmetic-overflow, unwind, and OOM runtime helpers so hot loops stay dense in L1 icache.
3. **Body-edit preparse tightening & CAS sharding/batching (`bin/nanorust/src/{batch.rs,fastpath.rs,shard.rs}`):** cap small body-edit preparse at 16 files / 32 KiB for `<= 2` changed functions, precompute per-server SHA-256 prefix states in `shard::owners_batch`, and raise `BATCH_RECORDS_MAX` from 4096 to 8192.
4. **Remaining Issue `#39` AArch64 NEON verification (`tests/ui/codegen/aarch64/c13_neon_remaining.rs`):** add 29-function ELF & Mach-O FileCheck coverage verifying native instructions for `vqdmulhq_*`, `vqtbl1q_u8`/`vqtbx1q_u8`, `vabdq_*`, `vpmaxq`/`vpminq_*`, `vqmovn_*`, `vld2q_u8`, narrowing/widening, and shifted-operand ALU / `bic` folding.
5. **Linker anonymous `.rodata` dedup, symtab stripping & `crates/front` UI tests (`crates/link/src/{merge.rs,image.rs}`, `tests/ui/front/c13_*.rs`):** extend anonymous `.rodata` deduplication and unexported symtab stripping to safe anonymous prefixes (`__unnamed_`, `switch.table.`, `type_id.`, `_MergedGlobals`, `__const.`, `ref.tmp`, `.Lanon.`) while preserving LSDA/asm anchors, plus 3 new `crates/front` UI tests.

Landed in Cycle 14 (pending 96-core re-measure):
1. **Fix `regex_syntax` SROA panic (`crates/opt/src/sroa.rs`):** gate `SROA_PRE_SCRATCH.sel_derived` lookups on `any_sel_rewrite` so stale thread-local entries from a larger function cannot index past `rewrite_sel` in a subsequent function with `has_null_cmp && !has_sel`, with regression UI test `c14_sroa_stale_sel_scratch.nir`.
2. **Reverse `b4781118` release runtime regression (`crates/opt/src/{cfgopt.rs,inline.rs}`, `crates/x86_64/src/compile.rs`):** tighten diamond if-conversion (`simple_jump_arm` `<= 3`, `selects_ok` `<= 2`, at most 1 non-const ALU op per arm or `<= 2` pure constants), require genuine constant-folding savings (`>= 6` hot insts saved) before bypassing normal inlining budgets, and eliminate dead `MInst::Extend` instructions in `peephole_minst`, with `c14_cfgopt_diamond_bounds.nir` and `c14_zext32_elim.nir`.
3. **Mega-repo body-edit cutoff fix (`bin/nanorust/src/direct.rs`):** resolve relative `-C incremental=` paths against `&unit.cwd` in `unit_source_body_only`, fall back to `{crate_name}.seed-key` when the session dir is absent, and avoid duplicate source re-parsing via `body_only_checked`.
4. **Linker local data symtab stripping (`crates/link/src/image.rs`):** strip local non-`STT_FUNC` symbols from `.symtab` in non-incremental final images (`self.growth.text == 0`) while preserving all `STT_FUNC` entries for backtraces and keeping `.dynsym` intact.
5. **`crates/front` match ergonomics & first pure cold-front UI test (`crates/front/src/{check.rs,lower.rs}`, `tests/ui/front/c14_match_ergonomics.rs`):** support `mut` bindings (for non-droppable types) and `&`/`&mut` patterns under default binding mode (RFC 2005) with sound move/drop guards behind pattern derefs, verified end-to-end under `NANORUST_COLD_FRONT=1 NANORUST_NO_RUSTC=1`.

Landed in Cycle 15 (pending 96-core re-measure):
1. **x86_64 `peephole_minst` `Setcc`-chain fusion & dead pure-inst DCE (`crates/x86_64/src/compile.rs`, `tests/ui/codegen/x86_64/c15_setcc_xor_fuse.nir`):** eliminate dead pure `Copy`/`MovImm`/`Lea`/`Lea32`/`Extend` definitions and fold `Setcc -> Xor $1` (inverting condition), `And $1`, `TestImm 1`, and `Cmp 0|1` directly into conditional branches/cmovs, verified via `--opt` disassembly.
2. **`crates/front` defaulted-`Rhs` trait resolution fix (`crates/front/src/deps.rs`):** default omitted `Rhs` type arguments to `impl_self` in `resolve_trait_call` and `project_assoc` for `PartialEq`/`PartialOrd`/arithmetic/bit-op impls, fixing silent `!=` misdispatch onto blanket `core::ptr::::eq` and eliminating `142x` false `core::ptr::::eq` unresolved externs.
3. **`crates/front` lazy iterator-pipeline & slice/array stdlib lowering (`crates/front/src/{lower.rs,stdlib.rs}`, `tests/ui/front/c15_stdlib_iter_slice.rs`):** lower `Iterator::enumerate`, `Enumerate<slice::Iter>::next`, `for pat in slice.iter().enumerate()`, `&[T; N]`/`&mut [T; N]` `iter`/`iter_mut`/`first`/`last`, `slice::get`/`get_mut`/`get_unchecked`/`get_unchecked_mut`, and raw-pointer `core::ptr::eq`; defer `abi_for` in `lower_iter_consumer`/`lower_iter_pipeline` until after builtin std-method and `slice_iter_offsets` lowering. Measured cold-front (`NANORUST_COLD_FRONT=1 NANORUST_NO_RUSTC=1`) `unresolved_ext` drops across workspace crates: `sim-core` **8 -> 1** (`14.25 ms`), `ir` **642 -> 540** (`-102`), `syntax` **643 -> 590** (`-53`), `object` **445 -> 395** (`-50`), `template` **293 -> 259** (`-34`) (**-245** total).

Landed in Cycle 16:
1. **First 100% cold workspace crate under `NANORUST_NO_RUSTC=1` (`crates/front/src/{check.rs,derive.rs,lower.rs,stdlib.rs}`, `tests/ui/front/c16_cold_front_drop_fmt.rs`):**
   - Lower `core::fmt::Debug::fmt` directly for `[T; N]`, `[T]`, `Vec<T>`, and `Option<T>` (passing proper lifetime args to `Formatter::write_str`), and fix `#[derive(Debug)]` named struct/enum brace escaping (`{{`/`}}` -> `{`/`}`).
   - Expand inline drop glue (`DropState::budget` `24 -> 64`, `field_tys` `24 -> 64`, `droppable_variants` `8 -> 32`, `drop_glue_depth < 8`, `Box<[T]>`/`Box<str>` drop) and emit local `impl Drop::drop` directly with `state.pad` to eliminate cleanup-pad recursion.
   - Lower `Range::{next,contains}`, `RangeInclusive::{new,contains}` (including `N::ExprRange` direct lowering and `Idx` unification for untyped integer literals in `check.rs`), `bool::then`, `Option::as_deref`, `Cell::{new,get,set}`, `UnsafeCell::get`, `RefCell::new`, and defer `abi_for` for `Vec::push`/`String::push` in `lower_iter_pipeline`.
   - Measured cold-front (`NANORUST_COLD_FRONT=1 NANORUST_NO_RUSTC=1`) `unresolved_ext` across 6 workspace crates: **`nanorust_sim_core` `1 -> 0` (compiled end-to-end 100% cold to a 152,340-byte `.rlib` with zero `rustc` calls)**, `nanorust_resolve` `25 -> 20`, `nanorust_ir` `330 -> 225` (`-31.8%`), `nanorust_object` `214 -> 164` (`-23.4%`), `nanorust_syntax` `315 -> 276` (`-12.4%`), `nanorust_template` `153 -> 130` (`-15.0%`) (**`1038 -> 815`**, **`-21.5%`** total).
2. **Multi-root fastpath dirty-set pruning (`bin/nanorust/src/fastpath.rs`):** intersect multi-root `sub_dirty` traversal with pruned `live_dirty` so intermediate rlib pruning is preserved during multi-root body edits.
3. **Verification:** `171/171` UI tests pass (including `front/c16_cold_front_drop_fmt.rs` compiled and executed under `NANORUST_COLD_FRONT=1 NANORUST_NO_RUSTC=1`), `9/9` `nanorust-jit verify` suites pass, `168/168` `nanorust-sim` canaries caught (`0` survived), `0` failures across `seeds 0..8` and `seeds 0..32 --check ir,opt,native`.

Landed in Cycle 17:
1. **Cold-front stdlib coverage & local `impl Drop` soundness fix (`crates/front/src/{stdlib.rs,lower.rs,world.rs,deps.rs}`, `tests/ui/front/c17_cold_front_vec_zip_refcell.rs`):**
   - Lower `TrustedRandomAccess`-ABI-exact `Iterator::zip` + `Zip::next` (handling `slice::Iter`, `slice::IterMut`, `ops::Range<int>`, and nested `Zip<A, B>`), generalize `Enumerate::next` over TRA iterators, and route `for`-loop `into_iter`/`next` through stdlib lowering before `abi_for`.
   - Lower `Vec::{with_capacity,set_len,resize,extend,remove}`, `slice::{copy_from_slice,fill,contains}`, `str::{strip_prefix,strip_suffix,split_once}`, double-ref `to_string`/`to_owned`/`to_vec`, `RefCell::{borrow,borrow_mut}` + `Ref`/`RefMut` deref and drop borrow-count release, `core::ptr::{copy,copy_nonoverlapping}`, `core::slice::from_raw_parts{,_mut}`, `MaybeUninit::assume_init_{ref,mut}`, `bool::then_some`, and `Option::flatten`.
   - Fix `World::has_drop_impl` and `World::needs_drop` so local structs with `impl Drop` (which have no external `def_hash`) are recognized and lowered inline via `trait_impls_by_adt`.
   - Measured cold-front (`NANORUST_COLD_FRONT=1 NANORUST_NO_RUSTC=1`) `unresolved_ext` across 8 workspace crates: `nanorust_sim_core` stays **0** (`152,340`-byte `.rlib`), `nanorust_template` **130 -> 21** (**`-83.8%`**), `nanorust_object` **164 -> 104** (`-36.6%`), `nanorust_fncache` **78 -> 56** (`-28.2%`), `nanorust_ir` **225 -> 170** (`-24.4%`), `nanorust_export` **54 -> 44** (`-18.5%`), `nanorust_syntax` **276 -> 229** (`-17.0%`), `nanorust_resolve` **20 -> 18** (`-10.0%`) (**`947 -> 642`**, **`-32.2%`** across the 7 remaining crates, `0` refusals on 7/8 crates).
2. **Verification:** `172/172` UI tests pass (including `front/c17_cold_front_vec_zip_refcell.rs` compiled and executed under `NANORUST_COLD_FRONT=1 NANORUST_NO_RUSTC=1`), `9/9` `nanorust-jit verify` suites pass, `168/168` `nanorust-sim` canaries caught (`0` survived), `0` failures across `seeds 0..8` and `seeds 0..32 --check ir,opt,native`.

Landed in Cycle 18:
1. **Second 100% cold workspace crate under `NANORUST_NO_RUSTC=1` (`crates/front/src/{stdlib.rs,lower.rs,deps.rs,check.rs}`, `tests/ui/front/c18_cold_front_iter_adapters.rs`):**
   - Lower `core::array::iter::IntoIter` (including `next`/`next_back` and partial-iteration drop glue), `core::option::IntoIter`, `Iterator::{flatten,chain,skip,rev}`, `core::iter::from_fn`, `MaybeUninit::write`, `Vec::extend` (for `Option<T>` and supported iterators), thin-ref `PartialEq` forwarding, `K::Tuple` and `core::cmp::Ordering` in `try_inline_eq`, inline `Ord::cmp` (`try_inline_cmp` across ints/bool/char, thin refs, tuples, `Combinator(65)`, and `binary_search_by_key`), and `slice::{sort_unstable,sort}` (heapsort and stable insertion sort).
   - Add `trait_hash_of` fallbacks in `World::lang_def` for `eq`/`partial_ord`/`ord`/`clone`, unify unresolved element inference variables across `Vec`/slice/array `==`/`!=` before `zonk` in `overloaded_cmp`, and fix drop of remaining array elements on early exit in `for`-loop lowering (`lower_for`/`lower_for_builtin`).
   - Measured cold-front (`NANORUST_COLD_FRONT=1 NANORUST_NO_RUSTC=1 NANORUST_NO_CACHE=1`) across 8 workspace crates: **`nanorust_template` (14K+ LOC, 5 workspace deps) `21 -> 0` unresolved externs (compiled end-to-end 100% cold to a 6.57 MB `.rlib` in `273.5 ms` vs nightly `rustc` `1170.0 ms`, `4.28x` faster)**, `nanorust_sim_core` stays **0** (`32.5 ms` vs `rustc` `138.1 ms`, `4.25x` faster), `nanorust_object` `104 -> 85` (`-19`), `nanorust_syntax` `229 -> 206` (`-23`), `nanorust_ir` `170 -> 163` (`-7`), `nanorust_export` `44 -> 42`, `nanorust_fncache` `56 -> 54`, `nanorust_resolve` `18` (**`642 -> 568`**, **`-74` / `-11.5%`** across the 7 remaining crates).
2. **Verification:** `173/173` UI tests pass (including `front/c18_cold_front_iter_adapters.rs` compiled and executed under `NANORUST_COLD_FRONT=1 NANORUST_NO_RUSTC=1` with drop-count, iterator-adapter, tuple-`cmp`, and stable-sort assertions), `9/9` `nanorust-jit verify` suites pass, `168/168` `nanorust-sim` canaries caught (`0` survived), `0` failures across `seeds 0..8` and `seeds 0..32 --check ir,opt,native`.

Landed in Cycle 19:
1. **Third 100% cold workspace crate under `NANORUST_NO_RUSTC=1` (`crates/front/src/{stdlib_sync_map.rs,stdlib.rs,lower.rs}`, `tests/ui/front/c19_cold_front_hashmap_rwlock.rs`):**
   - Lower ABI-exact SwissTable `std::collections::hash::map::HashMap<K, V, S>` (`default`, `new`, `with_capacity`, `with_hasher`, `with_capacity_and_hasher`, `len`, `is_empty`, `contains_key`, `get`, `get_mut`, `insert` with growth/rehash and 16-byte control-tail mirroring, `remove`, `clear`, `BuildHasherDefault<H>` + custom `BuildHasher`, inline `Hash`, `Borrow` equality for `String`/`str` and `Vec<T>`/`[T]`, and `RawTable` drop glue).
   - Lower `std::sync::{RwLock,Mutex}` (`new`, `read`, `write`, `lock`, `into_inner`, `Deref`/`DerefMut` on guards, fast-path atomics + `libstd` futex slow paths, and non-unwinding direct drop calls), `core::str::get` with UTF-8 boundary checks, `ExactSizeIterator::len`, `PartialOrd::{lt,le,gt,ge}` (float `fcmp` + `memcmp` byte-slice ordering), and direct `Default::default` impl routing.
   - Measured cold-front (`NANORUST_COLD_FRONT=1 NANORUST_NO_RUSTC=1`) `unresolved_ext`: **`nanorust_resolve` `18 -> 0` (3rd 100% cold workspace crate, compiled in `35-43 ms` crate time / `192.5 ms` median wall vs nightly `rustc` `927.2 ms`, `4.82x` faster)**, `nanorust_sim_core` stays **0** (`22 ms`), `nanorust_export` `42 -> 21` (`-50.0%`), `nanorust_object` `85 -> 70` (`-15`), `nanorust_ir` `137 -> 130` (`-7`), `nanorust_syntax` `202 -> 196` (`-6`).
2. **Swarm CAS `--target-dir` worktree snapshots (`bin/nanorust/src/{worktree.rs,noop.rs}`, `tests/ui/front/c19_target_dir_worktree_snapshot.rs`):**
   - Strip `--target-dir` / `--target-dir=VALUE` from `worktree::key` and `dep_bundle_key`, resolve `Plan::target_root` per invocation, and remove the `custom_target` worktree-snapshot guard so distinct worktrees using explicit `--target-dir` share CAS snapshots just like `CARGO_TARGET_DIR`.
   - Verified cross-`--target-dir` restore hits in **`4.4 ms` wall (`1.3 ms` restore, `no cargo`)** on a fresh `--target-dir`.
3. **Verification:** `175/175` UI tests pass (including `front/c19_cold_front_hashmap_rwlock.rs` and `front/c19_target_dir_worktree_snapshot.rs`), `9/9` `nanorust-jit verify` suites pass, `168/168` `nanorust-sim` canaries caught (`0` survived), `0` failures across `seeds 0..8` and `seeds 0..32 --check ir,opt,native`.

Landed in Cycle 20:
1. **4th & 5th 100% cold workspace crates under `NANORUST_NO_RUSTC=1` (`crates/front/src/{stdlib_iter_fmt.rs,stdlib.rs,lower.rs}`, `tests/ui/front/c20_cold_front_iter_fmt_vec.rs`):**
   - Lower `Iterator::map` + `Map::next` (closures, `fn` pointers, and `FnDef` functions/tuple constructors), `core::iter::once` + `Once::next`, `Iterator::collect` into `Vec<T>`, `Enumerate`/`Chain` over mapped & `Once` iterators, `Vec::insert`, `Vec::drain` (all 6 `usize` range bounds + `Drain::next` + inline `Drain` drop glue with element drops, tail `memmove`, and length restoration), `Vec::retain` with inlined `Vec::truncate`, `BinaryHeap::{new,default}`, and `slice::{swap,split_first,split_first_mut,split_last,split_last_mut,binary_search}`.
   - Lower `Formatter::write_fmt`, `<String as core::fmt::Write>::write_fmt` (with cached local vtable and UTF-8 `write_str`/`write_char`/`write_fmt` thunks), and `build_fmt_arguments` auto-ref peeling plus cached local `&str`/`String` `Display`/`Debug` thunks.
   - Measured cold-front (`NANORUST_COLD_FRONT=1 NANORUST_NO_CACHE=1`) `unresolved_ext` across all 13 workspace crates (**`990 -> 802`**, **`-188` / `-19.0%`** total): **`nanorust_codegen` `8 -> 0`** (4th 100% cold crate, `72.0 ms` direct vs `581.4 ms` `rustc` = **`8.07x`**; end-to-end `nanorust build -p nanorust-codegen` under `NANORUST_NO_RUSTC=1` **`282.6 ms`** vs `1071.9 ms` `cargo build` = **`3.79x`**), **`nanorust_export` `21 -> 0`** (5th 100% cold crate, `66.5 ms` direct vs `476.1 ms` `rustc` = **`7.16x`**), `nanorust_sim_core`/`nanorust_template`/`nanorust_resolve` stay **`0`**, `nanorust_fncache` `38 -> 31`, `nanorust_object` `70 -> 46`, `nanorust_aarch64` `73 -> 54`, `nanorust_x86_64` `123 -> 88`, `nanorust_backend` `110 -> 103`, `nanorust_ir` `130 -> 105`, `nanorust_syntax` `196 -> 189`, `nanorust_opt` `221 -> 186`.
2. **Verification:** `176/176` UI tests pass (including `front/c20_cold_front_iter_fmt_vec.rs` compiled and executed under `NANORUST_COLD_FRONT=1 NANORUST_NO_RUSTC=1`), `9/9` `nanorust-jit verify` suites pass, `168/168` `nanorust-sim` canaries caught (`0` survived), `0` failures across `seeds 0..8` and `seeds 0..32 --check ir,opt,native`, zero warnings on `cargo check --workspace --all-targets` and `cargo clippy -p nanorust-front -- -D warnings`.

Measured at `6b561ec5` (96-core `c7i.metal-24xl` x86_64 Linux, full build + runtime + `perf` + tests + concurrent CAS):
- **Core & ecosystem builds (`0` nanorust fallbacks across all 10/10 repos):**
  - Core (`--runs 2`): `harnesslang` dbg `5.95s` / rel `7.38s` (`2.59x`, `0.17x` size), edit `16ms`, wt `4ms`; `libnanocode` dbg `22.91s` / rel `36.64s` (`4.72x`, `1.25x` size), edit `56ms`, wt `6ms`; `nanoevolve` dbg `3.82s` / rel `4.63s` (`2.03x`, `0.15x` size), edit `19ms`, wt `2ms`; `nanograde` dbg `8.44s` / rel `11.07s` (`2.10x`, `0.63x` size), edit `19ms`, wt `2ms`; `nanoversion` dbg `2.34s` / rel `2.75s` (`2.18x`, `0.12x` size), edit `38ms`, wt `2ms`.
  - Ecosystem (`--runs 1`): `nanocode` dbg `93.85s` / rel `92.33s` (`1.59x`, 15-file rel size `1,351.7 MB` vs `657.8 MB` = `2.05x`), edit `805ms`, wt `168ms`; `alloy-core` dbg `7.15s` / rel `7.11s` (`0.48x` size), wt `3ms`; `alloy` dbg `16.37s` / rel `27.01s` (`1.86x`, `0.53x` size), wt `7ms`; `foundry` dbg `77.80s` / rel `112.38s` (`1.36x`, `0.98x` size), edit `543ms`, wt `12ms`; `tempo` dbg `100.74s` / rel `133.80s` (`1.12x` wall, `2.90x` less CPU, **`0.88x` size**), edit `507ms`, wt **`14ms`**.
- **Concurrent monorepo CAS (`0` failures at every concurrency level):**
  - `alloy-core` (79 crates, `0 not cacheable`): `N=8` **`8ms`** (`p50=5ms`), `N=16` **`11ms`** (`p50=5ms`), `N=32` **`17ms`** (`p50=5ms`), `N=64` **`72ms`** (`p50=57ms`, `0/64` failures).
  - `foundry --workspace` (1,090 crates, `1 not cacheable` from `eyre/build.rs` probe): `N=8` **`377ms`** (`p50=280ms`, `0/8`), `N=16` **`892ms`** (`p50=697ms`, `0/16`), `N=32` **`2844ms`** (`p50=2171ms`, `0/32` failures).
- **Release runtime (`--runs 3` median, 6/6 deterministic hash match):** **`1.111x`** geomean (`harnesslang` `1.10x`, `nanograde` `1.08x`, `nanoversion` `1.14x`, `nanocode` default `1.29x`, `nanocode` turns `1.08x`, `nanocode` executor `1.00x`).
  - `perf stat` root-cause diagnosis: on both `nanocode-sim` (`+42.9%` L1-icache misses, up from `+31.1%` at `0a18f7e`, `.text` `+14.6%`) and `nanoversion-sim` (`+45.4%` L1-icache misses, `IPC 1.52 vs 1.62`, while beating LLVM on branch-misses `-3.7%` and L1-dcache misses `-2.7%`), the `1.076x -> 1.111x` regression came from `has_slot_arg || has_sret_slot_arg` in `crates/opt/src/inline.rs` bypassing the `900 / 1600 / 2000`-inst caller L1-icache caps on almost every `&self`/`&mut self` method call.
  - Size diagnosis: every `opt-level = 3` repo beats LLVM on size (`0.12x - 0.98x`), while only the two `opt-level = "s"` repos (`nanocode` `2.05x`, `libnanocode` `1.25x`) exceed `1.0x` because `OptProfile::Size` and `ThinProfile::Size` skipped multi-site & caller-size throttling and used oversized `Hint`/`single_local`/`loop_single_cap` limits.
- **Test suite (`nanocode`):** `51 passed, 3 failed` (`0` compile errors, `0` fallbacks, `3/3` hash match; standalone `nanorust test --workspace` and 50x `nc_build` loop passed `50/50`).

Landed in Cycle 21 (`2c208a76`):
1. **6th 100% cold workspace crate under `NANORUST_NO_RUSTC=1` (`crates/front/src/{stdlib.rs,lower.rs,check.rs}`):** lower `Vec::into_iter` + `IntoIter` drop, `Box<dyn>` drop, `std::panic::catch_unwind`, array `PartialEq`/`Ord`, slice range indexing, and const patterns; **`nanorust_fncache`** joins `nanorust_sim_core`, `nanorust_codegen`, `nanorust_template`, `nanorust_export`, and `nanorust_resolve` (6/13 workspace library crates 100% cold-front clean). `177/177` UI tests, `168/168` canaries, `9/9` JIT verify, `0` sim failures.

Landed in Cycle 22 (pending 96-core re-measure):
1. **Restore Speed big-caller L1-icache protection (`crates/opt/src/inline.rs`, `tests/ui/middle-end/c22_inline_icache_caps.nir`):** remove `has_slot_arg || has_sret_slot_arg` from `small_callee_bypass`/`big_caller_small_bypass`, tighten `INLINE_BIG_CALLER_COST_MAX` (`100 -> 48`), `INLINE_BIG_CALLER_HOT_MAX` (`48 -> 28`), and `INLINE_BIG_CALLER_GROWTH` (`1_600 -> 480`), require leaf callees for `small_loop_callee` (`hot_call_count == 0`) and `<= 1` hot call for `const_folded_callee`, and require `eff_hot + 6 <= callee_hot` before applying `const_fold_bonus` or `site_hot` multi-site reductions.
2. **Eliminate `opt-level = "s"` multi-site over-inlining (`crates/opt/src/inline.rs`, `crates/lto/src/thin.rs`, `bin/nanorust-ir/src/main.rs`, `tests/ui/middle-end/c22_size_inline_caps.nir`):** add multi-site call-count caps and caller-size throttling for `OptProfile::Size`/`SizeMin` and `ThinProfile::Size`/`SizeMin`, gate big-caller bypasses on `!profile.is_size()`, tighten `Size` base budgets (`Hint 100 -> 48`, `None 44 -> 22`), `single_limit` (`800 -> 200`), `loop_single_cap` (`520 -> 110`), `drop_cap` (`40 -> 24`), caller growth caps (`1800 -> 1100` in opt, `1000 -> 560` in ThinLTO), and `single_local` growth caps, plus `--size`/`--size-min` flags on `nanorust-ir opt`.

Landed in Cycle 23:
1. **7th 100% cold workspace crate under `NANORUST_NO_RUSTC=1` (`crates/front/src/{stdlib_btree.rs,stdlib.rs,stdlib_sync_map.rs,lower.rs,check.rs}`, `tests/ui/front/c23_cold_front_btree.rs`):**
   - Lower ABI-compatible `alloc::collections::BTreeMap<K, V>` and `BTreeSet<K>` (`new`, `default`, `len`, `is_empty`, `contains_key`/`contains`, `get`, `get_mut`, `insert` with B=6 leaf/internal splits, `remove` with borrow/merge/root-collapse rebalancing, `clear`, `first`/`last`, `first_key_value`/`last_key_value`, `range`/`range_mut` with `Range`/`RangeMut` `next`/`next_back`, `Index`, `Clone`, `PartialEq`, `Debug::fmt` via cached thunk, and post-order `Drop` glue), using exact nightly `LeafNode`/`InternalNode` field layouts and supporting both `Encoding::Niche` and `Encoding::Direct` `Option` roots.
   - Add `core::slice::reverse`, `<String as core::fmt::Debug>::fmt` forwarding to `<str as Debug>::fmt`, and `K::IntVar` key unification for `BTreeMap`/`BTreeSet`/`HashMap`/`HashSet` lookup/range/index arguments in `check.rs`.
   - Measured cold-front (`NANORUST_COLD_FRONT=1`) across workspace library crates: **`nanorust_interp` compiles 100% cleanly via cold-front (`bodies=51 lowered=42 mono=0 obj=181976B`)** — now **7/13** workspace library crates 100% cold natively (`nanorust_sim_core`, `nanorust_codegen`, `nanorust_template`, `nanorust_export`, `nanorust_resolve`, `nanorust_fncache`, `nanorust_interp`), with `nanorust_object` down `38 -> 30` and `nanorust_backend` `58 -> 50` (`0` refusals).
   - Verification: `180/180` UI tests pass (including `front/c23_cold_front_btree.rs` compiled and executed under `NANORUST_COLD_FRONT=1 NANORUST_NO_RUSTC=1`), `9/9` `nanorust-jit verify` suites pass, `168/168` canaries caught (`0` survived), `0` failures across `seeds 0..8`.

Measured at `6ca21461` (96-core `c7i.metal-24xl` x86_64 Linux, runtime + `perf` + `opt-level = "s"` release builds):
- **Release runtime (`--runs 3` median, 6/6 deterministic hash match):** **`1.110x`** geomean vs LLVM `-O3` (`harnesslang` **`1.10x`** PASS, `nanocode` executor **`1.00x`** PASS, `nanograde` **`1.08x`** PASS, `nanocode` turns `1.11x`, `nanocode` default **`1.25x`** vs `1.36x` at `6b561ec5`, `nanoversion` `1.14x` vs `1.04x` regressed).
  - Hardware `perf stat` / `perf record` diagnosis: on `nanoversion-sim --seeds 0..4`, nanorust retired `+18.9%` more instructions (`23.51B vs 19.78B`), `+14.5%` cycles (`10.14B vs 8.86B`), and `+20.0%` L1i misses (`108.7M vs 90.6M`) because Cycle 22's Speed big-caller inline cap blocked hot inlines (`compress::choose` 3.54%, `huffman::tree_lengths` 3.40%, `<Tables>::decode_tables` 2.20%, `<Map<Range<usize>, _> as Iterator>::fold` in `dictionary::train` 1.53%). On `nanocode-sim --seeds 0..16`, nanorust retired `+29.6%` more instructions (`8.93B vs 6.89B`), `+25.9%` cycles (`4.55B vs 3.61B`), and `+36.6%` L1i misses (`191.8M vs 140.4M`).
- **Cold release builds & `opt-level = "s"` size (`0` fallbacks):** `libnanocode` built in **`34.06s` vs `173.41s` LLVM (`5.09x` faster)** with size **`109.6 MiB` vs `92.0 MiB` (`1.19x`, down from `1.25x`)**; `nanocode` (15 binaries) built in **`91.28s` vs `146.36s` LLVM (`1.60x` faster)** with aggregate size `1267.0 MiB` vs `627.3 MiB` (`2.02x`, down from `2.05x`) and single `nanocode-sim` binary **`201 MiB` vs `206 MiB` LLVM (`0.976x`, smaller than LLVM)**.

Landed in Cycle 24:
1. **8th 100% cold workspace crate under `NANORUST_NO_RUSTC=1` (`crates/front/src/{stdlib_sync_map.rs,stdlib_iter_fmt.rs,stdlib.rs,stdlib_btree.rs,lower.rs}`, `tests/ui/front/c24_cold_front_object_stdlib.rs`):**
   - Lower `HashMap::{entry,reserve,clone,eq,Debug::fmt}`, `Entry::{or_insert,or_default}` (lazy default construction on vacant path), `VacantEntry::{insert,key,into_key}`, `OccupiedEntry::{get,get_mut,into_mut,insert,key}`, and ZST `Clone` for `BuildHasherDefault`/`PhantomData`/`Global`. Direct RawTable ctrl+bucket cloning avoids rehashing and eliminates mid-CFG empty-block fallbacks.
   - Lower `Iterator::{filter,take,copied}`, `str::{bytes,split(char),lines}` iterators (calling `world.load_adt` before `field_layout` for cached external iterator ADTs), `char` patterns for `str::{contains,starts_with,ends_with,strip_prefix,strip_suffix}` and `str::{trim_start_matches,trim_end_matches}`, `Cow::into_owned`, `Option<T>`/`Vec<T>`/`String`/`[T]` `Ord`/`PartialOrd`, and generalized `fmt_debug_thunk` for tuples, `Option`, `Vec`, arrays, `BTreeMap`/`BTreeSet`, and `HashMap`.
   - Measured cold-front (`NANORUST_COLD_FRONT=1 NANORUST_NO_RUSTC=1`): **`nanorust_object` compiles 100% cold natively (`bodies=333 lowered=302 mono=22 obj=1743928B`, `0.40s` wall via `nanorust build -p nanorust-object`)** — now **8/20** eligible workspace library crates 100% cold-front clean (`nanorust_sim_core`, `nanorust_codegen`, `nanorust_object`, `nanorust_export`, `nanorust_resolve`, `nanorust_template`, `nanorust_interp`, `nanorust_fncache`).
   - Verification: `181/181` UI tests pass (including `front/c24_cold_front_object_stdlib.rs` compiled and executed under `NANORUST_COLD_FRONT=1 NANORUST_NO_RUSTC=1`), `9/9` `nanorust-jit verify` suites pass, `168/168` canaries caught (`0` survived), `0` failures across `seeds 0..8`, zero warnings on `RUSTFLAGS='-D warnings' cargo check --workspace --all-targets`.

Landed in Cycle 25:
1. **Speed-profile runtime optimizations (`crates/opt/src/{memcmp.rs,cond.rs,fold.rs,inline.rs,lib.rs}`, `tests/ui/middle-end/{pipeline/memcmp-inline.nir,c25_memcmp_wide_and_select_niche.nir}`):**
   - **Wide order-mode `memcmp` expansion (`crates/opt/src/memcmp.rs`):** under `OptProfile::Speed` in non-cold blocks (`blocks <= 512`, up to 8 sites/fn), expand order-mode `memcmp(a, b, len)` for `len in {12, 16, 20, 24, 28, 32}` into a short-circuit `u64` load chain with a shared `bswap` + `ugt - ult` diff block, leaving `Size`/`SizeMin` untouched.
   - **Niche-`Select` truthiness collapse & dominated select operand rewriting (`crates/opt/src/{cond.rs,fold.rs}`):** add `simplify_truthy_cond` to peel `bitcast`/`zext`/`sext` and `Select(cond, nonzero, 0)` / `Select(cond, 0, nonzero)` across `Select`, `Brif`, and zero-`Icmp`, rewrite known-`Select` operands inside dominated blocks via `rewrite_inst_selects`, and fold `select(eq(x, k), v, expr(x)) -> expr(x)` (and inverted nested selects) in `fold.rs`. Collapses `Option<&T>` / `slice::Iter::filter` / `enumerate` inner loops (e.g., `<huffman::Code>::from_lengths` inner check 15 insns -> 4 insns, eliminating duplicate loads and redundant `cmov`s) while shrinking `.text` by `-13.2 KiB` to offset wide-`memcmp` expansion.
   - **Targeted leaf-loop inlining (`crates/opt/src/inline.rs`):** raise Speed-profile `leaf_loop_cap` / `med_loop_cap` from `60`/`64` to `110` when `!callee_has_hot_call && sites <= 4`, keeping all `Size` and non-loop icache caps intact.
   - **Measured on `nanoversion-sim --seeds 0..8` (5-round interleaved, identical stdout hash `401b1d9e57db9519`):** median drops **`4341.2 ms (1.1224x LLVM)` -> `4103.9 ms (1.0610x LLVM)` (`-5.47%` speedup; LLVM `-O3` `3867.8 ms`)** with flat `.text` (`2,071,400 B -> 2,072,331 B`, `+0.04%`).
2. **9th 100% cold workspace crate under `NANORUST_COLD_FRONT=1` (`crates/front/src/{lower.rs,stdlib.rs,stdlib_iter_fmt.rs,stdlib_sync_map.rs}`, `tests/ui/front/c25_cold_front_aarch64_stdlib.rs`):**
   - Lower `core::hash::Hash::hash` (including external monomorphized `Hasher` methods), `core::array::from_fn`, `[T; N]::map`, `Vec::extend` over generic iterators, `Option::Iter`/`IterMut` for `Flatten`, `Enumerate::next_back` and `Rev<Enumerate<...>>`, `Iterator::rposition`, `Option<T>::partial_cmp`, `Reverse<T>` `Ord`, `BinaryHeap::{with_capacity,len,is_empty,clear,peek,push,pop}`, `str::replacen`, `Vec::{dedup,swap_remove}`, `Range<{u128,i128}>::contains`, `Option::{is_some,is_none}` via `FnDef` callbacks, `[T]::is_sorted`, `[T]::is_sorted_by_key`, and `[T]::select_nth_unstable`.
   - Measured cold-front (`NANORUST_COLD_FRONT=1`): **`nanorust_aarch64` compiles 100% cleanly via cold-front (`bodies=755 lowered=624 mono=218 obj=4845608B`)** — now **9/20** eligible workspace library crates 100% cold-front clean (`nanorust_sim_core`, `nanorust_codegen`, `nanorust_object`, `nanorust_aarch64`, `nanorust_export`, `nanorust_resolve`, `nanorust_template`, `nanorust_interp`, `nanorust_fncache`).
   - Verification: `183/183` UI tests pass (including `middle-end/c25_memcmp_wide_and_select_niche.nir` and `front/c25_cold_front_aarch64_stdlib.rs`), `9/9` `nanorust-jit verify` suites pass, `168/168` canaries caught (`0` survived), `0` failures across `seeds 0..8`, zero warnings on `RUSTFLAGS='-D warnings' cargo check --workspace --all-targets`.

Landed in Cycle 26:
1. **Middle-end bounds-check elimination, dereferenceable load speculation, self-recursive inline guard, and post-CFG fixed-trip unrolling (`crates/opt/src/{cond.rs,cfgopt.rs,inline.rs,unroll.rs,lib.rs}`, `tests/ui/middle-end/c26_*.nir`):**
   - **Inductive loop edge facts & strict diff bounds (`crates/opt/src/cond.rs`):** extract `Band`/`Bor` condition conjuncts in `edge_icmps`, generalize `learn_common_edge_facts` to handle dominating `Jump` preheaders via `facts.query` and monotone inductive loop backedges (`v == param` / `v <= param` / `v >= param`), and preserve strictness (`IntCC::Ult`/`IntCC::Ugt`) through `query_diff_bound`'s `check_add_le` (`Option<bool>`). Eliminates 3 inner-loop panic bounds checks in `<lz::Matcher>::parse`.
   - **Dereferenceable load speculation & 2-load tuple if-conversion (`crates/opt/src/cfgopt.rs`):** allow speculating non-volatile loads covered by a non-volatile load before any barrier in post-dominating `merge` or in a dominating block with barrier-free paths (`dom_covers_load`), and allow 2-load `simple_jump_arm` arms for boolean-diff if-conversion. Converts all 6 tuple-comparison branches in `core::slice::sort::quicksort` to branchless `select`.
   - **Self-recursive callee inline guard (`crates/opt/src/inline.rs`):** skip non-`Always` inlining when `callee_self_calls >= 2` (or `callee_self_calls == 1` inside a loop, `callee_hot > 24`, or non-`Speed`), preventing `median3_rec` call-site blowup inside `quicksort`.
   - **Post-CFG fixed-trip unrolling (`crates/opt/src/{unroll.rs,lib.rs}`):** split `unroll::run_fixed` out of `unroll::run` and invoke it once after `Pass::Cfg` for non-cold `Speed` functions when `cfg_changed && has_cycle(body)`, unrolling fixed-trip loops (such as `<huffman::Code>::from_lengths`) that simplify to single-block form during `Pass::Cfg`.
   - **Measured across 3 local runtime suites (5-round interleaved medians, 100% deterministic stdout match vs LLVM `-O3`):**
     - `nanoversion-sim --seeds 0..8`: **`4062.5 ms (1.0563x)` -> `3976.4 ms (1.0339x LLVM)` (`-2.12%`)**, `.text` `-0.18%`.
     - `nanograde-sim --seeds 64`: **`3423.3 ms (1.1076x)` -> `3325.3 ms (1.0759x LLVM)` (`-2.86%`)**, `.text` `-0.16%` (`0.724x` LLVM).
     - `hl sim --target cloudflare --seeds 0..200 examples/agent.hl`: **`1081.7 ms (1.1123x)` -> `1075.6 ms (1.1060x LLVM)` (`-0.57%`)**, `.text` `-0.36%` (`0.950x` LLVM).
     - **3-suite geomean vs LLVM `-O3`:** **`1.0918x -> 1.0715x` (`-1.85%`)**.
2. **10th/20 100% cold workspace crate under `NANORUST_COLD_FRONT=1` (`crates/front/src/{lower.rs,stdlib.rs,stdlib_iter_fmt.rs,stdlib_sync_map.rs}`, `tests/ui/front/c26_cold_front_x86_stdlib.rs`):**
   - Lower `PartialOrd::{lt,le,gt,ge}` fallback to local/exported `Ord::cmp`/`PartialOrd::partial_cmp`, `Ord::{max,min,clamp}`, `RangeInclusive<Int>::{next,next_back}`, `Vec::clone_from`/`String::clone_from`, `core::iter::repeat_n` + `RepeatN::{next,next_back}`, `slice::chunks` + `Chunks::{next,next_back}`, `Iterator::peekable` + `Peekable::{peek,peek_mut,next}`, `core::mem::discriminant` + `Discriminant::{eq,ne}`, `str::split_whitespace` (full Unicode `White_Space`), generalized `<T as ToString>::to_string`, `alloc::slice::join`, `slice::{rotate_right,rotate_left,copy_within}`, and `Option::{as_deref,as_deref_mut}`.
   - Measured cold-front (`NANORUST_COLD_FRONT=1`): **`nanorust_x86_64` compiles 100% cleanly via cold-front (`bodies=818 lowered=693 mono=240 obj=6538984B`)** — now **10/20** eligible workspace library crates 100% cold-front clean (`nanorust_sim_core`, `nanorust_codegen`, `nanorust_object`, `nanorust_aarch64`, `nanorust_x86_64`, `nanorust_export`, `nanorust_resolve`, `nanorust_template`, `nanorust_interp`, `nanorust_fncache`), with bonus reductions on `nanorust_ir` (`66 -> 46`, `-20`) and `nanorust_opt` (`88 -> 82`, `-6`).
   - Verification: `188/188` UI tests pass, `9/9` `nanorust-jit verify` suites pass, `168/168` canaries caught (`0` survived), `0` failures across `seeds 0..8`, zero warnings on `RUSTFLAGS='-D warnings' cargo check --workspace --all-targets`.

Active targets for Cycle 27:
1. **Push release runtime below `1.00x` LLVM across local suites (`nanoversion` `1.034x -> <= 1.00x`, `nanograde` `1.076x -> <= 1.00x`, `hl` `1.106x -> <= 1.04x`)** and run full 96-core 10-repo + 6-spec `nanorust-bench` verification once Cycle 27 wins stack.
2. **Scale `crates/front` (`NANORUST_NO_RUSTC=1`) to 11-12/20 workspace library crates** (targeting `nanorust_backend` `39` ext and `nanorust_ir` `46` ext via `std::thread::scoped::scope`, `Arc` drop glue, `Iterator::zip`, and `BTreeMap::iter`).

### Build Wall-Clock & Artifact Sizes (`0a18f7e`, `--runs 2`, `LLVM / nanorust`)

All **10/10** built repos passed end-to-end with **`0` nanorust fallbacks**.

| Repo | Crates | Cold debug | Cold release | Body edit | Worktree | Rel size (MiB) |
| --- | ---: | --- | --- | --- | --- | --- |
| `harnesslang` | — | 11.46s / **6.01s** | 19.16s / **7.44s** | 326ms / **16ms** | 11.48s / **3ms** | 45.4 / **7.4 MiB** (`0.16x`) |
| `nanoevolve` | — | 4.52s / **3.87s** | 7.25s / **4.17s** | 186ms / **19ms** | 4.52s / **1ms** | 14.3 / **2.1 MiB** (`0.15x`) |
| `nanograde` | — | 14.80s / **8.60s** | 22.94s / **10.86s** | 732ms / **19ms** | 14.79s / **1ms** | 2.3 / **1.4 MiB** (`0.61x`) |
| `nanoversion` | — | 3.24s / **2.52s** | 5.86s / **2.72s** | 937ms / **44ms** | 3.18s / **2ms** | 63.9 / **7.6 MiB** (`0.12x`) |
| `libnanocode` | — | 26.39s / **23.82s** | 173.60s / **36.61s** (`4.74x`) | 1.88s / **53ms** | 26.39s / **6ms** | 91.9 / 115.1 MiB (`1.25x`) |
| `nanocode` | — | 106.25s / **92.89s** | 146.59s / **90.64s** | 8.82s / **806ms** | 99.71s / **166ms** | 627.3 / 1289.9 MiB (`2.06x`; `nanocode-sim` **1.00x**) |
| `alloy-core` | 79 | 7.97s / **7.08s** | 7.73s / **7.13s** | 1.21s / 1.45s | 7.97s / **3ms** | 8.9 / **4.2 MiB** (`0.47x`) |
| `alloy` | 481 | 22.52s / **16.60s** | 50.16s / **27.10s** (`1.85x`) | 1.18s / **878ms** | 22.51s / **7ms** | 4.2 / **2.2 MiB** (`0.52x`) |
| `foundry` | 982 | 107.58s / **75.96s** | 152.70s / **111.17s** | 2.57s / **546ms** | 107.78s / **11ms** | 144.6 / **141.7 MiB** (`0.98x`) |
| `tempo` | 1,070 | 165.56s / **106.21s** | 149.19s / **130.26s** | 2.86s / **511ms** | 171.93s / **13ms** | 143.9 / **126.3 MiB** (`0.88x`) |
| `reth` | — | blocked (host LLVM 23) | — | — | — | Both arms need `LLVM_SYS_231_PREFIX` for `evm2-jit-llvm v1.0.0` |
| **North-Star** | — | **`<=5s` nanocode** | **`<=12s` nanocode** | **`<15-25ms` body** | **`<50ms` CAS** | **`<=0.75x` LLVM** |

### Generated-Code Release Runtime (`nanorust-bench runtime`, `0a18f7e`, median of 3 runs)

Both arms (LLVM `-O3` and nanorust `0a18f7e`) measured together in the same
run on the same box and commit. All **6/6** specs ran and matched LLVM `-O3`
stdout FNV-1a hash (`hash_match = yes`). 6-spec geomean: **`1.076x`**
(`harnesslang` `1.08x -> 1.06x`; `nanoversion` `1.07x -> 1.06x`; 5/6 specs
`<= 1.10x`). Target: **`<= 0.85x` geomean** (`<= 0.95x` worst-case spec;
intermediate gate `<= 1.00x`).

| Repo | Spec | LLVM `-O3` | nanorust `0a18f7e` | nanorust / LLVM | `<= 1.10x` | Hash match |
| --- | --- | ---: | ---: | ---: | --- | --- |
| `harnesslang` | `hl sim --target cloudflare --seeds 0..200 examples/agent.hl` | 1227.8 ms | **1296.0 ms** | **1.06x** | PASS | yes |
| `nanograde` | `nanograde-sim --seeds 64` | 3654.3 ms | **3824.5 ms** | **1.05x** | PASS | yes |
| `nanoversion` | `nanoversion-sim --seeds 0..32` | 17982.2 ms | **19028.3 ms** | **1.06x** | PASS | yes |
| `nanocode` | `nanocode-sim --seeds 0..16` | 961.1 ms | **1189.2 ms** | **1.24x** | FAIL | yes |
| `nanocode` | `nanocode-sim --scenario turns --seeds 0..16` | 15.9 ms | **16.9 ms** | **1.07x** | PASS | yes |
| `nanocode` | `nanocode-sim --scenario executor --seeds 0..16` | 2993.1 ms | **2993.9 ms** | **1.00x** | PASS | yes |

### JIT Microbenchmarks (`nanorust-jit bench`, `dd36597`)

| Benchmark | Measured (`dd36597`) | Detail |
| --- | ---: | --- |
| Template throughput (x86_64 / aarch64) | **350.8 MB/s** / **576.7 MB/s** | `6.72x` up from `52.2 MB/s` on x86_64 |
| Cold lazy start (200 fns) | **298.2 us** | `TEST_BENCH_COLD`; `TEST_BENCH_CLI` `1.49 ms` cold / `0.59 ms` unchanged / `1.40 ms` 1-test-edited |
| Live hot-patch (100 patches) | **0.2 us** p50 | `BENCH_HOTPATCH` |
| In-memory ELF `.o` loader (200 fns) | **152.53x** faster than `cc` | `BENCH_ELF_LOAD` |

## Architecture Principles

1. **Std-only workspace:** zero third-party crate dependencies (only `crates/rustc_codegen_nanorust` links `rustc_private`).
2. **Deterministic output:** every byte of emitted objects, linked binaries, and cache artifacts is independent of thread count, scheduling order, wall clock, and checkout path.
3. **Static allocation & arena reuse:** pre-allocate and reuse scratch buffers, flat dense tables, and fixed arenas across functions, blocks, and passes instead of per-instruction/per-block heap churn.
4. **Simulation-first verification:** `bin/nanorust-sim` is the sole test suite; every bug class carries an armed canary that must fail differential checks when enabled.
5. **Measure on head:** every performance change reports before/after wall-clock numbers measured on the same rows and build against current head and the arithmetic speed-of-light bound.

## Verification & Benchmarking Commands

- Full repo check: `scripts/check` (format, clippy `-D warnings`, release build, `nanorust-sim` sweep, and canaries).
- Corpus build benchmark: `target/release/nanorust-bench build --corpus bench/corpus.txt --corpus-root /home/ubuntu/corpus --jobs 32 --markdown`
- Corpus runtime benchmark: `target/release/nanorust-bench runtime --corpus bench/corpus.txt --corpus-root /home/ubuntu/corpus --jobs 32 --runs 3`
- Component bounds: `target/release/nanorust-bench backend --ir <dir>`
