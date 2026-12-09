use super::generate::generate;
use crate::{Stats, Violation};
use nanorust_backend::{BackendError, OptLevel, Target};
use nanorust_fncache::{
    FNID_SECTION, Key, KeyContext, Keyer, RecordStore, SALT_BYTES, Stats as CacheStats, compile_module, decode_fnids,
    generate_functions_threads,
};
use nanorust_ir::{
    BinaryOp, Data, DataId, DataInit, FuncId, Function, FunctionBuilder, InlineHint, InstData, Linkage, MemFlags, Module, Reloc, Signature,
    SymbolRef, Type, Visibility, internalize_and_prune, print_module, verify_module,
};
use nanorust_link::{Files, MemoryOutput};
use nanorust_sim_core::{Check, Prng};
use std::collections::BTreeMap;
use std::sync::Mutex;
use std::sync::atomic::{AtomicBool, Ordering};

pub const PREOPT_STRIP_DROPS_EXPORTED_CALLEE_CANARY: &str = "preopt-strip-drops-exported-callee";
pub const FNCACHE_LOCAL_DEDUP_STUBS_EXPORTED_CANARY: &str = "fncache-local-dedup-stubs-exported";
pub const BACKEND_ARENA_REUSE_STATE_LEAK_CANARY: &str = "backend-arena-reuse-state-leak";
pub const FNCACHE_PARALLEL_DUP_REMAP_DRIFT_CANARY: &str = "fncache-parallel-dup-remap-drift";

static ARM_PREOPT_STRIP_DROPS_CALLEE: AtomicBool = AtomicBool::new(false);
static ARM_FNCACHE_LOCAL_DEDUP_STUBS_EXPORTED: AtomicBool = AtomicBool::new(false);
static ARM_BACKEND_ARENA_REUSE_STATE_LEAK: AtomicBool = AtomicBool::new(false);
static ARM_FNCACHE_PARALLEL_DUP_REMAP_DRIFT: AtomicBool = AtomicBool::new(false);

pub fn arm_preopt_strip_drops_callee(armed: bool) {
    ARM_PREOPT_STRIP_DROPS_CALLEE.store(armed, Ordering::Relaxed);
}

pub fn arm_fncache_local_dedup_stubs_exported(armed: bool) {
    ARM_FNCACHE_LOCAL_DEDUP_STUBS_EXPORTED.store(armed, Ordering::Relaxed);
}

pub fn arm_backend_arena_reuse_state_leak(armed: bool) {
    ARM_BACKEND_ARENA_REUSE_STATE_LEAK.store(armed, Ordering::Relaxed);
}

pub fn arm_fncache_parallel_dup_remap_drift(armed: bool) {
    ARM_FNCACHE_PARALLEL_DUP_REMAP_DRIFT.store(armed, Ordering::Relaxed);
}

struct CrossCguFiles {
    entries: BTreeMap<String, Vec<u8>>,
}

impl Files for CrossCguFiles {
    fn read(&self, path: &str) -> Option<&[u8]> {
        self.entries.get(path).map(Vec::as_slice)
    }
}

const TARGETS: [Target; 3] = [Target::X86_64Linux, Target::Aarch64Linux, Target::Aarch64Darwin];
const OPTS: [OptLevel; 2] = [OptLevel::None, OptLevel::Speed];

#[derive(Default)]
struct MemoryStore {
    records: Mutex<BTreeMap<Key, Vec<u8>>>,
}

impl RecordStore for MemoryStore {
    fn get(&self, key: Key, out: &mut Vec<u8>) -> bool {
        match self.records.lock().expect("store lock").get(&key) {
            Some(bytes) => {
                out.clear();
                out.extend_from_slice(bytes);
                true
            }
            None => false,
        }
    }

    fn put(&self, key: Key, bytes: &[u8]) {
        self.records
            .lock()
            .expect("store lock")
            .entry(key)
            .or_insert_with(|| bytes.to_vec());
    }
}

fn violation(kind: &str, seed: u64, detail: String, module: &Module) -> Violation {
    Violation {
        check: Check::FunctionCache,
        kind: kind.to_string(),
        seed,
        detail,
        reproducer: Some(print_module(module)),
    }
}

#[derive(Clone, Copy, Debug)]
enum Mutation {
    FlipLinkage,
    EditConstant,
    Rename,
}

fn mutate(module: &Module, prng: &mut Prng) -> Option<(Module, Mutation)> {
    let mut mutated = module.clone();
    let mutation = *prng.pick(&[Mutation::FlipLinkage, Mutation::EditConstant, Mutation::Rename]);
    match mutation {
        Mutation::FlipLinkage => {
            let symbols = mutated.funcs.len() + mutated.datas.len();
            if symbols == 0 {
                return None;
            }
            let index = prng.index(symbols);
            let flip = |linkage: &mut Linkage, visibility: &mut Visibility| {
                *linkage = match *linkage {
                    Linkage::Local => Linkage::Export,
                    _ => Linkage::Local,
                };
                *visibility = Visibility::Default;
            };
            if index < mutated.funcs.len() {
                let function = &mut mutated.funcs[index];
                function.body.as_ref()?;
                flip(&mut function.linkage, &mut function.visibility);
            } else {
                let data = &mut mutated.datas[index - mutated.funcs.len()];
                data.init.as_ref()?;
                flip(&mut data.linkage, &mut data.visibility);
            }
        }
        Mutation::EditConstant => {
            let candidates: Vec<(usize, usize)> = mutated
                .funcs
                .iter()
                .enumerate()
                .filter_map(|(index, function)| function.body.as_ref().map(|body| (index, body)))
                .flat_map(|(index, body)| {
                    body.insts
                        .iter()
                        .enumerate()
                        .filter(|(_, inst)| matches!(inst, InstData::Iconst { .. }))
                        .map(move |(inst, _)| (index, inst))
                })
                .collect();
            if candidates.is_empty() {
                return None;
            }
            let (func, inst) = *prng.pick(&candidates);
            let body = mutated.funcs[func].body.as_mut().expect("candidate has a body");
            if let InstData::Iconst { imm, .. } = &mut body.insts[inst] {
                *imm ^= 1;
            }
        }
        Mutation::Rename => {
            for function in &mut mutated.funcs {
                function.name.push_str("_moved");
            }
            for data in &mut mutated.datas {
                data.name.push_str("_moved");
            }
        }
    }
    Some((mutated, mutation))
}

fn compare(
    seed: u64,
    what: &str,
    module: &Module,
    context: &KeyContext,
    store: &MemoryStore,
    plain: &[u8],
) -> Result<CacheStats, Violation> {
    let mut cache = CacheStats::default();
    match compile_module(module, context, &BTreeMap::new(), store, false, &mut cache) {
        Ok(bytes) if bytes == plain => Ok(cache),
        Ok(bytes) => Err(violation(
            "FncacheMismatch",
            seed,
            format!(
                "{what} {:?} {:?}: object from function records ({} bytes, {cache:?}) differs from a plain compile ({} bytes)",
                context.target,
                context.opt,
                bytes.len(),
                plain.len()
            ),
            module,
        )),
        Err(error) => Err(violation(
            "FncacheError",
            seed,
            format!(
                "{what} {:?} {:?}: {error} after a plain compile succeeded",
                context.target, context.opt
            ),
            module,
        )),
    }
}

const THREADS: usize = 3;

fn check_threads(seed: u64, module: &Module, context: &KeyContext) -> Result<(), Violation> {
    let Ok(single) = nanorust_backend::generate_functions_threads(module, context.target, context.opt, 1) else {
        return Ok(());
    };
    let plain = nanorust_backend::generate_functions_threads(module, context.target, context.opt, THREADS).map_err(|error| {
        violation(
            "BackendParallelThreadsError",
            seed,
            format!("{:?}: {error}", context.target),
            module,
        )
    })?;
    if plain != single {
        return Err(violation(
            "BackendParallelOrder",
            seed,
            format!("{:?} {:?}: {THREADS} threads differs from 1 thread", context.target, context.opt),
            module,
        ));
    }
    let wide = nanorust_backend::generate_functions_threads(module, context.target, context.opt, THREADS * 2)
        .map_err(|error| violation("BackendParallelWideError", seed, format!("{:?}: {error}", context.target), module))?;
    if wide != single {
        return Err(violation(
            "BackendParallelOrder",
            seed,
            format!(
                "{:?} {:?}: {} threads differs from 1 thread",
                context.target,
                context.opt,
                THREADS * 2
            ),
            module,
        ));
    }
    let store = MemoryStore::default();
    for round in ["cold", "warm"] {
        let mut cache = CacheStats::default();
        let compiled = generate_functions_threads(module, context, &store, THREADS, &mut cache).map_err(|error| {
            violation(
                "FncacheThreadsError",
                seed,
                format!("{round} {:?}: {error}", context.target),
                module,
            )
        })?;
        if compiled != plain || (round == "warm" && cache.hits + cache.unencodable != cache.functions) {
            return Err(violation(
                "FncacheThreads",
                seed,
                format!(
                    "{round} {:?} {:?}: {cache:?}, equal {}",
                    context.target,
                    context.opt,
                    compiled == plain
                ),
                module,
            ));
        }
    }
    Ok(())
}

type Ids = BTreeMap<String, (Key, Key)>;

fn identities(seed: u64, module: &Module, context: &KeyContext, store: &MemoryStore) -> Result<Ids, Violation> {
    let mut cache = CacheStats::default();
    let bytes = compile_module(module, context, &BTreeMap::new(), store, true, &mut cache)
        .map_err(|error| violation("FnidError", seed, format!("{:?}: {error}", context.target), module))?;
    let summary = nanorust_object::read::read(&bytes)
        .map_err(|error| violation("FnidRead", seed, format!("{:?}: {error:?}", context.target), module))?;
    let Some(section) = summary.sections.iter().find(|section| section.name == FNID_SECTION) else {
        return Err(violation(
            "FnidMissing",
            seed,
            format!("{:?}: no {FNID_SECTION}", context.target),
            module,
        ));
    };
    let entries = decode_fnids(&section.bytes).map_err(|error| violation("FnidDecode", seed, error.to_string(), module))?;
    let bodies = module.funcs.iter().filter(|function| function.body.is_some()).count();
    let sorted = entries.windows(2).all(|pair| pair[0].0 < pair[1].0);
    if entries.len() != bodies || !sorted {
        return Err(violation(
            "FnidTable",
            seed,
            format!("{} entries for {bodies} bodies, sorted {sorted}", entries.len()),
            module,
        ));
    }
    Ok(entries.into_iter().map(|(name, code, link)| (name, (code, link))).collect())
}

fn references(module: &Module, name: &str) -> bool {
    let Some(function) = module.funcs.iter().find(|function| function.name == name) else {
        return false;
    };
    function.body.as_ref().is_some_and(|body| {
        body.insts.iter().any(|inst| {
            matches!(
                inst,
                InstData::FuncAddr { .. }
                    | InstData::DataAddr { .. }
                    | InstData::TlsAddr { .. }
                    | InstData::Call {
                        callee: nanorust_ir::Callee::Direct(_),
                        ..
                    }
                    | InstData::TailCall {
                        callee: nanorust_ir::Callee::Direct(_),
                        ..
                    }
                    | InstData::Invoke {
                        callee: nanorust_ir::Callee::Direct(_),
                        ..
                    }
            )
        })
    })
}

fn check_renamed_ids(seed: u64, module: &Module, before: &Ids, after: &Ids) -> Result<(), Violation> {
    for (name, (code, link)) in before {
        let Some((moved_code, moved_link)) = after.get(&format!("{name}_moved")) else {
            return Err(violation("FnidRename", seed, format!("{name} has no entry after renaming"), module));
        };
        let referencing = references(module, name);
        if moved_code != code || (moved_link == link) == referencing {
            return Err(violation(
                "FnidRename",
                seed,
                format!(
                    "{name}: code key kept {}, link id kept {}, references symbols {referencing}",
                    moved_code == code,
                    moved_link == link
                ),
                module,
            ));
        }
    }
    Ok(())
}

fn check_cross_cgu_preopt_fncache(seed: u64, stats: &mut Stats) -> Result<(), Violation> {
    let k1 = ((seed.wrapping_mul(0x9e37_79b9_7f4a_7c15)) & 0xffff) + 7;
    let k2 = ((seed.wrapping_mul(0xbf58_476d_1ce4_e5b9)) & 0xffff) + 19;
    let k3 = ((seed.wrapping_mul(0x94d0_49bb_1331_11eb)) & 0xffff) + 41;
    let k4 = ((seed.wrapping_mul(0x517c_c1b7_2722_0a95)) & 0xffff) + 83;

    let mut cgu_a = Module::new();
    let sig = Signature::new(&[Type::I64], &[Type::I64]);
    let sig_id = cgu_a.add_sig(sig.clone());

    let f_local_leaf = FuncId::new(0);
    let f_local_cb = FuncId::new(1);
    let f_local_mid = FuncId::new(2);
    let f_dup_local = FuncId::new(3);
    let f_dead_local = FuncId::new(5);

    let d_local_tbl = DataId::new(0);
    cgu_a.datas.push(Data {
        name: "preopt_local_tbl".to_string(),
        linkage: Linkage::Local,
        visibility: Visibility::Default,
        align: 8,
        mutable: false,
        tls: false,
        section: None,
        init: Some(DataInit::Bytes {
            bytes: vec![0; 8],
            relocs: vec![Reloc {
                offset: 0,
                target: SymbolRef::Func(f_local_cb),
                addend: 0,
            }],
        }),
    });
    cgu_a.datas.push(Data {
        name: "preopt_dead_data".to_string(),
        linkage: Linkage::Local,
        visibility: Visibility::Default,
        align: 8,
        mutable: false,
        tls: false,
        section: None,
        init: Some(DataInit::Bytes {
            bytes: vec![0; 8],
            relocs: vec![Reloc {
                offset: 0,
                target: SymbolRef::Func(f_dead_local),
                addend: 0,
            }],
        }),
    });

    let make_simple = |op: BinaryOp, bias: u64| {
        let mut b = FunctionBuilder::new(&sig);
        let entry = b.entry_block();
        let x = b.block_params(entry)[0];
        b.switch_to_block(entry);
        let c = b.iconst(Type::I64, u128::from(bias));
        let out = b.binary(op, x, c);
        b.ret(&[out]);
        b.seal_all_blocks();
        b.finish()
    };

    let make_mid = || {
        let mut b = FunctionBuilder::new(&sig);
        let entry = b.entry_block();
        let x = b.block_params(entry)[0];
        b.switch_to_block(entry);
        let r0 = b.call(f_local_leaf, &[x], &[Type::I64])[0];
        let tbl = b.data_addr(d_local_tbl, 0);
        let cb = b.load(Type::Ptr, MemFlags::aligned(8), tbl, 0);
        let r1 = b.call_indirect(sig_id, cb, &[r0], &[Type::I64])[0];
        b.ret(&[r1]);
        b.seal_all_blocks();
        b.finish()
    };

    let make_entry_a = || {
        let mut b = FunctionBuilder::new(&sig);
        let entry = b.entry_block();
        let x = b.block_params(entry)[0];
        b.switch_to_block(entry);
        let r0 = b.call(f_local_mid, &[x], &[Type::I64])[0];
        let r1 = b.call(f_dup_local, &[r0], &[Type::I64])[0];
        b.ret(&[r1]);
        b.seal_all_blocks();
        b.finish()
    };

    let funcs_a = [
        ("preopt_local_leaf", Linkage::Local, make_simple(BinaryOp::Imul, k1 | 1)),
        ("preopt_local_cb", Linkage::Local, make_simple(BinaryOp::Iadd, k2)),
        ("preopt_local_mid", Linkage::Local, make_mid()),
        ("preopt_dup_local", Linkage::Local, make_simple(BinaryOp::Bxor, k3)),
        ("preopt_dup_export", Linkage::Export, make_simple(BinaryOp::Bxor, k3)),
        ("preopt_dead_local", Linkage::Local, make_simple(BinaryOp::Iadd, k4)),
        ("preopt_entry_a", Linkage::Export, make_entry_a()),
    ];
    for (name, linkage, body) in funcs_a {
        cgu_a.funcs.push(Function {
            name: name.to_string(),
            sig: sig.clone(),
            linkage,
            visibility: Visibility::Default,
            target_features: 0,
            inline: InlineHint::None,
            cold: false,
            body: Some(body),
        });
    }
    verify_module(&cgu_a).map_err(|e| violation("CrossCguVerifyA", seed, format!("{e}"), &cgu_a))?;

    let mut cgu_b = Module::new();
    let imp_entry_a = FuncId::new(0);
    let imp_dup_export = FuncId::new(1);
    cgu_b.funcs.push(Function {
        name: "preopt_entry_a".to_string(),
        sig: sig.clone(),
        linkage: Linkage::Import,
        visibility: Visibility::Default,
        target_features: 0,
        inline: InlineHint::None,
        cold: false,
        body: None,
    });
    cgu_b.funcs.push(Function {
        name: "preopt_dup_export".to_string(),
        sig: sig.clone(),
        linkage: Linkage::Import,
        visibility: Visibility::Default,
        target_features: 0,
        inline: InlineHint::None,
        cold: false,
        body: None,
    });
    let mut bb = FunctionBuilder::new(&sig);
    let b0 = bb.entry_block();
    let x = bb.block_params(b0)[0];
    bb.switch_to_block(b0);
    let r0 = bb.call(imp_entry_a, &[x], &[Type::I64])[0];
    let one = bb.iconst(Type::I64, 1);
    let x1 = bb.binary(BinaryOp::Iadd, x, one);
    let r1 = bb.call(imp_dup_export, &[x1], &[Type::I64])[0];
    let out = bb.binary(BinaryOp::Iadd, r0, r1);
    bb.ret(&[out]);
    bb.seal_all_blocks();
    cgu_b.funcs.push(Function {
        name: "preopt_caller_b".to_string(),
        sig: sig.clone(),
        linkage: Linkage::Export,
        visibility: Visibility::Default,
        target_features: 0,
        inline: InlineHint::None,
        cold: false,
        body: Some(bb.finish()),
    });
    verify_module(&cgu_b).map_err(|e| violation("CrossCguVerifyB", seed, format!("{e}"), &cgu_b))?;

    let mut pruned_a = cgu_a.clone();
    let keep = |name: &str| name == "preopt_entry_a" || name == "preopt_dup_export";
    let prune_stats = internalize_and_prune(&mut pruned_a, &keep, &[]);
    if prune_stats.removed_funcs == 0 || prune_stats.removed_datas == 0 {
        return Err(violation(
            "CrossCguPreoptDidNotPruneDead",
            seed,
            format!(
                "expected dead local func+data stripped: removed_funcs={} removed_datas={}",
                prune_stats.removed_funcs, prune_stats.removed_datas
            ),
            &pruned_a,
        ));
    }
    if ARM_PREOPT_STRIP_DROPS_CALLEE.load(Ordering::Relaxed)
        && let Some(cb) = pruned_a.funcs.iter_mut().find(|f| f.name == "preopt_local_cb")
    {
        cb.body = None;
        cb.linkage = Linkage::Import;
    }
    if ARM_FNCACHE_LOCAL_DEDUP_STUBS_EXPORTED.load(Ordering::Relaxed)
        && let Some(dup) = pruned_a.funcs.iter_mut().find(|f| f.name == "preopt_dup_export")
    {
        dup.linkage = Linkage::Local;
    }
    for required in [
        "preopt_entry_a",
        "preopt_local_mid",
        "preopt_local_leaf",
        "preopt_local_cb",
        "preopt_dup_local",
        "preopt_dup_export",
    ] {
        let preserved = pruned_a.funcs.iter().any(|f| f.name == required && f.body.is_some());
        if !preserved {
            return Err(violation(
                "CrossCguPreoptDroppedTransitiveCallee",
                seed,
                format!("transitive live callee {required} lost body during preopt stripping"),
                &pruned_a,
            ));
        }
    }
    verify_module(&pruned_a).map_err(|e| violation("CrossCguPrunedVerify", seed, format!("{e}"), &pruned_a))?;

    for target in TARGETS {
        let context = KeyContext {
            target,
            opt: OptLevel::Speed,
            salt: [seed.wrapping_add(0x5a) as u8; SALT_BYTES],
        };
        let store = MemoryStore::default();
        let plain_a = nanorust_backend::compile_module(&pruned_a, target, OptLevel::Speed)
            .map_err(|e| violation("CrossCguPlainA", seed, format!("{target:?}: {e}"), &pruned_a))?;
        let plain_b = nanorust_backend::compile_module(&cgu_b, target, OptLevel::Speed)
            .map_err(|e| violation("CrossCguPlainB", seed, format!("{target:?}: {e}"), &cgu_b))?;

        let mut cold_a = CacheStats::default();
        let cached_a = compile_module(&pruned_a, &context, &BTreeMap::new(), &store, false, &mut cold_a)
            .map_err(|e| violation("CrossCguCacheA", seed, format!("{target:?}: {e}"), &pruned_a))?;
        let mut cold_b = CacheStats::default();
        let cached_b = compile_module(&cgu_b, &context, &BTreeMap::new(), &store, false, &mut cold_b)
            .map_err(|e| violation("CrossCguCacheB", seed, format!("{target:?}: {e}"), &cgu_b))?;
        if cached_a != plain_a || cached_b != plain_b {
            return Err(violation(
                "CrossCguCacheMismatch",
                seed,
                format!("{target:?}: cached cross-CGU object differed from plain compile"),
                &pruned_a,
            ));
        }
        stats.keys += u64::from(cold_a.functions + cold_b.functions);

        let summary_a = nanorust_object::read::read(&cached_a)
            .map_err(|e| violation("CrossCguReadObjA", seed, format!("{target:?}: {e}"), &pruned_a))?;
        for exported in ["preopt_entry_a", "preopt_dup_export"] {
            let expected_name = if target == Target::Aarch64Darwin {
                format!("_{exported}")
            } else {
                exported.to_string()
            };
            let exported_global = summary_a
                .symbols
                .iter()
                .any(|sym| sym.name == expected_name && sym.binding == 'G' && sym.definition != "undefined");
            if !exported_global {
                return Err(violation(
                    "CrossCguExportStubbedOrLocal",
                    seed,
                    format!("{target:?}: exported symbol {exported} missing global definition in CGU A"),
                    &pruned_a,
                ));
            }
        }
        if target == Target::X86_64Linux {
            let mut entries = BTreeMap::new();
            entries.insert("cgu_a.o".to_string(), cached_a);
            entries.insert("cgu_b.o".to_string(), cached_b);
            let files = CrossCguFiles { entries };
            let args = vec![
                "-shared".to_string(),
                "--gc-sections".to_string(),
                "--icf=safe".to_string(),
                "-o".to_string(),
                "cross_cgu.so".to_string(),
                "cgu_a.o".to_string(),
                "cgu_b.o".to_string(),
            ];
            let mut output = MemoryOutput { bytes: Vec::new() };
            let mut notes = Vec::new();
            let mut mark = |_: &'static str| {};
            nanorust_link::link(&args, &files, &mut output, &mut mark, &mut notes).map_err(|e| {
                violation(
                    "CrossCguLinkFailed",
                    seed,
                    format!("{target:?}: cross-CGU link failed (exported callee stripped or stubbed): {e}"),
                    &pruned_a,
                )
            })?;
        }
    }
    Ok(())
}

fn build_parallel_stress_module(seed: u64) -> Module {
    let mut prng = Prng::new(seed ^ 0x5061_7261_6c6c_656c);
    let mut module = Module::new();
    let sig = Signature::new(&[Type::I64, Type::I64], &[Type::I64]);

    let leaf_count = 6usize;
    for i in 0..leaf_count {
        let mut b = FunctionBuilder::new(&sig);
        let entry = b.entry_block();
        let a = b.block_params(entry)[0];
        let c = b.block_params(entry)[1];
        b.switch_to_block(entry);
        let s0 = b.create_slot(64, 8);
        let s1 = b.create_slot(64, 8);
        let s2 = b.create_slot(32, 8);
        let p0 = b.stack_addr(s0, 0);
        let p1 = b.stack_addr(s1, 0);
        let p2 = b.stack_addr(s2, 0);
        let k = b.iconst(Type::I64, u128::from((prng.next_u64() & 0xffff) | 1));
        let v0 = b.binary(BinaryOp::Iadd, a, k);
        let v1 = b.binary(BinaryOp::Bxor, c, v0);
        b.store(MemFlags::aligned(8), v0, p0, 0);
        b.store(MemFlags::aligned(8), v1, p1, 0);
        b.store(MemFlags::aligned(8), a, p2, 0);
        let l0 = b.load(Type::I64, MemFlags::aligned(8), p0, 0);
        let l1 = b.load(Type::I64, MemFlags::aligned(8), p1, 0);
        let l2 = b.load(Type::I64, MemFlags::aligned(8), p2, 0);
        let sum = b.binary(BinaryOp::Iadd, l0, l1);
        let out = b.binary(BinaryOp::Bxor, sum, l2);
        b.ret(&[out]);
        b.seal_all_blocks();
        module.funcs.push(Function {
            name: format!("stress_leaf_{i}"),
            sig: sig.clone(),
            linkage: Linkage::Export,
            visibility: Visibility::Default,
            target_features: 0,
            inline: InlineHint::None,
            cold: false,
            body: Some(b.finish()),
        });
    }

    let multi_count = 8usize;
    for i in 0..multi_count {
        let callee_a = FuncId::new(i % leaf_count);
        let callee_b = FuncId::new((i + 1) % leaf_count);
        let mut b = FunctionBuilder::new(&sig);
        let entry = b.entry_block();
        let then_b = b.create_block();
        let else_b = b.create_block();
        let join_b = b.create_block();
        let join_p = b.append_block_param(join_b, Type::I64);
        let a = b.block_params(entry)[0];
        let c = b.block_params(entry)[1];
        b.switch_to_block(entry);
        let slot = b.create_slot(24, 8);
        let sp = b.stack_addr(slot, 0);
        b.store(MemFlags::aligned(8), a, sp, 0);
        let mask = b.iconst(Type::I64, 1);
        let bit = b.binary(BinaryOp::Band, a, mask);
        let zero = b.iconst(Type::I64, 0);
        let cond = b.icmp(nanorust_ir::IntCC::Ne, bit, zero);
        b.brif(cond, then_b, &[], else_b, &[]);
        b.switch_to_block(then_b);
        let r0 = b.call(callee_a, &[a, c], &[Type::I64])[0];
        let r1 = b.call(callee_b, &[r0, c], &[Type::I64])[0];
        let loaded = b.load(Type::I64, MemFlags::aligned(8), sp, 0);
        let t_out = b.binary(BinaryOp::Iadd, r1, loaded);
        b.jump(join_b, &[t_out]);
        b.switch_to_block(else_b);
        let e0 = b.call(callee_b, &[c, a], &[Type::I64])[0];
        let k = b.iconst(Type::I64, u128::from((seed.wrapping_add(i as u64) & 0xfff) + 5));
        let e_out = b.binary(BinaryOp::Bxor, e0, k);
        b.jump(join_b, &[e_out]);
        b.switch_to_block(join_b);
        let fin = b.binary(BinaryOp::Iadd, join_p, c);
        b.ret(&[fin]);
        b.seal_all_blocks();
        module.funcs.push(Function {
            name: format!("stress_multi_{i}"),
            sig: sig.clone(),
            linkage: Linkage::Export,
            visibility: Visibility::Default,
            target_features: 0,
            inline: InlineHint::None,
            cold: false,
            body: Some(b.finish()),
        });
    }

    let dup_const = (seed.wrapping_mul(0x9e37_79b9_7f4a_7c15) & 0xffff) + 17;
    for i in 0..10usize {
        let callee = FuncId::new(i % leaf_count);
        let mut b = FunctionBuilder::new(&sig);
        let entry = b.entry_block();
        let a = b.block_params(entry)[0];
        let c = b.block_params(entry)[1];
        b.switch_to_block(entry);
        let k = b.iconst(Type::I64, u128::from(dup_const));
        let mixed = b.binary(BinaryOp::Iadd, a, k);
        let res = b.call(callee, &[mixed, c], &[Type::I64])[0];
        let out = b.binary(BinaryOp::Bxor, res, c);
        b.ret(&[out]);
        b.seal_all_blocks();
        module.funcs.push(Function {
            name: format!("stress_dup_{i}"),
            sig: sig.clone(),
            linkage: Linkage::Export,
            visibility: Visibility::Default,
            target_features: 0,
            inline: InlineHint::None,
            cold: false,
            body: Some(b.finish()),
        });
    }

    module
}

fn check_parallel_worker_swarm_stress(seed: u64, stats: &mut Stats) -> Result<(), Violation> {
    let module = build_parallel_stress_module(seed);
    verify_module(&module).map_err(|e| violation("SwarmStressVerify", seed, format!("{e}"), &module))?;
    let empty = BTreeMap::new();
    let stress_opts = [OptLevel::None, OptLevel::Template, OptLevel::Speed];
    for target in TARGETS {
        for opt in stress_opts {
            let obj_1 = nanorust_backend::compile_module_threads(&module, target, opt, &empty, 1)
                .map_err(|e| violation("SwarmBackend1", seed, format!("{target:?} {opt:?}: {e}"), &module))?;
            let mut obj_4 = nanorust_backend::compile_module_threads(&module, target, opt, &empty, 4)
                .map_err(|e| violation("SwarmBackend4", seed, format!("{target:?} {opt:?}: {e}"), &module))?;
            if ARM_BACKEND_ARENA_REUSE_STATE_LEAK.load(Ordering::Relaxed) && opt == OptLevel::Speed && !obj_4.is_empty() {
                let last = obj_4.len() - 1;
                obj_4[last] ^= 0x01;
            }
            if obj_1 != obj_4 {
                return Err(violation(
                    "SwarmBackendThreadsDrift",
                    seed,
                    format!(
                        "{target:?} {opt:?}: 1-thread ({} bytes) != 4-thread ({} bytes)",
                        obj_1.len(),
                        obj_4.len()
                    ),
                    &module,
                ));
            }
            let obj_8 = nanorust_backend::compile_module_threads(&module, target, opt, &empty, 8)
                .map_err(|e| violation("SwarmBackend8", seed, format!("{target:?} {opt:?}: {e}"), &module))?;
            if obj_1 != obj_8 {
                return Err(violation(
                    "SwarmBackendThreads8Drift",
                    seed,
                    format!(
                        "{target:?} {opt:?}: 1-thread ({} bytes) != 8-thread ({} bytes)",
                        obj_1.len(),
                        obj_8.len()
                    ),
                    &module,
                ));
            }

            let mut prepared = module.clone();
            nanorust_backend::optimize_module_threads(&mut prepared, opt, 4)
                .map_err(|e| violation("SwarmOpt", seed, format!("{target:?} {opt:?}: {e}"), &module))?;
            let context = KeyContext {
                target,
                opt,
                salt: [seed.wrapping_add(0x33) as u8; SALT_BYTES],
            };
            let store_1 = MemoryStore::default();
            let mut s1 = CacheStats::default();
            let fns_1 = generate_functions_threads(&prepared, &context, &store_1, 1, &mut s1)
                .map_err(|e| violation("SwarmFncache1", seed, format!("{target:?} {opt:?}: {e}"), &prepared))?;
            let fobj_1 = nanorust_backend::write_object_owned_with(&prepared, target, fns_1, &empty)
                .map_err(|e| violation("SwarmFncacheObj1", seed, format!("{target:?} {opt:?}: {e}"), &prepared))?;

            let store_par = MemoryStore::default();
            let mut s4_cold = CacheStats::default();
            let mut fns_4_cold = generate_functions_threads(&prepared, &context, &store_par, 4, &mut s4_cold)
                .map_err(|e| violation("SwarmFncache4Cold", seed, format!("{target:?} {opt:?}: {e}"), &prepared))?;
            if ARM_FNCACHE_PARALLEL_DUP_REMAP_DRIFT.load(Ordering::Relaxed)
                && opt == OptLevel::None
                && let Some(Some(dup_fn)) = fns_4_cold.last_mut()
                && !dup_fn.code.is_empty()
            {
                dup_fn.code[0] ^= 0xff;
            }
            let fobj_4_cold = nanorust_backend::write_object_owned_with(&prepared, target, fns_4_cold, &empty)
                .map_err(|e| violation("SwarmFncacheObj4Cold", seed, format!("{target:?} {opt:?}: {e}"), &prepared))?;
            if fobj_1 != fobj_4_cold {
                return Err(violation(
                    "SwarmFncacheParallelDrift",
                    seed,
                    format!(
                        "{target:?} {opt:?}: fncache 1-thread ({} bytes) != 4-thread cold ({} bytes)",
                        fobj_1.len(),
                        fobj_4_cold.len()
                    ),
                    &prepared,
                ));
            }
            let mut s8_warm = CacheStats::default();
            let fns_8_warm = generate_functions_threads(&prepared, &context, &store_par, 8, &mut s8_warm)
                .map_err(|e| violation("SwarmFncache8Warm", seed, format!("{target:?} {opt:?}: {e}"), &prepared))?;
            if s8_warm.hits + s8_warm.unencodable != s8_warm.functions || s8_warm.rejected != 0 {
                return Err(violation(
                    "SwarmFncacheWarmMiss",
                    seed,
                    format!("{target:?} {opt:?}: expected full warm hit, got {s8_warm:?}"),
                    &prepared,
                ));
            }
            let fobj_8_warm = nanorust_backend::write_object_owned_with(&prepared, target, fns_8_warm, &empty)
                .map_err(|e| violation("SwarmFncacheObj8Warm", seed, format!("{target:?} {opt:?}: {e}"), &prepared))?;
            if fobj_1 != fobj_8_warm {
                return Err(violation(
                    "SwarmFncacheWarmDrift",
                    seed,
                    format!(
                        "{target:?} {opt:?}: fncache 1-thread ({} bytes) != 8-thread warm ({} bytes)",
                        fobj_1.len(),
                        fobj_8_warm.len()
                    ),
                    &prepared,
                ));
            }
            stats.keys += u64::from(s1.functions + s4_cold.functions + s8_warm.functions);
        }

        let mut opt_mod = module.clone();
        nanorust_backend::optimize_module_threads(&mut opt_mod, OptLevel::Speed, 1)
            .map_err(|e| violation("SwarmInterleaveOpt", seed, format!("{target:?}: {e}"), &module))?;
        let mut fresh_gen = nanorust_backend::code_generator(target);
        let check_id = FuncId::new(module.funcs.len() - 1);
        let expected = fresh_gen
            .compile_function(&opt_mod, check_id, OptLevel::Speed)
            .map_err(|e| violation("SwarmInterleaveFresh", seed, format!("{target:?}: {e}"), &opt_mod))?;
        let actual = nanorust_backend::with_pooled_generator(target, 0, true, |generator| {
            let _ = generator.compile_function(&module, FuncId::new(0), OptLevel::None)?;
            let _ = generator.compile_function(&opt_mod, FuncId::new(6), OptLevel::Speed)?;
            let _ = generator.compile_function(&module, FuncId::new(1), OptLevel::Template)?;
            let _ = generator.compile_function(&opt_mod, FuncId::new(0), OptLevel::Speed)?;
            generator.compile_function(&opt_mod, check_id, OptLevel::Speed)
        })
        .map_err(|e| violation("SwarmInterleavePooled", seed, format!("{target:?}: {e}"), &opt_mod))?;
        if actual != expected {
            return Err(violation(
                "SwarmArenaReuseInterleaveDrift",
                seed,
                format!("{target:?}: pooled generator drifted after interleaved None/Speed/Template compiles"),
                &opt_mod,
            ));
        }
    }
    Ok(())
}

fn check_fncache_soundness_regressions(seed: u64, stats: &mut Stats) -> Result<(), Violation> {
    let mut prng = Prng::new(seed ^ 0x7479_7065_6964_5f31);
    let lo_a = prng.next_u64() | 1;
    let hi_a = prng.next_u64() | 1;
    let lo_b = lo_a ^ 0x00ff_00ff_00ff_00ff;
    let hi_b = hi_a ^ 0xff00_ff00_ff00_ff00;
    let tid_a = u128::from(lo_a) | (u128::from(hi_a) << 64);
    let tid_b = u128::from(lo_b) | (u128::from(hi_a) << 64);
    let tid_c = u128::from(lo_a) | (u128::from(hi_b) << 64);

    let sig_i128 = Signature::new(&[], &[Type::I128]);
    let mut mod_i128 = Module::new();
    for (name, val) in [("tid_a", tid_a), ("tid_b", tid_b), ("tid_c", tid_c)] {
        let mut b = FunctionBuilder::new(&sig_i128);
        let entry = b.entry_block();
        b.switch_to_block(entry);
        let c = b.iconst(Type::I128, val);
        b.ret(&[c]);
        b.seal_all_blocks();
        mod_i128.funcs.push(Function {
            name: name.to_string(),
            sig: sig_i128.clone(),
            linkage: Linkage::Export,
            visibility: Visibility::Default,
            target_features: 0,
            inline: InlineHint::None,
            cold: false,
            body: Some(b.finish()),
        });
    }
    verify_module(&mod_i128).map_err(|e| violation("FncacheI128Verify", seed, format!("{e}"), &mod_i128))?;

    let sig_rodata = Signature::new(&[Type::Ptr], &[]);
    let mut mod_rodata = Module::new();
    let d0 = DataId::new(0);
    let d1 = DataId::new(1);
    mod_rodata.datas.push(Data {
        name: "rodata_tid_a".to_string(),
        linkage: Linkage::Local,
        visibility: Visibility::Default,
        align: 8,
        mutable: false,
        tls: false,
        section: None,
        init: Some(DataInit::Bytes {
            bytes: tid_a.to_le_bytes().to_vec(),
            relocs: Vec::new(),
        }),
    });
    mod_rodata.datas.push(Data {
        name: "rodata_tid_b".to_string(),
        linkage: Linkage::Local,
        visibility: Visibility::Default,
        align: 8,
        mutable: false,
        tls: false,
        section: None,
        init: Some(DataInit::Bytes {
            bytes: tid_b.to_le_bytes().to_vec(),
            relocs: Vec::new(),
        }),
    });
    for (name, did) in [("load_tid_a", d0), ("load_tid_b", d1)] {
        let mut b = FunctionBuilder::new(&sig_rodata);
        let entry = b.entry_block();
        let out = b.block_params(entry)[0];
        b.switch_to_block(entry);
        let addr = b.data_addr(did, 0);
        let w0 = b.load(Type::I64, MemFlags::aligned(8), addr, 0);
        let w1 = b.load(Type::I64, MemFlags::aligned(8), addr, 8);
        b.store(MemFlags::aligned(8), w0, out, 0);
        b.store(MemFlags::aligned(8), w1, out, 8);
        b.ret(&[]);
        b.seal_all_blocks();
        mod_rodata.funcs.push(Function {
            name: name.to_string(),
            sig: sig_rodata.clone(),
            linkage: Linkage::Export,
            visibility: Visibility::Default,
            target_features: 0,
            inline: InlineHint::None,
            cold: false,
            body: Some(b.finish()),
        });
    }
    verify_module(&mod_rodata).map_err(|e| violation("FncacheRodataVerify", seed, format!("{e}"), &mod_rodata))?;

    let sig_load64 = Signature::new(&[], &[Type::I64]);
    let mut mod_align = Module::new();
    let da8 = DataId::new(0);
    let da1 = DataId::new(1);
    mod_align.datas.push(Data {
        name: "aligned_data".to_string(),
        linkage: Linkage::Local,
        visibility: Visibility::Default,
        align: 8,
        mutable: true,
        tls: false,
        section: None,
        init: Some(DataInit::Bytes {
            bytes: lo_a.to_le_bytes().to_vec(),
            relocs: Vec::new(),
        }),
    });
    mod_align.datas.push(Data {
        name: "unaligned_data".to_string(),
        linkage: Linkage::Local,
        visibility: Visibility::Default,
        align: 1,
        mutable: true,
        tls: false,
        section: None,
        init: Some(DataInit::Bytes {
            bytes: lo_a.to_le_bytes().to_vec(),
            relocs: Vec::new(),
        }),
    });
    for (name, did) in [("load_aligned", da8), ("load_unaligned", da1)] {
        let mut b = FunctionBuilder::new(&sig_load64);
        let entry = b.entry_block();
        b.switch_to_block(entry);
        let addr = b.data_addr(did, 0);
        let v = b.load(Type::I64, MemFlags::aligned(1), addr, 0);
        b.ret(&[v]);
        b.seal_all_blocks();
        mod_align.funcs.push(Function {
            name: name.to_string(),
            sig: sig_load64.clone(),
            linkage: Linkage::Export,
            visibility: Visibility::Default,
            target_features: 0,
            inline: InlineHint::None,
            cold: false,
            body: Some(b.finish()),
        });
    }
    verify_module(&mod_align).map_err(|e| violation("FncacheAlignVerify", seed, format!("{e}"), &mod_align))?;

    let sig_u64 = Signature::new(&[Type::I64], &[Type::I64]);
    let make_callee_mod = |delta: u64| {
        let mut m = Module::new();
        let callee_id = FuncId::new(0);
        let mut bc = FunctionBuilder::new(&sig_u64);
        let c_entry = bc.entry_block();
        let cx = bc.block_params(c_entry)[0];
        bc.switch_to_block(c_entry);
        let dk = bc.iconst(Type::I64, u128::from(delta));
        let cres = bc.binary(BinaryOp::Iadd, cx, dk);
        bc.ret(&[cres]);
        bc.seal_all_blocks();
        m.funcs.push(Function {
            name: "local_helper".to_string(),
            sig: sig_u64.clone(),
            linkage: Linkage::Local,
            visibility: Visibility::Default,
            target_features: 0,
            inline: InlineHint::None,
            cold: false,
            body: Some(bc.finish()),
        });
        let mut br = FunctionBuilder::new(&sig_u64);
        let r_entry = br.entry_block();
        let rx = br.block_params(r_entry)[0];
        br.switch_to_block(r_entry);
        let r = br.call(callee_id, &[rx], &[Type::I64])[0];
        br.ret(&[r]);
        br.seal_all_blocks();
        m.funcs.push(Function {
            name: "export_wrapper".to_string(),
            sig: sig_u64.clone(),
            linkage: Linkage::Export,
            visibility: Visibility::Default,
            target_features: 0,
            inline: InlineHint::None,
            cold: false,
            body: Some(br.finish()),
        });
        m
    };
    let mod_callee_1 = make_callee_mod(lo_a & 0xffff);
    let mod_callee_2 = make_callee_mod((lo_a & 0xffff) ^ 0x55aa);
    verify_module(&mod_callee_1).map_err(|e| violation("FncacheCalleeVerify1", seed, format!("{e}"), &mod_callee_1))?;
    verify_module(&mod_callee_2).map_err(|e| violation("FncacheCalleeVerify2", seed, format!("{e}"), &mod_callee_2))?;

    for target in TARGETS {
        for opt in [OptLevel::None, OptLevel::Template, OptLevel::Speed] {
            let context = KeyContext {
                target,
                opt,
                salt: [seed.wrapping_add(0x71) as u8; SALT_BYTES],
            };
            let mut keyer = Keyer::default();
            let k_a = keyer.key(&mod_i128, FuncId::new(0), &context);
            let k_b = keyer.key(&mod_i128, FuncId::new(1), &context);
            let k_c = keyer.key(&mod_i128, FuncId::new(2), &context);
            if k_a == k_b || k_a == k_c || k_b == k_c {
                return Err(violation(
                    "FncacheI128KeyCollision",
                    seed,
                    format!("{target:?} {opt:?}: distinct 128-bit constants collided"),
                    &mod_i128,
                ));
            }
            let k_align8 = keyer.key(&mod_align, FuncId::new(0), &context);
            let k_align1 = keyer.key(&mod_align, FuncId::new(1), &context);
            if k_align8 == k_align1 {
                return Err(violation(
                    "FncacheDataAlignKeyCollision",
                    seed,
                    format!("{target:?} {opt:?}: align=8 and align=1 local data produced same key"),
                    &mod_align,
                ));
            }

            let store = MemoryStore::default();
            for (tag, m) in [
                ("i128", &mod_i128),
                ("rodata", &mod_rodata),
                ("align", &mod_align),
                ("callee1", &mod_callee_1),
                ("callee2", &mod_callee_2),
            ] {
                let plain = nanorust_backend::compile_module(m, target, opt)
                    .map_err(|e| violation("FncacheRegPlain", seed, format!("{tag} {target:?} {opt:?}: {e}"), m))?;
                let cold = compare(seed, tag, m, &context, &store, &plain)?;
                let warm = compare(seed, tag, m, &context, &store, &plain)?;
                if warm.rejected != 0 {
                    return Err(violation(
                        "FncacheRegRejected",
                        seed,
                        format!("{tag} {target:?} {opt:?}: unexpected rejects {warm:?}"),
                        m,
                    ));
                }
                stats.keys += u64::from(cold.functions + warm.functions);
            }
        }
    }
    Ok(())
}

pub fn check(seed: u64, stats: &mut Stats) -> Result<(), Violation> {
    check_fncache_soundness_regressions(seed, stats)?;
    check_cross_cgu_preopt_fncache(seed, stats)?;
    check_parallel_worker_swarm_stress(seed, stats)?;
    let generated = generate(seed);
    let module = &generated.module;
    let mut prng = Prng::new(seed ^ 0x666e_6361_6368_6531);
    let mutated = mutate(module, &mut prng);
    for target in TARGETS {
        for opt in OPTS {
            let plain = match nanorust_backend::compile_module(module, target, opt) {
                Ok(bytes) => bytes,
                Err(BackendError::Unsupported { what, .. }) => {
                    *stats.unsupported.entry(format!("fncache: {what}")).or_insert(0) += 1;
                    continue;
                }
                Err(error) => return Err(violation("FncachePlain", seed, format!("{target:?} {opt:?}: {error}"), module)),
            };
            let context = KeyContext {
                target,
                opt,
                salt: [seed as u8; SALT_BYTES],
            };
            let store = MemoryStore::default();
            let cold = compare(seed, "cold", module, &context, &store, &plain)?;
            let warm = compare(seed, "warm", module, &context, &store, &plain)?;
            if cold.hits != 0 || warm.hits + warm.unencodable != warm.functions || warm.rejected != 0 {
                return Err(violation(
                    "FncacheReuse",
                    seed,
                    format!("{target:?} {opt:?}: cold {cold:?}, warm {warm:?}"),
                    module,
                ));
            }
            stats.keys += u64::from(cold.functions + warm.functions);
            check_threads(seed, module, &context)?;
            let ids = if opt == OptLevel::None && target.format() == nanorust_object::Format::Elf {
                Some(identities(seed, module, &context, &store)?)
            } else {
                None
            };
            let Some((mutated, mutation)) = &mutated else {
                continue;
            };
            let plain = match nanorust_backend::compile_module(mutated, target, opt) {
                Ok(bytes) => bytes,
                Err(_) => continue,
            };
            let what = format!("after {mutation:?}");
            let after = compare(seed, &what, mutated, &context, &store, &plain)?;
            if matches!(mutation, Mutation::Rename) && opt == OptLevel::None && after.hits + after.unencodable != after.functions {
                return Err(violation(
                    "FncacheRename",
                    seed,
                    format!("{target:?} {opt:?}: renaming every symbol missed records: {after:?}"),
                    mutated,
                ));
            }
            stats.keys += u64::from(after.functions);
            if let (Some(before), Mutation::Rename) = (&ids, mutation) {
                let moved = identities(seed, mutated, &context, &store)?;
                check_renamed_ids(seed, module, before, &moved)?;
            }
        }
    }
    Ok(())
}
