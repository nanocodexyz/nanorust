use std::hash::{Hash, Hasher};

use nanorust_backend::{CodeTarget, CompiledFunction, ObjectRelocKind as RelocKind, OptLevel, Target};
use nanorust_fncache::{Key, StreamDigest, decode, encode, link_id};
use std::collections::BTreeMap;
use std::sync::Arc;

use nanorust_backend::Precompiled;
use nanorust_ir::{
    AbiParam, CallConv, Data, DataId, DataInit, FuncId, Linkage, Module, ParamKind, Reloc, Signature, SymbolRef, Type, Visibility,
};
use rustc_data_structures::fx::{FxHashMap, FxHashSet};
use rustc_hir::def_id::{CrateNum, DefId};
use rustc_middle::ty::{self, ConstKind, GenericArgKind, Instance, Ty, TyCtxt, TyKind};
use rustc_session::config::Lto;

use crate::lower::R;
use crate::module::{FnAttrSummary, ModuleCx};

const MONO_MAGIC: u32 = u32::from_le_bytes(*b"NRMC");
const MONO_VERSION: u32 = 5;
const MONO_KEY_DOMAIN: &[u8] = b"NRMPv6";
const MONO_IR_MAGIC: u32 = u32::from_le_bytes(*b"NRMI");
const MONO_IR_VERSION: u32 = 4;
const MONO_IR_DOMAIN: &[u8] = b"NRMIv4";
pub const MONO_IR_LOCAL_PREFIX: &str = ".Lmi.";
const MONO_IR_RECORD_BYTES_MAX: usize = 512 * 1024;
const MONO_IR_DATAS_MAX: usize = 128;
const MONO_IR_DATA_BYTES_MAX: usize = 128 * 1024;
const MONO_IR_MIN_INSTS: usize = 8;
pub const MONO_FLAG_NEVER_INLINABLE: u8 = 0x01;
const IR_FLAG_LOCAL: u8 = 0x01;

pub fn ir_key_from_mono(key: Key) -> Key {
    let mut digest = StreamDigest::new();
    digest.write(MONO_IR_DOMAIN);
    digest.u64(key.0[0]);
    digest.u64(key.0[1]);
    digest.finish_key()
}

static IR_CACHE_POPULATED: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);

pub fn mark_store_populated() {
    IR_CACHE_POPULATED.store(true, std::sync::atomic::Ordering::Relaxed);
}

pub fn ir_store_has_entries(cfg: &MonoConfig) -> bool {
    IR_CACHE_POPULATED.load(std::sync::atomic::Ordering::Relaxed) || cfg.store.has_disk_entries()
}

pub fn should_record_ir(module: &Module, func_id: FuncId) -> bool {
    module.funcs[func_id.index()]
        .body
        .as_ref()
        .is_some_and(|body| body.insts.len() >= MONO_IR_MIN_INSTS)
}
pub const MONO_LOCAL_PREFIX: &str = ".Lmc.";
const ADDR_MODE_GOT: u8 = 1;
const ADDR_MODE_LOCAL: u8 = 2;
const REF_FLAG_EXT_INST: u8 = 0x40;
const REF_FLAG_LOCAL_INST: u8 = 0x80;

pub fn v0_crate_suffix(crate_name: &str, stable_crate_id: u64) -> Option<String> {
    if !crate_name.is_ascii() || crate_name.is_empty() {
        return None;
    }
    let mut out = String::with_capacity(24 + crate_name.len());
    out.push('C');
    if stable_crate_id != 0 {
        out.push('s');
        let x = stable_crate_id - 1;
        if x != 0 {
            const ALPHA: &[u8; 62] = b"0123456789abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ";
            let mut val = x - 1;
            let mut buf = [0u8; 16];
            let mut len = 0;
            loop {
                buf[len] = ALPHA[(val % 62) as usize];
                len += 1;
                val /= 62;
                if val == 0 {
                    break;
                }
            }
            for i in (0..len).rev() {
                out.push(buf[i] as char);
            }
        }
        out.push('_');
    }
    use std::fmt::Write;
    let _ = write!(out, "{}", crate_name.len());
    if crate_name.starts_with(|c: char| c == '_' || c.is_ascii_digit()) {
        out.push('_');
    }
    out.push_str(crate_name);
    Some(out)
}

fn extract_v0_crate_suffix(name: &str) -> Option<&str> {
    if !name.starts_with("_R") {
        return None;
    }
    let bytes = name.as_bytes();
    let mut pos = bytes.len();
    while pos > 2 {
        pos -= 1;
        if bytes[pos] != b'C' {
            continue;
        }
        let mut cur = pos + 1;
        if cur >= bytes.len() {
            continue;
        }
        if bytes[cur] == b's' {
            cur += 1;
            while cur < bytes.len() && bytes[cur].is_ascii_alphanumeric() {
                cur += 1;
            }
            if cur >= bytes.len() || bytes[cur] != b'_' {
                continue;
            }
            cur += 1;
        }
        let digit_start = cur;
        let mut ident_len: usize = 0;
        while cur < bytes.len() && bytes[cur].is_ascii_digit() {
            ident_len = ident_len.checked_mul(10)?.checked_add((bytes[cur] - b'0') as usize)?;
            cur += 1;
        }
        if cur == digit_start || ident_len == 0 {
            continue;
        }
        if cur < bytes.len() && bytes[cur] == b'_' && bytes.len() - (cur + 1) == ident_len {
            let ident = &bytes[cur + 1..];
            if ident.first().is_some_and(|&b| b == b'_' || b.is_ascii_digit()) {
                return Some(&name[pos..]);
            }
        }
        if bytes.len() - cur == ident_len {
            return Some(&name[pos..]);
        }
    }
    None
}
const MONO_RECORD_BYTES_MAX: usize = 512 * 1024;
const MONO_LOCAL_DATAS_MAX: usize = 128;
const MONO_LOCAL_DATA_BYTES_MAX: usize = 256 * 1024;
const MONO_LOCAL_TOTAL_BYTES_MAX: usize = 256 * 1024;
const MONO_MAX_DEPTH: usize = 16;
const MONO_LOCAL_DEPTH_MAX: usize = 8;

const REF_SELF_FUNC: u8 = 0;
const REF_FUNC_IMPORT: u8 = 1;
const REF_DATA_IMPORT: u8 = 2;
const REF_LOCAL_DATA: u8 = 3;

const INIT_ZEROS: u8 = 0;
const INIT_BYTES: u8 = 1;

pub struct MonoHit {
    pub func: FuncId,
    pub code: CompiledFunction,
    pub code_key: Key,
    pub link_key: Key,
}

pub struct MonoCrateInfo {
    pub opt_speed: bool,
    pub ir_only: bool,
    pub ir_enabled: bool,
    pub prefix: [u64; 2],
    pub local_crate_suffix: Option<String>,
    pub linked_crate_suffixes: FxHashSet<String>,
    pub crate_defined_exports: Option<FxHashSet<String>>,
    pub crate_hashes: FxHashMap<CrateNum, u128>,
}

pub struct MonoConfig {
    pub store: crate::fncache::DirStore,
    pub crate_info: Arc<MonoCrateInfo>,
    pub cgu_local_or_hidden: Option<Arc<FxHashSet<String>>>,
}

pub fn crate_info<'tcx>(
    tcx: TyCtxt<'tcx>,
    target: Target,
    opt: OptLevel,
    shared: Option<&crate::module::SharedQueryCache<'tcx>>,
) -> Option<Arc<MonoCrateInfo>> {
    let opt_speed = opt.is_optimized();
    if !opt_speed && !crate::env_flag("NANORUST_FNCACHE_O0") {
        return None;
    }
    let ir_only = !matches!(tcx.sess.lto(), Lto::No | Lto::ThinLocal) || crate::driver::embed_ir_for_session(tcx);
    let ir_enabled = std::env::var("NANORUST_MONO_IR").as_deref() != Ok("0");
    if ir_only && !ir_enabled {
        return None;
    }
    if crate::lower::verify_ir_enabled() || crate::gate::active() {
        return None;
    }
    if tcx.lang_items().iter().any(|(_, def)| def.is_local()) {
        return None;
    }
    static DISABLED: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    let disabled = *DISABLED.get_or_init(|| {
        std::env::var("NANORUST_MONO_PRELOWER").is_ok_and(|value| value == "0")
            || std::env::var("NANORUST_DUMP_IR").is_ok()
            || std::env::var("NANORUST_LOWER_ONLY").is_ok()
            || std::env::var("NANORUST_IR_ONLY").is_ok()
            || std::env::var("NANORUST_CANARY").is_ok()
            || std::env::var("NANORUST_FRONT").is_ok()
            || std::env::var("NANORUST_SURVEY").is_ok()
    });
    if disabled {
        return None;
    }
    let (_, salt) = crate::fncache::open_mono_store()?;
    let mut prefix_digest = StreamDigest::new();
    prefix_digest.write(MONO_KEY_DOMAIN);
    prefix_digest.write(&salt);
    (target as u8).hash(&mut prefix_digest);
    (opt as u8).hash(&mut prefix_digest);
    tcx.sess.overflow_checks().hash(&mut prefix_digest);
    tcx.sess.opts.debug_assertions.hash(&mut prefix_digest);
    tcx.sess.ub_checks().hash(&mut prefix_digest);
    std::mem::discriminant(&tcx.sess.panic_strategy()).hash(&mut prefix_digest);
    std::mem::discriminant(&tcx.sess.relocation_model()).hash(&mut prefix_digest);
    tcx.sess.code_model().map(|m| std::mem::discriminant(&m)).hash(&mut prefix_digest);
    std::mem::discriminant(&tcx.sess.tls_model()).hash(&mut prefix_digest);
    tcx.sess.must_emit_unwind_tables().hash(&mut prefix_digest);
    tcx.sess.opts.cg.force_frame_pointers.hash(&mut prefix_digest);
    tcx.sess.opts.cg.symbol_mangling_version.hash(&mut prefix_digest);
    tcx.sess.opts.cg.no_redzone.hash(&mut prefix_digest);
    tcx.sess.opts.cg.target_cpu.hash(&mut prefix_digest);
    tcx.sess.opts.cg.target_feature.hash(&mut prefix_digest);
    std::mem::discriminant(&tcx.sess.opts.debuginfo).hash(&mut prefix_digest);
    tcx.sess.opts.unstable_opts.sanitizer.bits().hash(&mut prefix_digest);
    tcx.sess.target.llvm_target.hash(&mut prefix_digest);
    tcx.sess.target.cpu.hash(&mut prefix_digest);
    let prefix = prefix_digest.finish_key().0;
    let is_v0 = matches!(
        tcx.sess.opts.cg.symbol_mangling_version,
        Some(rustc_session::config::SymbolManglingVersion::V0) | None
    );
    let local_crate_suffix = is_v0
        .then(|| {
            v0_crate_suffix(
                tcx.crate_name(rustc_hir::def_id::LOCAL_CRATE).as_str(),
                tcx.stable_crate_id(rustc_hir::def_id::LOCAL_CRATE).as_u64(),
            )
        })
        .flatten();
    let mut linked_crate_suffixes = FxHashSet::default();
    let crates = tcx.crates(());
    let mut crate_hashes = FxHashMap::with_capacity_and_hasher(crates.len(), Default::default());
    for &cnum in crates {
        crate_hashes.insert(cnum, tcx.crate_hash(cnum).as_u128());
        if is_v0 && let Some(sfx) = v0_crate_suffix(tcx.crate_name(cnum).as_str(), tcx.stable_crate_id(cnum).as_u64()) {
            linked_crate_suffixes.insert(sfx);
        }
    }
    let crate_defined_exports = if !tcx.dep_graph.is_fully_enabled()
        && let Some(ref sfx) = local_crate_suffix
    {
        let collect_cgu = |cgu: &rustc_middle::mono::CodegenUnit<'tcx>| {
            let mut local_exports: Vec<&'tcx str> = Vec::new();
            for (&item, data) in cgu.items() {
                if !matches!(crate::module::map_linkage(data.linkage, data.visibility), Ok((Linkage::Local, _))) {
                    match item {
                        rustc_middle::mono::MonoItem::Fn(instance) => {
                            let name = tcx.symbol_name(instance).name;
                            if let Some(s) = shared {
                                s.symbols.insert(instance, (name, rustc_middle::dep_graph::DepNodeIndex::ZERO));
                            }
                            if name.ends_with(sfx.as_str()) {
                                local_exports.push(name);
                            }
                        }
                        rustc_middle::mono::MonoItem::Static(def_id) => {
                            let inst = Instance::mono(tcx, def_id);
                            let name = tcx.symbol_name(inst).name;
                            if let Some(s) = shared {
                                s.symbols.insert(inst, (name, rustc_middle::dep_graph::DepNodeIndex::ZERO));
                            }
                            if name.ends_with(sfx.as_str()) {
                                local_exports.push(name);
                            }
                        }
                        rustc_middle::mono::MonoItem::GlobalAsm(_) => {}
                    }
                }
                if let rustc_middle::mono::MonoItem::Static(def_id) = item {
                    for &(alias_def_id, alias_linkage, alias_visibility) in &tcx.codegen_fn_attrs(def_id).foreign_item_symbol_aliases {
                        if !matches!(crate::module::map_linkage(alias_linkage, alias_visibility), Ok((Linkage::Local, _))) {
                            let inst = Instance::mono(tcx, alias_def_id);
                            let name = tcx.symbol_name(inst).name;
                            if let Some(s) = shared {
                                s.symbols.insert(inst, (name, rustc_middle::dep_graph::DepNodeIndex::ZERO));
                            }
                            if name.ends_with(sfx.as_str()) {
                                local_exports.push(name);
                            }
                        }
                    }
                }
            }
            local_exports
        };
        let partitions = tcx.collect_and_partition_mono_items(());
        let per_cgu: Vec<Vec<&'tcx str>> = partitions.codegen_units.iter().map(collect_cgu).collect();
        let total: usize = per_cgu.iter().map(Vec::len).sum();
        let mut exports = FxHashSet::with_capacity_and_hasher(total, Default::default());
        for names in per_cgu {
            for name in names {
                exports.insert(name.to_owned());
            }
        }
        Some(exports)
    } else {
        None
    };
    Some(Arc::new(MonoCrateInfo {
        opt_speed,
        ir_only,
        ir_enabled,
        prefix,
        local_crate_suffix,
        linked_crate_suffixes,
        crate_defined_exports,
        crate_hashes,
    }))
}

pub fn mono_key<'tcx>(
    mcx: &ModuleCx<'tcx>,
    instance: Instance<'tcx>,
    summary: FnAttrSummary,
    linkage: Linkage,
    visibility: Visibility,
    info: &MonoCrateInfo,
) -> Option<Key> {
    if summary.naked {
        return None;
    }
    let def_id = instance.def_id();
    if def_id.is_local() {
        return None;
    }
    let mut digest = StreamDigest::new();
    info.prefix[0].hash(&mut digest);
    info.prefix[1].hash(&mut digest);
    (mcx.base_features | summary.features).hash(&mut digest);
    summary.cold.hash(&mut digest);
    if !info.ir_only {
        let self_local = linkage == Linkage::Local || visibility == Visibility::Hidden;
        self_local.hash(&mut digest);
    }
    hash_instance_def(mcx, &info.crate_hashes, instance, &mut digest)?;
    (instance.args.len() as u32).hash(&mut digest);
    for arg in instance.args.iter() {
        hash_generic_arg(mcx, &info.crate_hashes, arg, &mut digest, 0)?;
    }
    Some(digest.finish_key())
}

fn hash_def_id<'tcx>(mcx: &ModuleCx<'tcx>, crate_hashes: &FxHashMap<CrateNum, u128>, def_id: DefId, sink: &mut StreamDigest) -> Option<()> {
    if def_id.is_local() {
        return None;
    }
    let (hi, lo) = mcx.def_path_hash_parts(def_id);
    hi.hash(sink);
    lo.hash(sink);
    let crate_hash = if mcx.incremental {
        mcx.crate_hash_u128(def_id.krate)
    } else {
        crate_hashes
            .get(&def_id.krate)
            .copied()
            .unwrap_or_else(|| mcx.crate_hash_u128(def_id.krate))
    };
    crate_hash.hash(sink);
    Some(())
}

fn hash_instance_def<'tcx>(
    mcx: &ModuleCx<'tcx>,
    crate_hashes: &FxHashMap<CrateNum, u128>,
    instance: Instance<'tcx>,
    sink: &mut StreamDigest,
) -> Option<()> {
    let (code, extra_ty, extra_u32) = crate::export_mir::instance_code(instance);
    code.hash(sink);
    extra_u32.hash(sink);
    hash_def_id(mcx, crate_hashes, instance.def_id(), sink)?;
    match extra_ty {
        Some(ty) => {
            1u8.hash(sink);
            hash_ty(mcx, crate_hashes, ty, sink, 0)
        }
        None => {
            0u8.hash(sink);
            Some(())
        }
    }
}

fn hash_generic_arg<'tcx>(
    mcx: &ModuleCx<'tcx>,
    crate_hashes: &FxHashMap<CrateNum, u128>,
    arg: ty::GenericArg<'tcx>,
    sink: &mut StreamDigest,
    depth: usize,
) -> Option<()> {
    hash_generic_arg_depth(mcx, crate_hashes, arg, sink, depth).map(|_| ())
}

fn hash_generic_arg_depth<'tcx>(
    mcx: &ModuleCx<'tcx>,
    crate_hashes: &FxHashMap<CrateNum, u128>,
    arg: ty::GenericArg<'tcx>,
    sink: &mut StreamDigest,
    depth: usize,
) -> Option<u8> {
    if depth >= MONO_MAX_DEPTH {
        return None;
    }
    match arg.kind() {
        GenericArgKind::Lifetime(_) => {
            0u8.hash(sink);
            Some(0)
        }
        GenericArgKind::Type(ty) => {
            1u8.hash(sink);
            hash_ty_depth(mcx, crate_hashes, ty, sink, depth + 1).map(|d| d.saturating_add(1))
        }
        GenericArgKind::Const(konst) => {
            2u8.hash(sink);
            hash_const_depth(mcx, crate_hashes, konst, sink, depth + 1).map(|d| d.saturating_add(1))
        }
    }
}

fn hash_const_depth<'tcx>(
    mcx: &ModuleCx<'tcx>,
    crate_hashes: &FxHashMap<CrateNum, u128>,
    konst: ty::Const<'tcx>,
    sink: &mut StreamDigest,
    depth: usize,
) -> Option<u8> {
    if depth >= MONO_MAX_DEPTH {
        return None;
    }
    match konst.kind() {
        ConstKind::Value(val) => {
            0u8.hash(sink);
            let d1 = hash_ty_depth(mcx, crate_hashes, val.ty, sink, depth + 1)?;
            let d2 = hash_valtree_depth(mcx, crate_hashes, val.valtree, sink, depth + 1)?;
            Some(d1.max(d2).saturating_add(1))
        }
        _ => None,
    }
}

fn hash_valtree_depth<'tcx>(
    mcx: &ModuleCx<'tcx>,
    crate_hashes: &FxHashMap<CrateNum, u128>,
    tree: ty::ValTree<'tcx>,
    sink: &mut StreamDigest,
    depth: usize,
) -> Option<u8> {
    if depth >= MONO_MAX_DEPTH {
        return None;
    }
    match &*tree {
        ty::ValTreeKind::Leaf(scalar) => {
            0u8.hash(sink);
            scalar.size().bytes().hash(sink);
            scalar.to_bits_unchecked().hash(sink);
            Some(0)
        }
        ty::ValTreeKind::Branch(children) => {
            1u8.hash(sink);
            (children.len() as u32).hash(sink);
            let mut max_d = 0u8;
            for child in children.iter() {
                let d = hash_const_depth(mcx, crate_hashes, child, sink, depth + 1)?;
                max_d = max_d.max(d.saturating_add(1));
            }
            Some(max_d)
        }
    }
}

fn hash_ty<'tcx>(
    mcx: &ModuleCx<'tcx>,
    crate_hashes: &FxHashMap<CrateNum, u128>,
    ty: Ty<'tcx>,
    sink: &mut StreamDigest,
    depth: usize,
) -> Option<()> {
    hash_ty_depth(mcx, crate_hashes, ty, sink, depth).map(|_| ())
}

fn hash_ty_depth<'tcx>(
    mcx: &ModuleCx<'tcx>,
    crate_hashes: &FxHashMap<CrateNum, u128>,
    ty: Ty<'tcx>,
    sink: &mut StreamDigest,
    depth: usize,
) -> Option<u8> {
    if depth >= MONO_MAX_DEPTH {
        return None;
    }
    match *ty.kind() {
        TyKind::Bool => {
            0u8.hash(sink);
            return Some(0);
        }
        TyKind::Char => {
            1u8.hash(sink);
            return Some(0);
        }
        TyKind::Int(int_ty) => {
            2u8.hash(sink);
            int_ty.hash(sink);
            return Some(0);
        }
        TyKind::Uint(uint_ty) => {
            3u8.hash(sink);
            uint_ty.hash(sink);
            return Some(0);
        }
        TyKind::Float(float_ty) => {
            4u8.hash(sink);
            float_ty.hash(sink);
            return Some(0);
        }
        TyKind::Str => {
            5u8.hash(sink);
            return Some(0);
        }
        TyKind::Never => {
            6u8.hash(sink);
            return Some(0);
        }
        _ => {}
    }
    if let Some(cached) = mcx.cached_mono_ty_hash(ty) {
        let (key, sub_depth) = cached?;
        if depth + usize::from(sub_depth) >= MONO_MAX_DEPTH {
            return None;
        }
        sink.u64(key[0]);
        sink.u64(key[1]);
        return Some(sub_depth);
    }
    let mut sub = StreamDigest::new();
    let computed = hash_ty_composite(mcx, crate_hashes, ty, &mut sub, 0);
    let stored = computed.map(|sub_depth| (sub.finish_key().0, sub_depth));
    mcx.store_mono_ty_hash(ty, stored);
    let (key, sub_depth) = stored?;
    if depth + usize::from(sub_depth) >= MONO_MAX_DEPTH {
        return None;
    }
    sink.u64(key[0]);
    sink.u64(key[1]);
    Some(sub_depth)
}

fn hash_ty_composite<'tcx>(
    mcx: &ModuleCx<'tcx>,
    crate_hashes: &FxHashMap<CrateNum, u128>,
    ty: Ty<'tcx>,
    sink: &mut StreamDigest,
    depth: usize,
) -> Option<u8> {
    match *ty.kind() {
        TyKind::Adt(adt, args) => {
            7u8.hash(sink);
            hash_def_id(mcx, crate_hashes, adt.did(), sink)?;
            (args.len() as u32).hash(sink);
            let mut max_d = 0u8;
            for arg in args.iter() {
                let d = hash_generic_arg_depth(mcx, crate_hashes, arg, sink, depth + 1)?;
                max_d = max_d.max(d.saturating_add(1));
            }
            Some(max_d)
        }
        TyKind::Foreign(def_id) => {
            8u8.hash(sink);
            hash_def_id(mcx, crate_hashes, def_id, sink)?;
            Some(0)
        }
        TyKind::Array(elem, len) => {
            9u8.hash(sink);
            let d1 = hash_ty_depth(mcx, crate_hashes, elem, sink, depth + 1)?;
            let d2 = hash_const_depth(mcx, crate_hashes, len, sink, depth + 1)?;
            Some(d1.max(d2).saturating_add(1))
        }
        TyKind::Slice(elem) => {
            10u8.hash(sink);
            hash_ty_depth(mcx, crate_hashes, elem, sink, depth + 1).map(|d| d.saturating_add(1))
        }
        TyKind::RawPtr(inner, mutbl) => {
            11u8.hash(sink);
            mutbl.hash(sink);
            hash_ty_depth(mcx, crate_hashes, inner, sink, depth + 1).map(|d| d.saturating_add(1))
        }
        TyKind::Ref(_, inner, mutbl) => {
            12u8.hash(sink);
            mutbl.hash(sink);
            hash_ty_depth(mcx, crate_hashes, inner, sink, depth + 1).map(|d| d.saturating_add(1))
        }
        TyKind::Tuple(elems) => {
            13u8.hash(sink);
            (elems.len() as u32).hash(sink);
            let mut max_d = 0u8;
            for elem in elems.iter() {
                let d = hash_ty_depth(mcx, crate_hashes, elem, sink, depth + 1)?;
                max_d = max_d.max(d.saturating_add(1));
            }
            Some(max_d)
        }
        TyKind::FnDef(def_id, args) => {
            14u8.hash(sink);
            hash_def_id(mcx, crate_hashes, def_id, sink)?;
            let args = args.skip_binder();
            (args.len() as u32).hash(sink);
            let mut max_d = 0u8;
            for arg in args.iter() {
                let d = hash_generic_arg_depth(mcx, crate_hashes, arg, sink, depth + 1)?;
                max_d = max_d.max(d.saturating_add(1));
            }
            Some(max_d)
        }
        TyKind::FnPtr(sig_tys, header) => {
            15u8.hash(sink);
            header.hash(sink);
            let inputs_and_output = sig_tys.skip_binder().inputs_and_output;
            (inputs_and_output.len() as u32).hash(sink);
            let mut max_d = 0u8;
            for elem in inputs_and_output.iter() {
                let d = hash_ty_depth(mcx, crate_hashes, elem, sink, depth + 1)?;
                max_d = max_d.max(d.saturating_add(1));
            }
            Some(max_d)
        }
        TyKind::Closure(def_id, args) => {
            16u8.hash(sink);
            hash_def_id(mcx, crate_hashes, def_id, sink)?;
            (args.len() as u32).hash(sink);
            let mut max_d = 0u8;
            for arg in args.iter() {
                let d = hash_generic_arg_depth(mcx, crate_hashes, arg, sink, depth + 1)?;
                max_d = max_d.max(d.saturating_add(1));
            }
            Some(max_d)
        }
        TyKind::Coroutine(def_id, args) => {
            17u8.hash(sink);
            hash_def_id(mcx, crate_hashes, def_id, sink)?;
            (args.len() as u32).hash(sink);
            let mut max_d = 0u8;
            for arg in args.iter() {
                let d = hash_generic_arg_depth(mcx, crate_hashes, arg, sink, depth + 1)?;
                max_d = max_d.max(d.saturating_add(1));
            }
            Some(max_d)
        }
        TyKind::Dynamic(preds, _) => {
            18u8.hash(sink);
            (preds.len() as u32).hash(sink);
            let mut max_d = 0u8;
            for pred in preds.iter() {
                match pred.skip_binder() {
                    ty::ExistentialPredicate::Trait(trait_ref) => {
                        0u8.hash(sink);
                        hash_def_id(mcx, crate_hashes, trait_ref.def_id, sink)?;
                        (trait_ref.args.len() as u32).hash(sink);
                        for arg in trait_ref.args.iter() {
                            let d = hash_generic_arg_depth(mcx, crate_hashes, arg, sink, depth + 1)?;
                            max_d = max_d.max(d.saturating_add(1));
                        }
                    }
                    ty::ExistentialPredicate::Projection(proj) => {
                        1u8.hash(sink);
                        hash_def_id(mcx, crate_hashes, proj.def_id, sink)?;
                        (proj.args.len() as u32).hash(sink);
                        for arg in proj.args.iter() {
                            let d = hash_generic_arg_depth(mcx, crate_hashes, arg, sink, depth + 1)?;
                            max_d = max_d.max(d.saturating_add(1));
                        }
                        match proj.term.kind() {
                            ty::TermKind::Ty(term_ty) => {
                                0u8.hash(sink);
                                let d = hash_ty_depth(mcx, crate_hashes, term_ty, sink, depth + 1)?;
                                max_d = max_d.max(d.saturating_add(1));
                            }
                            ty::TermKind::Const(term_const) => {
                                1u8.hash(sink);
                                let d = hash_const_depth(mcx, crate_hashes, term_const, sink, depth + 1)?;
                                max_d = max_d.max(d.saturating_add(1));
                            }
                        }
                    }
                    ty::ExistentialPredicate::AutoTrait(def_id) => {
                        2u8.hash(sink);
                        hash_def_id(mcx, crate_hashes, def_id, sink)?;
                    }
                }
            }
            Some(max_d)
        }
        _ => None,
    }
}

fn push_u32(out: &mut Vec<u8>, value: u32) {
    out.extend_from_slice(&value.to_le_bytes());
}

fn push_u64(out: &mut Vec<u8>, value: u64) {
    out.extend_from_slice(&value.to_le_bytes());
}

fn push_i64(out: &mut Vec<u8>, value: i64) {
    out.extend_from_slice(&value.to_le_bytes());
}

fn push_str(out: &mut Vec<u8>, value: &str) -> bool {
    let Ok(len) = u32::try_from(value.len()) else {
        return false;
    };
    push_u32(out, len);
    out.extend_from_slice(value.as_bytes());
    true
}

fn encode_type(ty: Type) -> u8 {
    match ty {
        Type::I8 => 0,
        Type::I16 => 1,
        Type::I32 => 2,
        Type::I64 => 3,
        Type::I128 => 4,
        Type::F32 => 5,
        Type::F64 => 6,
        Type::Ptr => 7,
        Type::V128 => 8,
    }
}

fn decode_type(tag: u8) -> Option<Type> {
    match tag {
        0 => Some(Type::I8),
        1 => Some(Type::I16),
        2 => Some(Type::I32),
        3 => Some(Type::I64),
        4 => Some(Type::I128),
        5 => Some(Type::F32),
        6 => Some(Type::F64),
        7 => Some(Type::Ptr),
        8 => Some(Type::V128),
        _ => None,
    }
}

fn encode_param(out: &mut Vec<u8>, param: AbiParam) {
    out.push(encode_type(param.ty));
    match param.kind {
        ParamKind::Plain => out.push(0),
        ParamKind::Zext => out.push(1),
        ParamKind::Sext => out.push(2),
        ParamKind::Sret => out.push(3),
        ParamKind::NoAlias { bytes } => {
            out.push(4);
            push_u32(out, bytes);
        }
        ParamKind::Vector => out.push(5),
        ParamKind::ByVal { size, align } => {
            out.push(6);
            push_u32(out, size);
            push_u32(out, align);
        }
    }
}

fn decode_param(cursor: &mut Cursor<'_>) -> Option<AbiParam> {
    let ty = decode_type(cursor.u8()?)?;
    let kind = match cursor.u8()? {
        0 => ParamKind::Plain,
        1 => ParamKind::Zext,
        2 => ParamKind::Sext,
        3 => ParamKind::Sret,
        4 => ParamKind::NoAlias { bytes: cursor.u32()? },
        5 => ParamKind::Vector,
        6 => ParamKind::ByVal {
            size: cursor.u32()?,
            align: cursor.u32()?,
        },
        _ => return None,
    };
    Some(AbiParam { ty, kind })
}

fn encode_sig(out: &mut Vec<u8>, sig: &Signature) -> bool {
    let Ok(params_len) = u32::try_from(sig.params.len()) else {
        return false;
    };
    let Ok(returns_len) = u32::try_from(sig.returns.len()) else {
        return false;
    };
    out.push(match sig.call_conv {
        CallConv::C => 0,
        CallConv::PreserveMost => 1,
        CallConv::PreserveNone => 2,
    });
    match sig.variadic {
        None => push_u32(out, u32::MAX),
        Some(index) => {
            if index == u32::MAX {
                return false;
            }
            push_u32(out, index);
        }
    }
    push_u32(out, params_len);
    for &param in &sig.params {
        encode_param(out, param);
    }
    push_u32(out, returns_len);
    for &ret in &sig.returns {
        encode_param(out, ret);
    }
    true
}

fn decode_sig(cursor: &mut Cursor<'_>) -> Option<Signature> {
    let call_conv = match cursor.u8()? {
        0 => CallConv::C,
        1 => CallConv::PreserveMost,
        2 => CallConv::PreserveNone,
        _ => return None,
    };
    let variadic_raw = cursor.u32()?;
    let variadic = (variadic_raw != u32::MAX).then_some(variadic_raw);
    let params_len = cursor.u32()? as usize;
    if params_len > 256 {
        return None;
    }
    let mut params = Vec::with_capacity(params_len);
    for _ in 0..params_len {
        params.push(decode_param(cursor)?);
    }
    let returns_len = cursor.u32()? as usize;
    if returns_len > 256 {
        return None;
    }
    let mut returns = Vec::with_capacity(returns_len);
    for _ in 0..returns_len {
        returns.push(decode_param(cursor)?);
    }
    Some(Signature {
        call_conv,
        params,
        returns,
        variadic,
    })
}

pub fn reloc_is_got(kind: RelocKind) -> bool {
    reloc_addr_mode(kind) == ADDR_MODE_GOT
}

fn reloc_addr_mode(kind: RelocKind) -> u8 {
    match kind {
        RelocKind::X86GotPcRel | RelocKind::X86GotPcRelX | RelocKind::X86RexGotPcRelX | RelocKind::A64GotPage21 | RelocKind::A64GotLo12 => {
            ADDR_MODE_GOT
        }
        RelocKind::X86Plt32
        | RelocKind::A64Call26
        | RelocKind::A64Jump26
        | RelocKind::Abs64
        | RelocKind::Abs32
        | RelocKind::Abs32Signed
        | RelocKind::X86TlsGd
        | RelocKind::X86TlsLd
        | RelocKind::X86DtpOff32
        | RelocKind::X86GotTpOff
        | RelocKind::X86TpOff32
        | RelocKind::DtpOff64
        | RelocKind::A64TlsLeHi12
        | RelocKind::A64TlsLeLo12Nc => 0,
        _ => ADDR_MODE_LOCAL,
    }
}

enum RefEntry<'a> {
    SelfFunc,
    FuncImport {
        name: &'a str,
        sig: &'a Signature,
        addr_mode: u8,
    },
    DataImport {
        name: &'a str,
        mutable: bool,
        tls: bool,
        align: u32,
        addr_mode: u8,
    },
    LocalData(u32),
}

enum LocalInitSpec<'a> {
    Zeros(u64),
    Bytes { bytes: &'a [u8], relocs: Vec<(u32, u32, i64)> },
}

struct LocalDataSpec<'a> {
    hash: [u8; 16],
    align: u32,
    mutable: bool,
    init: LocalInitSpec<'a>,
}

struct CollectCx<'a> {
    module: &'a Module,
    precompiled: &'a BTreeMap<String, Precompiled>,
    local_crate_suffix: Option<&'a str>,
    self_func: FuncId,
    refs: Vec<RefEntry<'a>>,
    ref_map: FxHashMap<SymbolRef, u32>,
    local_datas: Vec<LocalDataSpec<'a>>,
    local_map: FxHashMap<DataId, u32>,
    visiting: Vec<DataId>,
    total_local_bytes: usize,
}

impl<'a> CollectCx<'a> {
    fn classify_symbol_name(&self, name: &'a str) -> (&'a str, u8) {
        if let Some(sfx) = self.local_crate_suffix
            && name.starts_with("_R")
            && let Some(stem) = name.strip_suffix(sfx)
        {
            return (stem, REF_FLAG_LOCAL_INST);
        }
        if extract_v0_crate_suffix(name).is_some() {
            return (name, REF_FLAG_EXT_INST);
        }
        (name, 0)
    }

    fn intern_symbol(&mut self, symbol: SymbolRef, mode: u8, depth: usize) -> Option<u32> {
        if let Some(&idx) = self.ref_map.get(&symbol) {
            match &mut self.refs[idx as usize] {
                RefEntry::FuncImport { addr_mode, .. } | RefEntry::DataImport { addr_mode, .. } => {
                    *addr_mode |= mode;
                }
                RefEntry::SelfFunc | RefEntry::LocalData(_) => {}
            }
            return Some(idx);
        }
        match symbol {
            SymbolRef::Func(id) => {
                if id == self.self_func {
                    let idx = self.refs.len() as u32;
                    self.refs.push(RefEntry::SelfFunc);
                    self.ref_map.insert(symbol, idx);
                    return Some(idx);
                }
                let func = self.module.func(id);
                if func.name.starts_with('.') || self.precompiled.contains_key(&func.name) {
                    return None;
                }
                let (stored_name, inst_flag) = self.classify_symbol_name(&func.name);
                let idx = self.refs.len() as u32;
                self.refs.push(RefEntry::FuncImport {
                    name: stored_name,
                    sig: &func.sig,
                    addr_mode: mode | inst_flag,
                });
                self.ref_map.insert(symbol, idx);
                Some(idx)
            }
            SymbolRef::Data(id) => {
                let data = self.module.data(id);
                if data.linkage != Linkage::Local {
                    if data.name.starts_with('.') {
                        return None;
                    }
                    let (stored_name, inst_flag) = self.classify_symbol_name(&data.name);
                    let idx = self.refs.len() as u32;
                    self.refs.push(RefEntry::DataImport {
                        name: stored_name,
                        mutable: data.mutable,
                        tls: data.tls,
                        align: data.align,
                        addr_mode: mode | inst_flag,
                    });
                    self.ref_map.insert(symbol, idx);
                    return Some(idx);
                }
                if data.tls || data.section.is_some() || depth >= MONO_LOCAL_DEPTH_MAX {
                    return None;
                }
                if self.visiting.contains(&id) {
                    return None;
                }
                let local_idx = if let Some(&existing) = self.local_map.get(&id) {
                    existing
                } else {
                    if self.local_datas.len() >= MONO_LOCAL_DATAS_MAX {
                        return None;
                    }
                    self.visiting.push(id);
                    let init_spec = match data.init.as_ref()? {
                        DataInit::Zeros(size) => LocalInitSpec::Zeros(*size),
                        DataInit::Alias(_) => {
                            self.visiting.pop();
                            return None;
                        }
                        DataInit::Bytes { bytes, relocs } => {
                            if bytes.len() > MONO_LOCAL_DATA_BYTES_MAX || self.total_local_bytes + bytes.len() > MONO_LOCAL_TOTAL_BYTES_MAX
                            {
                                self.visiting.pop();
                                return None;
                            }
                            self.total_local_bytes += bytes.len();
                            let mut mapped_relocs = Vec::with_capacity(relocs.len());
                            for reloc in relocs {
                                let target_idx = match self.intern_symbol(reloc.target, 0, depth + 1) {
                                    Some(idx) => idx,
                                    None => {
                                        self.visiting.pop();
                                        return None;
                                    }
                                };
                                mapped_relocs.push((reloc.offset, target_idx, reloc.addend));
                            }
                            LocalInitSpec::Bytes {
                                bytes: bytes.as_slice(),
                                relocs: mapped_relocs,
                            }
                        }
                    };
                    self.visiting.pop();
                    let hash = hash_local_data(data.align, data.mutable, &init_spec, &self.refs, &self.local_datas);
                    let local_idx = self.local_datas.len() as u32;
                    self.local_datas.push(LocalDataSpec {
                        hash,
                        align: data.align,
                        mutable: data.mutable,
                        init: init_spec,
                    });
                    self.local_map.insert(id, local_idx);
                    local_idx
                };
                let idx = self.refs.len() as u32;
                self.refs.push(RefEntry::LocalData(local_idx));
                self.ref_map.insert(symbol, idx);
                Some(idx)
            }
        }
    }
}

fn hash_local_data(
    align: u32,
    mutable: bool,
    init: &LocalInitSpec<'_>,
    refs: &[RefEntry<'_>],
    local_datas: &[LocalDataSpec<'_>],
) -> [u8; 16] {
    let mut digest = StreamDigest::new();
    digest.write(b"NRMLD1");
    align.hash(&mut digest);
    mutable.hash(&mut digest);
    match init {
        LocalInitSpec::Zeros(size) => {
            0u8.hash(&mut digest);
            size.hash(&mut digest);
        }
        LocalInitSpec::Bytes { bytes, relocs } => {
            1u8.hash(&mut digest);
            (bytes.len() as u64).hash(&mut digest);
            digest.write(bytes);
            (relocs.len() as u32).hash(&mut digest);
            for &(offset, target_idx, addend) in relocs {
                offset.hash(&mut digest);
                addend.hash(&mut digest);
                match &refs[target_idx as usize] {
                    RefEntry::SelfFunc => 0u8.hash(&mut digest),
                    RefEntry::FuncImport { name, .. } => {
                        1u8.hash(&mut digest);
                        name.hash(&mut digest);
                    }
                    RefEntry::DataImport { name, .. } => {
                        2u8.hash(&mut digest);
                        name.hash(&mut digest);
                    }
                    RefEntry::LocalData(local_idx) => {
                        3u8.hash(&mut digest);
                        digest.write(&local_datas[*local_idx as usize].hash);
                    }
                }
            }
        }
    }
    digest.finish_key().to_bytes()
}

#[allow(clippy::too_many_arguments)]
#[derive(Default)]
pub struct MonoEncodeScratch {
    ref_map: FxHashMap<SymbolRef, u32>,
    local_map: FxHashMap<DataId, u32>,
    visiting: Vec<DataId>,
    inner: Vec<u8>,
}

#[allow(clippy::too_many_arguments)]
pub fn encode_record_with_scratch(
    module: &Module,
    precompiled: &BTreeMap<String, Precompiled>,
    local_crate_suffix: Option<&str>,
    func_id: FuncId,
    key: Key,
    code_key: Key,
    record_flags: u8,
    compiled: &CompiledFunction,
    scratch: &mut MonoEncodeScratch,
) -> Option<Vec<u8>> {
    scratch.ref_map.clear();
    scratch.local_map.clear();
    scratch.visiting.clear();
    scratch.inner.clear();
    let mut cx = CollectCx {
        module,
        precompiled,
        local_crate_suffix,
        self_func: func_id,
        refs: Vec::new(),
        ref_map: std::mem::take(&mut scratch.ref_map),
        local_datas: Vec::new(),
        local_map: std::mem::take(&mut scratch.local_map),
        visiting: std::mem::take(&mut scratch.visiting),
        total_local_bytes: 0,
    };
    let mut collect_ok = true;
    if let Some(CodeTarget::Symbol(symbol)) = &compiled.personality
        && cx.intern_symbol(*symbol, 0, 0).is_none()
    {
        collect_ok = false;
    }
    if collect_ok {
        for reloc in &compiled.relocs {
            if let CodeTarget::Symbol(symbol) = &reloc.target
                && cx.intern_symbol(*symbol, reloc_addr_mode(reloc.kind), 0).is_none()
            {
                collect_ok = false;
                break;
            }
        }
    }
    let inner_ok = collect_ok && encode(key, compiled, |target| cx.ref_map.get(&target).copied(), &mut scratch.inner);
    scratch.ref_map = cx.ref_map;
    scratch.local_map = cx.local_map;
    scratch.visiting = cx.visiting;
    if !inner_ok {
        return None;
    }
    let inner = &scratch.inner;
    let mut out = Vec::with_capacity(81 + inner.len() + cx.total_local_bytes);
    push_u32(&mut out, MONO_MAGIC);
    push_u32(&mut out, MONO_VERSION);
    out.extend_from_slice(&key.to_bytes());
    out.extend_from_slice(&code_key.to_bytes());
    out.push(record_flags);
    if !encode_sig(&mut out, &module.func(func_id).sig) {
        return None;
    }
    push_u32(&mut out, cx.refs.len() as u32);
    push_u32(&mut out, cx.local_datas.len() as u32);
    push_u32(&mut out, inner.len() as u32);
    for entry in &cx.refs {
        match entry {
            RefEntry::SelfFunc => out.push(REF_SELF_FUNC),
            RefEntry::FuncImport { name, sig, addr_mode } => {
                out.push(REF_FUNC_IMPORT);
                out.push(*addr_mode);
                if !push_str(&mut out, name) || !encode_sig(&mut out, sig) {
                    return None;
                }
            }
            RefEntry::DataImport {
                name,
                mutable,
                tls,
                align,
                addr_mode,
            } => {
                out.push(REF_DATA_IMPORT);
                out.push(*addr_mode);
                if !push_str(&mut out, name) {
                    return None;
                }
                out.push(u8::from(*mutable));
                out.push(u8::from(*tls));
                push_u32(&mut out, *align);
            }
            RefEntry::LocalData(local_idx) => {
                out.push(REF_LOCAL_DATA);
                push_u32(&mut out, *local_idx);
            }
        }
    }
    for local in &cx.local_datas {
        out.extend_from_slice(&local.hash);
        push_u32(&mut out, local.align);
        out.push(u8::from(local.mutable));
        match &local.init {
            LocalInitSpec::Zeros(size) => {
                out.push(INIT_ZEROS);
                push_u64(&mut out, *size);
            }
            LocalInitSpec::Bytes { bytes, relocs } => {
                out.push(INIT_BYTES);
                push_u32(&mut out, bytes.len() as u32);
                out.extend_from_slice(bytes);
                push_u32(&mut out, relocs.len() as u32);
                for &(offset, target_idx, addend) in relocs {
                    push_u32(&mut out, offset);
                    push_u32(&mut out, target_idx);
                    push_i64(&mut out, addend);
                }
            }
        }
    }
    out.extend_from_slice(inner);
    if out.len() > MONO_RECORD_BYTES_MAX {
        return None;
    }
    Some(out)
}

struct Cursor<'a> {
    bytes: &'a [u8],
    at: usize,
}

impl<'a> Cursor<'a> {
    fn take(&mut self, len: usize) -> Option<&'a [u8]> {
        let end = self.at.checked_add(len)?;
        let slice = self.bytes.get(self.at..end)?;
        self.at = end;
        Some(slice)
    }

    fn u8(&mut self) -> Option<u8> {
        Some(self.take(1)?[0])
    }

    fn u32(&mut self) -> Option<u32> {
        let slice = self.take(4)?;
        Some(u32::from_le_bytes([slice[0], slice[1], slice[2], slice[3]]))
    }

    fn u64(&mut self) -> Option<u64> {
        let slice = self.take(8)?;
        Some(u64::from_le_bytes([
            slice[0], slice[1], slice[2], slice[3], slice[4], slice[5], slice[6], slice[7],
        ]))
    }

    fn i64(&mut self) -> Option<i64> {
        let slice = self.take(8)?;
        Some(i64::from_le_bytes([
            slice[0], slice[1], slice[2], slice[3], slice[4], slice[5], slice[6], slice[7],
        ]))
    }

    fn str(&mut self) -> Option<&'a str> {
        let len = self.u32()? as usize;
        std::str::from_utf8(self.take(len)?).ok()
    }
}

enum DecodedRef {
    SelfFunc,
    FuncImport {
        name: String,
        sig: Signature,
        addr_mode: u8,
    },
    DataImport {
        name: String,
        mutable: bool,
        tls: bool,
        align: u32,
        addr_mode: u8,
    },
    LocalData(usize),
}

enum DecodedInit {
    Zeros(u64),
    Bytes { bytes: Vec<u8>, relocs: Vec<(u32, usize, i64)> },
}

struct DecodedLocalData {
    name: String,
    align: u32,
    mutable: bool,
    init: DecodedInit,
}

struct DecodedMono {
    code_key: Key,
    self_sig: Signature,
    refs: Vec<DecodedRef>,
    local_datas: Vec<DecodedLocalData>,
    inner: Vec<u8>,
}

fn format_local_name(hash: &[u8; 16]) -> String {
    let mut name = String::with_capacity(MONO_LOCAL_PREFIX.len() + 32);
    name.push_str(MONO_LOCAL_PREFIX);
    for byte in hash {
        const HEX: &[u8; 16] = b"0123456789abcdef";
        name.push(HEX[(byte >> 4) as usize] as char);
        name.push(HEX[(byte & 0xf) as usize] as char);
    }
    name
}

fn read_key(cursor: &mut Cursor<'_>) -> Option<Key> {
    let slice = cursor.take(16)?;
    let mut bytes = [0u8; 16];
    bytes.copy_from_slice(slice);
    Some(Key::from_bytes(bytes))
}

fn decode_mono_payload(key: Key, bytes: &[u8], require_never_inlinable: bool) -> Option<DecodedMono> {
    let mut cursor = Cursor { bytes, at: 0 };
    if cursor.u32()? != MONO_MAGIC || cursor.u32()? != MONO_VERSION {
        return None;
    }
    let stored_key = cursor.take(16)?;
    if stored_key != key.to_bytes() {
        return None;
    }
    let code_key = read_key(&mut cursor)?;
    let record_flags = cursor.u8()?;
    if require_never_inlinable && (record_flags & MONO_FLAG_NEVER_INLINABLE == 0) {
        return None;
    }
    let self_sig = decode_sig(&mut cursor)?;
    let ref_count = cursor.u32()? as usize;
    let local_count = cursor.u32()? as usize;
    let inner_len = cursor.u32()? as usize;
    if local_count > MONO_LOCAL_DATAS_MAX || ref_count > 4096 {
        return None;
    }
    let mut refs = Vec::with_capacity(ref_count);
    for _ in 0..ref_count {
        match cursor.u8()? {
            REF_SELF_FUNC => refs.push(DecodedRef::SelfFunc),
            REF_FUNC_IMPORT => {
                let addr_mode = cursor.u8()?;
                let name = cursor.str()?.to_string();
                let sig = decode_sig(&mut cursor)?;
                refs.push(DecodedRef::FuncImport { name, sig, addr_mode });
            }
            REF_DATA_IMPORT => {
                let addr_mode = cursor.u8()?;
                let name = cursor.str()?.to_string();
                let mutable = cursor.u8()? != 0;
                let tls = cursor.u8()? != 0;
                let align = cursor.u32()?;
                refs.push(DecodedRef::DataImport {
                    name,
                    mutable,
                    tls,
                    align,
                    addr_mode,
                });
            }
            REF_LOCAL_DATA => {
                let local_idx = cursor.u32()? as usize;
                if local_idx >= local_count {
                    return None;
                }
                refs.push(DecodedRef::LocalData(local_idx));
            }
            _ => return None,
        }
    }
    let mut local_datas = Vec::with_capacity(local_count);
    for _ in 0..local_count {
        let hash_slice = cursor.take(16)?;
        let mut hash = [0u8; 16];
        hash.copy_from_slice(hash_slice);
        let align = cursor.u32()?;
        let mutable = cursor.u8()? != 0;
        let init = match cursor.u8()? {
            INIT_ZEROS => DecodedInit::Zeros(cursor.u64()?),
            INIT_BYTES => {
                let len = cursor.u32()? as usize;
                if len > MONO_LOCAL_DATA_BYTES_MAX {
                    return None;
                }
                let bytes = cursor.take(len)?.to_vec();
                let reloc_count = cursor.u32()? as usize;
                let mut relocs = Vec::with_capacity(reloc_count);
                for _ in 0..reloc_count {
                    let offset = cursor.u32()?;
                    let target_idx = cursor.u32()? as usize;
                    if target_idx >= ref_count {
                        return None;
                    }
                    let addend = cursor.i64()?;
                    relocs.push((offset, target_idx, addend));
                }
                DecodedInit::Bytes { bytes, relocs }
            }
            _ => return None,
        };
        local_datas.push(DecodedLocalData {
            name: format_local_name(&hash),
            align,
            mutable,
            init,
        });
    }
    let inner = cursor.take(inner_len)?.to_vec();
    if cursor.at != bytes.len() {
        return None;
    }
    Some(DecodedMono {
        code_key,
        self_sig,
        refs,
        local_datas,
        inner,
    })
}

pub fn try_hit(mcx: &mut ModuleCx<'_>, cfg: &MonoConfig, func_id: FuncId, key: Key, require_never_inlinable: bool) -> R<Option<MonoHit>> {
    let info = &cfg.crate_info;
    let Some(mut decoded) = cfg
        .store
        .get_with(key, |bytes| decode_mono_payload(key, bytes, require_never_inlinable))
        .flatten()
    else {
        return Ok(None);
    };
    let cgu_local = cfg.cgu_local_or_hidden.as_deref();
    let local_sfx = info.local_crate_suffix.as_deref();
    let crate_exports = info.crate_defined_exports.as_ref();
    for entry in &mut decoded.refs {
        match entry {
            DecodedRef::FuncImport { name, addr_mode, .. } => {
                if *addr_mode & REF_FLAG_LOCAL_INST != 0 {
                    let Some(sfx) = local_sfx else {
                        return Ok(None);
                    };
                    name.push_str(sfx);
                    let defined_here = mcx.names.contains_key(name.as_str());
                    let defined_in_crate = defined_here || crate_exports.is_some_and(|set| set.contains(name.as_str()));
                    if !defined_in_crate {
                        return Ok(None);
                    }
                } else if *addr_mode & REF_FLAG_EXT_INST != 0 {
                    let Some(ext_sfx) = extract_v0_crate_suffix(name.as_str()) else {
                        return Ok(None);
                    };
                    if !info.linked_crate_suffixes.contains(ext_sfx) {
                        return Ok(None);
                    }
                }
                let local_in_module = match mcx.names.get(name.as_str()) {
                    Some(&SymbolRef::Func(id)) => {
                        let f = mcx.module.func(id);
                        f.linkage != Linkage::Import && (f.linkage == Linkage::Local || f.visibility == Visibility::Hidden)
                    }
                    Some(&SymbolRef::Data(_)) => return Ok(None),
                    None => false,
                };
                let local_in_cgu = local_in_module || cgu_local.is_some_and(|set| set.contains(name.as_str()));
                if (*addr_mode & ADDR_MODE_GOT != 0) && local_in_cgu {
                    return Ok(None);
                }
                if (*addr_mode & ADDR_MODE_LOCAL != 0) && !local_in_module {
                    return Ok(None);
                }
            }
            DecodedRef::DataImport { name, addr_mode, .. } => {
                if *addr_mode & REF_FLAG_LOCAL_INST != 0 {
                    let Some(sfx) = local_sfx else {
                        return Ok(None);
                    };
                    name.push_str(sfx);
                    let defined_here = mcx.names.contains_key(name.as_str());
                    let defined_in_crate = defined_here || crate_exports.is_some_and(|set| set.contains(name.as_str()));
                    if !defined_in_crate {
                        return Ok(None);
                    }
                } else if *addr_mode & REF_FLAG_EXT_INST != 0 {
                    let Some(ext_sfx) = extract_v0_crate_suffix(name.as_str()) else {
                        return Ok(None);
                    };
                    if !info.linked_crate_suffixes.contains(ext_sfx) {
                        return Ok(None);
                    }
                }
                let local_in_module = match mcx.names.get(name.as_str()) {
                    Some(&SymbolRef::Data(id)) => {
                        let d = mcx.module.data(id);
                        d.linkage != Linkage::Import && (d.linkage == Linkage::Local || d.visibility == Visibility::Hidden)
                    }
                    Some(&SymbolRef::Func(_)) => return Ok(None),
                    None => false,
                };
                let local_in_cgu = local_in_module || cgu_local.is_some_and(|set| set.contains(name.as_str()));
                if (*addr_mode & ADDR_MODE_GOT != 0) && local_in_cgu {
                    return Ok(None);
                }
                if (*addr_mode & ADDR_MODE_LOCAL != 0) && !local_in_module {
                    return Ok(None);
                }
            }
            DecodedRef::LocalData(local_idx) => {
                let local = &decoded.local_datas[*local_idx];
                if let Some(SymbolRef::Func(_)) = mcx.names.get(local.name.as_str()) {
                    return Ok(None);
                }
            }
            DecodedRef::SelfFunc => {}
        }
    }
    let mut local_ids: Vec<(DataId, bool)> = Vec::with_capacity(decoded.local_datas.len());
    for local in &decoded.local_datas {
        if let Some(&SymbolRef::Data(existing)) = mcx.names.get(local.name.as_str()) {
            local_ids.push((existing, false));
        } else {
            let id = mcx.declare_data(Data {
                name: local.name.clone(),
                linkage: Linkage::Local,
                visibility: Visibility::Default,
                align: local.align,
                mutable: local.mutable,
                tls: false,
                section: None,
                init: None,
            })?;
            local_ids.push((id, true));
        }
    }
    let mut resolved_refs: Vec<SymbolRef> = Vec::with_capacity(decoded.refs.len());
    for entry in &decoded.refs {
        let symbol = match entry {
            DecodedRef::SelfFunc => SymbolRef::Func(func_id),
            DecodedRef::FuncImport { name, sig, .. } => {
                if let Some(&SymbolRef::Func(existing)) = mcx.names.get(name.as_str()) {
                    SymbolRef::Func(existing)
                } else {
                    let id = mcx.declare_func(name, sig.clone(), Linkage::Import, Visibility::Default)?;
                    mcx.set_func_origin(
                        id,
                        crate::module::FuncOrigin::Lib {
                            name: name.clone(),
                            sig: sig.clone(),
                        },
                    );
                    SymbolRef::Func(id)
                }
            }
            DecodedRef::DataImport {
                name, mutable, tls, align, ..
            } => {
                if let Some(&SymbolRef::Data(existing)) = mcx.names.get(name.as_str()) {
                    SymbolRef::Data(existing)
                } else {
                    let id = mcx.declare_data(Data {
                        name: name.clone(),
                        linkage: Linkage::Import,
                        visibility: Visibility::Default,
                        align: *align,
                        mutable: *mutable,
                        tls: *tls,
                        section: None,
                        init: None,
                    })?;
                    SymbolRef::Data(id)
                }
            }
            DecodedRef::LocalData(local_idx) => SymbolRef::Data(local_ids[*local_idx].0),
        };
        resolved_refs.push(symbol);
    }
    let Ok(compiled) = decode(key, &decoded.inner, &resolved_refs) else {
        return Ok(None);
    };
    for (local, &(data_id, is_new)) in decoded.local_datas.into_iter().zip(local_ids.iter()) {
        if !is_new {
            continue;
        }
        let init = match local.init {
            DecodedInit::Zeros(size) => DataInit::Zeros(size),
            DecodedInit::Bytes { bytes, relocs } => {
                let mapped = relocs
                    .into_iter()
                    .map(|(offset, target_idx, addend)| Reloc {
                        offset,
                        target: resolved_refs[target_idx],
                        addend,
                    })
                    .collect();
                DataInit::Bytes { bytes, relocs: mapped }
            }
        };
        mcx.module.datas[data_id.index()].init = Some(init);
    }
    let mut scratch = Vec::new();
    let link_key = link_id(&mcx.module, decoded.code_key, &resolved_refs, &mut scratch);
    let func_entry = &mut mcx.module.funcs[func_id.index()];
    func_entry.sig = decoded.self_sig;
    func_entry.body = Some(nanorust_ir::Body::default());
    Ok(Some(MonoHit {
        func: func_id,
        code: compiled,
        code_key: decoded.code_key,
        link_key,
    }))
}

fn classify_ir_symbol<'a>(local_sfx: Option<&str>, name: &'a str) -> (&'a str, u8) {
    if let Some(sfx) = local_sfx
        && name.starts_with("_R")
        && let Some(stem) = name.strip_suffix(sfx)
    {
        return (stem, REF_FLAG_LOCAL_INST);
    }
    if extract_v0_crate_suffix(name).is_some() {
        return (name, REF_FLAG_EXT_INST);
    }
    (name, 0)
}

#[derive(Default)]
struct IrEncodeScratch {
    func_map: FxHashMap<FuncId, FuncId>,
    data_map: FxHashMap<DataId, DataId>,
    sig_map: FxHashMap<nanorust_ir::SigId, nanorust_ir::SigId>,
    mini_funcs: Vec<FuncId>,
    mini_datas: Vec<DataId>,
    mini_sigs: Vec<nanorust_ir::SigId>,
    func_flags: Vec<u8>,
    data_flags: Vec<u8>,
    encoded_mod: Vec<u8>,
}

struct IrExtractCx<'a, 's> {
    module: &'a Module,
    precompiled: &'a BTreeMap<String, Precompiled>,
    self_func: FuncId,
    local_sfx: Option<&'a str>,
    scratch: &'s mut IrEncodeScratch,
    total_data_bytes: usize,
}

impl<'a, 's> IrExtractCx<'a, 's> {
    fn intern_sig(&mut self, sig: nanorust_ir::SigId) -> nanorust_ir::SigId {
        if let Some(&mapped) = self.scratch.sig_map.get(&sig) {
            return mapped;
        }
        let next = nanorust_ir::SigId::new(self.scratch.mini_sigs.len());
        self.scratch.mini_sigs.push(sig);
        self.scratch.sig_map.insert(sig, next);
        next
    }

    fn intern_func(&mut self, id: FuncId) -> Option<FuncId> {
        if id == self.self_func {
            return Some(FuncId::new(0));
        }
        if let Some(&mapped) = self.scratch.func_map.get(&id) {
            return Some(mapped);
        }
        let func = &self.module.funcs[id.index()];
        if func.name.starts_with('.') || self.precompiled.contains_key(func.name.as_str()) {
            return None;
        }
        let (_, inst_flag) = classify_ir_symbol(self.local_sfx, func.name.as_str());
        let is_local = func.linkage == Linkage::Local;
        if is_local && inst_flag != REF_FLAG_LOCAL_INST {
            return None;
        }
        let next = FuncId::new(self.scratch.mini_funcs.len());
        self.scratch.mini_funcs.push(id);
        self.scratch.func_flags.push(inst_flag | if is_local { IR_FLAG_LOCAL } else { 0 });
        self.scratch.func_map.insert(id, next);
        Some(next)
    }

    fn intern_data(&mut self, id: DataId, depth: usize) -> Option<DataId> {
        if let Some(&mapped) = self.scratch.data_map.get(&id) {
            return Some(mapped);
        }
        if depth >= MONO_LOCAL_DEPTH_MAX || self.scratch.mini_datas.len() >= MONO_IR_DATAS_MAX {
            return None;
        }
        let data = &self.module.datas[id.index()];
        let dflag = match &data.init {
            None => {
                if data.name.starts_with('.') {
                    return None;
                }
                let (_, inst_flag) = classify_ir_symbol(self.local_sfx, data.name.as_str());
                let is_local = data.linkage == Linkage::Local;
                if is_local && inst_flag != REF_FLAG_LOCAL_INST {
                    return None;
                }
                inst_flag | if is_local { IR_FLAG_LOCAL } else { 0 }
            }
            Some(init) => {
                let allowed_name = data.name.starts_with(crate::constant::ALLOC_NAME_PREFIX)
                    || data.name.starts_with(MONO_IR_LOCAL_PREFIX)
                    || data.name.starts_with(MONO_LOCAL_PREFIX);
                if data.linkage != Linkage::Local || data.mutable || data.tls || data.section.is_some() || !allowed_name {
                    return None;
                }
                let size = init.size() as usize;
                self.total_data_bytes = self.total_data_bytes.checked_add(size)?;
                if self.total_data_bytes > MONO_IR_DATA_BYTES_MAX {
                    return None;
                }
                0
            }
        };
        let next = DataId::new(self.scratch.mini_datas.len());
        self.scratch.mini_datas.push(id);
        self.scratch.data_flags.push(dflag);
        self.scratch.data_map.insert(id, next);
        match &data.init {
            Some(DataInit::Bytes { relocs, .. }) => {
                for reloc in relocs {
                    let name = match reloc.target {
                        SymbolRef::Func(fid) => &self.module.func(fid).name,
                        SymbolRef::Data(did) => &self.module.data(did).name,
                    };
                    if classify_ir_symbol(self.local_sfx, name).1 == REF_FLAG_LOCAL_INST {
                        return None;
                    }
                    match reloc.target {
                        SymbolRef::Func(fid) => {
                            self.intern_func(fid)?;
                        }
                        SymbolRef::Data(did) => {
                            self.intern_data(did, depth + 1)?;
                        }
                    }
                }
            }
            Some(DataInit::Alias(target)) => {
                self.intern_data(*target, depth + 1)?;
            }
            _ => {}
        }
        Some(next)
    }
}

fn encode_ir_record(
    module: &Module,
    precompiled: &BTreeMap<String, Precompiled>,
    func_id: FuncId,
    key: Key,
    local_sfx: Option<&str>,
    scratch: &mut IrEncodeScratch,
) -> Option<Vec<u8>> {
    let func = &module.funcs[func_id.index()];
    let body = func.body.as_ref()?;
    if body.insts.len() < MONO_IR_MIN_INSTS {
        return None;
    }
    scratch.func_map.clear();
    scratch.data_map.clear();
    scratch.sig_map.clear();
    scratch.mini_funcs.clear();
    scratch.mini_datas.clear();
    scratch.mini_sigs.clear();
    scratch.func_flags.clear();
    scratch.data_flags.clear();
    scratch.mini_funcs.push(func_id);
    scratch.func_map.insert(func_id, FuncId::new(0));
    let mut body_clone = body.clone();
    {
        let mut cx = IrExtractCx {
            module,
            precompiled,
            self_func: func_id,
            local_sfx,
            scratch,
            total_data_bytes: 0,
        };
        for inst in &mut body_clone.insts {
            match inst {
                nanorust_ir::InstData::FuncAddr { func }
                | nanorust_ir::InstData::Call {
                    callee: nanorust_ir::Callee::Direct(func),
                    ..
                }
                | nanorust_ir::InstData::TailCall {
                    callee: nanorust_ir::Callee::Direct(func),
                    ..
                }
                | nanorust_ir::InstData::Invoke {
                    callee: nanorust_ir::Callee::Direct(func),
                    ..
                } => {
                    *func = cx.intern_func(*func)?;
                }
                nanorust_ir::InstData::Call {
                    callee: nanorust_ir::Callee::Indirect(sig),
                    ..
                }
                | nanorust_ir::InstData::TailCall {
                    callee: nanorust_ir::Callee::Indirect(sig),
                    ..
                }
                | nanorust_ir::InstData::Invoke {
                    callee: nanorust_ir::Callee::Indirect(sig),
                    ..
                } => {
                    *sig = cx.intern_sig(*sig);
                }
                nanorust_ir::InstData::DataAddr { data, .. } | nanorust_ir::InstData::TlsAddr { data } => {
                    *data = cx.intern_data(*data, 0)?;
                }
                _ => {}
            }
        }
    }
    let mut mini = Module::new();
    mini.sigs.reserve(scratch.mini_sigs.len());
    for sig_id in &scratch.mini_sigs {
        mini.sigs.push(module.sigs[sig_id.index()].clone());
    }
    mini.funcs.reserve(scratch.mini_funcs.len());
    mini.funcs.push(nanorust_ir::Function {
        name: String::new(),
        sig: func.sig.clone(),
        linkage: Linkage::Export,
        visibility: Visibility::Default,
        target_features: func.target_features,
        inline: func.inline,
        cold: func.cold,
        body: Some(body_clone),
    });
    for &fid in scratch.mini_funcs.iter().skip(1) {
        let f = &module.funcs[fid.index()];
        let (stored_name, _) = classify_ir_symbol(local_sfx, f.name.as_str());
        mini.funcs.push(nanorust_ir::Function {
            name: stored_name.to_owned(),
            sig: f.sig.clone(),
            linkage: Linkage::Import,
            visibility: Visibility::Default,
            target_features: f.target_features,
            inline: f.inline,
            cold: f.cold,
            body: None,
        });
    }
    mini.datas.reserve(scratch.mini_datas.len());
    for (idx, &did) in scratch.mini_datas.iter().enumerate() {
        let d = &module.datas[did.index()];
        let init = d.init.as_ref().map(|init| match init {
            DataInit::Zeros(size) => DataInit::Zeros(*size),
            DataInit::Alias(target) => DataInit::Alias(scratch.data_map[target]),
            DataInit::Bytes { bytes, relocs } => DataInit::Bytes {
                bytes: bytes.clone(),
                relocs: relocs
                    .iter()
                    .map(|reloc| Reloc {
                        offset: reloc.offset,
                        target: match reloc.target {
                            SymbolRef::Func(fid) => SymbolRef::Func(scratch.func_map[&fid]),
                            SymbolRef::Data(did) => SymbolRef::Data(scratch.data_map[&did]),
                        },
                        addend: reloc.addend,
                    })
                    .collect(),
            },
        });
        let stored_name = if init.is_none() {
            classify_ir_symbol(local_sfx, d.name.as_str()).0.to_owned()
        } else if crate::constant::is_hashed_alloc_name(d.name.as_str()) {
            d.name.clone()
        } else {
            format!("{MONO_IR_LOCAL_PREFIX}{:016x}{:016x}.{idx}", key.0[0], key.0[1])
        };
        mini.datas.push(Data {
            name: stored_name,
            linkage: if init.is_some() { Linkage::Local } else { Linkage::Import },
            visibility: Visibility::Default,
            align: d.align,
            mutable: d.mutable,
            tls: d.tls,
            section: d.section.clone(),
            init,
        });
    }
    scratch.encoded_mod.clear();
    nanorust_ir::encode_module_into(&mini, &mut scratch.encoded_mod);
    let header_len = 32 + scratch.func_flags.len() + scratch.data_flags.len();
    if scratch.encoded_mod.len() + header_len > MONO_IR_RECORD_BYTES_MAX {
        return None;
    }
    let mut out = Vec::with_capacity(header_len + scratch.encoded_mod.len());
    push_u32(&mut out, MONO_IR_MAGIC);
    push_u32(&mut out, MONO_IR_VERSION);
    out.extend_from_slice(&key.to_bytes());
    push_u32(&mut out, scratch.func_flags.len() as u32);
    out.extend_from_slice(&scratch.func_flags);
    push_u32(&mut out, scratch.data_flags.len() as u32);
    out.extend_from_slice(&scratch.data_flags);
    out.extend_from_slice(&scratch.encoded_mod);
    Some(out)
}

pub fn record_ir_misses(mcx: &ModuleCx<'_>, cfg: &MonoConfig, misses: &[(FuncId, Key)]) {
    if cfg.store.is_null() || misses.is_empty() {
        return;
    }
    let local_sfx = cfg.crate_info.local_crate_suffix.as_deref();
    let mut batch: Vec<(Key, Vec<u8>)> = Vec::with_capacity(misses.len());
    let mut scratch = IrEncodeScratch::default();
    for &(func_id, key) in misses {
        if let Some(bytes) = encode_ir_record(&mcx.module, &mcx.precompiled, func_id, key, local_sfx, &mut scratch) {
            batch.push((key, bytes));
        }
    }
    if !batch.is_empty() {
        IR_CACHE_POPULATED.store(true, std::sync::atomic::Ordering::Relaxed);
        cfg.store.put_batch(&batch);
    }
}

struct DecodedIr {
    mini: Module,
    func_flags: Vec<u8>,
    data_flags: Vec<u8>,
}

fn decode_ir_record(key: Key, bytes: &[u8]) -> Option<DecodedIr> {
    let mut cursor = Cursor { bytes, at: 0 };
    if cursor.u32()? != MONO_IR_MAGIC || cursor.u32()? != MONO_IR_VERSION {
        return None;
    }
    if cursor.take(16)? != key.to_bytes().as_slice() {
        return None;
    }
    let fcount = cursor.u32()? as usize;
    let func_flags = cursor.take(fcount)?.to_vec();
    let dcount = cursor.u32()? as usize;
    let data_flags = cursor.take(dcount)?.to_vec();
    let mini = nanorust_ir::decode_module(&bytes[cursor.at..]).ok()?;
    if mini.funcs.first().is_none_or(|f| f.body.is_none()) || mini.funcs.len() != fcount + 1 || mini.datas.len() != dcount {
        return None;
    }
    for d in &mini.datas {
        if d.init.is_some() && !crate::constant::is_hashed_alloc_name(d.name.as_str()) && !d.name.starts_with(MONO_IR_LOCAL_PREFIX) {
            return None;
        }
    }
    Some(DecodedIr {
        mini,
        func_flags,
        data_flags,
    })
}

pub fn try_hit_ir(mcx: &mut ModuleCx<'_>, cfg: &MonoConfig, func_id: FuncId, key: Key) -> R<bool> {
    let Some(DecodedIr {
        mut mini,
        func_flags,
        data_flags,
    }) = cfg.store.get_with(key, |bytes| decode_ir_record(key, bytes)).flatten()
    else {
        return Ok(false);
    };
    let info = &cfg.crate_info;
    let local_sfx = info.local_crate_suffix.as_deref();
    let crate_exports = info.crate_defined_exports.as_ref();
    for (f, &flag) in mini.funcs.iter_mut().skip(1).zip(func_flags.iter()) {
        if flag & REF_FLAG_LOCAL_INST != 0 {
            let Some(sfx) = local_sfx else {
                return Ok(false);
            };
            f.name.push_str(sfx);
            let defined_here = mcx.names.contains_key(f.name.as_str());
            let defined_in_crate =
                defined_here || ((flag & IR_FLAG_LOCAL == 0) && crate_exports.is_some_and(|set| set.contains(f.name.as_str())));
            if !defined_in_crate {
                return Ok(false);
            }
        } else if flag & REF_FLAG_EXT_INST != 0 {
            let Some(ext_sfx) = extract_v0_crate_suffix(f.name.as_str()) else {
                return Ok(false);
            };
            if !info.linked_crate_suffixes.contains(ext_sfx) {
                return Ok(false);
            }
        }
        if matches!(mcx.names.get(f.name.as_str()), Some(SymbolRef::Data(_))) {
            return Ok(false);
        }
    }
    for (d, &flag) in mini.datas.iter_mut().zip(data_flags.iter()) {
        if d.init.is_none() {
            if flag & REF_FLAG_LOCAL_INST != 0 {
                let Some(sfx) = local_sfx else {
                    return Ok(false);
                };
                d.name.push_str(sfx);
                let defined_here = mcx.names.contains_key(d.name.as_str());
                let defined_in_crate =
                    defined_here || ((flag & IR_FLAG_LOCAL == 0) && crate_exports.is_some_and(|set| set.contains(d.name.as_str())));
                if !defined_in_crate {
                    return Ok(false);
                }
            } else if flag & REF_FLAG_EXT_INST != 0 {
                let Some(ext_sfx) = extract_v0_crate_suffix(d.name.as_str()) else {
                    return Ok(false);
                };
                if !info.linked_crate_suffixes.contains(ext_sfx) {
                    return Ok(false);
                }
            }
        }
        if matches!(mcx.names.get(d.name.as_str()), Some(SymbolRef::Func(_))) {
            return Ok(false);
        }
    }
    let mut sig_map: Vec<nanorust_ir::SigId> = Vec::with_capacity(mini.sigs.len());
    for sig in mini.sigs.drain(..) {
        sig_map.push(mcx.module.add_sig(sig));
    }
    let mut funcs_iter = mini.funcs.into_iter();
    let mut target_fn = funcs_iter.next().expect("checked non-empty");
    let mut func_map: Vec<FuncId> = Vec::with_capacity(1 + funcs_iter.len());
    func_map.push(func_id);
    for f in funcs_iter {
        let id = if let Some(&SymbolRef::Func(existing)) = mcx.names.get(f.name.as_str()) {
            existing
        } else {
            let id = mcx.declare_func(&f.name, f.sig.clone(), Linkage::Import, Visibility::Default)?;
            let dst = &mut mcx.module.funcs[id.index()];
            dst.target_features = f.target_features;
            dst.inline = f.inline;
            dst.cold = f.cold;
            mcx.set_func_origin(id, crate::module::FuncOrigin::Lib { name: f.name, sig: f.sig });
            id
        };
        func_map.push(id);
    }
    let mut data_map: Vec<DataId> = Vec::with_capacity(mini.datas.len());
    let mut pending_inits: Vec<(DataId, DataInit)> = Vec::new();
    for d in mini.datas.drain(..) {
        let id = if let Some(&SymbolRef::Data(existing)) = mcx.names.get(d.name.as_str()) {
            existing
        } else {
            mcx.declare_data(Data {
                name: d.name,
                linkage: d.linkage,
                visibility: d.visibility,
                align: d.align,
                mutable: d.mutable,
                tls: d.tls,
                section: d.section,
                init: None,
            })?
        };
        if let Some(init) = d.init
            && mcx.module.datas[id.index()].init.is_none()
        {
            pending_inits.push((id, init));
        }
        data_map.push(id);
    }
    for (id, mut init) in pending_inits {
        match &mut init {
            DataInit::Bytes { relocs, .. } => {
                for reloc in relocs {
                    reloc.target = match reloc.target {
                        SymbolRef::Func(fid) => SymbolRef::Func(func_map[fid.index()]),
                        SymbolRef::Data(did) => SymbolRef::Data(data_map[did.index()]),
                    };
                }
            }
            DataInit::Alias(target) => {
                *target = data_map[target.index()];
            }
            DataInit::Zeros(_) => {}
        }
        mcx.module.datas[id.index()].init = Some(init);
    }
    let mut body = target_fn.body.take().expect("checked body");
    crate::module::remap_body_ids(&mut body, &func_map, &data_map, &sig_map);
    let dst = &mut mcx.module.funcs[func_id.index()];
    dst.sig = target_fn.sig;
    dst.target_features = target_fn.target_features;
    dst.inline = target_fn.inline;
    dst.cold = target_fn.cold;
    dst.body = Some(body);
    Ok(true)
}
