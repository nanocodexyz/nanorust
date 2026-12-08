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
const MONO_VERSION: u32 = 3;
const MONO_KEY_DOMAIN: &[u8] = b"NRMPv3";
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
    if opt == OptLevel::Speed || tcx.sess.lto() != Lto::No {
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
    let crate_defined_exports = if !tcx.dep_graph.is_fully_enabled() {
        let collect_exports = || {
            let partitions = tcx.collect_and_partition_mono_items(());
            let mut exports = FxHashSet::default();
            for cgu in partitions.codegen_units {
                for (&item, data) in cgu.items() {
                    if !matches!(crate::module::map_linkage(data.linkage, data.visibility), Ok((Linkage::Local, _))) {
                        match item {
                            rustc_middle::mono::MonoItem::Fn(instance) => {
                                let name = tcx.symbol_name(instance).name;
                                if let Some(s) = shared {
                                    s.symbols.insert(instance, (name, rustc_middle::dep_graph::DepNodeIndex::ZERO));
                                }
                                exports.insert(name.to_owned());
                            }
                            rustc_middle::mono::MonoItem::Static(def_id) => {
                                let inst = Instance::mono(tcx, def_id);
                                let name = tcx.symbol_name(inst).name;
                                if let Some(s) = shared {
                                    s.symbols.insert(inst, (name, rustc_middle::dep_graph::DepNodeIndex::ZERO));
                                }
                                exports.insert(name.to_owned());
                            }
                            rustc_middle::mono::MonoItem::GlobalAsm(_) => {}
                        }
                    }
                }
            }
            exports
        };
        Some(collect_exports())
    } else {
        None
    };
    Some(Arc::new(MonoCrateInfo {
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
    let self_local = linkage == Linkage::Local || visibility == Visibility::Hidden;
    self_local.hash(&mut digest);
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
    let crate_hash = crate_hashes
        .get(&def_id.krate)
        .copied()
        .unwrap_or_else(|| mcx.tcx.crate_hash(def_id.krate).as_u128());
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
    if depth >= MONO_MAX_DEPTH {
        return None;
    }
    match arg.kind() {
        GenericArgKind::Lifetime(_) => {
            0u8.hash(sink);
            Some(())
        }
        GenericArgKind::Type(ty) => {
            1u8.hash(sink);
            hash_ty(mcx, crate_hashes, ty, sink, depth + 1)
        }
        GenericArgKind::Const(konst) => {
            2u8.hash(sink);
            hash_const(mcx, crate_hashes, konst, sink, depth + 1)
        }
    }
}

fn hash_const<'tcx>(
    mcx: &ModuleCx<'tcx>,
    crate_hashes: &FxHashMap<CrateNum, u128>,
    konst: ty::Const<'tcx>,
    sink: &mut StreamDigest,
    depth: usize,
) -> Option<()> {
    if depth >= MONO_MAX_DEPTH {
        return None;
    }
    match konst.kind() {
        ConstKind::Value(val) => {
            0u8.hash(sink);
            hash_ty(mcx, crate_hashes, val.ty, sink, depth + 1)?;
            hash_valtree(mcx, crate_hashes, val.valtree, sink, depth + 1)
        }
        _ => None,
    }
}

fn hash_valtree<'tcx>(
    mcx: &ModuleCx<'tcx>,
    crate_hashes: &FxHashMap<CrateNum, u128>,
    tree: ty::ValTree<'tcx>,
    sink: &mut StreamDigest,
    depth: usize,
) -> Option<()> {
    if depth >= MONO_MAX_DEPTH {
        return None;
    }
    match &*tree {
        ty::ValTreeKind::Leaf(scalar) => {
            0u8.hash(sink);
            scalar.size().bytes().hash(sink);
            scalar.to_bits_unchecked().hash(sink);
            Some(())
        }
        ty::ValTreeKind::Branch(children) => {
            1u8.hash(sink);
            (children.len() as u32).hash(sink);
            for child in children.iter() {
                hash_const(mcx, crate_hashes, child, sink, depth + 1)?;
            }
            Some(())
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
    if depth >= MONO_MAX_DEPTH {
        return None;
    }
    match *ty.kind() {
        TyKind::Bool => {
            0u8.hash(sink);
            Some(())
        }
        TyKind::Char => {
            1u8.hash(sink);
            Some(())
        }
        TyKind::Int(int_ty) => {
            2u8.hash(sink);
            int_ty.hash(sink);
            Some(())
        }
        TyKind::Uint(uint_ty) => {
            3u8.hash(sink);
            uint_ty.hash(sink);
            Some(())
        }
        TyKind::Float(float_ty) => {
            4u8.hash(sink);
            float_ty.hash(sink);
            Some(())
        }
        TyKind::Str => {
            5u8.hash(sink);
            Some(())
        }
        TyKind::Never => {
            6u8.hash(sink);
            Some(())
        }
        TyKind::Adt(adt, args) => {
            7u8.hash(sink);
            hash_def_id(mcx, crate_hashes, adt.did(), sink)?;
            (args.len() as u32).hash(sink);
            for arg in args.iter() {
                hash_generic_arg(mcx, crate_hashes, arg, sink, depth + 1)?;
            }
            Some(())
        }
        TyKind::Foreign(def_id) => {
            8u8.hash(sink);
            hash_def_id(mcx, crate_hashes, def_id, sink)
        }
        TyKind::Array(elem, len) => {
            9u8.hash(sink);
            hash_ty(mcx, crate_hashes, elem, sink, depth + 1)?;
            hash_const(mcx, crate_hashes, len, sink, depth + 1)
        }
        TyKind::Slice(elem) => {
            10u8.hash(sink);
            hash_ty(mcx, crate_hashes, elem, sink, depth + 1)
        }
        TyKind::RawPtr(inner, mutbl) => {
            11u8.hash(sink);
            mutbl.hash(sink);
            hash_ty(mcx, crate_hashes, inner, sink, depth + 1)
        }
        TyKind::Ref(_, inner, mutbl) => {
            12u8.hash(sink);
            mutbl.hash(sink);
            hash_ty(mcx, crate_hashes, inner, sink, depth + 1)
        }
        TyKind::Tuple(elems) => {
            13u8.hash(sink);
            (elems.len() as u32).hash(sink);
            for elem in elems.iter() {
                hash_ty(mcx, crate_hashes, elem, sink, depth + 1)?;
            }
            Some(())
        }
        TyKind::FnDef(def_id, args) => {
            14u8.hash(sink);
            hash_def_id(mcx, crate_hashes, def_id, sink)?;
            let args = args.skip_binder();
            (args.len() as u32).hash(sink);
            for arg in args.iter() {
                hash_generic_arg(mcx, crate_hashes, arg, sink, depth + 1)?;
            }
            Some(())
        }
        TyKind::FnPtr(sig_tys, header) => {
            15u8.hash(sink);
            header.hash(sink);
            let inputs_and_output = sig_tys.skip_binder().inputs_and_output;
            (inputs_and_output.len() as u32).hash(sink);
            for elem in inputs_and_output.iter() {
                hash_ty(mcx, crate_hashes, elem, sink, depth + 1)?;
            }
            Some(())
        }
        TyKind::Closure(def_id, args) => {
            16u8.hash(sink);
            hash_def_id(mcx, crate_hashes, def_id, sink)?;
            (args.len() as u32).hash(sink);
            for arg in args.iter() {
                hash_generic_arg(mcx, crate_hashes, arg, sink, depth + 1)?;
            }
            Some(())
        }
        TyKind::Coroutine(def_id, args) => {
            17u8.hash(sink);
            hash_def_id(mcx, crate_hashes, def_id, sink)?;
            (args.len() as u32).hash(sink);
            for arg in args.iter() {
                hash_generic_arg(mcx, crate_hashes, arg, sink, depth + 1)?;
            }
            Some(())
        }
        TyKind::Dynamic(preds, _) => {
            18u8.hash(sink);
            (preds.len() as u32).hash(sink);
            for pred in preds.iter() {
                match pred.skip_binder() {
                    ty::ExistentialPredicate::Trait(trait_ref) => {
                        0u8.hash(sink);
                        hash_def_id(mcx, crate_hashes, trait_ref.def_id, sink)?;
                        (trait_ref.args.len() as u32).hash(sink);
                        for arg in trait_ref.args.iter() {
                            hash_generic_arg(mcx, crate_hashes, arg, sink, depth + 1)?;
                        }
                    }
                    ty::ExistentialPredicate::Projection(proj) => {
                        1u8.hash(sink);
                        hash_def_id(mcx, crate_hashes, proj.def_id, sink)?;
                        (proj.args.len() as u32).hash(sink);
                        for arg in proj.args.iter() {
                            hash_generic_arg(mcx, crate_hashes, arg, sink, depth + 1)?;
                        }
                        match proj.term.kind() {
                            ty::TermKind::Ty(term_ty) => {
                                0u8.hash(sink);
                                hash_ty(mcx, crate_hashes, term_ty, sink, depth + 1)?;
                            }
                            ty::TermKind::Const(term_const) => {
                                1u8.hash(sink);
                                hash_const(mcx, crate_hashes, term_const, sink, depth + 1)?;
                            }
                        }
                    }
                    ty::ExistentialPredicate::AutoTrait(def_id) => {
                        2u8.hash(sink);
                        hash_def_id(mcx, crate_hashes, def_id, sink)?;
                    }
                }
            }
            Some(())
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
pub fn encode_record(
    module: &Module,
    precompiled: &BTreeMap<String, Precompiled>,
    local_crate_suffix: Option<&str>,
    func_id: FuncId,
    key: Key,
    code_key: Key,
    compiled: &CompiledFunction,
) -> Option<Vec<u8>> {
    let mut cx = CollectCx {
        module,
        precompiled,
        local_crate_suffix,
        self_func: func_id,
        refs: Vec::new(),
        ref_map: FxHashMap::default(),
        local_datas: Vec::new(),
        local_map: FxHashMap::default(),
        visiting: Vec::new(),
        total_local_bytes: 0,
    };
    if let Some(CodeTarget::Symbol(symbol)) = &compiled.personality {
        cx.intern_symbol(*symbol, 0, 0)?;
    }
    for reloc in &compiled.relocs {
        if let CodeTarget::Symbol(symbol) = &reloc.target {
            cx.intern_symbol(*symbol, reloc_addr_mode(reloc.kind), 0)?;
        }
    }
    let mut inner = Vec::new();
    if !encode(key, compiled, |target| cx.ref_map.get(&target).copied(), &mut inner) {
        return None;
    }
    let mut out = Vec::with_capacity(80 + inner.len() + cx.total_local_bytes);
    push_u32(&mut out, MONO_MAGIC);
    push_u32(&mut out, MONO_VERSION);
    out.extend_from_slice(&key.to_bytes());
    out.extend_from_slice(&code_key.to_bytes());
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
    out.extend_from_slice(&inner);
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

fn decode_mono_payload(key: Key, bytes: &[u8]) -> Option<DecodedMono> {
    let mut cursor = Cursor { bytes, at: 0 };
    if cursor.u32()? != MONO_MAGIC || cursor.u32()? != MONO_VERSION {
        return None;
    }
    let stored_key = cursor.take(16)?;
    if stored_key != key.to_bytes() {
        return None;
    }
    let code_key = read_key(&mut cursor)?;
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

pub fn try_hit(mcx: &mut ModuleCx<'_>, cfg: &MonoConfig, func_id: FuncId, key: Key) -> R<Option<MonoHit>> {
    let info = &cfg.crate_info;
    let Some(mut decoded) = cfg.store.get_with(key, |bytes| decode_mono_payload(key, bytes)).flatten() else {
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
