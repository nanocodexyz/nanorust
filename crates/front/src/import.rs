use crate::ty::{K, Ty};
use crate::world::{DefKind, Encoding, Layout, Mono, NONE, Pass, Prim, Repr, Scalar, World};
use nanorust_export::Record;
use nanorust_export::schema;
use nanorust_export::section::S;
use nanorust_ir::{AbiParam, CallConv, ParamKind, Signature, Type};
use nanorust_ir::{FastMap, FastSet, Kernel};
use std::os::fd::AsRawFd;
use std::os::raw::c_void;
use std::path::Path;

unsafe extern "C" {
    fn mmap(address: *mut c_void, length: usize, protection: i32, flags: i32, descriptor: i32, offset: i64) -> *mut c_void;
}

const PROT_READ: i32 = 1;
const MAP_PRIVATE: i32 = 2;
const MAP_FAILED: *mut c_void = !0usize as *mut c_void;

pub fn map_file(path: &Path) -> Option<&'static [u8]> {
    let file = std::fs::File::open(path).ok()?;
    let length = usize::try_from(file.metadata().ok()?.len()).ok()?;
    if length == 0 {
        return Some(&[]);
    }
    let address = unsafe { mmap(std::ptr::null_mut(), length, PROT_READ, MAP_PRIVATE, file.as_raw_fd(), 0) };
    if address == MAP_FAILED || address.is_null() {
        return None;
    }
    Some(unsafe { std::slice::from_raw_parts(address as *const u8, length) })
}

#[derive(Default, Debug)]
pub struct ImportStats {
    pub defs_matched: u32,
    pub layouts: u32,
    pub monos: u32,
    pub signatures_differ: u32,
    pub ambiguous: u32,
    pub layout_failures: Vec<String>,
}

pub fn local_path(world: &World, def: u32, krate: &str) -> String {
    let mut parts = Vec::new();
    let mut cursor = def;
    while cursor != NONE && cursor != 0 {
        parts.push(world.name(cursor).to_string());
        cursor = world.def_parent[cursor as usize];
    }
    parts.push(krate.to_string());
    parts.reverse();
    parts.join("::")
}

fn param_type(text: &str) -> Option<AbiParam> {
    let mut words = text.split(' ');
    let ty = Type::from_name(words.next()?)?;
    let kind = match words.next() {
        None => ParamKind::Plain,
        Some("zext") => ParamKind::Zext,
        Some("sext") => ParamKind::Sext,
        Some("sret") => ParamKind::Sret,
        Some("noalias") => ParamKind::NoAlias { bytes: 0 },
        Some("vector") => ParamKind::Vector,
        Some(other) if other.starts_with("noalias(") => ParamKind::NoAlias {
            bytes: other.trim_start_matches("noalias(").trim_end_matches(')').parse().ok()?,
        },
        Some(other) if other.starts_with("byval(") => {
            let size: u32 = other.trim_start_matches("byval(").trim_end_matches(',').parse().ok()?;
            let align: u32 = words.next()?.trim_end_matches(')').parse().ok()?;
            ParamKind::ByVal { size, align }
        }
        _ => return None,
    };
    Some(AbiParam { ty, kind })
}

pub fn parse_sig(text: &str) -> Option<Signature> {
    let (conv, rest) = text.split_once(' ')?;
    let call_conv = CallConv::from_name(conv)?;
    let (params, returns) = rest.split_once(" -> ")?;
    let list = |text: &str| -> Option<(Vec<AbiParam>, Option<u32>)> {
        let inner = text.strip_prefix('(')?.strip_suffix(')')?;
        let mut out = Vec::new();
        let mut variadic = None;
        if inner.is_empty() {
            return Some((out, None));
        }
        let mut pending = String::new();
        for piece in inner.split(", ") {
            if !pending.is_empty() {
                pending.push_str(", ");
                pending.push_str(piece);
                if piece.ends_with(')') {
                    out.push(param_type(&pending)?);
                    pending.clear();
                }
                continue;
            }
            if piece == "..." {
                variadic = Some(out.len() as u32);
                continue;
            }
            if piece.contains("byval(") && !piece.ends_with(')') {
                pending = piece.to_string();
                continue;
            }
            out.push(param_type(piece)?);
        }
        Some((out, variadic))
    };
    let (params, variadic) = list(params)?;
    let (returns, _) = list(returns)?;
    Some(Signature {
        call_conv,
        params,
        returns,
        variadic,
    })
}

pub fn mono_row(world: &mut World, rec_id: u16, row: u32) -> Option<Mono> {
    let rec = world.ext.recs[rec_id as usize];
    let row = row as usize;
    let sig = parse_sig(rec.str(rec.u32(S::MonoSig, row)))?;
    let abi = rec.u32(S::MonoAbi, row) as usize;
    let mut passes = Vec::new();
    let mut casts = Vec::new();
    for at in rec.csr(S::AbiArgStart, abi) {
        let mut parts = Vec::new();
        for part in rec.csr(S::ArgCastStart, at) {
            let code = rec.u8(S::CastType, part) as usize;
            let ty = *Type::ALL.get(code)?;
            parts.push((rec.u64(S::CastOffset, part), ty));
        }
        casts.push(parts);
        passes.push(match rec.u8(S::ArgMode, at) {
            schema::PASS_IGNORE => Pass::Ignore,
            schema::PASS_DIRECT => Pass::Direct,
            schema::PASS_PAIR => Pass::Pair,
            schema::PASS_CAST => Pass::Cast,
            schema::PASS_INDIRECT => Pass::Indirect,
            schema::PASS_INDIRECT_ON_STACK => Pass::IndirectOnStack,
            _ => Pass::Unsupported,
        });
    }
    if passes.is_empty() {
        return None;
    }
    let ret = passes.remove(0);
    let ret_cast = casts.remove(0);
    Some(Mono {
        symbol: rec.str(rec.u32(S::MonoSymbol, row)).to_string(),
        sig,
        args: passes,
        ret,
        local: Some(rec_id) == world.ext.local_rec || world.ext.local_shards.contains(&rec_id),
        arg_casts: casts,
        ret_cast,
        can_unwind: rec.u8(S::AbiFlags, abi) & schema::ABI_CAN_UNWIND != 0,
    })
}

fn scalar(rec: &Record, id: u32) -> Option<Scalar> {
    if id == NONE {
        return None;
    }
    let code = rec.u8(S::ScPrim, id as usize);
    let union = rec.u8(S::ScFlags, id as usize) & schema::SCALAR_UNION != 0;
    let (prim, signed) = if code & schema::PRIM_POINTER != 0 {
        (Prim::Ptr, false)
    } else if code & schema::PRIM_FLOAT != 0 {
        match code & 0x3f {
            1 => (Prim::F32, false),
            2 => (Prim::F64, false),
            _ => return None,
        }
    } else {
        let prim = match code & 0x1f {
            0 => Prim::I8,
            1 => Prim::I16,
            2 => Prim::I32,
            3 => Prim::I64,
            4 => Prim::I128,
            _ => return None,
        };
        (prim, code & schema::PRIM_SIGNED != 0)
    };
    if union {
        return Some(Scalar::int(prim, signed));
    }
    Some(Scalar {
        prim,
        signed,
        valid_lo: rec.u128(S::ScStart, id as usize),
        valid_hi: rec.u128(S::ScEnd, id as usize),
    })
}

fn layout(world: &mut World, rec: &Record, memo: &mut FastMap<u32, u32>, id: u32) -> Option<u32> {
    if let Some(found) = memo.get(&id) {
        return Some(*found);
    }
    let row = id as usize;
    let size = rec.u64(S::LaySize, row);
    let align = 1u32 << rec.u8(S::LayAlign, row);
    let repr_code = rec.u8(S::LayRepr, row);
    let uninhabited = repr_code & 0x80 != 0;
    let repr = match repr_code & 0x7f {
        schema::REPR_SCALAR => Repr::Scalar(scalar(rec, rec.u32(S::LayScA, row))?),
        schema::REPR_SCALAR_PAIR => Repr::Pair(scalar(rec, rec.u32(S::LayScA, row))?, scalar(rec, rec.u32(S::LayScB, row))?),
        schema::REPR_MEMORY_SIZED => Repr::Memory,
        schema::REPR_MEMORY => Repr::Unsized,
        _ => return None,
    };
    let repr = if uninhabited && size == 0 { Repr::Uninhabited } else { repr };
    let mut offsets = Vec::new();
    if rec.u8(S::LayFields, row) == schema::FIELDS_ARBITRARY {
        for at in rec.csr(S::LayFieldStart, row) {
            offsets.push(rec.u64(S::FieldOffset, at));
        }
    }
    let variants_kind = rec.u8(S::LayVariants, row);
    let mut variants = Vec::new();
    let mut tag = None;
    let mut variant = NONE;
    match variants_kind {
        schema::VARIANTS_SINGLE => variant = rec.u32(S::LayVariantIndex, row),
        schema::VARIANTS_DIRECT | schema::VARIANTS_NICHE => {
            let tag_scalar = scalar(rec, rec.u32(S::LayTag, row))?;
            let tag_field = rec.u32(S::LayTagField, row) as usize;
            let offset = *offsets.get(tag_field)?;
            let encoding = if variants_kind == schema::VARIANTS_DIRECT {
                Encoding::Direct
            } else {
                Encoding::Niche {
                    untagged: rec.u32(S::LayUntagged, row),
                    lo: rec.u32(S::LayNicheLo, row),
                    hi: rec.u32(S::LayNicheHi, row),
                    start: rec.u128(S::LayNicheStart, row),
                }
            };
            tag = Some((tag_scalar, offset, encoding));
            for at in rec.csr(S::LayVariantStart, row) {
                let variant_row = rec.u32(S::VariantLayout, at);
                variants.push(layout(world, rec, memo, variant_row)?);
            }
        }
        _ => {}
    }
    let my = world.layouts.len() as u32;
    let flags = if rec.u32(S::LayTy, row) != NONE && rec.rows(S::LayFlags) > row {
        Some(rec.u8(S::LayFlags, row))
    } else {
        None
    };
    world.layouts.push(std::sync::Arc::new(Layout {
        size,
        align,
        repr,
        offsets,
        variant,
        tag,
        variants,
        flags,
    }));
    memo.insert(id, my);
    Some(my)
}

pub fn load(world: &mut World, bytes: &'static [u8], deps: Vec<&'static [u8]>) -> Result<(), String> {
    let local_index = deps.len();
    let mut all = deps;
    all.push(bytes);
    world.load_records(all, Some(local_index))
}

fn local_rec_kind(code: u8) -> Option<DefKind> {
    match code {
        x if x == schema::DefKind::Mod as u8 => Some(DefKind::Mod),
        x if x == schema::DefKind::Struct as u8 => Some(DefKind::Struct),
        x if x == schema::DefKind::Union as u8 => Some(DefKind::Union),
        x if x == schema::DefKind::Enum as u8 => Some(DefKind::Enum),
        x if x == schema::DefKind::Variant as u8 => Some(DefKind::Variant),
        x if x == schema::DefKind::Trait as u8 || x == schema::DefKind::TraitAlias as u8 => Some(DefKind::Trait),
        x if x == schema::DefKind::TyAlias as u8 => Some(DefKind::TyAlias),
        x if x == schema::DefKind::ForeignTy as u8 => Some(DefKind::Foreign),
        x if x == schema::DefKind::AssocTy as u8 => Some(DefKind::AssocTy),
        x if x == schema::DefKind::Fn as u8 => Some(DefKind::Fn),
        x if x == schema::DefKind::Const as u8 => Some(DefKind::Const),
        x if x == schema::DefKind::Static as u8 => Some(DefKind::Static),
        x if x == schema::DefKind::AssocFn as u8 => Some(DefKind::AssocFn),
        x if x == schema::DefKind::AssocConst as u8 => Some(DefKind::AssocConst),
        x if x == schema::DefKind::Macro as u8 => Some(DefKind::Macro),
        x if x == schema::DefKind::OpaqueTy as u8 => Some(DefKind::Opaque),
        x if x == schema::DefKind::Impl as u8 => Some(DefKind::Impl),
        _ => None,
    }
}

pub fn import_local(world: &mut World) -> Result<ImportStats, String> {
    let local = world.ext.local_rec.ok_or("no local record")?;
    let rec = world.ext.recs[local as usize];
    let mut stats = ImportStats::default();
    let krate = rec.krate().to_string();
    let rec_root = (0..rec.defs() as u32).find(|&d| {
        rec.def_flags(d) & schema::DEF_FOREIGN == 0 && rec.def_parent(d) == NONE && rec.str(rec.u32(S::DefKrate, d as usize)) == krate
    });
    let mut matched: Vec<(u32, u32)> = Vec::new();
    let mut children_by_parent: FastMap<(u32, String, DefKind), Vec<u32>> = FastMap::default();
    let mut has_children: FastSet<u32> = FastSet::default();
    for def in 1..world.def_kind.len() as u32 {
        if world.ext.def_src.contains_key(&def) {
            continue;
        }
        let parent = world.def_parent[def as usize];
        let seg = world.name(def).to_string();
        let kind = world.kind(def);
        has_children.insert(parent);
        children_by_parent.entry((parent, seg, kind)).or_default().push(def);
    }
    if let Some(root_rec) = rec_root {
        let mut frontier: FastMap<u32, u32> = FastMap::default();
        frontier.insert(root_rec, 0);
        for (&w_def, &(r_id, r_def)) in &world.ext.def_src {
            if r_id == local && has_children.contains(&w_def) {
                frontier.insert(r_def, w_def);
            }
        }
        let mut rec_matches: FastMap<(u32, String, DefKind), Option<u32>> = FastMap::default();
        while !frontier.is_empty() {
            let mut next_frontier: FastMap<u32, u32> = FastMap::default();
            rec_matches.clear();
            for d in 0..rec.defs() as u32 {
                if rec.def_flags(d) & schema::DEF_FOREIGN != 0 {
                    continue;
                }
                let Some(kind) = local_rec_kind(rec.def_kind(d)) else {
                    continue;
                };
                let mut rp = rec.def_parent(d);
                if rp != NONE && rec.def_kind(rp) == schema::DefKind::ForeignMod as u8 {
                    rp = rec.def_parent(rp);
                }
                let Some(&wp) = frontier.get(&rp) else {
                    continue;
                };
                let raw_seg = rec.def_segment(d);
                let seg = raw_seg.rsplit("::").next().unwrap_or(raw_seg);
                let key = (wp, seg.to_string(), kind);
                if children_by_parent.contains_key(&key) {
                    rec_matches.entry(key).and_modify(|slot| *slot = None).or_insert(Some(d));
                }
            }
            for (key, found_opt) in rec_matches.drain() {
                let Some(list) = children_by_parent.get(&key) else {
                    continue;
                };
                let Some(found) = found_opt else {
                    stats.ambiguous += list.len() as u32;
                    continue;
                };
                if list.len() > 1 {
                    stats.ambiguous += list.len() as u32;
                    continue;
                }
                let def = list[0];
                let hash = rec.def_hash(found);
                world.ext.def_of_hash.insert(hash, def);
                world.ext.def_src.insert(def, (local, found));
                world.def_hash.insert(def, hash);
                if let Some(kernel) = Kernel::from_export_code(rec.def_kernel(found)) {
                    std::sync::Arc::make_mut(&mut world.kernel_defs).insert(def, kernel);
                }
                matched.push((found, def));
                stats.defs_matched += 1;
                if has_children.contains(&def) {
                    next_frontier.insert(found, def);
                }
            }
            frontier = next_frontier;
        }
    }
    for (row, def) in matched {
        if !matches!(world.kind(def), DefKind::Fn | DefKind::AssocFn) {
            continue;
        }
        let ty_id = rec.def_type(row);
        if ty_id == NONE {
            continue;
        }
        let theirs = world.rec_ty(local, ty_id);
        if theirs != Some(world.def_ty[def as usize]) {
            stats.signatures_differ += 1;
            world.def_ty[def as usize] = crate::ty::Ty::NONE;
        }
    }
    let local_stable = rec.stable_crate_id();
    let mut layout_recs = vec![local];
    for (idx, other) in world.ext.recs.iter().enumerate() {
        let id = idx as u16;
        if id == local {
            continue;
        }
        if other.krate() == krate && other.stable_crate_id() == local_stable {
            std::sync::Arc::make_mut(&mut world.ext.local_shards).insert(id);
            layout_recs.push(id);
        } else if other.rows(S::LayTy) > 0
            && other.rows(S::ChildName) == 0
            && other.rows(S::LangName) == 0
            && other.rows(S::ImplDef) == 0
            && other.rows(S::MirDef) == 0
        {
            layout_recs.push(id);
        }
    }
    for &rec_id in &layout_recs {
        let shard = world.ext.recs[rec_id as usize];
        stats.monos += shard.rows(S::MonoDef) as u32;
    }
    world.ext.layout_recs = std::sync::Arc::new(layout_recs);
    world.exported = true;
    Ok(stats)
}

fn search_layout_recs(world: &mut World, ty: Ty, start: usize) -> Option<u32> {
    if start == 0 {
        let key = world.ty_fp(ty)?;
        world.ensure_layout_index();
        let start_idx = world.ext.layout_by_key_sorted.partition_point(|e| e.0 < key);
        let mut i = start_idx;
        while i < world.ext.layout_by_key_sorted.len() {
            let (k, rec_id, row) = world.ext.layout_by_key_sorted[i];
            if k != key {
                break;
            }
            i += 1;
            let rec = world.ext.recs[rec_id as usize];
            let ty_id = rec.u32(S::LayTy, row as usize);
            if world.rec_ty(rec_id, ty_id) == Some(ty) {
                let mut memo = FastMap::default();
                let id = layout(world, &rec, &mut memo, row)?;
                world.set_layout_id(ty, id);
                return Some(id);
            }
        }
        return None;
    }
    if !world.ty_all_hashed(ty) {
        return None;
    }
    let rec_ids: Vec<u16> = world.ext.layout_recs[start..].to_vec();
    search_layout_in_recs(world, ty, &rec_ids)
}

fn search_layout_in_recs(world: &mut World, ty: Ty, rec_ids: &[u16]) -> Option<u32> {
    let kind = world.tys.kind(ty);
    match kind {
        K::Adt | K::Closure => {
            let def = world.tys.a(ty);
            let hash = *world.def_hash.get(&def)?;
            let want = if kind == K::Adt { schema::Ty::Adt } else { schema::Ty::Closure };
            for &rec_id in rec_ids {
                let rec = world.ext.recs[rec_id as usize];
                let Some(rec_def) = rec.find_def(hash) else {
                    continue;
                };
                for row in 0..rec.rows(S::LayTy) {
                    let ty_id = rec.u32(S::LayTy, row);
                    if ty_id == NONE {
                        continue;
                    }
                    let rk = rec.ty_kind(ty_id);
                    let matched = if want == schema::Ty::Closure {
                        rk == schema::Ty::Closure && rec.ty_ops(ty_id)[0] == rec_def
                    } else {
                        (matches!(
                            rk,
                            schema::Ty::Adt | schema::Ty::Closure | schema::Ty::Coroutine | schema::Ty::CoroutineWitness
                        ) && rec.ty_ops(ty_id)[0] == rec_def)
                            || (rk == schema::Ty::Alias && rec.ty_ops(ty_id)[0] == schema::ALIAS_OPAQUE && rec.ty_ops(ty_id)[1] == rec_def)
                    };
                    if !matched {
                        continue;
                    }
                    if world.rec_ty(rec_id, ty_id) == Some(ty) {
                        let mut memo = FastMap::default();
                        let id = layout(world, &rec, &mut memo, row as u32)?;
                        world.set_layout_id(ty, id);
                        return Some(id);
                    }
                }
            }
            None
        }
        K::Tuple => {
            let want_len = world.tys.args_of(ty).len();
            for &rec_id in rec_ids {
                let rec = world.ext.recs[rec_id as usize];
                for row in 0..rec.rows(S::LayTy) {
                    let ty_id = rec.u32(S::LayTy, row);
                    if ty_id == NONE {
                        continue;
                    }
                    if rec.ty_kind(ty_id) != schema::Ty::Tuple || rec.list_len(rec.ty_list(ty_id)) != want_len {
                        continue;
                    }
                    if world.rec_ty(rec_id, ty_id) == Some(ty) {
                        let mut memo = FastMap::default();
                        let id = layout(world, &rec, &mut memo, row as u32)?;
                        world.set_layout_id(ty, id);
                        return Some(id);
                    }
                }
            }
            None
        }
        K::Array => {
            let want_len = world.tys.b(ty);
            for &rec_id in rec_ids {
                let rec = world.ext.recs[rec_id as usize];
                for row in 0..rec.rows(S::LayTy) {
                    let ty_id = rec.u32(S::LayTy, row);
                    if ty_id == NONE {
                        continue;
                    }
                    if rec.ty_kind(ty_id) != schema::Ty::Array || rec.ty_ops(ty_id)[1] != want_len {
                        continue;
                    }
                    if world.rec_ty(rec_id, ty_id) == Some(ty) {
                        let mut memo = FastMap::default();
                        let id = layout(world, &rec, &mut memo, row as u32)?;
                        world.set_layout_id(ty, id);
                        return Some(id);
                    }
                }
            }
            None
        }
        _ => {
            let want = match kind {
                K::Ref | K::RefMut => Some(schema::Ty::Ref),
                K::Ptr | K::PtrMut => Some(schema::Ty::RawPtr),
                K::Slice => Some(schema::Ty::Slice),
                K::Dyn => Some(schema::Ty::Dynamic),
                K::FnPtr => Some(schema::Ty::FnPtr),
                _ => None,
            };
            for &rec_id in rec_ids {
                let rec = world.ext.recs[rec_id as usize];
                for row in 0..rec.rows(S::LayTy) {
                    let ty_id = rec.u32(S::LayTy, row);
                    if ty_id == NONE {
                        continue;
                    }
                    if let Some(w) = want
                        && rec.ty_kind(ty_id) != w
                    {
                        continue;
                    }
                    if world.rec_ty(rec_id, ty_id) == Some(ty) {
                        let mut memo = FastMap::default();
                        let id = layout(world, &rec, &mut memo, row as u32)?;
                        world.set_layout_id(ty, id);
                        return Some(id);
                    }
                }
            }
            None
        }
    }
}

fn search_foreign_nrx_layouts(world: &mut World, ty: Ty) -> Option<u32> {
    let n_recs = world.ext.recs.len();
    if world.ext.layout_recs.len() >= n_recs {
        return None;
    }
    let mut indexed_mask = 0u64;
    let use_mask = n_recs <= 64;
    if use_mask {
        for &id in world.ext.layout_recs.iter() {
            indexed_mask |= 1u64 << (id as u32);
        }
    }
    let mut def_rec: Option<u16> = None;
    if world.tys.kind(ty) == K::Adt {
        let def = world.tys.a(ty);
        if let Some(&(rec_id, _)) = world.ext.def_src.get(&def)
            && world.ext.recs[rec_id as usize].rows(S::LayTy) > 0
            && !(if use_mask {
                (indexed_mask & (1u64 << (rec_id as u32))) != 0
            } else {
                world.ext.layout_recs.contains(&rec_id)
            })
        {
            if !world.ty_all_hashed(ty) {
                return None;
            }
            def_rec = Some(rec_id);
            if let Some(id) = search_layout_in_recs(world, ty, &[rec_id]) {
                return Some(id);
            }
        }
    }
    let mut has_unindexed = false;
    for (idx, rec) in world.ext.recs.iter().enumerate() {
        let id = idx as u16;
        let indexed = if use_mask {
            (indexed_mask & (1u64 << (id as u32))) != 0
        } else {
            world.ext.layout_recs.contains(&id)
        };
        if Some(id) != def_rec && rec.rows(S::LayTy) > 0 && !indexed {
            has_unindexed = true;
            break;
        }
    }
    if !has_unindexed || !world.ty_all_hashed(ty) {
        return None;
    }
    let mut extra: Vec<u16> = Vec::new();
    for (idx, rec) in world.ext.recs.iter().enumerate() {
        let id = idx as u16;
        let indexed = if use_mask {
            (indexed_mask & (1u64 << (id as u32))) != 0
        } else {
            world.ext.layout_recs.contains(&id)
        };
        if Some(id) != def_rec && rec.rows(S::LayTy) > 0 && !indexed {
            extra.push(id);
        }
    }
    search_layout_in_recs(world, ty, &extra)
}

pub fn lookup_layout(world: &mut World, ty: Ty) -> Option<u32> {
    if let Some(id) = world.layout_id(ty) {
        return Some(id);
    }
    if world.ext.layout_miss.contains(&ty) {
        return None;
    }
    if let Ok(Some(id)) = crate::layout::path_family_layout(world, ty) {
        return Some(id);
    }
    let found = search_layout_recs(world, ty, 0)
        .or_else(|| search_foreign_nrx_layouts(world, ty))
        .or_else(|| {
            loop {
                let prev = world.ext.layout_recs.len();
                if !world.load_next_upstream_dir() {
                    return None;
                }
                if let Some(id) = search_layout_recs(world, ty, prev) {
                    return Some(id);
                }
            }
        });
    if let Some(id) = found {
        return Some(crate::layout::refine_imported_layout(world, ty, id).unwrap_or(id));
    }
    world.ext.layout_miss.insert(ty);
    None
}
