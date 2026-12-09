use nanorust_export::{Builder, S, schema};
use nanorust_front::lower::{cold_fn_symbol, fn_abi};
use nanorust_front::program::ColdProgram;
use nanorust_front::ty::{K, Ty};
use nanorust_front::world::{DefKind, Encoding, NONE, Pass, Prim, Repr, Scalar, World};
use nanorust_ir::{FastMap, FastSet, Linkage, ParamKind, Signature, Type};
use std::collections::BTreeMap;

pub fn emit_nrx(crate_name: &str, built: &mut ColdProgram) -> Vec<u8> {
    let mut out = Vec::new();
    emit_nrx_into(crate_name, built, &mut out);
    out
}

pub fn emit_nrx_into(crate_name: &str, built: &mut ColdProgram, out: &mut Vec<u8>) {
    let mut b = Builder::new();
    let world = &mut built.world;
    let total_defs = world.def_kind.len();
    let mut def_map = vec![NONE; total_defs];
    let stable_crate_id = fnv1a_64(crate_name.as_bytes());
    let local_krate_str = b.str(crate_name);

    for (def, slot) in def_map.iter_mut().enumerate() {
        let def_u32 = def as u32;
        if let Some(&(rec_id, rec_def)) = world.ext.def_src.get(&def_u32) {
            let rec = world.ext.recs[rec_id as usize];
            let hash = rec.def_hash(rec_def);
            let mut path = String::new();
            rec.def_path(rec_def, &mut path);
            let name = rec.def_name(rec_def);
            let kind = schema::DefKind::from_u8(rec.def_kind(rec_def)).unwrap_or(schema::DefKind::Mod);
            let krate = rec.str(rec.u32(S::DefKrate, rec_def as usize));
            let flags = rec.def_flags(rec_def) | schema::DEF_FOREIGN;
            *slot = b.def(hash, &path, name, kind, krate, flags);
            continue;
        }
        let kind = map_def_kind(world.kind(def_u32));
        let path = local_def_path(world, def_u32, crate_name);
        let name = world.name(def_u32);
        let hash = stable_def_hash(stable_crate_id, &path, kind as u8, def_u32);
        *slot = b.def_with_krate(hash, &path, name, kind, local_krate_str, schema::DEF_PUBLIC);
    }

    for def in 0..total_defs {
        let row = def_map[def];
        if row == NONE {
            continue;
        }
        let parent = world.def_parent[def];
        let parent_row = if parent != NONE && (parent as usize) < def_map.len() && parent as usize != def {
            def_map[parent as usize]
        } else {
            NONE
        };
        b.set(S::DefParent, row, parent_row as u128);
    }

    let erased_region = b.region(schema::Region::Erased, 0, 0);
    let mut ty_memo: FastMap<Ty, u32> = FastMap::default();

    for def in 0..total_defs {
        let def_u32 = def as u32;
        if world.ext.def_src.contains_key(&def_u32) {
            continue;
        }
        let row = def_map[def];
        if row == NONE {
            continue;
        }
        let n_params = world.def_params[def];
        if n_params > 0 {
            let gen_row = b.rows(S::GenParent);
            let parent_gen = {
                let p = world.def_parent[def];
                if p != NONE && (p as usize) < def_map.len() {
                    let pr = def_map[p as usize];
                    if pr != NONE { b.get_u32(S::DefGenerics, pr) } else { NONE }
                } else {
                    NONE
                }
            };
            b.push_u32(S::GenParent, parent_gen);
            b.push_u8(S::GenFlags, 0);
            b.open(S::GenParamStart);
            for i in 0..n_params {
                let pname = b.str(&format!("T{i}"));
                b.push_u32(S::ParamName, pname);
                b.push_u8(S::ParamKind, schema::PARAM_TYPE);
                b.push_u32(S::ParamIndex, i);
                b.push_u32(S::ParamDef, row);
                b.push_u32(S::ParamDefault, NONE);
            }
            let empty_preds = b.list(&[]);
            b.push_u32(S::GenPreds, empty_preds);
            b.set(S::DefGenerics, row, gen_row as u128);
        }

        let ty = world.def_ty[def];
        if !ty.is_none() {
            let ety = export_ty(world, &mut b, &def_map, erased_region, ty, &mut ty_memo);
            b.set(S::DefType, row, ety as u128);
        }
    }

    for def in 0..total_defs {
        let def_u32 = def as u32;
        if world.ext.def_src.contains_key(&def_u32) {
            continue;
        }
        let kind = world.kind(def_u32);
        let adt_kind = match kind {
            DefKind::Struct => schema::ADT_STRUCT,
            DefKind::Enum => schema::ADT_ENUM,
            DefKind::Union => schema::ADT_UNION,
            _ => continue,
        };
        let adt_row = b.rows(S::AdtDef);
        b.push_u32(S::AdtDef, def_map[def]);
        b.push_u8(S::AdtKind, adt_kind);
        b.push_u32(S::AdtRepr, 0);
        b.open(S::AdtVariantStart);

        let variants: Vec<u32> = if kind == DefKind::Enum {
            world.def_variants[def].clone()
        } else {
            vec![def_u32]
        };
        for &vdef in &variants {
            let vidx = vdef as usize;
            let vrow = def_map[vidx];
            let vname = b.str(world.name(vdef));
            let discr = if vidx < world.def_discr.len() { world.def_discr[vidx] } else { 0 };
            let ctor = if vidx < world.def_ctor_fn.len() && world.def_ctor_fn[vidx] {
                schema::CTOR_FN
            } else {
                schema::CTOR_NONE
            };
            b.push_u32(S::VarDef, vrow);
            b.push_u32(S::VarName, vname);
            b.push_u128(S::VarDiscr, discr);
            b.push_u8(S::VarCtor, ctor);
            b.open(S::VarFieldStart);

            let fields = world.def_fields[vidx].clone();
            for field in fields {
                let fname = b.str(world.syms.str(field.name));
                let fdef_row = if field.def != NONE && (field.def as usize) < def_map.len() {
                    def_map[field.def as usize]
                } else {
                    NONE
                };
                let fty = export_ty(world, &mut b, &def_map, erased_region, field.ty, &mut ty_memo);
                b.push_u32(S::FieldDef, fdef_row);
                b.push_u32(S::FieldName, fname);
                b.push_u32(S::FieldTy, fty);
                b.push_u8(S::FieldVis, 1);
            }
        }
        b.set(S::DefExtra, def_map[def], adt_row as u128);
    }

    let mut children_by_parent: FastMap<u32, Vec<u32>> = FastMap::default();
    for (def, &p) in world.def_parent.iter().enumerate().take(total_defs) {
        if p != NONE && (p as usize) < total_defs && p as usize != def {
            children_by_parent.entry(p).or_default().push(def as u32);
        }
    }

    let mut assoc_rows: FastMap<u32, u32> = FastMap::default();
    for def in 0..total_defs {
        let def_u32 = def as u32;
        if world.ext.def_src.contains_key(&def_u32) {
            continue;
        }
        let akind = match world.kind(def_u32) {
            DefKind::AssocFn => schema::ASSOC_FN,
            DefKind::AssocConst => schema::ASSOC_CONST,
            DefKind::AssocTy => schema::ASSOC_TYPE,
            _ => continue,
        };
        let parent = world.def_parent[def];
        let container = if parent != NONE && (parent as usize) < def_map.len() {
            def_map[parent as usize]
        } else {
            NONE
        };
        let arow = b.rows(S::AssocDef);
        let aname = b.str(world.name(def_u32));
        let mut aflags = 0u8;
        if def < world.def_has_self.len() && world.def_has_self[def] {
            aflags |= schema::ASSOC_HAS_SELF;
        }
        b.push_u32(S::AssocDef, def_map[def]);
        b.push_u8(S::AssocKind, akind);
        b.push_u32(S::AssocName, aname);
        b.push_u32(S::AssocContainer, container);
        b.push_u32(S::AssocTraitItem, NONE);
        b.push_u8(S::AssocFlags, aflags);
        assoc_rows.insert(def_u32, arow);
    }

    for (def, &def_row) in def_map.iter().enumerate() {
        let def_u32 = def as u32;
        if world.ext.def_src.contains_key(&def_u32) || world.kind(def_u32) != DefKind::Trait {
            continue;
        }
        let mut items = Vec::new();
        if let Some(kids) = children_by_parent.get(&def_u32) {
            for &kid in kids {
                if let Some(&arow) = assoc_rows.get(&kid) {
                    items.push(arow);
                }
            }
        }
        let assoc_list = b.list(&items);
        let trow = b.rows(S::TraitDef);
        b.push_u32(S::TraitDef, def_row);
        b.push_u32(S::TraitFlags, 0);
        b.push_u32(S::TraitAssoc, assoc_list);
        b.set(S::DefExtra, def_row, trow as u128);
    }

    for def in 0..total_defs {
        let def_u32 = def as u32;
        if world.ext.def_src.contains_key(&def_u32) || world.kind(def_u32) != DefKind::Impl {
            continue;
        }
        let Some(&self_ty) = world.impl_self.get(&def_u32) else {
            continue;
        };
        let self_ety = export_ty(world, &mut b, &def_map, erased_region, self_ty, &mut ty_memo);
        let (trait_row, trait_list) = if let Some((tdef, targs)) = world.impl_trait.get(&def_u32).cloned() {
            let trow = if (tdef as usize) < def_map.len() {
                def_map[tdef as usize]
            } else {
                NONE
            };
            let mut arg_ids = Vec::with_capacity(targs.len() + 1);
            arg_ids.push(schema::tagged(schema::TAG_TY, self_ety));
            for targ in targs {
                let ety = export_ty(world, &mut b, &def_map, erased_region, targ, &mut ty_memo);
                arg_ids.push(schema::tagged(schema::TAG_TY, ety));
            }
            (trow, b.list(&arg_ids))
        } else {
            (NONE, b.list(&[]))
        };
        let simple_hash = simple_self_hash(world, &b, &def_map, self_ty);
        let mut items = Vec::new();
        if let Some(kids) = children_by_parent.get(&def_u32) {
            for &kid in kids {
                if let Some(&arow) = assoc_rows.get(&kid) {
                    items.push(arow);
                }
            }
        }
        let assoc_list = b.list(&items);
        let irow = b.rows(S::ImplDef);
        b.push_u32(S::ImplDef, def_map[def]);
        b.push_u32(S::ImplTrait, trait_row);
        b.push_u32(S::ImplList, trait_list);
        b.push_u32(S::ImplSelf, self_ety);
        b.push_u32(S::ImplFlags, 0);
        b.push_u128(S::ImplSimple, simple_hash);
        b.push_u32(S::ImplAssoc, assoc_list);
        b.set(S::DefExtra, def_map[def], irow as u128);
    }

    let mut combined_children: BTreeMap<(u32, String, u32), u8> = BTreeMap::new();
    for (&(mod_def, name_sym), &target_def) in &world.types_ns {
        if (mod_def as usize) < total_defs
            && (target_def as usize) < total_defs
            && !world.ext.def_src.contains_key(&mod_def)
            && def_map[mod_def as usize] != NONE
            && def_map[target_def as usize] != NONE
        {
            let key = (
                def_map[mod_def as usize],
                world.syms.str(name_sym).to_string(),
                def_map[target_def as usize],
            );
            *combined_children.entry(key).or_insert(schema::CHILD_PUBLIC) |= schema::CHILD_NS_TYPE;
        }
    }
    for (&(mod_def, name_sym), &target_def) in &world.values_ns {
        if (mod_def as usize) < total_defs
            && (target_def as usize) < total_defs
            && !world.ext.def_src.contains_key(&mod_def)
            && def_map[mod_def as usize] != NONE
            && def_map[target_def as usize] != NONE
        {
            let key = (
                def_map[mod_def as usize],
                world.syms.str(name_sym).to_string(),
                def_map[target_def as usize],
            );
            *combined_children.entry(key).or_insert(schema::CHILD_PUBLIC) |= schema::CHILD_NS_VALUE;
        }
    }
    for ((mod_row, name, res_row), flags) in combined_children {
        let name_id = b.str(&name);
        b.push_u32(S::ChildModule, mod_row);
        b.push_u32(S::ChildName, name_id);
        b.push_u32(S::ChildRes, res_row);
        b.push_u8(S::ChildPrim, 0);
        b.push_u8(S::ChildFlags, flags);
    }

    let mut layout_memo: FastMap<u32, u32> = FastMap::default();
    let num_tys = world.layout_of.len();
    for ty_idx in 0..num_tys {
        let lid = world.layout_of[ty_idx];
        if lid == NONE || (lid as usize) >= world.layouts.len() {
            continue;
        }
        let ty = Ty(ty_idx as u32);
        if world.tys.has_param(ty) || world.tys.has_infer(ty) {
            continue;
        }
        let ety = export_ty(world, &mut b, &def_map, erased_region, ty, &mut ty_memo);
        let _ = export_layout(world, &mut b, lid, ety, &mut layout_memo);
    }

    let emitted_symbols: FastSet<String> = built
        .module
        .funcs
        .iter()
        .filter(|f| f.body.is_some() && f.linkage == Linkage::Export)
        .map(|f| f.name.clone())
        .collect();
    let mut exported_mono_symbols: FastSet<String> = FastSet::default();

    for def in 0..total_defs {
        let def_u32 = def as u32;
        if world.ext.def_src.contains_key(&def_u32)
            || !matches!(world.kind(def_u32), DefKind::Fn | DefKind::AssocFn)
            || world.def_params[def] != 0
            || world.def_ty[def].is_none()
        {
            continue;
        }
        let symbol = if world.name(def_u32) == "main" && world.def_parent[def] == 0 {
            "main".to_string()
        } else {
            cold_fn_symbol(crate_name, world, def_u32, &[])
        };
        if !emitted_symbols.contains(symbol.as_str()) || !exported_mono_symbols.insert(symbol.clone()) {
            continue;
        }
        let sig_ty = world.def_ty[def];
        let Ok((sig, arg_passes, ret_pass)) = fn_abi(world, sig_ty) else {
            continue;
        };
        let abi_row = b.rows(S::AbiConv);
        b.push_u8(S::AbiConv, 0);
        b.push_u8(S::AbiFlags, schema::ABI_CAN_UNWIND);
        b.open(S::AbiArgStart);
        let mut all_passes = Vec::with_capacity(arg_passes.len() + 1);
        all_passes.push(ret_pass);
        all_passes.extend_from_slice(&arg_passes);
        for pass in all_passes {
            b.push_u8(S::ArgMode, export_pass_mode(pass));
            b.push_u32(S::ArgLayout, NONE);
            b.push_u32(S::ArgAttrs, 0);
            b.open(S::ArgCastStart);
        }
        let empty_list = b.list(&[]);
        let sym_id = b.str(&symbol);
        let sig_id = b.str(&format_sig(&sig));
        b.push_u32(S::MonoDef, def_map[def]);
        b.push_u32(S::MonoList, empty_list);
        b.push_u8(S::MonoKind, schema::MONO_ITEM);
        b.push_u32(S::MonoSymbol, sym_id);
        b.push_u32(S::MonoAbi, abi_row);
        b.push_u32(S::MonoSig, sig_id);
        b.push_u8(S::MonoShim, 0);
    }

    let mut world_monos: Vec<ExportMono> = Vec::new();
    for (&(def, _), &mono_idx) in &world.monos {
        let Some(mono) = world.mono.get(mono_idx as usize) else {
            continue;
        };
        if !mono.local || !exported_mono_symbols.insert(mono.symbol.clone()) {
            continue;
        }
        if (def as usize) >= def_map.len() || def_map[def as usize] == NONE {
            continue;
        }
        world_monos.push(ExportMono {
            def_row: def_map[def as usize],
            symbol: mono.symbol.clone(),
            sig: mono.sig.clone(),
            ret_pass: mono.ret,
            arg_passes: mono.args.clone(),
            ret_cast: mono.ret_cast.clone(),
            arg_casts: mono.arg_casts.clone(),
            can_unwind: mono.can_unwind,
        });
    }
    world_monos.sort_by(|a, c| a.symbol.cmp(&c.symbol));
    for m in world_monos {
        let abi_row = b.rows(S::AbiConv);
        b.push_u8(S::AbiConv, 0);
        b.push_u8(S::AbiFlags, if m.can_unwind { schema::ABI_CAN_UNWIND } else { 0 });
        b.open(S::AbiArgStart);
        push_arg_pass(&mut b, m.ret_pass, &m.ret_cast);
        for (idx, &pass) in m.arg_passes.iter().enumerate() {
            let cast = m.arg_casts.get(idx).map(|v| v.as_slice()).unwrap_or(&[]);
            push_arg_pass(&mut b, pass, cast);
        }
        let empty_list = b.list(&[]);
        let sym_id = b.str(&m.symbol);
        let sig_id = b.str(&format_sig(&m.sig));
        b.push_u32(S::MonoDef, m.def_row);
        b.push_u32(S::MonoList, empty_list);
        b.push_u8(S::MonoKind, schema::MONO_ITEM);
        b.push_u32(S::MonoSymbol, sym_id);
        b.push_u32(S::MonoAbi, abi_row);
        b.push_u32(S::MonoSig, sig_id);
        b.push_u8(S::MonoShim, 0);
    }

    b.finish(crate_name, stable_crate_id, out);
}

struct ExportMono {
    def_row: u32,
    symbol: String,
    sig: Signature,
    ret_pass: Pass,
    arg_passes: Vec<Pass>,
    ret_cast: Vec<(u64, Type)>,
    arg_casts: Vec<Vec<(u64, Type)>>,
    can_unwind: bool,
}

fn push_arg_pass(b: &mut Builder, pass: Pass, cast: &[(u64, Type)]) {
    b.push_u8(S::ArgMode, export_pass_mode(pass));
    b.push_u32(S::ArgLayout, NONE);
    b.push_u32(S::ArgAttrs, 0);
    b.open(S::ArgCastStart);
    for &(off, ty) in cast {
        b.push(S::CastOffset, off as u128);
        b.push_u8(S::CastType, ir_type_code(ty));
    }
}

fn fnv1a_64(bytes: &[u8]) -> u64 {
    let mut h = 0xcbf2_9ce4_8422_2325u64;
    for &b in bytes {
        h ^= b as u64;
        h = h.wrapping_mul(0x0000_0100_0000_01b3);
    }
    h
}

fn stable_def_hash(stable_crate_id: u64, path: &str, kind: u8, def: u32) -> u128 {
    let mut lo = 0xcbf2_9ce4_8422_2325u64;
    for &b in path.as_bytes() {
        lo = (lo ^ b as u64).wrapping_mul(0x0000_0100_0000_01b3);
    }
    lo = (lo ^ kind as u64).wrapping_mul(0x0000_0100_0000_01b3);
    lo = (lo ^ def as u64).wrapping_mul(0x0000_0100_0000_01b3);
    ((stable_crate_id as u128) << 64) | (lo as u128)
}

fn local_def_path(world: &World, def: u32, crate_name: &str) -> String {
    let mut segs: Vec<&str> = Vec::new();
    let mut cur = def;
    let mut depth = 0usize;
    while cur != NONE && (cur as usize) < world.def_parent.len() && depth < 64 {
        depth += 1;
        let parent = world.def_parent[cur as usize];
        if parent == NONE || parent == cur {
            break;
        }
        let name = world.name(cur);
        if !name.is_empty() {
            segs.push(name);
        }
        cur = parent;
    }
    segs.reverse();
    if segs.is_empty() {
        crate_name.to_string()
    } else {
        format!("{crate_name}::{}", segs.join("::"))
    }
}

fn map_def_kind(kind: DefKind) -> schema::DefKind {
    match kind {
        DefKind::Crate | DefKind::Mod => schema::DefKind::Mod,
        DefKind::Fn => schema::DefKind::Fn,
        DefKind::AssocFn => schema::DefKind::AssocFn,
        DefKind::Struct => schema::DefKind::Struct,
        DefKind::Enum => schema::DefKind::Enum,
        DefKind::Union => schema::DefKind::Union,
        DefKind::Variant => schema::DefKind::Variant,
        DefKind::Const => schema::DefKind::Const,
        DefKind::AssocConst => schema::DefKind::AssocConst,
        DefKind::Static => schema::DefKind::Static,
        DefKind::Trait => schema::DefKind::Trait,
        DefKind::Impl => schema::DefKind::Impl,
        DefKind::TyAlias => schema::DefKind::TyAlias,
        DefKind::AssocTy => schema::DefKind::AssocTy,
        DefKind::Use => schema::DefKind::Use,
        DefKind::Macro => schema::DefKind::Macro,
        DefKind::Foreign => schema::DefKind::ForeignTy,
        DefKind::Opaque => schema::DefKind::OpaqueTy,
    }
}

fn export_pass_mode(pass: Pass) -> u8 {
    match pass {
        Pass::Ignore => schema::PASS_IGNORE,
        Pass::Direct => schema::PASS_DIRECT,
        Pass::Pair => schema::PASS_PAIR,
        Pass::Cast => schema::PASS_CAST,
        Pass::Indirect => schema::PASS_INDIRECT,
        Pass::IndirectOnStack => schema::PASS_INDIRECT_ON_STACK,
        Pass::Unsupported => schema::PASS_INDIRECT_UNSIZED,
    }
}

fn export_ty(world: &World, b: &mut Builder, def_map: &[u32], erased_region: u32, ty: Ty, memo: &mut FastMap<Ty, u32>) -> u32 {
    let empty = b.list(&[]);
    if ty.is_none() {
        return b.ty(schema::Ty::Error, 0, 0, 0, empty);
    }
    if let Some(&id) = memo.get(&ty) {
        return id;
    }
    let k = world.tys.kind(ty);
    let a = world.tys.a(ty);
    let b_op = world.tys.b(ty);
    let ety = match k {
        K::Bool => b.ty(schema::Ty::Bool, 0, 0, 0, empty),
        K::Char => b.ty(schema::Ty::Char, 0, 0, 0, empty),
        K::I8 => b.ty(schema::Ty::Int, 1, 0, 0, empty),
        K::I16 => b.ty(schema::Ty::Int, 2, 0, 0, empty),
        K::I32 => b.ty(schema::Ty::Int, 3, 0, 0, empty),
        K::I64 => b.ty(schema::Ty::Int, 4, 0, 0, empty),
        K::I128 => b.ty(schema::Ty::Int, 5, 0, 0, empty),
        K::Isize => b.ty(schema::Ty::Int, 0, 0, 0, empty),
        K::U8 => b.ty(schema::Ty::Uint, 1, 0, 0, empty),
        K::U16 => b.ty(schema::Ty::Uint, 2, 0, 0, empty),
        K::U32 => b.ty(schema::Ty::Uint, 3, 0, 0, empty),
        K::U64 => b.ty(schema::Ty::Uint, 4, 0, 0, empty),
        K::U128 => b.ty(schema::Ty::Uint, 5, 0, 0, empty),
        K::Usize => b.ty(schema::Ty::Uint, 0, 0, 0, empty),
        K::F32 => b.ty(schema::Ty::Float, 1, 0, 0, empty),
        K::F64 => b.ty(schema::Ty::Float, 2, 0, 0, empty),
        K::Str => b.ty(schema::Ty::Str, 0, 0, 0, empty),
        K::Never => b.ty(schema::Ty::Never, 0, 0, 0, empty),
        K::Tuple => {
            let args = world.tys.args_small(ty);
            let items: Vec<u32> = args
                .iter()
                .map(|&item| schema::tagged(schema::TAG_TY, export_ty(world, b, def_map, erased_region, item, memo)))
                .collect();
            let list = b.list(&items);
            b.ty(schema::Ty::Tuple, 0, 0, 0, list)
        }
        K::Ref | K::RefMut => {
            let inner = export_ty(world, b, def_map, erased_region, Ty(a), memo);
            let mutbl = if k == K::RefMut { 1 } else { 0 };
            b.ty(schema::Ty::Ref, inner, mutbl, erased_region, empty)
        }
        K::Ptr | K::PtrMut => {
            let inner = export_ty(world, b, def_map, erased_region, Ty(a), memo);
            let mutbl = if k == K::PtrMut { 1 } else { 0 };
            b.ty(schema::Ty::RawPtr, inner, mutbl, 0, empty)
        }
        K::Slice => {
            let inner = export_ty(world, b, def_map, erased_region, Ty(a), memo);
            b.ty(schema::Ty::Slice, inner, 0, 0, empty)
        }
        K::Array => {
            let inner = export_ty(world, b, def_map, erased_region, Ty(a), memo);
            let usize_ty = b.ty(schema::Ty::Uint, 0, 0, 0, empty);
            let len_const = b.konst(schema::Const::Leaf, usize_ty, 0, empty, b_op as u128);
            b.ty(schema::Ty::Array, inner, len_const, 0, empty)
        }
        K::Adt => {
            let def_row = if (a as usize) < def_map.len() { def_map[a as usize] } else { NONE };
            if def_row == NONE {
                b.ty(schema::Ty::Error, 0, 0, 0, empty)
            } else {
                let args = world.tys.args_small(ty);
                let items: Vec<u32> = args
                    .iter()
                    .map(|&item| schema::tagged(schema::TAG_TY, export_ty(world, b, def_map, erased_region, item, memo)))
                    .collect();
                let list = b.list(&items);
                b.ty(schema::Ty::Adt, def_row, 0, 0, list)
            }
        }
        K::FnDef => {
            let def_row = if (a as usize) < def_map.len() { def_map[a as usize] } else { NONE };
            if def_row == NONE {
                b.ty(schema::Ty::Error, 0, 0, 0, empty)
            } else {
                let args = world.tys.args_small(ty);
                let items: Vec<u32> = args
                    .iter()
                    .map(|&item| schema::tagged(schema::TAG_TY, export_ty(world, b, def_map, erased_region, item, memo)))
                    .collect();
                let list = b.list(&items);
                b.ty(schema::Ty::FnDef, def_row, 0, 0, list)
            }
        }
        K::FnPtr => {
            let args = world.tys.args_small(ty);
            let items: Vec<u32> = args
                .iter()
                .map(|&item| schema::tagged(schema::TAG_TY, export_ty(world, b, def_map, erased_region, item, memo)))
                .collect();
            let list = b.list(&items);
            let abi = b.str("Rust");
            b.ty(schema::Ty::FnPtr, 0, 0, abi, list)
        }
        K::Param => {
            let name = b.str(&format!("T{a}"));
            b.ty(schema::Ty::Param, a, name, 0, empty)
        }
        K::Alias => {
            let def_row = if (a as usize) < def_map.len() { def_map[a as usize] } else { NONE };
            if def_row == NONE {
                b.ty(schema::Ty::Error, 0, 0, 0, empty)
            } else {
                let args = world.tys.args_small(ty);
                let items: Vec<u32> = args
                    .iter()
                    .map(|&item| schema::tagged(schema::TAG_TY, export_ty(world, b, def_map, erased_region, item, memo)))
                    .collect();
                let list = b.list(&items);
                b.ty(schema::Ty::Alias, schema::ALIAS_PROJECTION, def_row, 0, list)
            }
        }
        _ => b.ty(schema::Ty::Error, 0, 0, 0, empty),
    };
    memo.insert(ty, ety);
    ety
}

fn simple_self_hash(world: &World, b: &Builder, def_map: &[u32], ty: Ty) -> u128 {
    match world.tys.kind(ty) {
        K::Adt => {
            let def = world.tys.a(ty) as usize;
            if def < def_map.len() && def_map[def] != NONE {
                b.def_hash(def_map[def])
            } else {
                0
            }
        }
        _ => 0,
    }
}

fn export_scalar(b: &mut Builder, sc: Scalar) -> u32 {
    let prim = match sc.prim {
        Prim::I8 => {
            if sc.signed {
                schema::PRIM_SIGNED
            } else {
                0
            }
        }
        Prim::I16 => 1 | if sc.signed { schema::PRIM_SIGNED } else { 0 },
        Prim::I32 => 2 | if sc.signed { schema::PRIM_SIGNED } else { 0 },
        Prim::I64 => 3 | if sc.signed { schema::PRIM_SIGNED } else { 0 },
        Prim::I128 => 4 | if sc.signed { schema::PRIM_SIGNED } else { 0 },
        Prim::F32 => schema::PRIM_FLOAT | 1,
        Prim::F64 => schema::PRIM_FLOAT | 2,
        Prim::Ptr => schema::PRIM_POINTER,
    };
    b.scalar(prim, 0, sc.valid_lo, sc.valid_hi)
}

fn export_layout(world: &World, b: &mut Builder, lid: u32, ety: u32, memo: &mut FastMap<u32, u32>) -> u32 {
    if let Some(&row) = memo.get(&lid) {
        return row;
    }
    let lay = world.layouts[lid as usize].clone();
    let mut var_rows = Vec::with_capacity(lay.variants.len());
    for &vlid in &lay.variants {
        let vrow = if vlid != NONE && (vlid as usize) < world.layouts.len() {
            export_layout(world, b, vlid, NONE, memo)
        } else {
            NONE
        };
        var_rows.push(vrow);
    }
    let (repr_code, sc_a, sc_b) = match lay.repr {
        Repr::Uninhabited => (schema::REPR_UNINHABITED, NONE, NONE),
        Repr::Scalar(s) => (schema::REPR_SCALAR, export_scalar(b, s), NONE),
        Repr::Pair(a, c) => (schema::REPR_SCALAR_PAIR, export_scalar(b, a), export_scalar(b, c)),
        Repr::Memory => (schema::REPR_MEMORY, NONE, NONE),
        Repr::Unsized => (schema::REPR_MEMORY, NONE, NONE),
    };
    let (lay_variants, tag_sc, tag_field, niche_lo, niche_hi, niche_start, untagged, niche_off, niche_sc) = if !lay.variants.is_empty() {
        match lay.tag {
            Some((sc, off, Encoding::Direct)) => {
                let s_id = export_scalar(b, sc);
                (schema::VARIANTS_DIRECT, s_id, 0, 0, 0, 0, 0, off, NONE)
            }
            Some((sc, off, Encoding::Niche { untagged, lo, hi, start })) => {
                let s_id = export_scalar(b, sc);
                (schema::VARIANTS_NICHE, s_id, 0, lo, hi, start, untagged, off, s_id)
            }
            None => (schema::VARIANTS_SINGLE, NONE, 0, 0, 0, 0, 0, 0, NONE),
        }
    } else {
        (schema::VARIANTS_SINGLE, NONE, 0, 0, 0, 0, 0, 0, NONE)
    };
    let row = b.rows(S::LayTy);
    b.push_u32(S::LayTy, ety);
    b.push(S::LaySize, lay.size as u128);
    b.push_u32(S::LayAlign, lay.align);
    b.push_u8(S::LayRepr, repr_code);
    b.push_u32(S::LayScA, sc_a);
    b.push_u32(S::LayScB, sc_b);
    b.push_u8(
        S::LayFields,
        if lay.offsets.is_empty() {
            schema::FIELDS_PRIMITIVE
        } else {
            schema::FIELDS_ARBITRARY
        },
    );
    b.open(S::LayFieldStart);
    for (i, &off) in lay.offsets.iter().enumerate() {
        b.push(S::FieldOffset, off as u128);
        b.push_u32(S::FieldMemIndex, i as u32);
    }
    b.push_u8(S::LayVariants, lay_variants);
    b.push_u32(S::LayVariantIndex, if lay.variant == NONE { 0 } else { lay.variant });
    b.push_u32(S::LayTag, tag_sc);
    b.push_u32(S::LayTagField, tag_field);
    b.push_u32(S::LayNicheLo, niche_lo);
    b.push_u32(S::LayNicheHi, niche_hi);
    b.push_u128(S::LayNicheStart, niche_start);
    b.push_u32(S::LayUntagged, untagged);
    b.open(S::LayVariantStart);
    for vr in var_rows {
        b.push_u32(S::VariantLayout, vr);
    }
    b.push(S::LayNicheOffset, niche_off as u128);
    b.push_u32(S::LayNicheScalar, niche_sc);
    b.push_u8(S::LayFlags, lay.flags.unwrap_or(0));
    memo.insert(lid, row);
    row
}

fn format_sig(sig: &Signature) -> String {
    let mut out = String::new();
    out.push_str(sig.call_conv.name());
    out.push_str(" (");
    for (idx, param) in sig.params.iter().enumerate() {
        if idx > 0 {
            out.push_str(", ");
        }
        if sig.variadic == Some(idx as u32) {
            out.push_str("..., ");
        }
        format_param(&mut out, param);
    }
    if sig.variadic == Some(sig.params.len() as u32) {
        if !sig.params.is_empty() {
            out.push_str(", ");
        }
        out.push_str("...");
    }
    out.push_str(") -> (");
    for (idx, ret) in sig.returns.iter().enumerate() {
        if idx > 0 {
            out.push_str(", ");
        }
        format_param(&mut out, ret);
    }
    out.push(')');
    out
}

fn format_param(out: &mut String, param: &nanorust_ir::AbiParam) {
    out.push_str(param.ty.name());
    match param.kind {
        ParamKind::Plain => {}
        ParamKind::Zext => out.push_str(" zext"),
        ParamKind::Sext => out.push_str(" sext"),
        ParamKind::Sret => out.push_str(" sret"),
        ParamKind::Vector => out.push_str(" vector"),
        ParamKind::NoAlias { bytes: 0 } => out.push_str(" noalias"),
        ParamKind::NoAlias { bytes } => out.push_str(&format!(" noalias({bytes})")),
        ParamKind::ByVal { size, align } => out.push_str(&format!(" byval({size}, {align})")),
    }
}

fn ir_type_code(ty: Type) -> u8 {
    Type::ALL.iter().position(|t| *t == ty).unwrap_or(0) as u8
}
