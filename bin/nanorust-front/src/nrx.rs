use nanorust_export::{Builder, S, schema};
use nanorust_front::lower::{cold_fn_symbol, fn_abi};
use nanorust_front::program::ColdProgram;
use nanorust_front::ty::{K, Ty};
use nanorust_front::world::{DefKind, Encoding, NONE, Pass, Prim, Repr, Scalar, World};
use nanorust_ir::{FastSet, Linkage, ParamKind, Signature, Type};
use std::cell::RefCell;
use std::fmt::Write as _;

thread_local! {
    static NRX_BUILDER_POOL: RefCell<Option<Builder>> = const { RefCell::new(None) };
}

fn take_nrx_builder() -> Builder {
    NRX_BUILDER_POOL.with(|cell| {
        if let Some(mut b) = cell.borrow_mut().take() {
            b.clear();
            b
        } else {
            Builder::new()
        }
    })
}

fn put_nrx_builder(b: Builder) {
    NRX_BUILDER_POOL.with(|cell| {
        *cell.borrow_mut() = Some(b);
    });
}

pub fn emit_early_nrx(crate_name: &str, world: &mut World) -> Vec<u8> {
    let mut out = Vec::new();
    emit_nrx_core(crate_name, world, None, &mut out);
    out
}

pub fn emit_nrx(crate_name: &str, built: &mut ColdProgram) -> Vec<u8> {
    let mut out = Vec::new();
    emit_nrx_into(crate_name, built, &mut out);
    out
}

pub fn emit_nrx_parts(crate_name: &str, world: &mut World, module: &nanorust_ir::Module) -> Vec<u8> {
    let mut out = Vec::new();
    emit_nrx_core(crate_name, world, Some(module), &mut out);
    out
}

pub fn emit_nrx_into(crate_name: &str, built: &mut ColdProgram, out: &mut Vec<u8>) {
    emit_nrx_core(crate_name, &mut built.world, Some(&built.module), out);
}

#[inline]
fn bitset_insert(bits: &mut Vec<u64>, idx: usize) -> bool {
    let word = idx >> 6;
    if word >= bits.len() {
        bits.resize(word + 1, 0);
    }
    let mask = 1u64 << (idx & 63);
    let prev = bits[word];
    if (prev & mask) != 0 {
        return false;
    }
    bits[word] = prev | mask;
    true
}

fn emit_nrx_core(crate_name: &str, world: &mut World, module: Option<&nanorust_ir::Module>, out: &mut Vec<u8>) {
    world.sync_nrx_meta();
    let mut b = take_nrx_builder();
    let total_defs = world.def_kind.len();
    let mut is_foreign = vec![false; total_defs];
    for &d in world.ext.def_src.keys() {
        if (d as usize) < total_defs {
            is_foreign[d as usize] = true;
        }
    }
    let mut def_map = vec![NONE; total_defs];
    let stable_crate_id = fnv1a_64(crate_name.as_bytes());
    let local_krate_str = b.str(crate_name);

    let emitted_symbols_pre: FastSet<&str> = match module {
        Some(m) => m
            .funcs
            .iter()
            .filter(|f| f.body.is_some() && f.linkage == Linkage::Export)
            .map(|f| f.name.as_str())
            .collect(),
        None => FastSet::default(),
    };
    let mut export_layout_tys: Vec<Ty> = Vec::new();
    let mut emitted_concrete_fns: Vec<(usize, String)> = Vec::new();
    let mut impl_defs_pre: Vec<u32> = world.impl_self.keys().copied().collect();
    impl_defs_pre.sort_unstable();
    if module.is_some() {
        let mut seen_layout_tys = vec![0u64; world.tys.kind.len().div_ceil(64).max(1)];
        let mut push_lay_ty = |w: &World, ty: Ty| {
            if !ty.is_none() && !w.tys.has_param(ty) && !w.tys.has_infer(ty) && bitset_insert(&mut seen_layout_tys, ty.0 as usize) {
                export_layout_tys.push(ty);
            }
        };
        for def in 0..total_defs {
            let def_u32 = def as u32;
            if is_foreign[def] {
                continue;
            }
            let kind = world.kind(def_u32);
            if matches!(kind, DefKind::Struct | DefKind::Enum | DefKind::Union) && world.def_params[def] == 0 {
                let adt_ty = world.tys.adt(def_u32, &[]);
                push_lay_ty(world, adt_ty);
            }
            let dty = world.def_ty[def];
            if !dty.is_none() && !matches!(kind, DefKind::Fn | DefKind::AssocFn) {
                push_lay_ty(world, dty);
            }
            for field in &world.def_fields[def] {
                push_lay_ty(world, field.ty);
            }
            if matches!(kind, DefKind::Fn | DefKind::AssocFn) && world.def_params[def] == 0 && !dty.is_none() {
                for &pty in world.tys.args_of(dty) {
                    push_lay_ty(world, pty);
                }
                let symbol = if world.name(def_u32) == "main" && world.def_parent[def] == 0 {
                    "main".to_string()
                } else {
                    cold_fn_symbol(crate_name, world, def_u32, &[])
                };
                if emitted_symbols_pre.contains(symbol.as_str()) {
                    emitted_concrete_fns.push((def, symbol));
                }
            }
        }
        for idef in &impl_defs_pre {
            if (*idef as usize) < total_defs && !is_foreign[*idef as usize] {
                push_lay_ty(world, world.impl_self[idef]);
            }
        }
    }

    let mut foreign_bits = vec![0u64; total_defs.div_ceil(64).max(1)];
    let mut foreign_needed: Vec<u32> = Vec::with_capacity(world.ext.def_src.len().min(2048));
    let mut seen_walk_tys = vec![0u64; world.tys.kind.len().div_ceil(64).max(1)];
    fn collect_foreign_in_ty(
        world: &World,
        ty: Ty,
        is_foreign: &[bool],
        seen_tys: &mut Vec<u64>,
        foreign_bits: &mut Vec<u64>,
        out: &mut Vec<u32>,
    ) {
        if ty.is_none() || !bitset_insert(seen_tys, ty.0 as usize) {
            return;
        }
        match world.tys.kind(ty) {
            K::Ref | K::RefMut | K::Ptr | K::PtrMut | K::Array | K::Slice => {
                collect_foreign_in_ty(world, world.tys.inner(ty), is_foreign, seen_tys, foreign_bits, out);
            }
            K::ArrayConst => {
                collect_foreign_in_ty(world, world.tys.inner(ty), is_foreign, seen_tys, foreign_bits, out);
                collect_foreign_in_ty(world, Ty(world.tys.b(ty)), is_foreign, seen_tys, foreign_bits, out);
            }
            K::Adt | K::Alias | K::FnDef | K::Foreign => {
                let d = world.tys.a(ty);
                if (d as usize) < is_foreign.len() && is_foreign[d as usize] && bitset_insert(foreign_bits, d as usize) {
                    out.push(d);
                }
            }
            K::Dyn => {
                let dyn_id = world.tys.a(ty) as usize;
                if let Some(preds) = world.ext.dyn_preds.get(dyn_id) {
                    for (_, _, pargs, pty) in preds {
                        for &a in pargs {
                            collect_foreign_in_ty(world, a, is_foreign, seen_tys, foreign_bits, out);
                        }
                        if let Some(t) = pty {
                            collect_foreign_in_ty(world, *t, is_foreign, seen_tys, foreign_bits, out);
                        }
                    }
                }
            }
            _ => {}
        }
        for &a in world.tys.args_of(ty) {
            collect_foreign_in_ty(world, a, is_foreign, seen_tys, foreign_bits, out);
        }
    }
    for def in 0..total_defs {
        if is_foreign[def] {
            continue;
        }
        collect_foreign_in_ty(
            world,
            world.def_ty[def],
            &is_foreign,
            &mut seen_walk_tys,
            &mut foreign_bits,
            &mut foreign_needed,
        );
        for field in &world.def_fields[def] {
            if field.def != NONE
                && (field.def as usize) < total_defs
                && is_foreign[field.def as usize]
                && bitset_insert(&mut foreign_bits, field.def as usize)
            {
                foreign_needed.push(field.def);
            }
            collect_foreign_in_ty(
                world,
                field.ty,
                &is_foreign,
                &mut seen_walk_tys,
                &mut foreign_bits,
                &mut foreign_needed,
            );
        }
        let parent = world.def_parent[def];
        if parent != NONE
            && (parent as usize) < total_defs
            && is_foreign[parent as usize]
            && bitset_insert(&mut foreign_bits, parent as usize)
        {
            foreign_needed.push(parent);
        }
    }
    for idef in &impl_defs_pre {
        if (*idef as usize) < total_defs && !is_foreign[*idef as usize] {
            collect_foreign_in_ty(
                world,
                world.impl_self[idef],
                &is_foreign,
                &mut seen_walk_tys,
                &mut foreign_bits,
                &mut foreign_needed,
            );
            if let Some((tdef, targs)) = world.impl_trait.get(idef) {
                if (*tdef as usize) < total_defs && is_foreign[*tdef as usize] && bitset_insert(&mut foreign_bits, *tdef as usize) {
                    foreign_needed.push(*tdef);
                }
                for &ta in targs {
                    collect_foreign_in_ty(world, ta, &is_foreign, &mut seen_walk_tys, &mut foreign_bits, &mut foreign_needed);
                }
            }
        }
    }
    for (&(mod_def, _), &target_def) in world.types_ns.iter() {
        if (mod_def as usize) < total_defs
            && (target_def as usize) < total_defs
            && !is_foreign[mod_def as usize]
            && is_foreign[target_def as usize]
            && bitset_insert(&mut foreign_bits, target_def as usize)
        {
            foreign_needed.push(target_def);
        }
    }
    for (&(mod_def, _), &target_def) in world.values_ns.iter() {
        if (mod_def as usize) < total_defs
            && (target_def as usize) < total_defs
            && !is_foreign[mod_def as usize]
            && is_foreign[target_def as usize]
            && bitset_insert(&mut foreign_bits, target_def as usize)
        {
            foreign_needed.push(target_def);
        }
    }
    for &ty in &export_layout_tys {
        collect_foreign_in_ty(world, ty, &is_foreign, &mut seen_walk_tys, &mut foreign_bits, &mut foreign_needed);
    }
    for (&(def, args), &idx) in &world.monos {
        if world.mono[idx as usize].local && is_foreign[def as usize] {
            if bitset_insert(&mut foreign_bits, def as usize) {
                foreign_needed.push(def);
            }
            collect_foreign_in_ty(world, args, &is_foreign, &mut seen_walk_tys, &mut foreign_bits, &mut foreign_needed);
        }
    }
    let mut fi = 0usize;
    while fi < foreign_needed.len() {
        let d = foreign_needed[fi];
        fi += 1;
        let p = world.def_parent[d as usize];
        if p != NONE && (p as usize) < total_defs && is_foreign[p as usize] && bitset_insert(&mut foreign_bits, p as usize) {
            foreign_needed.push(p);
        }
    }

    let mut path_buf = String::with_capacity(64);
    let mut seg_buf: Vec<&str> = Vec::with_capacity(8);
    for (def, slot) in def_map.iter_mut().enumerate().take(total_defs) {
        let def_u32 = def as u32;
        if is_foreign[def] {
            continue;
        }
        let kind = map_def_kind(world.kind(def_u32));
        write_local_def_path(world, def_u32, crate_name, &mut seg_buf, &mut path_buf);
        let name = world.name(def_u32);
        let hash = stable_def_hash(stable_crate_id, &path_buf, kind as u8, def_u32);
        *slot = b.def_with_krate(hash, &path_buf, name, kind, local_krate_str, schema::DEF_PUBLIC);
        if world.kind(def_u32) == DefKind::Static
            && let Some(module) = module
        {
            nanorust_front::program::export_static_symbol(&mut b, module, world, crate_name, def_u32, *slot);
        }
    }
    let mut foreign_sorted: Vec<(u128, u16, u32, u32)> = Vec::with_capacity(foreign_needed.len());
    for def_u32 in foreign_needed {
        if let Some(&(rec_id, rec_def)) = world.ext.def_src.get(&def_u32) {
            let hash = world.ext.recs[rec_id as usize].def_hash(rec_def);
            foreign_sorted.push((hash, rec_id, rec_def, def_u32));
        }
    }
    foreign_sorted.sort_unstable_by(|a, c| {
        a.0.cmp(&c.0).then_with(|| {
            let mut pa = String::new();
            let mut pc = String::new();
            world.ext.recs[a.1 as usize].def_path(a.2, &mut pa);
            world.ext.recs[c.1 as usize].def_path(c.2, &mut pc);
            pa.cmp(&pc)
        })
    });
    for (hash, rec_id, rec_def, def_u32) in foreign_sorted {
        let rec = world.ext.recs[rec_id as usize];
        path_buf.clear();
        rec.def_path(rec_def, &mut path_buf);
        let name = rec.def_name(rec_def);
        let kind = schema::DefKind::from_u8(rec.def_kind(rec_def)).unwrap_or(schema::DefKind::Mod);
        let krate = rec.str(rec.u32(S::DefKrate, rec_def as usize));
        let flags = rec.def_flags(rec_def) | schema::DEF_FOREIGN;
        def_map[def_u32 as usize] = b.def(hash, &path_buf, name, kind, krate, flags);
    }

    for def in 0..total_defs {
        let row = def_map[def];
        if row == NONE {
            continue;
        }
        if let Some(kernel) = world.kernel_defs.get(&(def as u32)) {
            b.set(S::DefKernel, row, kernel.export_code() as u128);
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
    let mut ty_memo: Vec<u32> = vec![NONE; world.tys.kind.len()];

    for def in 0..total_defs {
        if is_foreign[def] {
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
            let mut tbuf = [0u8; 16];
            let pkinds = world.def_param_kinds.get(&(def as u32));
            for i in 0..n_params {
                tbuf[0] = b'T';
                let mut pos = tbuf.len();
                let mut v = i;
                if v == 0 {
                    pos -= 1;
                    tbuf[pos] = b'0';
                } else {
                    while v > 0 {
                        pos -= 1;
                        tbuf[pos] = b'0' + (v % 10) as u8;
                        v /= 10;
                    }
                }
                let digits = tbuf.len() - pos;
                tbuf.copy_within(pos.., 1);
                let pname_str = std::str::from_utf8(&tbuf[..1 + digits]).expect("ascii");
                let pname = b.str(pname_str);
                b.push_u32(S::ParamName, pname);
                let pkind = pkinds.and_then(|ks| ks.get(i as usize).copied()).unwrap_or(schema::PARAM_TYPE);
                b.push_u8(S::ParamKind, pkind);
                b.push_u32(S::ParamIndex, i);
                b.push_u32(S::ParamDef, row);
                b.push_u32(S::ParamDefault, NONE);
            }
            b.push_u32(S::GenPreds, 0);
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
        if is_foreign[def] {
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

        let single_variant = [def_u32];
        let variants: &[u32] = if kind == DefKind::Enum {
            &world.def_variants[def]
        } else {
            &single_variant
        };
        for &vdef in variants {
            let vidx = vdef as usize;
            let vrow = def_map[vidx];
            let vname = b.str(world.name(vdef));
            let discr = if vidx < world.def_discr.len() { world.def_discr[vidx] } else { 0 };
            let ctor = if vidx < world.def_ctor_fn.domain_size() && world.def_ctor_fn.contains(vdef) {
                schema::CTOR_FN
            } else {
                schema::CTOR_NONE
            };
            b.push_u32(S::VarDef, vrow);
            b.push_u32(S::VarName, vname);
            b.push_u128(S::VarDiscr, discr);
            b.push_u8(S::VarCtor, ctor);
            b.open(S::VarFieldStart);

            for field in &world.def_fields[vidx] {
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

    let mut assoc_by_parent: Vec<(u32, u32)> = Vec::new();
    for def in 0..total_defs {
        let def_u32 = def as u32;
        if is_foreign[def] {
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
        if def < world.def_has_self.domain_size() && world.def_has_self.contains(def_u32) {
            aflags |= schema::ASSOC_HAS_SELF;
        }
        b.push_u32(S::AssocDef, def_map[def]);
        b.push_u8(S::AssocKind, akind);
        b.push_u32(S::AssocName, aname);
        b.push_u32(S::AssocContainer, container);
        b.push_u32(S::AssocTraitItem, NONE);
        b.push_u8(S::AssocFlags, aflags);
        if parent != NONE && (parent as usize) < total_defs && parent as usize != def {
            assoc_by_parent.push((parent, arow));
        }
    }
    assoc_by_parent.sort_unstable();

    let mut items_buf: Vec<u32> = Vec::new();
    let mut ap_trait = 0usize;
    for (def, &def_row) in def_map.iter().enumerate() {
        let def_u32 = def as u32;
        if is_foreign[def] || world.kind(def_u32) != DefKind::Trait {
            continue;
        }
        items_buf.clear();
        while ap_trait < assoc_by_parent.len() && assoc_by_parent[ap_trait].0 < def_u32 {
            ap_trait += 1;
        }
        while ap_trait < assoc_by_parent.len() && assoc_by_parent[ap_trait].0 == def_u32 {
            items_buf.push(assoc_by_parent[ap_trait].1);
            ap_trait += 1;
        }
        let assoc_list = if items_buf.is_empty() { 0 } else { b.list(&items_buf) };
        let trow = b.rows(S::TraitDef);
        b.push_u32(S::TraitDef, def_row);
        b.push_u32(S::TraitFlags, 0);
        b.push_u32(S::TraitAssoc, assoc_list);
        b.set(S::DefExtra, def_row, trow as u128);
    }

    let mut arg_ids_buf: Vec<u32> = Vec::new();
    let mut ap_impl = 0usize;
    for def in 0..total_defs {
        let def_u32 = def as u32;
        if is_foreign[def] || world.kind(def_u32) != DefKind::Impl {
            continue;
        }
        let Some(&self_ty) = world.impl_self.get(&def_u32) else {
            continue;
        };
        let self_ety = export_ty(world, &mut b, &def_map, erased_region, self_ty, &mut ty_memo);
        let (trait_row, trait_list) = if let Some((tdef, targs)) = world.impl_trait.get(&def_u32) {
            let trow = if (*tdef as usize) < def_map.len() {
                def_map[*tdef as usize]
            } else {
                NONE
            };
            arg_ids_buf.clear();
            arg_ids_buf.push(schema::tagged(schema::TAG_TY, self_ety));
            for &targ in targs {
                let ety = export_ty(world, &mut b, &def_map, erased_region, targ, &mut ty_memo);
                arg_ids_buf.push(schema::tagged(schema::TAG_TY, ety));
            }
            (trow, b.list(&arg_ids_buf))
        } else {
            (NONE, 0)
        };
        let simple_hash = simple_self_hash(world, &b, &def_map, self_ty);
        items_buf.clear();
        while ap_impl < assoc_by_parent.len() && assoc_by_parent[ap_impl].0 < def_u32 {
            ap_impl += 1;
        }
        while ap_impl < assoc_by_parent.len() && assoc_by_parent[ap_impl].0 == def_u32 {
            items_buf.push(assoc_by_parent[ap_impl].1);
            ap_impl += 1;
        }
        let assoc_list = if items_buf.is_empty() { 0 } else { b.list(&items_buf) };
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

    {
        let mut combined_children: Vec<(u32, &str, u32, u8)> = Vec::with_capacity(world.types_ns.len() + world.values_ns.len());
        for (&(mod_def, name_sym), &target_def) in world.types_ns.iter() {
            if (mod_def as usize) < total_defs
                && (target_def as usize) < total_defs
                && !is_foreign[mod_def as usize]
                && def_map[mod_def as usize] != NONE
                && def_map[target_def as usize] != NONE
            {
                combined_children.push((
                    def_map[mod_def as usize],
                    world.syms.str(name_sym),
                    def_map[target_def as usize],
                    schema::CHILD_PUBLIC | schema::CHILD_NS_TYPE,
                ));
            }
        }
        for (&(mod_def, name_sym), &target_def) in world.values_ns.iter() {
            if (mod_def as usize) < total_defs
                && (target_def as usize) < total_defs
                && !is_foreign[mod_def as usize]
                && def_map[mod_def as usize] != NONE
                && def_map[target_def as usize] != NONE
            {
                combined_children.push((
                    def_map[mod_def as usize],
                    world.syms.str(name_sym),
                    def_map[target_def as usize],
                    schema::CHILD_PUBLIC | schema::CHILD_NS_VALUE,
                ));
            }
        }
        combined_children.sort_unstable_by(|a, c| a.0.cmp(&c.0).then_with(|| a.1.cmp(c.1)).then_with(|| a.2.cmp(&c.2)));
        let mut ci = 0usize;
        while ci < combined_children.len() {
            let (mod_row, name, res_row, mut flags) = combined_children[ci];
            ci += 1;
            while ci < combined_children.len()
                && combined_children[ci].0 == mod_row
                && combined_children[ci].1 == name
                && combined_children[ci].2 == res_row
            {
                flags |= combined_children[ci].3;
                ci += 1;
            }
            let name_id = b.str(name);
            b.push_u32(S::ChildModule, mod_row);
            b.push_u32(S::ChildName, name_id);
            b.push_u32(S::ChildRes, res_row);
            b.push_u8(S::ChildPrim, 0);
            b.push_u8(S::ChildFlags, flags);
        }
    }

    let empty_list = 0u32;
    let mut exported_mono_symbols = vec![0u64; (b.rows(S::StrEnd) as usize).div_ceil(64).max(1)];
    let mut sig_buf = String::with_capacity(64);

    if module.is_some() {
        let mut layout_memo: Vec<u32> = vec![NONE; world.layouts.len()];
        for ty in export_layout_tys {
            let Ok(lid) = nanorust_front::layout::layout(world, ty) else {
                continue;
            };
            if lid == NONE || (lid as usize) >= world.layouts.len() {
                continue;
            }
            let lay_flags = match world.layouts[lid as usize].flags {
                Some(f) => f,
                None => match world.needs_drop(ty) {
                    Some(true) => schema::LAYOUT_NEEDS_DROP,
                    _ => 0,
                },
            };
            let ety = export_ty(world, &mut b, &def_map, erased_region, ty, &mut ty_memo);
            let _ = export_layout(world, &mut b, lid, ety, Some(lay_flags), &mut layout_memo);
        }
    }

    for (def, symbol) in emitted_concrete_fns {
        let sym_id = b.str(&symbol);
        if !bitset_insert(&mut exported_mono_symbols, sym_id as usize) {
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
        b.push_u8(S::ArgMode, export_pass_mode(ret_pass));
        b.push_u32(S::ArgLayout, NONE);
        b.push_u32(S::ArgAttrs, 0);
        b.open(S::ArgCastStart);
        for pass in arg_passes {
            b.push_u8(S::ArgMode, export_pass_mode(pass));
            b.push_u32(S::ArgLayout, NONE);
            b.push_u32(S::ArgAttrs, 0);
            b.open(S::ArgCastStart);
        }
        format_sig_into(&sig, &mut sig_buf);
        let sig_id = b.str(&sig_buf);
        b.push_u32(S::MonoDef, def_map[def]);
        b.push_u32(S::MonoList, empty_list);
        b.push_u8(S::MonoKind, schema::MONO_ITEM);
        b.push_u32(S::MonoSymbol, sym_id);
        b.push_u32(S::MonoAbi, abi_row);
        b.push_u32(S::MonoSig, sig_id);
        b.push_u8(S::MonoShim, 0);
    }

    let mut world_monos = Vec::new();
    for (&(def, args), &mono_idx) in &world.monos {
        let Some(mono) = world.mono.get(mono_idx as usize) else {
            continue;
        };
        if !mono.local {
            continue;
        }
        if (def as usize) >= def_map.len() || def_map[def as usize] == NONE {
            continue;
        }
        world_monos.push((def_map[def as usize], mono_idx, args));
    }
    world_monos.sort_unstable_by(|a, c| {
        world.mono[a.1 as usize]
            .symbol
            .cmp(&world.mono[c.1 as usize].symbol)
            .then_with(|| a.0.cmp(&c.0))
            .then_with(|| a.1.cmp(&c.1))
    });
    for (def_row, mono_idx, args) in world_monos {
        let m = &world.mono[mono_idx as usize];
        let sym_id = b.str(&m.symbol);
        if !bitset_insert(&mut exported_mono_symbols, sym_id as usize) {
            continue;
        }
        let abi_row = b.rows(S::AbiConv);
        b.push_u8(S::AbiConv, 0);
        b.push_u8(S::AbiFlags, if m.can_unwind { schema::ABI_CAN_UNWIND } else { 0 });
        b.open(S::AbiArgStart);
        push_arg_pass(&mut b, m.ret, &m.ret_cast);
        for (idx, &pass) in m.args.iter().enumerate() {
            let cast = m.arg_casts.get(idx).map(|v| v.as_slice()).unwrap_or(&[]);
            push_arg_pass(&mut b, pass, cast);
        }
        format_sig_into(&m.sig, &mut sig_buf);
        let sig_id = b.str(&sig_buf);
        let list = if args.is_none() || world.tys.args_of(args).is_empty() {
            empty_list
        } else {
            export_ty_list(world, &mut b, &def_map, erased_region, world.tys.args_of(args), &mut ty_memo)
        };
        b.push_u32(S::MonoDef, def_row);
        b.push_u32(S::MonoList, list);
        b.push_u8(S::MonoKind, schema::MONO_ITEM);
        b.push_u32(S::MonoSymbol, sym_id);
        b.push_u32(S::MonoAbi, abi_row);
        b.push_u32(S::MonoSig, sig_id);
        b.push_u8(S::MonoShim, 0);
    }

    b.finish_reusable(crate_name, stable_crate_id, out);
    if out.len() <= 2 * 1024 * 1024 {
        put_nrx_builder(b);
    }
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

fn write_local_def_path<'a>(world: &'a World, def: u32, crate_name: &str, segs: &mut Vec<&'a str>, out: &mut String) {
    segs.clear();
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
    out.clear();
    out.push_str(crate_name);
    for &seg in segs.iter().rev() {
        out.push_str("::");
        out.push_str(seg);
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

fn export_ty_list(world: &World, b: &mut Builder, def_map: &[u32], erased_region: u32, args: &[Ty], memo: &mut Vec<u32>) -> u32 {
    if args.is_empty() {
        return 0;
    }
    if args.len() <= 16 {
        let mut items = [0u32; 16];
        for (i, &item) in args.iter().enumerate() {
            items[i] = schema::tagged(schema::TAG_TY, export_ty(world, b, def_map, erased_region, item, memo));
        }
        b.list(&items[..args.len()])
    } else {
        let items: Vec<u32> = args
            .iter()
            .map(|&item| schema::tagged(schema::TAG_TY, export_ty(world, b, def_map, erased_region, item, memo)))
            .collect();
        b.list(&items)
    }
}

fn export_ty(world: &World, b: &mut Builder, def_map: &[u32], erased_region: u32, ty: Ty, memo: &mut Vec<u32>) -> u32 {
    let empty = 0u32;
    if ty.is_none() {
        return b.ty(schema::Ty::Error, 0, 0, 0, empty);
    }
    let idx = ty.0 as usize;
    if idx < memo.len() {
        let cached = memo[idx];
        if cached != NONE {
            return cached;
        }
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
            let list = export_ty_list(world, b, def_map, erased_region, &args, memo);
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
                let list = export_ty_list(world, b, def_map, erased_region, &args, memo);
                b.ty(schema::Ty::Adt, def_row, 0, 0, list)
            }
        }
        K::FnDef => {
            let def_row = if (a as usize) < def_map.len() { def_map[a as usize] } else { NONE };
            if def_row == NONE {
                b.ty(schema::Ty::Error, 0, 0, 0, empty)
            } else {
                let args = world.tys.args_small(ty);
                let list = export_ty_list(world, b, def_map, erased_region, &args, memo);
                b.ty(schema::Ty::FnDef, def_row, 0, 0, list)
            }
        }
        K::FnPtr => {
            let args = world.tys.args_small(ty);
            let list = export_ty_list(world, b, def_map, erased_region, &args, memo);
            let abi = b.str("Rust");
            b.ty(schema::Ty::FnPtr, 0, 0, abi, list)
        }
        K::Param => {
            let mut tbuf = [0u8; 16];
            tbuf[0] = b'T';
            let mut pos = tbuf.len();
            let mut v = a;
            if v == 0 {
                pos -= 1;
                tbuf[pos] = b'0';
            } else {
                while v > 0 {
                    pos -= 1;
                    tbuf[pos] = b'0' + (v % 10) as u8;
                    v /= 10;
                }
            }
            let digits = tbuf.len() - pos;
            tbuf.copy_within(pos.., 1);
            let pname = std::str::from_utf8(&tbuf[..1 + digits]).expect("ascii");
            let name = b.str(pname);
            b.ty(schema::Ty::Param, a, name, 0, empty)
        }
        K::Alias => {
            let def_row = if (a as usize) < def_map.len() { def_map[a as usize] } else { NONE };
            if def_row == NONE {
                b.ty(schema::Ty::Error, 0, 0, 0, empty)
            } else {
                let args = world.tys.args_small(ty);
                let list = export_ty_list(world, b, def_map, erased_region, &args, memo);
                b.ty(schema::Ty::Alias, schema::ALIAS_PROJECTION, def_row, 0, list)
            }
        }
        _ => b.ty(schema::Ty::Error, 0, 0, 0, empty),
    };
    if idx >= memo.len() {
        memo.resize(idx + 1, NONE);
    }
    memo[idx] = ety;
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

fn export_layout(world: &World, b: &mut Builder, lid: u32, ety: u32, flags_override: Option<u8>, memo: &mut Vec<u32>) -> u32 {
    let lidx = lid as usize;
    if ety == NONE && lidx < memo.len() && memo[lidx] != NONE {
        return memo[lidx];
    }
    let lay = &world.layouts[lid as usize];
    let mut var_rows = Vec::with_capacity(lay.variants.len());
    for &vlid in &lay.variants {
        if vlid != NONE && (vlid as usize) < world.layouts.len() {
            var_rows.push(export_layout(world, b, vlid, NONE, None, memo));
        }
    }
    let (repr_code, sc_a, sc_b) = match lay.repr {
        Repr::Uninhabited => (schema::REPR_UNINHABITED | 0x80, NONE, NONE),
        Repr::Scalar(s) => (schema::REPR_SCALAR, export_scalar(b, s), NONE),
        Repr::Pair(a, c) => (schema::REPR_SCALAR_PAIR, export_scalar(b, a), export_scalar(b, c)),
        Repr::Memory => (schema::REPR_MEMORY_SIZED, NONE, NONE),
        Repr::Unsized => (schema::REPR_MEMORY, NONE, NONE),
    };
    let align_pow = lay.align.max(1).trailing_zeros() as u8;
    let mut extra_tag_off: Option<u64> = None;
    let (lay_variants, tag_sc, tag_field, niche_lo, niche_hi, niche_start, untagged, niche_off, niche_sc) = match lay.tag {
        None => {
            let vk = if lay.repr == Repr::Uninhabited {
                schema::VARIANTS_EMPTY
            } else {
                schema::VARIANTS_SINGLE
            };
            (vk, NONE, 0u32, 0u32, 0u32, 0u128, 0u32, 0u64, NONE)
        }
        Some((sc, off, Encoding::Direct)) => {
            let s_id = export_scalar(b, sc);
            let tf = lay.offsets.iter().position(|&o| o == off).unwrap_or_else(|| {
                extra_tag_off = Some(off);
                lay.offsets.len()
            }) as u32;
            (schema::VARIANTS_DIRECT, s_id, tf, 0, 0, 0, 0, off, s_id)
        }
        Some((sc, off, Encoding::Niche { untagged, lo, hi, start })) => {
            let s_id = export_scalar(b, sc);
            let tf = lay.offsets.iter().position(|&o| o == off).unwrap_or_else(|| {
                extra_tag_off = Some(off);
                lay.offsets.len()
            }) as u32;
            (schema::VARIANTS_NICHE, s_id, tf, lo, hi, start, untagged, off, s_id)
        }
    };
    let total_fields = lay.offsets.len() + usize::from(extra_tag_off.is_some());
    let row = b.rows(S::LayTy);
    b.push_u32(S::LayTy, ety);
    b.push(S::LaySize, lay.size as u128);
    b.push_u8(S::LayAlign, align_pow);
    b.push_u8(S::LayRepr, repr_code);
    b.push_u32(S::LayScA, sc_a);
    b.push_u32(S::LayScB, sc_b);
    b.push_u8(
        S::LayFields,
        if total_fields == 0 {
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
    if let Some(off) = extra_tag_off {
        b.push(S::FieldOffset, off as u128);
        b.push_u32(S::FieldMemIndex, lay.offsets.len() as u32);
    }
    b.push_u8(S::LayVariants, lay_variants);
    b.push_u32(S::LayVariantIndex, lay.variant);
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
    b.push_u8(S::LayFlags, flags_override.unwrap_or_else(|| lay.flags.unwrap_or(0)));
    if ety == NONE {
        if lidx >= memo.len() {
            memo.resize(lidx + 1, NONE);
        }
        memo[lidx] = row;
    }
    row
}

fn format_sig_into(sig: &Signature, out: &mut String) {
    out.clear();
    out.push_str(sig.call_conv.name());
    out.push_str(" (");
    for (idx, param) in sig.params.iter().enumerate() {
        if idx > 0 {
            out.push_str(", ");
        }
        if sig.variadic == Some(idx as u32) {
            out.push_str("..., ");
        }
        format_param(out, param);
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
        format_param(out, ret);
    }
    out.push(')');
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
        ParamKind::NoAlias { bytes } => {
            let _ = write!(out, " noalias({bytes})");
        }
        ParamKind::ByVal { size, align } => {
            let _ = write!(out, " byval({size}, {align})");
        }
    }
}

fn ir_type_code(ty: Type) -> u8 {
    Type::ALL.iter().position(|t| *t == ty).unwrap_or(0) as u8
}
