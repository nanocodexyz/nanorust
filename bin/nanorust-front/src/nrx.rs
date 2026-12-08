use nanorust_export::schema::{self, NONE};
use nanorust_export::section::S;
use nanorust_export::{Builder, Record};
use nanorust_front::program::ColdProgram;
use nanorust_front::world::{DefKind, Pass};
use nanorust_ir::{AbiParam, ParamKind, Signature, Type};
use std::collections::BTreeMap;

fn fnv64(seed: u64, bytes: &[u8]) -> u64 {
    let mut h = seed;
    for &b in bytes {
        h ^= b as u64;
        h = h.wrapping_mul(0x0000_0100_0000_01b3);
    }
    h
}

fn hash128(krate: &str, path: &str, kind: u8, disamb: u32) -> u128 {
    let mut lo = fnv64(0xcbf2_9ce4_8422_2325, krate.as_bytes());
    lo = fnv64(lo ^ 0xff, path.as_bytes());
    lo = fnv64(lo ^ (kind as u64), &disamb.to_le_bytes());
    let mut hi = fnv64(0x8422_2325_cbf2_9ce4, path.as_bytes());
    hi = fnv64(hi ^ (disamb as u64).rotate_left(17), krate.as_bytes());
    hi = fnv64(hi ^ ((kind as u64) << 8), &disamb.to_be_bytes());
    ((hi as u128) << 64) | (lo as u128)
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
        DefKind::Foreign => schema::DefKind::ForeignMod,
        DefKind::Opaque => schema::DefKind::OpaqueTy,
    }
}

fn map_pass(pass: Pass) -> u8 {
    match pass {
        Pass::Ignore => schema::PASS_IGNORE,
        Pass::Direct => schema::PASS_DIRECT,
        Pass::Pair => schema::PASS_PAIR,
        Pass::Cast => schema::PASS_CAST,
        Pass::Indirect => schema::PASS_INDIRECT,
        Pass::IndirectOnStack => schema::PASS_INDIRECT_ON_STACK,
        Pass::Unsupported => u8::MAX,
    }
}

fn type_code(ty: Type) -> u8 {
    Type::ALL.iter().position(|&t| t == ty).unwrap_or(0) as u8
}

fn format_param(param: &AbiParam) -> String {
    let base = param.ty.name();
    match param.kind {
        ParamKind::Plain => base.to_string(),
        ParamKind::Zext => format!("{base} zext"),
        ParamKind::Sext => format!("{base} sext"),
        ParamKind::Sret => format!("{base} sret"),
        ParamKind::NoAlias { bytes: 0 } => format!("{base} noalias"),
        ParamKind::NoAlias { bytes } => format!("{base} noalias({bytes})"),
        ParamKind::Vector => format!("{base} vector"),
        ParamKind::ByVal { size, align } => format!("{base} byval({size}, {align})"),
    }
}

fn format_sig(sig: &Signature) -> String {
    let mut params: Vec<String> = sig.params.iter().map(format_param).collect();
    if sig.variadic.is_some() {
        params.push("...".to_string());
    }
    let rets: Vec<String> = sig.returns.iter().map(format_param).collect();
    format!("{} ({}) -> ({})", sig.call_conv.name(), params.join(", "), rets.join(", "))
}

pub fn emit_nrx(crate_name: &str, built: &ColdProgram) -> Vec<u8> {
    let effective_crate = if crate_name.is_empty() { "crate" } else { crate_name };
    let stable_crate_id = fnv64(0xcbf2_9ce4_8422_2325, effective_crate.as_bytes());
    let mut b = Builder::new();
    let krate_str = b.str(effective_crate);
    let mut def_map: BTreeMap<u32, u32> = BTreeMap::new();
    let world = &built.world;
    let total_defs = world.def_kind.len() as u32;
    for def in 0..total_defs {
        if world.crate_root_of(def) != 0 {
            continue;
        }
        let kind = world.kind(def);
        let skind = map_def_kind(kind);
        let path = if def == 0 {
            effective_crate.to_string()
        } else {
            nanorust_front::import::local_path(world, def, effective_crate)
        };
        let name = if def == 0 { effective_crate } else { world.name(def) };
        let mut h = world
            .def_hash
            .get(&def)
            .copied()
            .unwrap_or_else(|| hash128(effective_crate, &path, skind as u8, 0));
        let mut disamb = 1u32;
        while b.def_of(h).is_some() {
            h = hash128(effective_crate, &path, skind as u8, disamb);
            disamb += 1;
        }
        let id = b.def_with_krate(h, &path, name, skind, krate_str, schema::DEF_PUBLIC);
        def_map.insert(def, id);
    }
    for (&local_def, &exp_id) in &def_map {
        let parent = world.def_parent[local_def as usize];
        if parent != NONE
            && let Some(&parent_exp) = def_map.get(&parent)
        {
            b.set(S::DefParent, exp_id, parent_exp as u128);
        }
    }
    let mut children: Vec<(u32, String, u32, u8)> = Vec::new();
    for (&(parent_def, sym), &child_def) in &world.types_ns {
        if let (Some(&parent_exp), Some(&child_exp)) = (def_map.get(&parent_def), def_map.get(&child_def)) {
            children.push((parent_exp, world.syms.str(sym).to_string(), child_exp, 0));
        }
    }
    for (&(parent_def, sym), &child_def) in &world.values_ns {
        if let (Some(&parent_exp), Some(&child_exp)) = (def_map.get(&parent_def), def_map.get(&child_def)) {
            children.push((parent_exp, world.syms.str(sym).to_string(), child_exp, 1));
        }
    }
    children.sort();
    children.dedup();
    for (parent_exp, name, child_exp, flags) in children {
        let name_str = b.str(&name);
        b.push_u32(S::ChildModule, parent_exp);
        b.push_u32(S::ChildName, name_str);
        b.push_u32(S::ChildRes, child_exp);
        b.push_u8(S::ChildPrim, u8::MAX);
        b.push_u8(S::ChildFlags, flags);
    }
    let empty_list = b.list(&[]);
    let mut mono_entries: Vec<(String, u32, u32)> = Vec::new();
    for (&(def, _), &mono_id) in &world.monos {
        if let Some(&exp_def) = def_map.get(&def)
            && let Some(mono) = world.mono.get(mono_id as usize)
            && mono.local
        {
            mono_entries.push((mono.symbol.clone(), exp_def, mono_id));
        }
    }
    mono_entries.sort();
    for (symbol, exp_def, mono_id) in mono_entries {
        let mono = &world.mono[mono_id as usize];
        let abi_id = b.rows(S::AbiConv);
        b.push_u8(S::AbiConv, 0);
        b.push_u8(S::AbiFlags, u8::from(mono.can_unwind));
        let arg_start = b.rows(S::ArgMode);
        b.push_u32(S::AbiArgStart, arg_start);
        let push_arg = |b: &mut Builder, pass: Pass, casts: &[(u64, Type)]| {
            let cast_start = b.rows(S::CastOffset);
            b.push_u32(S::ArgCastStart, cast_start);
            for &(offset, ty) in casts {
                b.push(S::CastOffset, offset as u128);
                b.push_u8(S::CastType, type_code(ty));
            }
            b.push_u8(S::ArgMode, map_pass(pass));
            b.push_u32(S::ArgLayout, NONE);
            b.push_u32(S::ArgAttrs, 0);
        };
        push_arg(&mut b, mono.ret, &mono.ret_cast);
        for (idx, &pass) in mono.args.iter().enumerate() {
            let casts = mono.arg_casts.get(idx).map(Vec::as_slice).unwrap_or(&[]);
            push_arg(&mut b, pass, casts);
        }
        let sym_str = b.str(&symbol);
        let sig_str = b.str(&format_sig(&mono.sig));
        b.push_u32(S::MonoDef, exp_def);
        b.push_u32(S::MonoList, empty_list);
        b.push_u8(S::MonoKind, 0);
        b.push_u32(S::MonoSymbol, sym_str);
        b.push_u32(S::MonoAbi, abi_id);
        b.push_u32(S::MonoSig, sig_str);
        b.push_u8(S::MonoShim, 0);
    }
    let mut out = Vec::new();
    b.finish(effective_crate, stable_crate_id, &mut out);
    assert!(Record::parse(&out).is_ok());
    out
}
