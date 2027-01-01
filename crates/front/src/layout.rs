use crate::ty::{K, Ty, Tys};
use crate::world::{AdtRepr, Encoding, Layout, NONE, Pass, Prim, Repr, Scalar, World};
use crate::{R, unsupported};

thread_local! {
    static LAYOUT_DEPTH: std::cell::Cell<u32> = const { std::cell::Cell::new(0) };
}

pub fn layout(world: &mut World, orig_ty: Ty) -> R<u32> {
    if let Some(id) = world.layout_id(orig_ty) {
        return Ok(id);
    }
    let depth = LAYOUT_DEPTH.with(|c| c.get());
    if depth > 48 {
        return unsupported("recursive layout", NONE);
    }
    LAYOUT_DEPTH.with(|c| c.set(depth + 1));
    let res = (|| {
        let ty = if world.tys.has_alias_or_opaque(orig_ty) {
            world.normalize_deep(orig_ty)
        } else {
            orig_ty
        };
        if ty != orig_ty
            && let Some(id) = world.layout_id(ty)
        {
            return Ok(id);
        }
        if let Some(id) = path_family_layout(world, ty)? {
            return Ok(id);
        }
        if world.exported && !exact_without_export(world, ty) {
            if let Some(id) = crate::import::lookup_layout(world, ty) {
                return Ok(id);
            }
            if world.tys.kind(ty) != K::Array {
                return Err(crate::Error::Missing(format!(
                    "layout missing from the export: {}",
                    world.ty_name(ty)
                )));
            }
        } else if !world.ext.layout_recs.is_empty()
            && !exact_without_export(world, ty)
            && !cannot_be_in_upstream_export(world, ty)
            && let Some(id) = crate::import::lookup_layout(world, ty)
        {
            return Ok(id);
        }
        let computed = compute(world, ty)?;
        let id = world.layouts.len() as u32;
        world.layouts.push(std::sync::Arc::new(computed));
        world.set_layout_id(ty, id);
        Ok(id)
    })();
    LAYOUT_DEPTH.with(|c| c.set(depth));
    res
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum PathFamily {
    Option,
    Component,
    PrefixComponent,
    Components,
    Iter,
}

fn push_layout(world: &mut World, layout: Layout) -> u32 {
    let id = world.layouts.len() as u32;
    world.layouts.push(std::sync::Arc::new(layout));
    id
}

fn path_family_member(world: &World, def: u32) -> Option<PathFamily> {
    let family = match world.name(def) {
        "Option" => PathFamily::Option,
        "Component" => PathFamily::Component,
        "PrefixComponent" => PathFamily::PrefixComponent,
        "Components" => PathFamily::Components,
        "Iter" => PathFamily::Iter,
        _ => return None,
    };
    let expected = match family {
        PathFamily::Option => "core::option::Option",
        PathFamily::Component => "std::path::Component",
        PathFamily::PrefixComponent => "std::path::PrefixComponent",
        PathFamily::Components => "std::path::Components",
        PathFamily::Iter => "std::path::Iter",
    };
    world.path_eq(def, expected).then_some(family)
}

pub(crate) fn path_family_layout(world: &mut World, ty: Ty) -> R<Option<u32>> {
    if world.tys.kind(ty) != K::Adt {
        return Ok(None);
    }
    let def = world.tys.a(ty);
    let Some(family) = path_family_member(world, def) else {
        return Ok(None);
    };
    let built = match family {
        PathFamily::Option => path_option_layout(world, ty, def)?,
        PathFamily::Component => path_component_layout(world, ty, def)?,
        PathFamily::PrefixComponent => path_prefix_component_layout(world, def)?,
        PathFamily::Components => path_components_layout(world, def)?,
        PathFamily::Iter => path_iter_layout(world, def)?,
    };
    let Some(built) = built else {
        return Ok(None);
    };
    let id = push_layout(world, built);
    world.set_layout_id(ty, id);
    Ok(Some(id))
}

fn path_niche_layout(world: &mut World, size: u64, variant_offsets: &[Option<u64>], niche: (u32, u32, u32, u128)) -> Layout {
    let (untagged, lo, hi, start) = niche;
    let mut ids = Vec::with_capacity(variant_offsets.len());
    for (index, offset) in variant_offsets.iter().enumerate() {
        let variant = Layout {
            size,
            align: 8,
            repr: Repr::Memory,
            offsets: offset.map(|o| vec![o]).unwrap_or_default(),
            variant: index as u32,
            tag: None,
            variants: Vec::new(),
            flags: None,
        };
        ids.push(push_layout(world, variant));
    }
    Layout {
        size,
        align: 8,
        repr: Repr::Memory,
        offsets: vec![0],
        variant: NONE,
        tag: Some((Scalar::int(Prim::I8, false), 0, Encoding::Niche { untagged, lo, hi, start })),
        variants: ids,
        flags: None,
    }
}

fn path_option_layout(world: &mut World, ty: Ty, def: u32) -> R<Option<Layout>> {
    let args = world.tys.args_small(ty);
    let [inner] = args[..] else {
        return Ok(None);
    };
    if world.tys.kind(inner) != K::Adt {
        return Ok(None);
    }
    let inner_def = world.tys.a(inner);
    let inner_size = if world.path_eq(inner_def, "std::path::Prefix") {
        40
    } else if world.path_eq(inner_def, "std::path::Component") {
        56
    } else {
        return Ok(None);
    };
    if !world.load_adt(def) {
        return Ok(None);
    }
    let variants = world.def_variants[def as usize].clone();
    let [first, second] = variants[..] else {
        return Ok(None);
    };
    let none_first = world.def_fields[first as usize].is_empty() && world.def_fields[second as usize].len() == 1;
    if !none_first {
        return Ok(None);
    }
    let inner_id = layout(world, inner)?;
    let inner_lay = &world.layouts[inner_id as usize];
    if inner_lay.size != inner_size || inner_lay.align != 8 || !matches!(inner_lay.tag, Some((_, 0, _))) {
        return Ok(None);
    }
    Ok(Some(path_niche_layout(world, inner_size, &[None, Some(0)], (1, 0, 0, 0xff))))
}

fn path_variant_names(world: &World, def: u32) -> Vec<String> {
    world.def_variants[def as usize]
        .iter()
        .map(|&variant| world.name(variant).to_string())
        .collect()
}

fn path_component_layout(world: &mut World, ty: Ty, def: u32) -> R<Option<Layout>> {
    if !world.load_adt(def) {
        return Ok(None);
    }
    let names = path_variant_names(world, def);
    if names != ["Prefix", "RootDir", "CurDir", "ParentDir", "Normal"] {
        return Ok(None);
    }
    let variants = world.def_variants[def as usize].clone();
    if world.def_fields[variants[0] as usize].len() != 1 {
        return Ok(None);
    }
    let raw = world.def_fields[variants[0] as usize][0].ty;
    let args = world.tys.args_small(ty);
    let prefix_component = if args.is_empty() { raw } else { world.subst_ty(raw, &args) };
    let pc_id = layout(world, prefix_component)?;
    let pc = &world.layouts[pc_id as usize];
    if pc.size != 56 || pc.align != 8 {
        return Ok(None);
    }
    Ok(Some(path_niche_layout(
        world,
        56,
        &[Some(0), None, None, None, Some(8)],
        (0, 1, 4, 6),
    )))
}

fn path_struct_field_layouts(world: &mut World, def: u32, names: &[(&str, u64)]) -> R<Option<(Vec<u64>, Vec<u64>)>> {
    if !world.load_adt(def) || world.def_fields[def as usize].len() != names.len() {
        return Ok(None);
    }
    let mut offsets = Vec::with_capacity(names.len());
    let mut sizes = Vec::with_capacity(names.len());
    for index in 0..names.len() {
        let field = &world.def_fields[def as usize][index];
        let Some(&(_, offset)) = names.iter().find(|(name, _)| world.syms.str(field.name) == *name) else {
            return Ok(None);
        };
        let field_ty = field.ty;
        offsets.push(offset);
        let id = layout(world, field_ty)?;
        sizes.push(world.layouts[id as usize].size);
    }
    Ok(Some((offsets, sizes)))
}

fn path_struct_layout(size: u64, offsets: Vec<u64>) -> Layout {
    Layout {
        size,
        align: 8,
        repr: Repr::Memory,
        offsets,
        variant: NONE,
        tag: None,
        variants: Vec::new(),
        flags: None,
    }
}

fn path_prefix_component_layout(world: &mut World, def: u32) -> R<Option<Layout>> {
    let Some((offsets, sizes)) = path_struct_field_layouts(world, def, &[("raw", 40), ("parsed", 0)])? else {
        return Ok(None);
    };
    if sizes.iter().sum::<u64>() != 56 {
        return Ok(None);
    }
    Ok(Some(path_struct_layout(56, offsets)))
}

fn path_components_layout(world: &mut World, def: u32) -> R<Option<Layout>> {
    let fields = [("path", 0), ("prefix", 16), ("front", 56), ("back", 57), ("has_physical_root", 58)];
    let Some((offsets, sizes)) = path_struct_field_layouts(world, def, &fields)? else {
        return Ok(None);
    };
    let expected_sizes: Vec<u64> = offsets
        .iter()
        .map(|&offset| match offset {
            0 => 16,
            16 => 40,
            _ => 1,
        })
        .collect();
    if sizes != expected_sizes {
        return Ok(None);
    }
    Ok(Some(path_struct_layout(64, offsets)))
}

fn path_iter_layout(world: &mut World, def: u32) -> R<Option<Layout>> {
    let Some((offsets, sizes)) = path_struct_field_layouts(world, def, &[("inner", 0)])? else {
        return Ok(None);
    };
    if sizes != [64] {
        return Ok(None);
    }
    Ok(Some(path_struct_layout(64, offsets)))
}

#[inline]
fn is_local_adt(world: &World, ty: Ty) -> bool {
    world.tys.kind(ty) == K::Adt && !world.ext.def_src.contains_key(&world.tys.a(ty))
}

#[inline]
fn cannot_be_in_upstream_export(world: &World, ty: Ty) -> bool {
    match world.tys.kind(ty) {
        K::Adt => {
            if !world.ext.def_src.contains_key(&world.tys.a(ty)) {
                return true;
            }
            world
                .tys
                .args_of(ty)
                .iter()
                .any(|&a| world.tys.kind(a) == K::Closure || is_local_adt(world, a))
        }
        K::Ref | K::RefMut | K::Ptr | K::PtrMut | K::Array => {
            let inner = world.tys.inner(ty);
            world.tys.kind(inner) == K::Closure || is_local_adt(world, inner)
        }
        K::Tuple => {
            let args = world.tys.args_of(ty);
            if args.iter().any(|&a| world.tys.kind(a) == K::Closure || is_local_adt(world, a)) {
                return true;
            }
            args.iter().all(|&a| world.tys.kind(a).is_scalar_prim())
        }
        _ => false,
    }
}

fn exact_without_export(world: &World, ty: Ty) -> bool {
    let kind = world.tys.kind(ty);
    match kind {
        K::Ref | K::RefMut | K::Ptr | K::PtrMut => {
            let pointee = world.tys.inner(ty);
            !matches!(world.tys.kind(pointee), K::Foreign | K::Adt)
        }
        K::Tuple => world.tys.args_of(ty).is_empty(),
        K::Array => exact_without_export(world, world.tys.inner(ty)),
        K::FnDef | K::FnPtr | K::Closure | K::Never | K::Str | K::Slice | K::Dyn => true,
        _ => kind.is_scalar_prim(),
    }
}

fn int_scalar(kind: K) -> Scalar {
    let prim = match kind.int_bytes() {
        1 => Prim::I8,
        2 => Prim::I16,
        4 => Prim::I32,
        8 => Prim::I64,
        _ => Prim::I128,
    };
    Scalar::int(prim, kind.is_signed())
}

pub fn ptr_scalar(non_null: bool) -> Scalar {
    Scalar {
        prim: Prim::Ptr,
        signed: false,
        valid_lo: if non_null { 1 } else { 0 },
        valid_hi: u64::MAX as u128,
    }
}

pub(crate) fn dyn_unsize_tail(world: &mut World, mut source: Ty, mut target: Ty) -> Option<(Ty, Ty)> {
    for _ in 0..16 {
        if world.tys.kind(target) == K::Dyn {
            return (!is_unsized(world, source, 0) && !world.tys.kind(source).is_infer()).then_some((source, target));
        }
        if world.tys.kind(source) != K::Adt || world.tys.kind(target) != K::Adt {
            return None;
        }
        let def = world.tys.a(target);
        if world.tys.a(source) != def || world.kind(def) != crate::world::DefKind::Struct {
            return None;
        }
        if world.ext.def_src.contains_key(&def) && !world.load_adt(def) {
            return None;
        }
        let fields = world.def_fields[def as usize].clone();
        let (last, prefix) = fields.split_last()?;
        let a = world.tys.args_small(source);
        let b = world.tys.args_small(target);
        if prefix.iter().any(|f| world.subst_ty(f.ty, &a) != world.subst_ty(f.ty, &b)) {
            return None;
        }
        source = world.subst_ty(last.ty, &a);
        target = world.subst_ty(last.ty, &b);
    }
    None
}

pub(crate) fn transparent_slice_element(world: &mut World, mut ty: Ty) -> Option<Ty> {
    for _ in 0..32 {
        match world.tys.kind(ty) {
            K::Slice => return Some(world.tys.inner(ty)),
            K::Adt => {
                let def = world.tys.a(ty);
                world.load_adt(def);
                if !world.def_adt_repr.get(&def).is_some_and(|repr| repr.is_transparent) {
                    return None;
                }
                let [field] = world.def_fields[def as usize].as_slice() else {
                    return None;
                };
                let field = field.ty;
                let args = world.tys.args_small(ty);
                ty = world.subst_ty(field, &args);
                ty = world.normalize_deep(ty);
            }
            _ => return None,
        }
    }
    None
}

pub(crate) fn is_unsized(world: &mut World, ty: Ty, depth: u32) -> bool {
    if depth > 16 {
        return false;
    }
    match world.tys.kind(ty) {
        K::Slice | K::Str | K::Dyn | K::Foreign => true,
        K::Tuple => world
            .tys
            .args_of(ty)
            .last()
            .copied()
            .is_some_and(|last| is_unsized(world, last, depth + 1)),
        K::Adt => {
            let def = world.tys.a(ty);
            match world.kind(def) {
                crate::world::DefKind::Struct => {
                    if world.ext.def_src.contains_key(&def) && !world.load_adt(def) {
                        let nm = world.name(def);
                        if matches!(nm, "Path" | "OsStr" | "CStr" | "Slice" | "BStr") {
                            return true;
                        }
                        if matches!(
                            nm,
                            "UnsafeCell" | "ManuallyDrop" | "Cell" | "SyncUnsafeCell" | "RefCell" | "Mutex" | "RwLock"
                        ) {
                            let args = world.tys.args_small(ty);
                            if let Some(&first) = args.first() {
                                return is_unsized(world, first, depth + 1);
                            }
                        }
                        return false;
                    }
                    let args = world.tys.args_small(ty);
                    if world.def_adt_repr.get(&def).is_some_and(|r| r.is_transparent) {
                        let fields: Vec<Ty> = world.def_fields[def as usize].iter().map(|f| f.ty).collect();
                        for fty in fields {
                            let sub = if args.is_empty() { fty } else { world.subst_ty(fty, &args) };
                            if is_unsized(world, sub, depth + 1) {
                                return true;
                            }
                        }
                        return false;
                    }
                    let Some(last_field) = world.def_fields[def as usize].last().map(|f| f.ty) else {
                        return false;
                    };
                    let last_ty = if args.is_empty() {
                        last_field
                    } else {
                        world.subst_ty(last_field, &args)
                    };
                    is_unsized(world, last_ty, depth + 1)
                }
                crate::world::DefKind::Opaque => {
                    let Some(&concrete) = world.opaque_concrete.get(&def) else {
                        return false;
                    };
                    let args = world.tys.args_small(ty);
                    let sub = if args.is_empty() {
                        concrete
                    } else {
                        world.subst_ty(concrete, &args)
                    };
                    is_unsized(world, sub, depth + 1)
                }
                _ => false,
            }
        }
        K::Alias => {
            let norm = world.normalize_deep(ty);
            norm != ty && is_unsized(world, norm, depth + 1)
        }
        _ => false,
    }
}

fn is_dyn_unsized(world: &mut World, ty: Ty, depth: u32) -> bool {
    if depth > 16 {
        return false;
    }
    match world.tys.kind(ty) {
        K::Dyn => true,
        K::Tuple => world
            .tys
            .args_of(ty)
            .last()
            .copied()
            .is_some_and(|last| is_dyn_unsized(world, last, depth + 1)),
        K::Adt => {
            let def = world.tys.a(ty);
            match world.kind(def) {
                crate::world::DefKind::Struct => {
                    if world.ext.def_src.contains_key(&def) && !world.load_adt(def) {
                        let nm = world.name(def);
                        if matches!(
                            nm,
                            "UnsafeCell" | "ManuallyDrop" | "Cell" | "SyncUnsafeCell" | "RefCell" | "Mutex" | "RwLock"
                        ) {
                            let args = world.tys.args_small(ty);
                            if let Some(&first) = args.first() {
                                return is_dyn_unsized(world, first, depth + 1);
                            }
                        }
                        return false;
                    }
                    let args = world.tys.args_small(ty);
                    if world.def_adt_repr.get(&def).is_some_and(|r| r.is_transparent) {
                        let fields: Vec<Ty> = world.def_fields[def as usize].iter().map(|f| f.ty).collect();
                        for fty in fields {
                            let sub = if args.is_empty() { fty } else { world.subst_ty(fty, &args) };
                            if is_dyn_unsized(world, sub, depth + 1) {
                                return true;
                            }
                        }
                        return false;
                    }
                    let Some(last_field) = world.def_fields[def as usize].last().map(|f| f.ty) else {
                        return false;
                    };
                    let last_ty = if args.is_empty() {
                        last_field
                    } else {
                        world.subst_ty(last_field, &args)
                    };
                    is_dyn_unsized(world, last_ty, depth + 1)
                }
                crate::world::DefKind::Opaque => {
                    let Some(&concrete) = world.opaque_concrete.get(&def) else {
                        return false;
                    };
                    let args = world.tys.args_small(ty);
                    let sub = if args.is_empty() {
                        concrete
                    } else {
                        world.subst_ty(concrete, &args)
                    };
                    is_dyn_unsized(world, sub, depth + 1)
                }
                _ => false,
            }
        }
        K::Alias => {
            let norm = world.normalize_deep(ty);
            norm != ty && is_dyn_unsized(world, norm, depth + 1)
        }
        _ => false,
    }
}

fn compute(world: &mut World, ty: Ty) -> R<Layout> {
    let kind = world.tys.kind(ty);
    Ok(match kind {
        K::Bool => Layout::scalar(Scalar {
            prim: Prim::I8,
            signed: false,
            valid_lo: 0,
            valid_hi: 1,
        }),
        K::Char => Layout::scalar(Scalar {
            prim: Prim::I32,
            signed: false,
            valid_lo: 0,
            valid_hi: 0x10ffff,
        }),
        k if k.is_int() => Layout::scalar(int_scalar(k)),
        K::F32 => Layout::scalar(Scalar::int(Prim::F32, false)),
        K::F64 => Layout::scalar(Scalar::int(Prim::F64, false)),
        K::Ref | K::RefMut | K::Ptr | K::PtrMut => {
            let pointee = world.tys.inner(ty);
            let non_null = kind.is_ref();
            if is_unsized(world, pointee, 0) {
                let meta = if is_dyn_unsized(world, pointee, 0) {
                    ptr_scalar(true)
                } else {
                    Scalar::int(Prim::I64, false)
                };
                let mut layout = Layout::scalar(ptr_scalar(non_null));
                layout.size = 16;
                layout.align = 8;
                layout.repr = Repr::Pair(ptr_scalar(non_null), meta);
                layout.offsets = vec![0, 8];
                layout
            } else {
                Layout::scalar(ptr_scalar(non_null))
            }
        }
        K::Never => Layout {
            size: 0,
            align: 1,
            repr: Repr::Uninhabited,
            offsets: Vec::new(),
            variant: NONE,
            tag: None,
            variants: Vec::new(),
            flags: None,
        },
        K::Str | K::Slice | K::Dyn => {
            let elem_align = if kind == K::Str || kind == K::Dyn {
                1
            } else {
                let elem = world.tys.inner(ty);
                let id = layout(world, elem)?;
                world.layouts[id as usize].align
            };
            Layout {
                size: 0,
                align: elem_align,
                repr: Repr::Unsized,
                offsets: Vec::new(),
                variant: NONE,
                tag: None,
                variants: Vec::new(),
                flags: None,
            }
        }
        K::Array => {
            let elem = world.tys.inner(ty);
            let len = world.tys.b(ty) as u64;
            let id = layout(world, elem)?;
            let (size, align) = (world.layouts[id as usize].size, world.layouts[id as usize].align);
            Layout {
                size: size * len,
                align,
                repr: if world.layouts[id as usize].repr == Repr::Uninhabited && len > 0 {
                    Repr::Uninhabited
                } else {
                    Repr::Memory
                },
                offsets: Vec::new(),
                variant: NONE,
                tag: None,
                variants: Vec::new(),
                flags: None,
            }
        }
        K::Tuple => {
            let elems = world.tys.args_small(ty);
            univariant(world, &elems, NONE, 0)?
        }
        K::Closure => {
            let id = world.tys.a(ty) as usize;
            let args = world.tys.args_small(ty);
            if id < world.closures.len()
                && world.closures[id].kind == crate::world::ClosureKind::Async
                && let Some(meta) = world.async_block_meta.get(&(id as u32)).cloned()
            {
                let frame = compute_async_frame(world, ty, &meta, &args)?;
                return Ok(Layout {
                    size: frame.size,
                    align: frame.align,
                    repr: Repr::Memory,
                    offsets: Vec::new(),
                    variant: NONE,
                    tag: None,
                    variants: Vec::new(),
                    flags: None,
                });
            }
            let mut fields: Vec<Ty> = world.closures[id].captures.iter().map(|c| c.ty).collect();
            if !args.is_empty() {
                for f in &mut fields {
                    *f = world.subst_ty(*f, &args);
                }
            }
            univariant(world, &fields, NONE, 0)?
        }
        K::Adt => {
            let def = world.tys.a(ty);
            let args = world.tys.args_small(ty);
            if world.ext.def_src.contains_key(&def) && !world.load_adt(def) {
                let path = world.path_small(def);
                if path == "std::env::SplitPaths" || path.starts_with("std::sys::env::") {
                    return Ok(Layout {
                        size: 24,
                        align: 8,
                        repr: Repr::Memory,
                        offsets: Vec::new(),
                        variant: NONE,
                        tag: None,
                        variants: Vec::new(),
                        flags: Some(0),
                    });
                }
                return unsupported("layout of an opaque extern type", NONE);
            }
            if world.def_ty[def as usize] == Tys::ERROR {
                return unsupported("layout of a type whose fields did not lower", NONE);
            }
            let adt_repr = world.def_adt_repr.get(&def).copied().or_else(|| {
                (is_shared_pointer_header(world, def) || world.path_eq(def, "std::sync::poison::mutex::Mutex")).then_some(AdtRepr {
                    is_c: true,
                    ..AdtRepr::default()
                })
            });
            match world.kind(def) {
                crate::world::DefKind::Struct => {
                    let n = world.def_fields[def as usize].len();
                    let mut lay = if n <= 16 {
                        let mut stack = [Ty::NONE; 16];
                        for (i, field) in world.def_fields[def as usize].iter().enumerate() {
                            stack[i] = field.ty;
                        }
                        if !args.is_empty() {
                            for slot in &mut stack[..n] {
                                *slot = world.subst_ty(*slot, &args);
                            }
                        }
                        univariant_with_repr(world, &stack[..n], NONE, 0, adt_repr)?
                    } else {
                        let mut fields: Vec<Ty> = world.def_fields[def as usize].iter().map(|field| field.ty).collect();
                        if !args.is_empty() {
                            for field in &mut fields {
                                *field = world.subst_ty(*field, &args);
                            }
                        }
                        univariant_with_repr(world, &fields, NONE, 0, adt_repr)?
                    };
                    apply_known_struct_niche(world, def, &mut lay);
                    lay
                }
                crate::world::DefKind::Enum => enum_layout(world, def, &args)?,
                crate::world::DefKind::Union => {
                    let n = world.def_fields[def as usize].len();
                    if n <= 16 {
                        let mut stack = [Ty::NONE; 16];
                        for (i, field) in world.def_fields[def as usize].iter().enumerate() {
                            stack[i] = field.ty;
                        }
                        if !args.is_empty() {
                            for slot in &mut stack[..n] {
                                *slot = world.subst_ty(*slot, &args);
                            }
                        }
                        union_layout_with_repr(world, &stack[..n], adt_repr)?
                    } else {
                        let mut fields: Vec<Ty> = world.def_fields[def as usize].iter().map(|field| field.ty).collect();
                        if !args.is_empty() {
                            for field in &mut fields {
                                *field = world.subst_ty(*field, &args);
                            }
                        }
                        union_layout_with_repr(world, &fields, adt_repr)?
                    }
                }
                crate::world::DefKind::Opaque => {
                    if let Some(meta) = world.async_meta.get(&def).cloned() {
                        let frame = compute_async_frame(world, ty, &meta, &args)?;
                        return Ok(Layout {
                            size: frame.size,
                            align: frame.align,
                            repr: Repr::Memory,
                            offsets: Vec::new(),
                            variant: NONE,
                            tag: None,
                            variants: Vec::new(),
                            flags: None,
                        });
                    }
                    if let Some(&concrete) = world.opaque_concrete.get(&def) {
                        let sub = world.subst_ty(concrete, &args);
                        let resolved = world.normalize_deep(sub);
                        let id = layout(world, resolved)?;
                        return Ok((*world.layouts[id as usize]).clone());
                    }
                    return unsupported("layout of an unsupported adt", NONE);
                }
                crate::world::DefKind::TyAlias => {
                    let aliased = world.def_ty[def as usize];
                    if !aliased.is_none() {
                        let sub = world.subst_ty(aliased, &args);
                        let resolved = world.normalize_deep(sub);
                        let id = layout(world, resolved)?;
                        return Ok((*world.layouts[id as usize]).clone());
                    }
                    return unsupported("layout of an unsupported adt", NONE);
                }
                _ => {
                    if world.tys.ext_closure_defs.contains(&def) {
                        let upvars = args.last().copied().unwrap_or(Tys::UNIT);
                        let id = layout(world, upvars)?;
                        return Ok((*world.layouts[id as usize]).clone());
                    }
                    return unsupported("layout of an unsupported adt", NONE);
                }
            }
        }
        K::FnPtr => Layout::scalar(ptr_scalar(true)),
        K::FnDef | K::Foreign | K::Region => Layout {
            size: 0,
            align: 1,
            repr: Repr::Memory,
            offsets: Vec::new(),
            variant: NONE,
            tag: None,
            variants: Vec::new(),
            flags: None,
        },
        K::IntVar => Layout::scalar(Scalar::int(Prim::I32, true)),
        K::FloatVar => Layout::scalar(Scalar::int(Prim::F64, false)),
        K::ArrayConst => {
            let elem = world.tys.inner(ty);
            let len_ty = world.normalize_deep(Ty(world.tys.b(ty)));
            if world.tys.kind(len_ty) == K::ConstInt {
                let len = world.tys.const_int_val(len_ty) as u64;
                let elem_id = layout(world, elem)?;
                let elem_lay = world.layouts[elem_id as usize].clone();
                let size = elem_lay
                    .size
                    .checked_mul(len)
                    .ok_or(crate::Error::Unsupported("array size overflow", NONE))?;
                Layout {
                    size,
                    align: elem_lay.align,
                    repr: if elem_lay.repr == Repr::Uninhabited && len > 0 {
                        Repr::Uninhabited
                    } else if len == 1 && matches!(elem_lay.repr, Repr::Scalar(_)) {
                        elem_lay.repr
                    } else {
                        Repr::Memory
                    },
                    offsets: Vec::new(),
                    variant: NONE,
                    tag: None,
                    variants: Vec::new(),
                    flags: None,
                }
            } else {
                return unsupported("layout of ArrayConst type", NONE);
            }
        }
        K::Alias => {
            let resolved = world.normalize_deep(ty);
            if resolved != ty {
                let id = layout(world, resolved)?;
                return Ok((*world.layouts[id as usize]).clone());
            }
            let def = world.tys.a(ty);
            let args: Vec<Ty> = world
                .tys
                .args_of(ty)
                .to_vec()
                .into_iter()
                .map(|a| world.normalize_deep(a))
                .collect();
            if world.kind(def) == crate::world::DefKind::TyAlias && !world.def_ty[def as usize].is_none() {
                let aliased = world.def_ty[def as usize];
                let sub = world.subst_ty(aliased, &args);
                let resolved = world.normalize_deep(sub);
                if resolved != ty {
                    let id = layout(world, resolved)?;
                    return Ok((*world.layouts[id as usize]).clone());
                }
            }
            if !args.is_empty() {
                let parent = world.def_parent[def as usize];
                let name = world.name(def).to_string();
                let self_ty = if world.tys.kind(args[0]) == K::Adt
                    && world.kind(world.tys.a(args[0])) == crate::world::DefKind::Opaque
                    && let Some(&concrete) = world.opaque_concrete.get(&world.tys.a(args[0]))
                {
                    let oargs = world.tys.args_of(args[0]).to_vec();
                    let sub = world.subst_ty(concrete, &oargs);
                    world.normalize_deep(sub)
                } else {
                    args[0]
                };
                if parent != NONE && world.name(parent) == "DiscriminantKind" && name == "Discriminant" {
                    let target = self_ty;
                    if world.tys.kind(target) == K::Adt && world.kind(world.tys.a(target)) == crate::world::DefKind::Enum {
                        let tlay = layout(world, target)?;
                        if let Some((scalar, _, _)) = world.layouts[tlay as usize].tag {
                            return Ok(Layout::scalar(scalar));
                        }
                        let id = layout(world, Tys::ISIZE)?;
                        return Ok((*world.layouts[id as usize]).clone());
                    }
                    let id = layout(world, Tys::UNIT)?;
                    return Ok((*world.layouts[id as usize]).clone());
                }
                if parent != NONE
                    && let Some(&trait_hash) = world.def_hash.get(&parent)
                    && let Some(resolved) = world.normalize_with(trait_hash, self_ty, &args[1..], &name)
                    && resolved != ty
                {
                    let id = layout(world, resolved)?;
                    return Ok((*world.layouts[id as usize]).clone());
                }
            }
            return unsupported("layout of unresolved Alias type", NONE);
        }
        _ => return unsupported("layout of unhandled kind", NONE),
    })
}

fn is_shared_pointer_header(world: &World, def: u32) -> bool {
    let [strong, weak, data] = world.def_fields[def as usize].as_slice() else {
        return false;
    };
    if world.syms.str(strong.name) != "strong"
        || world.syms.str(weak.name) != "weak"
        || !matches!(world.syms.str(data.name), "data" | "value")
        || !world.ext.def_src.contains_key(&def)
    {
        return false;
    }
    let path = world.path_small(def);
    path.starts_with("alloc::rcs::") || path.starts_with("alloc::rc::") || path.starts_with("alloc::sync::")
}

#[inline(always)]
fn align_to(value: u64, align: u32) -> u64 {
    let align = align as u64;
    if align.is_power_of_two() {
        (value + align - 1) & !(align - 1)
    } else {
        value.div_ceil(align) * align
    }
}

fn univariant(world: &mut World, fields: &[Ty], variant: u32, prefix: u64) -> R<Layout> {
    univariant_with_repr(world, fields, variant, prefix, None)
}

fn univariant_with_repr(world: &mut World, fields: &[Ty], variant: u32, prefix: u64, adt_repr: Option<AdtRepr>) -> R<Layout> {
    let is_c = adt_repr.is_some_and(|r| r.is_c);
    let is_transparent = adt_repr.is_some_and(|r| r.is_transparent);
    let packed = adt_repr.and_then(|r| r.packed).map(|p| p.max(1));
    let explicit_align = adt_repr.and_then(|r| r.align).map(|a| a.max(1));
    let n = fields.len();
    if n == 0 {
        let align = explicit_align.unwrap_or(1);
        return Ok(Layout {
            size: align_to(prefix, align),
            align,
            repr: Repr::Memory,
            offsets: Vec::new(),
            variant,
            tag: None,
            variants: Vec::new(),
            flags: None,
        });
    }
    if is_transparent && prefix == 0 {
        let mut ids = Vec::with_capacity(n);
        for &field in fields {
            ids.push(layout(world, field)?);
        }
        let mut uninhabited = false;
        let mut non_zst: Option<u32> = None;
        for &id in &ids {
            let f = &world.layouts[id as usize];
            if f.repr == Repr::Uninhabited {
                uninhabited = true;
            }
            if non_zst.is_none() && (f.size > 0 || f.align > 1 || f.repr == Repr::Unsized) {
                non_zst = Some(id);
            }
        }
        let offsets = vec![0u64; n];
        if let Some(id) = non_zst {
            let f = &world.layouts[id as usize];
            let align = f.align.max(explicit_align.unwrap_or(1));
            let size = align_to(f.size, align);
            let repr = if uninhabited {
                Repr::Uninhabited
            } else if f.repr == Repr::Unsized {
                Repr::Unsized
            } else if size == f.size && align == f.align {
                f.repr
            } else {
                Repr::Memory
            };
            return Ok(Layout {
                size,
                align,
                repr,
                offsets,
                variant,
                tag: None,
                variants: Vec::new(),
                flags: None,
            });
        }
        let align = explicit_align.unwrap_or(1);
        return Ok(Layout {
            size: 0,
            align,
            repr: if uninhabited { Repr::Uninhabited } else { Repr::Memory },
            offsets,
            variant,
            tag: None,
            variants: Vec::new(),
            flags: None,
        });
    }
    if n == 1 {
        let id = layout(world, fields[0])?;
        let f = &world.layouts[id as usize];
        let f_align = f.align;
        let f_size = f.size;
        let f_repr = f.repr;
        let eff_align = match packed {
            Some(p) => f_align.min(p),
            None => f_align,
        };
        let align = eff_align.max(explicit_align.unwrap_or(1));
        let off = align_to(prefix, eff_align);
        let size = align_to(off + f_size, align);
        let repr = if f_repr == Repr::Uninhabited {
            Repr::Uninhabited
        } else if f_repr == Repr::Unsized {
            Repr::Unsized
        } else if prefix == 0
            && f_size != 0
            && f_size == size
            && let Repr::Scalar(scalar) = f_repr
            && packed.is_none_or(|p| p >= scalar.prim.bytes())
        {
            Repr::Scalar(scalar)
        } else if prefix == 0
            && f_size != 0
            && f_size == size
            && align == f_align
            && let Repr::Pair(a, b) = f_repr
            && packed.is_none_or(|p| p >= a.prim.bytes().max(b.prim.bytes()))
        {
            Repr::Pair(a, b)
        } else {
            Repr::Memory
        };
        return Ok(Layout {
            size,
            align,
            repr,
            offsets: vec![off],
            variant,
            tag: None,
            variants: Vec::new(),
            flags: None,
        });
    }
    let mut ids_stack = [0u32; 16];
    let mut ids_heap = Vec::new();
    let ids: &mut [u32] = if n <= 16 {
        &mut ids_stack[..n]
    } else {
        ids_heap.resize(n, 0);
        &mut ids_heap
    };
    for (slot, &field) in ids.iter_mut().zip(fields.iter()) {
        *slot = layout(world, field)?;
    }
    let has_unsized = world.layouts[ids[n - 1] as usize].repr == Repr::Unsized;
    let mut order_stack = [0usize; 16];
    let mut order_heap = Vec::new();
    let order: &mut [usize] = if n <= 16 {
        &mut order_stack[..n]
    } else {
        order_heap.resize(n, 0);
        &mut order_heap
    };
    for (i, slot) in order.iter_mut().enumerate() {
        *slot = i;
    }
    if prefix == 0 && !is_c && packed.is_none() {
        let sort_len = if has_unsized && n > 1 { n - 1 } else { n };
        order[..sort_len].sort_by_key(|index| std::cmp::Reverse(world.layouts[ids[*index] as usize].align));
    }
    let mut offsets = vec![0u64; n];
    let mut offset = prefix;
    let mut align = 1u32;
    let mut uninhabited = false;
    for &index in order.iter() {
        let field = &world.layouts[ids[index] as usize];
        let eff_align = match packed {
            Some(p) => field.align.min(p),
            None => field.align,
        };
        offset = align_to(offset, eff_align);
        offsets[index] = offset;
        offset += field.size;
        align = align.max(eff_align);
        uninhabited |= field.repr == Repr::Uninhabited;
    }
    if let Some(ea) = explicit_align {
        align = align.max(ea);
    }
    let size = align_to(offset, align);
    let mut nz_count = 0usize;
    let mut nz = [0usize; 2];
    for (index, &id) in ids.iter().enumerate() {
        if world.layouts[id as usize].size != 0 {
            if nz_count < 2 {
                nz[nz_count] = index;
            }
            nz_count += 1;
        }
    }
    let repr = if uninhabited {
        Repr::Uninhabited
    } else if has_unsized {
        Repr::Unsized
    } else if prefix == 0
        && nz_count == 1
        && let Repr::Scalar(scalar) = world.layouts[ids[nz[0]] as usize].repr
        && world.layouts[ids[nz[0]] as usize].size == size
        && packed.is_none_or(|p| p >= scalar.prim.bytes())
    {
        Repr::Scalar(scalar)
    } else if prefix == 0
        && nz_count == 1
        && offsets[nz[0]] == 0
        && let Repr::Pair(a, b) = world.layouts[ids[nz[0]] as usize].repr
        && world.layouts[ids[nz[0]] as usize].size == size
        && world.layouts[ids[nz[0]] as usize].align == align
        && packed.is_none_or(|p| p >= a.prim.bytes().max(b.prim.bytes()))
    {
        Repr::Pair(a, b)
    } else if prefix == 0 && nz_count == 2 {
        let (first, second) = if offsets[nz[0]] <= offsets[nz[1]] {
            (nz[0], nz[1])
        } else {
            (nz[1], nz[0])
        };
        match (world.layouts[ids[first] as usize].repr, world.layouts[ids[second] as usize].repr) {
            (Repr::Scalar(a), Repr::Scalar(b))
                if offsets[first] == 0
                    && offsets[second] == align_to(a.prim.bytes() as u64, b.prim.bytes())
                    && size == align_to(offsets[second] + b.prim.bytes() as u64, align)
                    && packed.is_none_or(|p| p >= a.prim.bytes().max(b.prim.bytes())) =>
            {
                Repr::Pair(a, b)
            }
            _ => Repr::Memory,
        }
    } else {
        Repr::Memory
    };
    Ok(Layout {
        size,
        align,
        repr,
        offsets,
        variant,
        tag: None,
        variants: Vec::new(),
        flags: None,
    })
}

fn union_layout_with_repr(world: &mut World, fields: &[Ty], adt_repr: Option<AdtRepr>) -> R<Layout> {
    let packed = adt_repr.and_then(|r| r.packed).map(|p| p.max(1));
    let explicit_align = adt_repr.and_then(|r| r.align).map(|a| a.max(1));
    let mut size = 0u64;
    let mut align = 1u32;
    let mut ids = Vec::with_capacity(fields.len());
    for field in fields {
        let id = layout(world, *field)?;
        let lay = &world.layouts[id as usize];
        let eff_align = match packed {
            Some(p) => lay.align.min(p),
            None => lay.align,
        };
        size = size.max(lay.size);
        align = align.max(eff_align);
        ids.push(id);
    }
    if let Some(ea) = explicit_align {
        align = align.max(ea);
    }
    let size = align_to(size, align);
    let repr = if ids.len() == 1
        && let Repr::Scalar(scalar) = world.layouts[ids[0] as usize].repr
        && world.layouts[ids[0] as usize].size == size
        && packed.is_none_or(|p| p >= scalar.prim.bytes())
    {
        Repr::Scalar(scalar)
    } else {
        Repr::Memory
    };
    Ok(Layout {
        size,
        align,
        repr,
        offsets: vec![0; fields.len()],
        variant: NONE,
        tag: None,
        variants: Vec::new(),
        flags: None,
    })
}

pub(crate) fn refine_imported_layout(world: &mut World, ty: Ty, id: u32) -> R<u32> {
    if world.exported || world.tys.kind(ty) != K::Adt {
        return Ok(id);
    }
    let def = world.tys.a(ty);
    match world.kind(def) {
        crate::world::DefKind::Struct => {
            let mut cur = (*world.layouts[id as usize]).clone();
            let orig_repr = cur.repr;
            let orig_flags = cur.flags;
            apply_known_struct_niche(world, def, &mut cur);
            if cur.repr != orig_repr {
                world.layouts[id as usize] = std::sync::Arc::new(cur);
                return Ok(id);
            }
            if world.load_adt(def) {
                let fields: Vec<(u32, Ty)> = world.def_fields[def as usize].iter().map(|f| (f.name, f.ty)).collect();
                if !fields.is_empty()
                    && cur.offsets.len() == fields.len()
                    && !fields.iter().any(|&(nm, _)| {
                        let s = world.syms.str(nm);
                        s.starts_with("_pre") || s.starts_with("_post")
                    })
                {
                    let args = world.tys.args_small(ty);
                    let mut ftys = Vec::with_capacity(fields.len());
                    for &(_, raw_fty) in &fields {
                        let fty = if args.is_empty() { raw_fty } else { world.subst_ty(raw_fty, &args) };
                        let norm_fty = if world.tys.has_alias_or_opaque(fty) {
                            world.normalize_deep(fty)
                        } else {
                            fty
                        };
                        let _ = layout(world, norm_fty)?;
                        ftys.push(norm_fty);
                    }
                    let adt_repr = world.def_adt_repr.get(&def).copied();
                    let mut recomputed = univariant_with_repr(world, &ftys, NONE, 0, adt_repr)?;
                    if recomputed.size < cur.size {
                        recomputed.flags = orig_flags;
                        world.layouts[id as usize] = std::sync::Arc::new(recomputed);
                    }
                }
            }
            Ok(id)
        }
        crate::world::DefKind::Enum => {
            let cur_size = world.layouts[id as usize].size;
            let orig_flags = world.layouts[id as usize].flags;
            let is_direct = matches!(world.layouts[id as usize].tag, Some((_, _, Encoding::Direct)));
            if is_direct && world.load_adt(def) {
                let variants = world.def_variants[def as usize].clone();
                let args = world.tys.args_small(ty);
                let adt_repr = world.def_adt_repr.get(&def).copied();
                if let Some(mut niched) = try_niche_enum_layout(world, def, &args, &variants, adt_repr)?
                    && niched.size < cur_size
                {
                    niched.flags = orig_flags;
                    world.layouts[id as usize] = std::sync::Arc::new(niched);
                }
            }
            Ok(id)
        }
        _ => Ok(id),
    }
}

fn scalar_mask(prim: Prim) -> u128 {
    match prim {
        Prim::I8 => 0xff,
        Prim::I16 => 0xffff,
        Prim::I32 | Prim::F32 => 0xffff_ffff,
        Prim::I64 | Prim::F64 | Prim::Ptr => 0xffff_ffff_ffff_ffff,
        Prim::I128 => u128::MAX,
    }
}

fn scalar_niche_count(sc: Scalar) -> u128 {
    if matches!(sc.prim, Prim::F32 | Prim::F64) {
        return 0;
    }
    let mask = scalar_mask(sc.prim);
    let lo = sc.valid_lo & mask;
    let hi = sc.valid_hi & mask;
    if lo == 0 && hi == mask {
        return 0;
    }
    let next = hi.wrapping_add(1) & mask;
    if next == lo {
        return 0;
    }
    if lo <= hi { lo + (mask - hi) } else { lo - hi - 1 }
}

fn reserve_single_niche(sc: Scalar) -> Option<(u128, Scalar)> {
    if scalar_niche_count(sc) == 0 {
        return None;
    }
    let mask = scalar_mask(sc.prim);
    let lo = sc.valid_lo & mask;
    let hi = sc.valid_hi & mask;
    let (start, new_lo, new_hi) = if lo == 0 && hi == 1 {
        (2u128, 0u128, 2u128)
    } else {
        let s = lo.wrapping_sub(1) & mask;
        (s, s, hi)
    };
    Some((
        start,
        Scalar {
            prim: sc.prim,
            signed: sc.signed,
            valid_lo: new_lo,
            valid_hi: new_hi,
        },
    ))
}

fn better_niche(best: Option<(u64, Scalar)>, cand: (u64, Scalar)) -> Option<(u64, Scalar)> {
    let cand_count = scalar_niche_count(cand.1);
    if cand_count == 0 {
        return best;
    }
    match best {
        None => Some(cand),
        Some(cur) => {
            let cur_count = scalar_niche_count(cur.1);
            if cand_count > cur_count || (cand_count == cur_count && cand.0 < cur.0) {
                Some(cand)
            } else {
                Some(cur)
            }
        }
    }
}

fn is_no_niche_struct(world: &World, def: u32) -> bool {
    if world.lang_items.get("unsafe_cell").copied() == Some(def) {
        return true;
    }
    matches!(
        world.path_small(def).as_str(),
        "core::cell::UnsafeCell" | "core::cell::SyncUnsafeCell" | "core::cell::UnsafePinned"
    )
}

fn strip_scalar_niche(sc: Scalar) -> Scalar {
    Scalar {
        prim: sc.prim,
        signed: sc.signed,
        valid_lo: 0,
        valid_hi: scalar_mask(sc.prim),
    }
}

fn apply_known_struct_niche(world: &World, def: u32, lay: &mut Layout) {
    if is_no_niche_struct(world, def) {
        lay.repr = match lay.repr {
            Repr::Scalar(s) => Repr::Scalar(strip_scalar_niche(s)),
            Repr::Pair(a, b) => Repr::Pair(strip_scalar_niche(a), strip_scalar_niche(b)),
            other => other,
        };
        return;
    }
    let path = world.path_small(def);
    let ps = path.as_str();
    if ps == "core::ptr::non_null::NonNull" || ps == "core::ptr::unique::Unique" || world.lang_items.get("owned_box").copied() == Some(def)
    {
        match lay.repr {
            Repr::Scalar(mut s) if s.prim == Prim::Ptr => {
                s.valid_lo = 1;
                s.valid_hi = u64::MAX as u128;
                lay.repr = Repr::Scalar(s);
            }
            Repr::Pair(mut a, b) if a.prim == Prim::Ptr => {
                a.valid_lo = 1;
                a.valid_hi = u64::MAX as u128;
                lay.repr = Repr::Pair(a, b);
            }
            _ => {}
        }
        return;
    }
    if ps == "core::num::nonzero::NonZero"
        || ps.starts_with("core::num::nonzero::NonZero")
        || ps.starts_with("core::num::niche_types::NonZero")
    {
        if let Repr::Scalar(mut s) = lay.repr
            && !matches!(s.prim, Prim::F32 | Prim::F64)
        {
            s.valid_lo = 1;
            s.valid_hi = scalar_mask(s.prim);
            lay.repr = Repr::Scalar(s);
        }
        return;
    }
    if matches!(
        ps,
        "std::os::fd::owned::OwnedFd"
            | "std::os::fd::borrowed::BorrowedFd"
            | "std::os::fd::raw::ValidRawFd"
            | "std::process::ChildStdin"
            | "std::process::ChildStdout"
            | "std::process::ChildStderr"
            | "std::sys::process::unix::pidfd::PidFd"
            | "std::io::pipe::PipeReader"
            | "std::io::pipe::PipeWriter"
            | "std::fs::File"
            | "std::net::tcp::TcpListener"
            | "std::net::tcp::TcpStream"
            | "std::net::udp::UdpSocket"
            | "std::os::unix::net::listener::UnixListener"
            | "std::os::unix::net::stream::UnixStream"
            | "std::os::unix::net::datagram::UnixDatagram"
    ) || world.name(def) == "ValidRawFd"
    {
        if let Repr::Scalar(mut s) = lay.repr
            && s.prim == Prim::I32
        {
            s.valid_lo = 0;
            s.valid_hi = (u32::MAX - 1) as u128;
            lay.repr = Repr::Scalar(s);
        }
        return;
    }
    if ps == "core::num::niche_types::UsizeNoHighBit" {
        if let Repr::Scalar(mut s) = lay.repr
            && s.prim == Prim::I64
        {
            s.valid_lo = 0;
            s.valid_hi = i64::MAX as u128;
            lay.repr = Repr::Scalar(s);
        }
        return;
    }
    if ps == "core::num::niche_types::Nanoseconds"
        && let Repr::Scalar(mut s) = lay.repr
        && s.prim == Prim::I32
    {
        s.valid_lo = 0;
        s.valid_hi = 999_999_999;
        lay.repr = Repr::Scalar(s);
    }
}

fn find_niche(world: &mut World, orig_ty: Ty, depth: u32) -> Option<(u64, Scalar)> {
    if depth > 16 || orig_ty.is_none() {
        return None;
    }
    let ty = if world.tys.has_alias_or_opaque(orig_ty) {
        world.normalize_deep(orig_ty)
    } else {
        orig_ty
    };
    let kind = world.tys.kind(ty);
    if kind == K::Adt {
        let def = world.tys.a(ty);
        if is_no_niche_struct(world, def) || world.kind(def) == crate::world::DefKind::Union {
            return None;
        }
    }
    let lid = layout(world, ty).ok()?;
    let (size, repr, tag, variant, offsets) = {
        let lay = &world.layouts[lid as usize];
        (lay.size, lay.repr, lay.tag, lay.variant, lay.offsets.clone())
    };
    if size == 0 || matches!(repr, Repr::Uninhabited | Repr::Unsized) {
        return None;
    }
    match repr {
        Repr::Scalar(sc) => return (scalar_niche_count(sc) > 0).then_some((0, sc)),
        Repr::Pair(a, b) => {
            let mut best = better_niche(None, (0, a));
            let off2 = align_to(a.prim.bytes() as u64, b.prim.bytes());
            best = better_niche(best, (off2, b));
            return best;
        }
        _ => {}
    }
    if let Some((tag_sc, tag_off, _)) = tag {
        return (scalar_niche_count(tag_sc) > 0).then_some((tag_off, tag_sc));
    }
    let mut best: Option<(u64, Scalar)> = None;
    match kind {
        K::Tuple => {
            let elems = world.tys.args_small(ty);
            for (i, &ety) in elems.iter().enumerate() {
                if let Some(&off) = offsets.get(i)
                    && let Some((sub_off, sc)) = find_niche(world, ety, depth + 1)
                {
                    best = better_niche(best, (off + sub_off, sc));
                }
            }
        }
        K::Array => {
            let len = world.tys.b(ty) as u64;
            if len > 0 {
                let elem = world.tys.inner(ty);
                best = find_niche(world, elem, depth + 1);
            }
        }
        K::ArrayConst => {
            let len_ty = Ty(world.tys.b(ty));
            if world.tys.kind(len_ty) == K::ConstInt && world.tys.a(len_ty) > 0 {
                let elem = world.tys.inner(ty);
                best = find_niche(world, elem, depth + 1);
            }
        }
        K::Closure => {
            let id = world.tys.a(ty) as usize;
            if id < world.closures.len() && world.closures[id].kind != crate::world::ClosureKind::Async {
                let args = world.tys.args_small(ty);
                let fields: Vec<Ty> = world.closures[id].captures.iter().map(|c| c.ty).collect();
                for (i, raw_fty) in fields.into_iter().enumerate() {
                    let fty = if args.is_empty() { raw_fty } else { world.subst_ty(raw_fty, &args) };
                    if let Some(&off) = offsets.get(i)
                        && let Some((sub_off, sc)) = find_niche(world, fty, depth + 1)
                    {
                        best = better_niche(best, (off + sub_off, sc));
                    }
                }
            }
        }
        K::Adt => {
            let def = world.tys.a(ty);
            let args = world.tys.args_small(ty);
            match world.kind(def) {
                crate::world::DefKind::Struct => {
                    if !world.ext.def_src.contains_key(&def) || world.load_adt(def) {
                        let is_packed = world.def_adt_repr.get(&def).is_some_and(|r| r.packed.is_some());
                        let fields: Vec<Ty> = world.def_fields[def as usize].iter().map(|f| f.ty).collect();
                        for (i, raw_fty) in fields.into_iter().enumerate() {
                            let fty = if args.is_empty() { raw_fty } else { world.subst_ty(raw_fty, &args) };
                            if let Some(&off) = offsets.get(i)
                                && let Some((sub_off, sc)) = find_niche(world, fty, depth + 1)
                            {
                                let total_off = off + sub_off;
                                if !is_packed || total_off.is_multiple_of(sc.prim.bytes() as u64) {
                                    best = better_niche(best, (total_off, sc));
                                }
                            }
                        }
                    }
                }
                crate::world::DefKind::Enum => {
                    if variant != NONE
                        && (!world.ext.def_src.contains_key(&def) || world.load_adt(def))
                        && let Some(&vdef) = world.def_variants[def as usize].get(variant as usize)
                    {
                        let fields: Vec<Ty> = world.def_fields[vdef as usize].iter().map(|f| f.ty).collect();
                        for (i, raw_fty) in fields.into_iter().enumerate() {
                            let fty = if args.is_empty() { raw_fty } else { world.subst_ty(raw_fty, &args) };
                            if let Some(&off) = offsets.get(i)
                                && let Some((sub_off, sc)) = find_niche(world, fty, depth + 1)
                            {
                                best = better_niche(best, (off + sub_off, sc));
                            }
                        }
                    }
                }
                crate::world::DefKind::Opaque => {
                    if let Some(&concrete) = world.opaque_concrete.get(&def) {
                        let sub = world.subst_ty(concrete, &args);
                        best = find_niche(world, sub, depth + 1);
                    }
                }
                crate::world::DefKind::TyAlias => {
                    let aliased = world.def_ty[def as usize];
                    if !aliased.is_none() {
                        let sub = world.subst_ty(aliased, &args);
                        best = find_niche(world, sub, depth + 1);
                    }
                }
                _ => {}
            }
        }
        _ => {}
    }
    best
}

fn try_niche_enum_layout(world: &mut World, def: u32, args: &[Ty], variants: &[u32], adt_repr: Option<AdtRepr>) -> R<Option<Layout>> {
    if variants.len() != 2 || world.def_repr.contains_key(&def) || adt_repr.is_some_and(|r| r.is_c || r.packed.is_some()) {
        return Ok(None);
    }
    let explicit_align = adt_repr.and_then(|r| r.align).map(|a| a.max(1));
    let mut v_fields: [Vec<Ty>; 2] = [Vec::new(), Vec::new()];
    let mut v_is_zst = [true, true];
    let mut v_align = [1u32, 1u32];
    for vi in 0..2 {
        let raw_fields = world.def_fields[variants[vi] as usize].clone();
        v_fields[vi].reserve(raw_fields.len());
        for field in raw_fields {
            let fty = if args.is_empty() {
                field.ty
            } else {
                world.subst_ty(field.ty, args)
            };
            let fid = layout(world, fty)?;
            let fl = &world.layouts[fid as usize];
            if matches!(fl.repr, Repr::Uninhabited | Repr::Unsized) {
                return Ok(None);
            }
            if fl.size != 0 {
                v_is_zst[vi] = false;
            }
            v_align[vi] = v_align[vi].max(fl.align);
            v_fields[vi].push(fty);
        }
    }
    if v_is_zst[0] != v_is_zst[1] {
        let (zst_idx, data_idx) = if v_is_zst[0] { (0usize, 1usize) } else { (1usize, 0usize) };
        let data_lay = univariant_with_repr(world, &v_fields[data_idx], data_idx as u32, 0, None)?;
        if data_lay.size == 0 || matches!(data_lay.repr, Repr::Uninhabited | Repr::Unsized) {
            return Ok(None);
        }
        let mut best: Option<(u64, Scalar)> = None;
        for (fi, &fty) in v_fields[data_idx].iter().enumerate() {
            let foff = data_lay.offsets[fi];
            if let Some((sub_off, sc)) = find_niche(world, fty, 0) {
                best = better_niche(best, (foff + sub_off, sc));
            }
        }
        let Some((niche_off, niche_sc)) = best else {
            return Ok(None);
        };
        let Some((start, new_tag_sc)) = reserve_single_niche(niche_sc) else {
            return Ok(None);
        };
        let align = data_lay.align.max(v_align[zst_idx]).max(explicit_align.unwrap_or(1));
        let size = align_to(data_lay.size, align);
        let repr = if size == data_lay.size && align == data_lay.align {
            match data_lay.repr {
                Repr::Scalar(s) if niche_off == 0 && s.prim == new_tag_sc.prim => Repr::Scalar(new_tag_sc),
                Repr::Pair(a, b) if niche_off == 0 && a.prim == new_tag_sc.prim => Repr::Pair(new_tag_sc, b),
                Repr::Pair(a, b) if niche_off == align_to(a.prim.bytes() as u64, b.prim.bytes()) && b.prim == new_tag_sc.prim => {
                    Repr::Pair(a, new_tag_sc)
                }
                _ => Repr::Memory,
            }
        } else {
            Repr::Memory
        };
        let mut ids = Vec::with_capacity(2);
        for vi in 0..2 {
            let offs = if vi == data_idx {
                data_lay.offsets.clone()
            } else {
                vec![0u64; v_fields[zst_idx].len()]
            };
            let vl = Layout {
                size,
                align,
                repr: Repr::Memory,
                offsets: offs,
                variant: vi as u32,
                tag: None,
                variants: Vec::new(),
                flags: None,
            };
            ids.push(push_layout(world, vl));
        }
        return Ok(Some(Layout {
            size,
            align,
            repr,
            offsets: vec![niche_off],
            variant: NONE,
            tag: Some((
                new_tag_sc,
                niche_off,
                Encoding::Niche {
                    untagged: data_idx as u32,
                    lo: zst_idx as u32,
                    hi: zst_idx as u32,
                    start,
                },
            )),
            variants: ids,
            flags: None,
        }));
    }
    if !v_is_zst[0] && !v_is_zst[1] {
        let mut lays = [
            univariant_with_repr(world, &v_fields[0], 0, 0, None)?,
            univariant_with_repr(world, &v_fields[1], 1, 0, None)?,
        ];
        let direct_max_size = {
            let l0 = univariant_with_repr(world, &v_fields[0], 0, 1, None)?;
            let l1 = univariant_with_repr(world, &v_fields[1], 1, 1, None)?;
            let da = l0.align.max(l1.align).max(explicit_align.unwrap_or(1));
            align_to(l0.size.max(l1.size), da)
        };
        struct TwoDataNiche {
            data_idx: usize,
            other_idx: usize,
            size: u64,
            align: u32,
            tag_sc: Scalar,
            start: u128,
            data_lay: Layout,
            other_lay: Layout,
        }
        let mut chosen: Option<TwoDataNiche> = None;
        for data_idx in 0..2 {
            let other_idx = 1 - data_idx;
            let mut best: Option<(u64, Scalar)> = None;
            for (fi, &fty) in v_fields[data_idx].iter().enumerate() {
                let foff = lays[data_idx].offsets[fi];
                if let Some((sub_off, sc)) = find_niche(world, fty, 0)
                    && foff + sub_off == 0
                {
                    best = better_niche(best, (0, sc));
                }
            }
            let Some((_, niche_sc)) = best else {
                continue;
            };
            let Some((start, new_tag_sc)) = reserve_single_niche(niche_sc) else {
                continue;
            };
            let tag_bytes = new_tag_sc.prim.bytes() as u64;
            let other_lay = univariant_with_repr(world, &v_fields[other_idx], other_idx as u32, tag_bytes, None)?;
            let align = lays[data_idx].align.max(other_lay.align).max(explicit_align.unwrap_or(1));
            let size = align_to(lays[data_idx].size.max(other_lay.size), align);
            if size < direct_max_size && other_lay.size <= size && chosen.as_ref().is_none_or(|c| size < c.size) {
                chosen = Some(TwoDataNiche {
                    data_idx,
                    other_idx,
                    size,
                    align,
                    tag_sc: new_tag_sc,
                    start,
                    data_lay: lays[data_idx].clone(),
                    other_lay,
                });
            }
        }
        let _ = &mut lays;
        if let Some(c) = chosen {
            let mut ids = Vec::with_capacity(2);
            for vi in 0..2 {
                let offs = if vi == c.data_idx {
                    c.data_lay.offsets.clone()
                } else {
                    c.other_lay.offsets.clone()
                };
                let vl = Layout {
                    size: c.size,
                    align: c.align,
                    repr: Repr::Memory,
                    offsets: offs,
                    variant: vi as u32,
                    tag: None,
                    variants: Vec::new(),
                    flags: None,
                };
                ids.push(push_layout(world, vl));
            }
            return Ok(Some(Layout {
                size: c.size,
                align: c.align,
                repr: Repr::Memory,
                offsets: vec![0],
                variant: NONE,
                tag: Some((
                    c.tag_sc,
                    0,
                    Encoding::Niche {
                        untagged: c.data_idx as u32,
                        lo: c.other_idx as u32,
                        hi: c.other_idx as u32,
                        start: c.start,
                    },
                )),
                variants: ids,
                flags: None,
            }));
        }
    }
    Ok(None)
}

fn enum_layout(world: &mut World, def: u32, args: &[Ty]) -> R<Layout> {
    let vlen = world.def_variants[def as usize].len();
    let mut vstack = [0u32; 32];
    let vheap;
    let variants: &[u32] = if vlen <= 32 {
        vstack[..vlen].copy_from_slice(&world.def_variants[def as usize]);
        &vstack[..vlen]
    } else {
        vheap = world.def_variants[def as usize].clone();
        &vheap
    };
    let adt_repr = world.def_adt_repr.get(&def).copied();
    let explicit_align = adt_repr.and_then(|r| r.align).map(|a| a.max(1));
    if variants.is_empty() {
        return Ok(Layout {
            size: 0,
            align: explicit_align.unwrap_or(1),
            repr: Repr::Uninhabited,
            offsets: Vec::new(),
            variant: NONE,
            tag: None,
            variants: Vec::new(),
            flags: None,
        });
    }
    if adt_repr.is_some_and(|r| r.is_transparent) && variants.len() == 1 {
        let variant = variants[0];
        let mut fields_buf: Vec<Ty> = world.def_fields[variant as usize].iter().map(|f| f.ty).collect();
        if !args.is_empty() {
            for field in &mut fields_buf {
                *field = world.subst_ty(*field, args);
            }
        }
        return univariant_with_repr(world, &fields_buf, 0, 0, adt_repr);
    }
    if let Some(niched) = try_niche_enum_layout(world, def, args, variants, adt_repr)? {
        return Ok(niched);
    }
    let mut min = i128::MAX;
    let mut max = i128::MIN;
    for &variant in variants {
        let d = world.def_discr[variant as usize] as i128;
        if d < min {
            min = d;
        }
        if d > max {
            max = d;
        }
    }
    let (prim, signed) = if let Some(&(rprim, rsigned)) = world.def_repr.get(&def) {
        (rprim, rsigned)
    } else if min < 0 {
        if min >= i8::MIN as i128 && max <= i8::MAX as i128 {
            (Prim::I8, true)
        } else if min >= i16::MIN as i128 && max <= i16::MAX as i128 {
            (Prim::I16, true)
        } else if min >= i32::MIN as i128 && max <= i32::MAX as i128 {
            (Prim::I32, true)
        } else {
            (Prim::I64, true)
        }
    } else if max <= u8::MAX as i128 {
        (Prim::I8, false)
    } else if max <= u16::MAX as i128 {
        (Prim::I16, false)
    } else if max <= u32::MAX as i128 {
        (Prim::I32, false)
    } else {
        (Prim::I64, false)
    };
    let mask = if prim.bytes() == 16 {
        u128::MAX
    } else {
        (1u128 << (prim.bytes() * 8)) - 1
    };
    let tag = Scalar {
        prim,
        signed,
        valid_lo: (min as u128) & mask,
        valid_hi: (max as u128) & mask,
    };
    let tag_bytes = prim.bytes() as u64;
    let mut size = tag_bytes;
    let mut align = prim.bytes();
    let mut ids = Vec::with_capacity(variants.len());
    let mut fields_buf: Vec<Ty> = Vec::new();
    let mut all_empty = true;
    for (index, &variant) in variants.iter().enumerate() {
        let raw_fields = &world.def_fields[variant as usize];
        let variant_layout = if raw_fields.is_empty() {
            Layout {
                size: tag_bytes,
                align: 1,
                repr: Repr::Memory,
                offsets: Vec::new(),
                variant: index as u32,
                tag: None,
                variants: Vec::new(),
                flags: None,
            }
        } else {
            all_empty = false;
            fields_buf.clear();
            fields_buf.extend(raw_fields.iter().map(|field| field.ty));
            if !args.is_empty() {
                for field in &mut fields_buf {
                    *field = world.subst_ty(*field, args);
                }
            }
            univariant_with_repr(world, &fields_buf, index as u32, tag_bytes, adt_repr.filter(|r| r.is_c))?
        };
        size = size.max(variant_layout.size);
        align = align.max(variant_layout.align);
        let id = world.layouts.len() as u32;
        world.layouts.push(std::sync::Arc::new(variant_layout));
        ids.push(id);
    }
    if let Some(ea) = explicit_align {
        align = align.max(ea);
    }
    let size = align_to(size, align);
    for id in &ids {
        let vl = std::sync::Arc::make_mut(&mut world.layouts[*id as usize]);
        vl.size = size;
        vl.align = align;
    }
    Ok(Layout {
        size,
        align,
        repr: if all_empty && size == tag_bytes {
            Repr::Scalar(tag)
        } else {
            Repr::Memory
        },
        offsets: vec![0],
        variant: NONE,
        tag: Some((tag, 0, Encoding::Direct)),
        variants: ids,
        flags: None,
    })
}

pub fn pass_of(world: &World, id: u32) -> Pass {
    let layout = &world.layouts[id as usize];
    match layout.repr {
        Repr::Uninhabited => Pass::Ignore,
        _ if layout.size == 0 => Pass::Ignore,
        Repr::Scalar(_) => Pass::Direct,
        Repr::Pair(a, b) if a.prim != Prim::I128 && b.prim != Prim::I128 => Pass::Pair,
        Repr::Pair(..) | Repr::Memory => Pass::Indirect,
        Repr::Unsized => Pass::Indirect,
    }
}

pub fn ty_is_zst(world: &mut World, ty: Ty) -> R<bool> {
    let id = layout(world, ty)?;
    Ok(world.layouts[id as usize].size == 0)
}

pub fn unit() -> Ty {
    Tys::UNIT
}

pub(crate) const ASYNC_CLEANUP_PTR_BYTES: i32 = 8;

pub fn compute_async_frame(
    world: &mut World,
    fut_ty: Ty,
    meta: &crate::world::AsyncBodyMeta,
    args: &[Ty],
) -> R<std::sync::Arc<crate::world::AsyncFrameLayout>> {
    if let Some(existing) = world.async_frames.get(&fut_ty) {
        let stale_ast = existing.await_offs.iter().any(|aw| aw.0 == 0) && meta.awaits.iter().any(|aw| aw.expr != 0);
        if !stale_ast {
            return Ok(std::sync::Arc::clone(existing));
        }
    }
    let mut offset = 4u64;
    let mut align = 4u32;
    let mut local_offs = Vec::with_capacity(meta.local_tys.len());
    for &raw_ty in &meta.local_tys {
        let sub = world.subst_ty(raw_ty, args);
        let ty = world.normalize_deep(sub);
        let lid = layout(world, ty)?;
        let (sz, al) = (world.layouts[lid as usize].size, world.layouts[lid as usize].align.max(1));
        offset = align_to(offset, al);
        local_offs.push((offset, ty));
        offset += sz;
        align = align.max(al);
    }
    let mut borrowed_offs = Vec::with_capacity(meta.awaits.len());
    let mut await_offs = Vec::with_capacity(meta.awaits.len());
    for aw in &meta.awaits {
        let mut borrowed = Vec::with_capacity(aw.borrowed.len());
        for &(node, raw_ty) in &aw.borrowed {
            let sub = world.subst_ty(raw_ty, args);
            let ty = world.normalize_deep(sub);
            let lid = layout(world, ty)?;
            let lay = &world.layouts[lid as usize];
            offset = align_to(offset, lay.align);
            borrowed.push((node, offset, ty));
            offset += lay.size;
            align = align.max(lay.align);
        }
        borrowed_offs.push(borrowed);
    }
    let await_base = offset;
    for aw in &meta.awaits {
        let f_sub = world.subst_ty(aw.fut_ty, args);
        let f_ty = world.normalize_deep(f_sub);
        let o_sub = world.subst_ty(aw.out_ty, args);
        let o_ty = world.normalize_deep(o_sub);
        let lid = layout(world, f_ty)?;
        let (sz, al) = (world.layouts[lid as usize].size, world.layouts[lid as usize].align.max(1));
        let slot = align_to(await_base, al);
        await_offs.push((aw.expr, aw.inner, slot, f_ty, o_ty));
        offset = offset.max(slot + sz);
        align = align.max(al);
    }
    let mut extra_offs = nanorust_ir::FastMap::default();
    for &(node, raw_ty) in &meta.extra_slots {
        let sub = world.subst_ty(raw_ty, args);
        let ty = world.normalize_deep(sub);
        let lid = layout(world, ty)?;
        let (sz, al) = (world.layouts[lid as usize].size, world.layouts[lid as usize].align.max(1));
        offset = align_to(offset, al);
        extra_offs.insert(node, (offset, ty));
        offset += sz;
        align = align.max(al);
    }
    let flags_len = meta.local_tys.len() + 64;
    if !meta.awaits.is_empty() {
        offset += ASYNC_CLEANUP_PTR_BYTES as u64;
    }
    let flags_off = offset;
    offset += flags_len as u64;
    let size = align_to(offset, align);
    let out_sub = world.subst_ty(meta.output_ty, args);
    let output_ty = world.normalize_deep(out_sub);
    let clamped_param_count = meta.param_count.min(meta.local_ids.len()).min(local_offs.len());
    let frame = std::sync::Arc::new(crate::world::AsyncFrameLayout {
        size,
        align,
        local_offs,
        local_ids: meta.local_ids.clone(),
        await_offs,
        borrowed_offs,
        extra_offs,
        flags_off,
        flags_len,
        param_count: clamped_param_count,
        output_ty,
    });
    if !fut_ty.is_scratch() {
        world.async_frames.insert(fut_ty, std::sync::Arc::clone(&frame));
    }
    Ok(frame)
}
