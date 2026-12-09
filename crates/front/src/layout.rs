use crate::ty::{K, Ty, Tys};
use crate::world::{Encoding, Layout, NONE, Pass, Prim, Repr, Scalar, World};
use crate::{R, unsupported};

pub fn layout(world: &mut World, ty: Ty) -> R<u32> {
    let ty = if world.tys.has_alias_or_opaque(ty) {
        world.normalize_deep(ty)
    } else {
        ty
    };
    if let Some(id) = world.layout_id(ty) {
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
        && let Some(id) = crate::import::lookup_layout(world, ty)
    {
        return Ok(id);
    }
    let computed = compute(world, ty)?;
    let id = world.layouts.len() as u32;
    world.layouts.push(std::rc::Rc::new(computed));
    world.set_layout_id(ty, id);
    Ok(id)
}

fn exact_without_export(world: &World, ty: Ty) -> bool {
    let kind = world.tys.kind(ty);
    match kind {
        K::Ref | K::RefMut | K::Ptr | K::PtrMut => {
            let pointee = world.tys.inner(ty);
            !matches!(world.tys.kind(pointee), K::Dyn | K::Foreign | K::Adt)
        }
        K::Tuple => world.tys.args_of(ty).is_empty(),
        K::Array => exact_without_export(world, world.tys.inner(ty)),
        K::FnDef | K::FnPtr | K::Closure | K::Never | K::Str | K::Slice => true,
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

fn is_unsized(world: &mut World, ty: Ty, depth: u32) -> bool {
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
                        return matches!(world.name(def), "Path" | "OsStr" | "CStr" | "Slice");
                    }
                    let Some(last_field) = world.def_fields[def as usize].last().map(|f| f.ty) else {
                        return false;
                    };
                    let args = world.tys.args_of(ty).to_vec();
                    let last_ty = world.subst_ty(last_field, &args);
                    is_unsized(world, last_ty, depth + 1)
                }
                crate::world::DefKind::Opaque => {
                    let Some(&concrete) = world.opaque_concrete.get(&def) else {
                        return false;
                    };
                    let args = world.tys.args_of(ty).to_vec();
                    let sub = world.subst_ty(concrete, &args);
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
                        return false;
                    }
                    let Some(last_field) = world.def_fields[def as usize].last().map(|f| f.ty) else {
                        return false;
                    };
                    let args = world.tys.args_of(ty).to_vec();
                    let last_ty = world.subst_ty(last_field, &args);
                    is_dyn_unsized(world, last_ty, depth + 1)
                }
                crate::world::DefKind::Opaque => {
                    let Some(&concrete) = world.opaque_concrete.get(&def) else {
                        return false;
                    };
                    let args = world.tys.args_of(ty).to_vec();
                    let sub = world.subst_ty(concrete, &args);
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
            let elems = world.tys.args_of(ty).to_vec();
            univariant(world, &elems, NONE, 0)?
        }
        K::Closure => {
            let id = world.tys.a(ty) as usize;
            let args = world.tys.args_small(ty);
            let raw_fields: Vec<Ty> = world.closures[id].captures.iter().map(|c| c.ty).collect();
            let fields: Vec<Ty> = raw_fields.into_iter().map(|t| world.subst_ty(t, &args)).collect();
            univariant(world, &fields, NONE, 0)?
        }
        K::Adt => {
            let def = world.tys.a(ty);
            let args = world.tys.args_small(ty);
            if world.ext.def_src.contains_key(&def) && !world.load_adt(def) {
                let path = world.path(def);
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
            match world.kind(def) {
                crate::world::DefKind::Struct => {
                    let fields: Vec<Ty> = world.def_fields[def as usize].iter().map(|field| field.ty).collect::<Vec<_>>();
                    let fields: Vec<Ty> = fields.into_iter().map(|field| world.subst_ty(field, &args)).collect();
                    univariant(world, &fields, NONE, 0)?
                }
                crate::world::DefKind::Enum => enum_layout(world, def, &args)?,
                crate::world::DefKind::Union => {
                    let fields: Vec<Ty> = world.def_fields[def as usize].iter().map(|field| field.ty).collect::<Vec<_>>();
                    let fields: Vec<Ty> = fields.into_iter().map(|field| world.subst_ty(field, &args)).collect();
                    union_layout(world, &fields)?
                }
                crate::world::DefKind::Opaque => {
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
                _ => return unsupported("layout of an unsupported adt", NONE),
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
            let len_ty = Ty(world.tys.b(ty));
            if world.tys.kind(len_ty) == K::ConstInt {
                let len = world.tys.a(len_ty) as u64;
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
                return unsupported("layout of this type", NONE);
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
            return unsupported("layout of this type", NONE);
        }
        _ => return unsupported("layout of this type", NONE),
    })
}

fn align_to(value: u64, align: u32) -> u64 {
    let align = align as u64;
    value.div_ceil(align) * align
}

fn univariant(world: &mut World, fields: &[Ty], variant: u32, prefix: u64) -> R<Layout> {
    let mut ids = Vec::with_capacity(fields.len());
    for field in fields {
        ids.push(layout(world, *field)?);
    }
    let mut order: Vec<usize> = (0..fields.len()).collect();
    if prefix == 0 {
        order.sort_by_key(|index| std::cmp::Reverse(world.layouts[ids[*index] as usize].align));
    }
    let mut offsets = vec![0u64; fields.len()];
    let mut offset = prefix;
    let mut align = 1u32;
    let mut uninhabited = false;
    for index in order {
        let field = &world.layouts[ids[index] as usize];
        offset = align_to(offset, field.align);
        offsets[index] = offset;
        offset += field.size;
        align = align.max(field.align);
        uninhabited |= field.repr == Repr::Uninhabited;
    }
    let size = align_to(offset, align);
    let non_zst: Vec<usize> = (0..fields.len())
        .filter(|index| world.layouts[ids[*index] as usize].size != 0)
        .collect();
    let repr = if uninhabited {
        Repr::Uninhabited
    } else if prefix == 0
        && non_zst.len() == 1
        && let Repr::Scalar(scalar) = world.layouts[ids[non_zst[0]] as usize].repr
        && world.layouts[ids[non_zst[0]] as usize].size == size
    {
        Repr::Scalar(scalar)
    } else if prefix == 0 && non_zst.len() == 2 {
        let (first, second) = if offsets[non_zst[0]] <= offsets[non_zst[1]] {
            (non_zst[0], non_zst[1])
        } else {
            (non_zst[1], non_zst[0])
        };
        match (world.layouts[ids[first] as usize].repr, world.layouts[ids[second] as usize].repr) {
            (Repr::Scalar(a), Repr::Scalar(b))
                if offsets[first] == 0
                    && offsets[second] == align_to(a.prim.bytes() as u64, b.prim.bytes())
                    && size == align_to(offsets[second] + b.prim.bytes() as u64, align) =>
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

fn union_layout(world: &mut World, fields: &[Ty]) -> R<Layout> {
    let mut size = 0u64;
    let mut align = 1u32;
    let mut ids = Vec::with_capacity(fields.len());
    for field in fields {
        let id = layout(world, *field)?;
        let lay = &world.layouts[id as usize];
        size = size.max(lay.size);
        align = align.max(lay.align);
        ids.push(id);
    }
    let size = align_to(size, align);
    let repr = if ids.len() == 1
        && let Repr::Scalar(scalar) = world.layouts[ids[0] as usize].repr
        && world.layouts[ids[0] as usize].size == size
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

fn enum_layout(world: &mut World, def: u32, args: &[Ty]) -> R<Layout> {
    let variants = world.def_variants[def as usize].clone();
    if variants.is_empty() {
        return Ok(Layout {
            size: 0,
            align: 1,
            repr: Repr::Uninhabited,
            offsets: Vec::new(),
            variant: NONE,
            tag: None,
            variants: Vec::new(),
            flags: None,
        });
    }
    let discrs: Vec<i128> = variants.iter().map(|variant| world.def_discr[*variant as usize] as i128).collect();
    let (min, max) = (*discrs.iter().min().expect("discr"), *discrs.iter().max().expect("discr"));
    let (prim, signed) = if min < 0 {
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
    let mut ids = Vec::new();
    let mut all_empty = true;
    for (index, variant) in variants.iter().enumerate() {
        let fields: Vec<Ty> = world.def_fields[*variant as usize].iter().map(|field| field.ty).collect();
        let fields: Vec<Ty> = fields.into_iter().map(|field| world.subst_ty(field, args)).collect();
        all_empty &= fields.is_empty();
        let variant_layout = univariant(world, &fields, index as u32, tag_bytes)?;
        size = size.max(variant_layout.size);
        align = align.max(variant_layout.align);
        let id = world.layouts.len() as u32;
        world.layouts.push(std::rc::Rc::new(variant_layout));
        ids.push(id);
    }
    let size = align_to(size, align);
    for id in &ids {
        let vl = std::rc::Rc::make_mut(&mut world.layouts[*id as usize]);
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
