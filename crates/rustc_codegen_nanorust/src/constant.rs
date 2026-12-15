use crate::lower::{FunctionCx, R, unsupported};
use crate::module::{ModuleCx, TodoItem};
use crate::place::CValue;
use nanorust_ir::{Data, DataId, DataInit, Linkage, Reloc, SymbolRef, Type, Value, Visibility};
use rustc_abi::BackendRepr;
use rustc_hir::Mutability;
use rustc_hir::def_id::DefId;
use rustc_middle::middle::codegen_fn_attrs::CodegenFnAttrFlags;
use rustc_middle::mir::interpret::{AllocId, GlobalAlloc, Scalar, read_target_uint};
use rustc_middle::mir::{ConstOperand, ConstValue};
use rustc_middle::ty::layout::TyAndLayout;
use rustc_middle::ty::{self, ExistentialTraitRef, Instance, Ty};

pub fn is_uninit_constant<'tcx>(fx: &mut FunctionCx<'_, 'tcx>, constant: &ConstOperand<'tcx>) -> bool {
    let value = fx.monomorphize_const(constant.const_);
    let ty = value.ty();
    let layout = fx.layout_of(ty);
    if layout.is_unsized() || layout.is_zst() {
        return false;
    }
    let Some(ConstValue::Indirect { alloc_id, offset }) = fx.mcx.eval_const(value, constant.span) else {
        return false;
    };
    let GlobalAlloc::Memory(alloc) = fx.mcx.global_alloc(alloc_id) else {
        return false;
    };
    let alloc = alloc.inner();
    if !alloc.provenance().ptrs().is_empty() {
        return false;
    }
    alloc
        .init_mask()
        .range_as_init_chunks(rustc_middle::mir::interpret::alloc_range(offset, layout.size))
        .all(|chunk| !chunk.is_init())
}

pub fn lower_constant<'tcx>(fx: &mut FunctionCx<'_, 'tcx>, constant: &ConstOperand<'tcx>) -> R<CValue<'tcx>> {
    let value = fx.monomorphize_const(constant.const_);
    let ty = value.ty();
    let Some(evaluated) = fx.mcx.eval_const(value, constant.span) else {
        return unsupported("constant that fails to evaluate");
    };
    lower_const_value(fx, evaluated, ty)
}

pub fn lower_const_value<'tcx>(fx: &mut FunctionCx<'_, 'tcx>, value: ConstValue, ty: Ty<'tcx>) -> R<CValue<'tcx>> {
    let layout = fx.layout_of(ty);
    if layout.is_unsized() {
        return unsupported(format!("unsized constant {ty}"));
    }
    if layout.is_zst() {
        return Ok(CValue::zst(fx, layout));
    }
    match value {
        ConstValue::ZeroSized => Ok(CValue::zst(fx, layout)),
        ConstValue::Scalar(Scalar::Int(int)) => {
            let bits = int.to_bits(int.size());
            if let BackendRepr::Scalar(_) = layout.backend_repr {
                return CValue::const_val(fx, layout, bits);
            }
            let Some(ty) = Type::int_of_bytes(int.size().bytes() as u32) else {
                return unsupported("odd scalar constant size");
            };
            let constant = fx.b.iconst(ty, bits & ty.mask());
            let slot = fx.stack_slot(layout.size.bytes(), layout.align.bytes())?;
            fx.b.store(crate::place::align_flags(layout.align.bytes()), constant, slot, 0);
            Ok(CValue::by_ref(slot, layout))
        }
        ConstValue::Scalar(Scalar::Ptr(pointer, _)) => {
            let (provenance, offset) = pointer.prov_and_relative_offset();
            let base = match fx.mcx.global_alloc(provenance.alloc_id()) {
                GlobalAlloc::Memory(alloc) => {
                    if alloc.inner().len() == 0 {
                        fx.b.iconst(Type::Ptr, u128::from(alloc.inner().align.bytes()))
                    } else {
                        let data = data_for_alloc(fx.mcx, provenance.alloc_id(), alloc.inner().mutability)?;
                        fx.b.data_addr(data, 0)
                    }
                }
                GlobalAlloc::Function { instance, .. } => {
                    let func = fx.mcx.get_func(instance)?;
                    fx.b.func_addr(func)
                }
                GlobalAlloc::VTable(vtable_ty, dyn_ty) => {
                    let trait_ref = dyn_ty
                        .principal()
                        .map(|principal| fx.tcx.instantiate_bound_regions_with_erased(principal));
                    vtable_addr(fx, vtable_ty, trait_ref)?
                }
                GlobalAlloc::TypeId { .. } => return CValue::const_val(fx, layout, u128::from(offset.bytes())),
                GlobalAlloc::Static(def_id) => {
                    let data = data_for_static(fx.mcx, def_id)?;
                    if fx.mcx.is_thread_local(def_id) {
                        fx.b.tls_addr(data)
                    } else {
                        fx.b.data_addr(data, 0)
                    }
                }
            };
            let value = fx.ptr_offset(base, offset.bytes() as i64);
            let BackendRepr::Scalar(scalar) = layout.backend_repr else {
                return unsupported(format!("pointer constant of layout {ty}"));
            };
            let target = crate::module::scalar_type(fx.tcx, scalar)?;
            let value = fx.convert(value, target)?;
            Ok(CValue::by_val(value, layout))
        }
        ConstValue::Indirect { alloc_id, offset } => {
            let base = pointer_for_alloc(fx, alloc_id)?;
            let pointer = fx.ptr_offset(base, offset.bytes() as i64);
            Ok(CValue::by_ref(pointer, layout))
        }
        ConstValue::Slice { alloc_id, meta } => {
            let pointer = pointer_for_alloc(fx, alloc_id)?;
            let len = fx.b.iconst(Type::I64, u128::from(meta));
            Ok(CValue::by_val_pair(pointer, len, layout))
        }
    }
}

fn pointer_for_alloc(fx: &mut FunctionCx<'_, '_>, alloc_id: AllocId) -> R<Value> {
    let GlobalAlloc::Memory(alloc) = fx.mcx.global_alloc(alloc_id) else {
        return unsupported("constant pointing at a non-memory allocation");
    };
    let data = data_for_alloc(fx.mcx, alloc_id, alloc.inner().mutability)?;
    Ok(fx.b.data_addr(data, 0))
}

pub const ALLOC_NAME_DEPTH_MAX: u32 = 4;
pub const ALLOC_NAME_PREFIX: &str = "__nanorust_alloc.";

pub fn is_hashed_alloc_name(name: &str) -> bool {
    let Some(rest) = name.strip_prefix(ALLOC_NAME_PREFIX) else {
        return false;
    };
    !rest.is_empty() && rest.len() <= 32 && rest.bytes().all(|b| b.is_ascii_digit() || matches!(b, b'a'..=b'f'))
}

fn hash_alloc<'tcx>(
    mcx: &ModuleCx<'tcx>,
    alloc_id: AllocId,
    depth: u32,
    stable: &mut rustc_data_structures::stable_hash::StableHasher,
) -> bool {
    use std::hash::Hasher;
    let tcx = mcx.tcx;
    match mcx.global_alloc(alloc_id) {
        GlobalAlloc::Memory(alloc) => {
            let alloc = alloc.inner();
            if alloc.mutability.is_mut() || depth == 0 {
                return false;
            }
            let bytes = alloc.inspect_with_uninit_and_ptr_outside_interpreter(0..alloc.len());
            stable.write(&[0]);
            stable.write(&alloc.align.bytes().to_le_bytes());
            stable.write(&(bytes.len() as u64).to_le_bytes());
            stable.write(bytes);
            let ptrs = alloc.provenance().ptrs();
            stable.write(&(ptrs.len() as u64).to_le_bytes());
            for &(offset, provenance) in ptrs.iter() {
                stable.write(&offset.bytes().to_le_bytes());
                if !hash_alloc(mcx, provenance.alloc_id(), depth - 1, stable) {
                    return false;
                }
            }
            true
        }
        GlobalAlloc::Function { instance } => {
            stable.write(&[1]);
            stable.write(mcx.symbol_name_str(instance).as_bytes());
            true
        }
        GlobalAlloc::Static(def_id) => {
            stable.write(&[2]);
            stable.write(mcx.symbol_name_str(Instance::mono(tcx, def_id)).as_bytes());
            true
        }
        GlobalAlloc::VTable(vtable_ty, dyn_ty) => {
            if depth == 0 {
                return false;
            }
            stable.write(&[3]);
            let trait_ref = dyn_ty
                .principal()
                .map(|principal| tcx.instantiate_bound_regions_with_erased(principal));
            hash_alloc(mcx, mcx.vtable_allocation(vtable_ty, trait_ref), depth - 1, stable)
        }
        GlobalAlloc::TypeId { ty } => {
            stable.write(&[4]);
            stable.write(&tcx.type_id_hash(ty).as_u128().to_le_bytes());
            true
        }
    }
}

fn hashed_alloc_name(mcx: &ModuleCx<'_>, alloc_id: AllocId) -> Option<std::sync::Arc<str>> {
    if let Some(found) = mcx.cached_alloc_name(alloc_id) {
        return found;
    }
    let mut stable = rustc_data_structures::stable_hash::StableHasher::new();
    let hashed: Option<std::sync::Arc<str>> = if hash_alloc(mcx, alloc_id, ALLOC_NAME_DEPTH_MAX, &mut stable) {
        let fingerprint: rustc_data_structures::fingerprint::Fingerprint = stable.finish();
        Some(std::sync::Arc::from(format!("{ALLOC_NAME_PREFIX}{}", fingerprint.to_hex())))
    } else {
        None
    };
    mcx.store_alloc_name(alloc_id, hashed.clone());
    hashed
}

pub fn data_for_alloc(mcx: &mut ModuleCx<'_>, alloc_id: AllocId, mutability: Mutability) -> R<DataId> {
    if let Some(id) = mcx.allocs.get(&alloc_id) {
        return Ok(*id);
    }
    let hashed = if mutability.is_mut() {
        None
    } else {
        hashed_alloc_name(mcx, alloc_id)
    };
    let name = match hashed {
        Some(name) => {
            if let Some(SymbolRef::Data(existing)) = mcx.names.get(name.as_ref()).copied() {
                mcx.allocs.insert(alloc_id, existing);
                return Ok(existing);
            }
            name.to_string()
        }
        None => mcx.fresh_anon_alloc_name(),
    };
    let id = mcx.declare_data(Data {
        name,
        linkage: Linkage::Local,
        visibility: Visibility::Default,
        align: 1,
        mutable: mutability.is_mut(),
        tls: false,
        section: None,
        init: Some(DataInit::Zeros(0)),
    })?;
    mcx.allocs.insert(alloc_id, id);
    mcx.set_data_origin(id, crate::module::DataOrigin::Alloc(alloc_id, mutability));
    mcx.todo.push(TodoItem::Alloc(alloc_id));
    Ok(id)
}

pub fn vtable_addr<'tcx>(fx: &mut FunctionCx<'_, 'tcx>, ty: Ty<'tcx>, trait_ref: Option<ExistentialTraitRef<'tcx>>) -> R<Value> {
    let alloc_id = fx.mcx.vtable_allocation(ty, trait_ref);
    let data = data_for_alloc(fx.mcx, alloc_id, Mutability::Not)?;
    Ok(fx.b.data_addr(data, 0))
}

fn ensure_objc_image_info(mcx: &mut ModuleCx<'_>) -> R<()> {
    if mcx.objc_image_info {
        return Ok(());
    }
    mcx.objc_image_info = true;
    let name = format!("L_OBJC_IMAGE_INFO.{}", mcx.local_prefix);
    mcx.declare_data(Data {
        name,
        linkage: Linkage::Local,
        visibility: Visibility::Default,
        align: 4,
        mutable: false,
        tls: false,
        section: Some("__DATA,__objc_imageinfo".to_string()),
        init: Some(DataInit::Bytes {
            bytes: vec![0, 0, 0, 0, 64, 0, 0, 0],
            relocs: Vec::new(),
        }),
    })?;
    Ok(())
}

pub fn data_for_static(mcx: &mut ModuleCx<'_>, def_id: DefId) -> R<DataId> {
    if let Some((id, _)) = mcx.statics.get(&def_id) {
        return Ok(*id);
    }
    let tcx = mcx.tcx;
    let attrs = mcx.codegen_fn_attrs(def_id);
    if let Some(class_name) = attrs.objc_class {
        let class_sym = format!("OBJC_CLASS_$_{class_name}");
        let class_id = match mcx.names.get(class_sym.as_str()).copied() {
            Some(SymbolRef::Data(id)) => id,
            Some(SymbolRef::Func(_)) => return unsupported(format!("symbol {class_sym} is both function and data")),
            None => mcx.declare_data(Data {
                name: class_sym,
                linkage: Linkage::Import,
                visibility: Visibility::Default,
                align: 8,
                mutable: true,
                tls: false,
                section: None,
                init: None,
            })?,
        };
        let ptr_bytes = tcx.data_layout.pointer_size().bytes() as usize;
        let idx = mcx.module.datas.len();
        let ref_name = format!("L_OBJC_CLASSLIST_REFERENCES_$_.{}{idx}", mcx.local_prefix);
        let id = mcx.declare_data(Data {
            name: ref_name,
            linkage: Linkage::Local,
            visibility: Visibility::Default,
            align: ptr_bytes as u32,
            mutable: true,
            tls: false,
            section: Some("__DATA,__objc_classrefs".to_string()),
            init: Some(DataInit::Bytes {
                bytes: vec![0; ptr_bytes],
                relocs: vec![Reloc {
                    offset: 0,
                    target: SymbolRef::Data(class_id),
                    addend: 0,
                }],
            }),
        })?;
        ensure_objc_image_info(mcx)?;
        mcx.statics.insert(def_id, (id, true));
        mcx.set_data_origin(id, crate::module::DataOrigin::Static(def_id));
        return Ok(id);
    }
    if let Some(selector_name) = attrs.objc_selector {
        let idx = mcx.module.datas.len();
        let mut cstr = selector_name.as_str().as_bytes().to_vec();
        cstr.push(0);
        let meth_name = format!("L_OBJC_METH_VAR_NAME_.{}{idx}", mcx.local_prefix);
        let meth_id = mcx.declare_data(Data {
            name: meth_name,
            linkage: Linkage::Local,
            visibility: Visibility::Default,
            align: 1,
            mutable: false,
            tls: false,
            section: Some("__TEXT,__objc_methname".to_string()),
            init: Some(DataInit::Bytes {
                bytes: cstr,
                relocs: Vec::new(),
            }),
        })?;
        let ptr_bytes = tcx.data_layout.pointer_size().bytes() as usize;
        let ref_name = format!("L_OBJC_SELECTOR_REFERENCES_.{}{idx}", mcx.local_prefix);
        let id = mcx.declare_data(Data {
            name: ref_name,
            linkage: Linkage::Local,
            visibility: Visibility::Default,
            align: ptr_bytes as u32,
            mutable: true,
            tls: false,
            section: Some("__DATA,__objc_selrefs".to_string()),
            init: Some(DataInit::Bytes {
                bytes: vec![0; ptr_bytes],
                relocs: vec![Reloc {
                    offset: 0,
                    target: SymbolRef::Data(meth_id),
                    addend: 0,
                }],
            }),
        })?;
        ensure_objc_image_info(mcx)?;
        mcx.statics.insert(def_id, (id, true));
        mcx.set_data_origin(id, crate::module::DataOrigin::Static(def_id));
        return Ok(id);
    }
    if attrs.import_linkage.is_some() {
        return unsupported("static with #[linkage] import");
    }
    let name = mcx.symbol_name(Instance::mono(tcx, def_id));
    let id = mcx.declare_data(Data {
        name,
        linkage: Linkage::Import,
        visibility: Visibility::Default,
        align: 1,
        mutable: true,
        tls: attrs.flags.contains(CodegenFnAttrFlags::THREAD_LOCAL),
        section: None,
        init: None,
    })?;
    mcx.statics.insert(def_id, (id, false));
    mcx.set_data_origin(id, crate::module::DataOrigin::Static(def_id));
    Ok(id)
}

pub fn define_static(mcx: &mut ModuleCx<'_>, def_id: DefId, linkage: Linkage, visibility: Visibility) -> R<()> {
    let attrs = mcx.codegen_fn_attrs(def_id);
    let id = data_for_static(mcx, def_id)?;
    let data = &mut mcx.module.datas[id];
    data.section = attrs.link_section.map(|section| section.to_string());
    data.linkage = linkage;
    data.visibility = if linkage == Linkage::Local {
        Visibility::Default
    } else {
        visibility
    };
    data.init = Some(DataInit::Zeros(0));
    mcx.statics.insert(def_id, (id, true));
    mcx.todo.push(TodoItem::Static(def_id));
    Ok(())
}

pub fn thread_local_ref<'tcx>(fx: &mut FunctionCx<'_, 'tcx>, def_id: DefId, layout: TyAndLayout<'tcx>) -> R<CValue<'tcx>> {
    let pointer = if !def_id.is_local() && fx.mcx.needs_thread_local_shim(def_id) {
        let instance = Instance {
            def: ty::InstanceKind::Shim(ty::ShimKind::ThreadLocal(def_id)),
            args: ty::GenericArgs::empty(),
        };
        let func = fx.mcx.get_func(instance)?;
        fx.b.call(func, &[], &[Type::Ptr])[0]
    } else {
        let data = data_for_static(fx.mcx, def_id)?;
        fx.b.tls_addr(data)
    };
    Ok(CValue::by_val(pointer, layout))
}

pub fn define_all(mcx: &mut ModuleCx<'_>) -> R<()> {
    let tcx = mcx.tcx;
    while let Some(item) = mcx.todo.pop() {
        if !mcx.done.insert(item) {
            continue;
        }
        let (id, alloc) = match item {
            TodoItem::Alloc(alloc_id) => {
                let GlobalAlloc::Memory(alloc) = mcx.global_alloc(alloc_id) else {
                    return unsupported("allocation that is not memory");
                };
                (mcx.allocs[&alloc_id], alloc)
            }
            TodoItem::Static(def_id) => {
                let Some(alloc) = mcx.eval_static_initializer(def_id) else {
                    return unsupported("static whose initializer fails to evaluate");
                };
                let id = data_for_static(mcx, def_id)?;
                let mutable = mcx.static_mutable(def_id, alloc.inner().mutability);
                mcx.module.datas[id].mutable = mutable;
                (id, alloc)
            }
        };
        let alloc = alloc.inner();
        let raw = alloc.inspect_with_uninit_and_ptr_outside_interpreter(0..alloc.len());
        let align_bytes = alloc.align.bytes().max(1);
        if align_bytes > u64::from(nanorust_ir::ALIGN_BYTES_MAX) || !align_bytes.is_power_of_two() {
            return unsupported(format!("allocation alignment of {align_bytes} bytes"));
        }
        let align = align_bytes as u32;
        if alloc.provenance().ptrs().is_empty() && is_all_zero(raw) {
            let data = &mut mcx.module.datas[id];
            data.align = align;
            data.init = Some(DataInit::Zeros(raw.len() as u64));
            continue;
        }
        let mut bytes = raw.to_vec();
        let pointer_bytes = tcx.data_layout.pointer_size().bytes() as usize;
        let mut relocs = Vec::with_capacity(alloc.provenance().ptrs().len());
        for &(offset, provenance) in alloc.provenance().ptrs().iter() {
            let at = offset.bytes() as usize;
            let Ok(addend) = read_target_uint(tcx.data_layout.endian, &bytes[at..at + pointer_bytes]) else {
                return unsupported("unreadable pointer in a constant");
            };
            let target = match mcx.global_alloc(provenance.alloc_id()) {
                GlobalAlloc::Function { instance, .. } => SymbolRef::Func(mcx.get_func(instance)?),
                GlobalAlloc::Memory(target) => SymbolRef::Data(data_for_alloc(mcx, provenance.alloc_id(), target.inner().mutability)?),
                GlobalAlloc::VTable(vtable_ty, dyn_ty) => {
                    let trait_ref = dyn_ty
                        .principal()
                        .map(|principal| tcx.instantiate_bound_regions_with_erased(principal));
                    let vtable = mcx.vtable_allocation(vtable_ty, trait_ref);
                    SymbolRef::Data(data_for_alloc(mcx, vtable, Mutability::Not)?)
                }
                GlobalAlloc::TypeId { .. } => continue,
                GlobalAlloc::Static(def_id) => {
                    if mcx.is_thread_local(def_id) {
                        return unsupported("constant pointing at a thread-local static");
                    }
                    SymbolRef::Data(data_for_static(mcx, def_id)?)
                }
            };
            bytes[at..at + pointer_bytes].fill(0);
            relocs.push(Reloc {
                offset: at as u32,
                target,
                addend: addend as i64,
            });
        }
        relocs.sort_by_key(|reloc| reloc.offset);
        let data = &mut mcx.module.datas[id];
        data.align = align;
        data.init = Some(if relocs.is_empty() && is_all_zero(&bytes) {
            DataInit::Zeros(bytes.len() as u64)
        } else {
            DataInit::Bytes { bytes, relocs }
        });
    }
    Ok(())
}

fn is_all_zero(bytes: &[u8]) -> bool {
    let (prefix, middle, suffix) = unsafe { bytes.align_to::<u64>() };
    prefix.iter().all(|&b| b == 0) && middle.iter().all(|&w| w == 0) && suffix.iter().all(|&b| b == 0)
}
