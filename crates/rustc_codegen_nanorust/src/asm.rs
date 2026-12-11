use crate::lower::{FunctionCx, R, unsupported};
use crate::place::CValue;
use nanorust_ir::{AtomicOrdering, Linkage, MemFlags, Signature, Type, Value, Visibility};
use rustc_abi::BackendRepr;
use rustc_ast::{InlineAsmOptions, InlineAsmTemplatePiece};
use rustc_middle::mir::{BasicBlock, InlineAsmOperand};
use rustc_target::asm::InlineAsmRegOrRegClass;

pub fn strip_comments(text: &str) -> String {
    let mut out = String::with_capacity(text.len());
    let mut rest = text;
    while let Some(c) = rest.chars().next() {
        if let Some(after) = rest.strip_prefix("/*") {
            match after.find("*/") {
                Some(end) => rest = &after[end + 2..],
                None => rest = "",
            }
            continue;
        }
        if rest.starts_with('#') || rest.starts_with("//") {
            match rest.find('\n') {
                Some(end) => rest = &rest[end..],
                None => rest = "",
            }
            continue;
        }
        out.push(c);
        rest = &rest[c.len_utf8()..];
    }
    out
}

pub fn template_text(template: &[InlineAsmTemplatePiece]) -> String {
    let mut text = String::new();
    for piece in template {
        match piece {
            InlineAsmTemplatePiece::String(s) => text.push_str(s),
            InlineAsmTemplatePiece::Placeholder { operand_idx, .. } => text.push_str(&format!("{{{operand_idx}}}")),
        }
    }
    text
}

pub fn lower_inline_asm<'tcx>(
    fx: &mut FunctionCx<'_, 'tcx>,
    template: &[InlineAsmTemplatePiece],
    operands: &[InlineAsmOperand<'tcx>],
    options: InlineAsmOptions,
    targets: &[BasicBlock],
) -> R<()> {
    let code = strip_comments(&template_text(template));
    if !code.trim().is_empty() {
        return lower_assembled(fx, template, operands, options, targets);
    }
    for operand in operands {
        match operand {
            InlineAsmOperand::In { value, .. } => {
                let val = fx.lower_operand(value)?;
                if matches!(val.layout.backend_repr, BackendRepr::Scalar(_)) {
                    let scalar = val.load_scalar(fx)?;
                    let ty = fx.b.body.value_type(scalar);
                    let bytes = ty.bytes().max(1);
                    let ptr = fx.stack_slot(u64::from(bytes), u64::from(bytes))?;
                    let mut flags = MemFlags::aligned(bytes);
                    flags.volatile = true;
                    fx.b.store(flags, scalar, ptr, 0);
                }
            }
            InlineAsmOperand::InOut { in_value, out_place, .. } => {
                let value = fx.lower_operand(in_value)?;
                if matches!(value.layout.backend_repr, BackendRepr::Scalar(_)) {
                    let scalar = value.load_scalar(fx)?;
                    let ty = fx.b.body.value_type(scalar);
                    let bytes = ty.bytes().max(1);
                    let ptr = fx.stack_slot(u64::from(bytes), u64::from(bytes))?;
                    let mut flags = MemFlags::aligned(bytes);
                    flags.volatile = true;
                    fx.b.store(flags, scalar, ptr, 0);
                    if let Some(place) = out_place {
                        let reloaded = fx.b.load(ty, flags, ptr, 0);
                        let place = fx.lower_place(*place)?;
                        place.write_cvalue(fx, CValue::by_val(reloaded, value.layout))?;
                    }
                } else if let Some(place) = out_place {
                    let place = fx.lower_place(*place)?;
                    place.write_cvalue(fx, value)?;
                }
            }
            InlineAsmOperand::Out { .. }
            | InlineAsmOperand::Const { .. }
            | InlineAsmOperand::SymFn { .. }
            | InlineAsmOperand::SymStatic { .. } => {}
            InlineAsmOperand::Label { .. } => return unsupported("inline assembly with labels"),
        }
    }
    if !options.contains(InlineAsmOptions::NOMEM) {
        fx.b.fence(AtomicOrdering::Compiler);
    }
    match targets.first() {
        Some(target) => {
            let block = fx.block(*target);
            fx.b.jump(block, &[]);
        }
        None => fx.b.unreachable(),
    }
    Ok(())
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Kind {
    Int(Type),
    Float(Type),
    Vector(u64),
}

fn operand_kind<'tcx>(fx: &FunctionCx<'_, 'tcx>, layout: rustc_middle::ty::layout::TyAndLayout<'tcx>) -> R<Kind> {
    match layout.backend_repr {
        BackendRepr::Scalar(scalar) => {
            let ty = crate::module::scalar_type(fx.tcx, scalar)?;
            if ty == Type::I128 {
                return unsupported(format!("inline assembly operand of type {}", layout.ty));
            }
            Ok(if ty.is_float() { Kind::Float(ty) } else { Kind::Int(ty) })
        }
        BackendRepr::SimdVector { .. } if matches!(layout.size.bytes(), 8 | 16 | 32) => Ok(Kind::Vector(layout.size.bytes())),
        _ => unsupported(format!("inline assembly operand of type {}", layout.ty)),
    }
}

fn store_input<'tcx>(fx: &mut FunctionCx<'_, 'tcx>, buffer: Value, offset: i32, value: CValue<'tcx>) -> R<()> {
    match operand_kind(fx, value.layout)? {
        Kind::Int(_) => {
            let scalar = value.load_scalar(fx)?;
            let ty = fx.b.body.value_type(scalar);
            let wide = if ty == Type::Ptr {
                fx.convert(scalar, Type::I64)?
            } else {
                fx.convert_int(scalar, Type::I64, false)?
            };
            fx.b.store(MemFlags::aligned(8), wide, buffer, offset);
        }
        Kind::Float(_) => {
            let zero = fx.b.iconst(Type::I64, 0);
            fx.b.store(MemFlags::aligned(8), zero, buffer, offset);
            fx.b.store(MemFlags::aligned(8), zero, buffer, offset + 8);
            let scalar = value.load_scalar(fx)?;
            fx.b.store(MemFlags::aligned(8), scalar, buffer, offset);
        }
        Kind::Vector(bytes) => {
            let (ptr, _) = value.force_stack(fx)?;
            let target = fx.ptr_offset(buffer, i64::from(offset));
            let size = fx.b.iconst(Type::Ptr, u128::from(bytes));
            fx.b.memcpy(target, ptr, size);
        }
    }
    Ok(())
}

fn load_output<'tcx>(fx: &mut FunctionCx<'_, 'tcx>, buffer: Value, offset: i32, place: crate::place::CPlace<'tcx>) -> R<()> {
    match operand_kind(fx, place.layout)? {
        Kind::Int(ty) => {
            let wide = fx.b.load(Type::I64, MemFlags::aligned(8), buffer, offset);
            let value = if ty == Type::Ptr {
                fx.convert(wide, Type::Ptr)?
            } else {
                fx.convert_int(wide, ty, false)?
            };
            place.write_cvalue(fx, CValue::by_val(value, place.layout))
        }
        Kind::Float(ty) => {
            let value = fx.b.load(ty, MemFlags::aligned(8), buffer, offset);
            place.write_cvalue(fx, CValue::by_val(value, place.layout))
        }
        Kind::Vector(_) => {
            let source = fx.ptr_offset(buffer, i64::from(offset));
            place.write_cvalue(fx, CValue::by_ref(source, place.layout))
        }
    }
}

fn constraint(reg: &InlineAsmRegOrRegClass) -> R<nanorust_asm::Constraint> {
    match reg {
        InlineAsmRegOrRegClass::Reg(reg) => Ok(nanorust_asm::Constraint::Explicit(reg.name().to_string())),
        InlineAsmRegOrRegClass::RegClass(class) => match class.name().as_str() {
            "reg" => Ok(nanorust_asm::Constraint::Class(nanorust_asm::Class::Reg)),
            "vreg" => Ok(nanorust_asm::Constraint::Class(nanorust_asm::Class::VReg)),
            "vreg_low16" => Ok(nanorust_asm::Constraint::Class(nanorust_asm::Class::VRegLow16)),
            "reg_abcd" => Ok(nanorust_asm::Constraint::Class(nanorust_asm::Class::RegAbcd)),
            "reg_byte" => Ok(nanorust_asm::Constraint::Class(nanorust_asm::Class::RegByte)),
            "xmm_reg" => Ok(nanorust_asm::Constraint::Class(nanorust_asm::Class::Xmm)),
            "ymm_reg" => Ok(nanorust_asm::Constraint::Class(nanorust_asm::Class::Ymm)),
            other => unsupported(format!("inline assembly register class {other}")),
        },
    }
}

pub fn lower_naked<'tcx>(
    mcx: &mut crate::module::ModuleCx<'tcx>,
    instance: rustc_middle::ty::Instance<'tcx>,
    linkage: Linkage,
    visibility: Visibility,
) -> R<()> {
    let tcx = mcx.tcx;
    let aarch64 = tcx.sess.target.arch == rustc_target::spec::Arch::AArch64;
    if tcx.sess.target.arch != rustc_target::spec::Arch::X86_64 && !aarch64 {
        return unsupported("naked function on this architecture");
    }
    let mir = tcx.instance_mir(instance.def);
    let block = &mir.basic_blocks[rustc_middle::mir::START_BLOCK];
    let rustc_middle::mir::TerminatorKind::InlineAsm {
        template,
        operands,
        options,
        ..
    } = &block.terminator().kind
    else {
        return unsupported("naked function without naked_asm!");
    };
    let monomorphize = |value: rustc_middle::mir::Const<'tcx>| {
        instance.instantiate_mir_and_normalize_erasing_regions(
            tcx,
            rustc_middle::ty::TypingEnv::fully_monomorphized(),
            rustc_middle::ty::EarlyBinder::bind(tcx, value),
        )
    };
    let mut specs = Vec::with_capacity(operands.len());
    for operand in operands.iter() {
        let spec = match operand {
            InlineAsmOperand::Const { value } => {
                let evaluated = monomorphize(value.const_);
                let Ok(rustc_middle::mir::ConstValue::Scalar(rustc_middle::mir::interpret::Scalar::Int(int))) =
                    evaluated.eval(tcx, rustc_middle::ty::TypingEnv::fully_monomorphized(), value.span)
                else {
                    return unsupported("naked_asm! const operand");
                };
                let raw = int.to_bits(int.size());
                let bits = if crate::num::is_signed(evaluated.ty()) {
                    int.size().sign_extend(raw)
                } else {
                    raw as i128
                };
                nanorust_asm::Operand {
                    constant: Some(bits),
                    symbol: None,
                    ..sym_operand(String::new())
                }
            }
            InlineAsmOperand::SymFn { value } => {
                let constant = monomorphize(value.const_);
                let rustc_middle::ty::FnDef(def_id, args) = *constant.ty().kind() else {
                    return unsupported("naked_asm! sym operand that is not a function");
                };
                let Some(args) = args.no_bound_vars() else {
                    return unsupported("naked_asm! sym operand with bound variables");
                };
                let target =
                    rustc_middle::ty::Instance::resolve_for_fn_ptr(tcx, rustc_middle::ty::TypingEnv::fully_monomorphized(), def_id, args)
                        .ok_or_else(|| crate::lower::Unsupported("naked_asm! sym operand that does not resolve".to_string()))?;
                let func = mcx.get_func(target)?;
                anchor(mcx, func)?;
                sym_operand(mcx.module.funcs[func.index()].name.clone())
            }
            InlineAsmOperand::SymStatic { def_id } => {
                if mcx.is_thread_local(*def_id) {
                    return unsupported("naked_asm! sym operand of a thread local");
                }
                let data = crate::constant::data_for_static(mcx, *def_id)?;
                sym_operand(mcx.module.datas[data.index()].name.clone())
            }
            _ => return unsupported("naked_asm! operand that is not const or sym"),
        };
        specs.push(spec);
    }
    let pieces = template
        .iter()
        .map(|piece| match piece {
            InlineAsmTemplatePiece::String(s) => nanorust_asm::Piece::Text(s.to_string()),
            InlineAsmTemplatePiece::Placeholder { operand_idx, modifier, .. } => nanorust_asm::Piece::Placeholder {
                operand: *operand_idx,
                modifier: *modifier,
            },
        })
        .collect();
    let block = nanorust_asm::Block {
        pieces,
        operands: specs,
        att_syntax: options.contains(InlineAsmOptions::ATT_SYNTAX),
        noreturn: true,
    };
    let helper = if aarch64 {
        nanorust_asm::aarch64::assemble_naked(&block)
    } else {
        nanorust_asm::assemble_naked(&block)
    }
    .map_err(|error| crate::lower::Unsupported(error.to_string()))?;
    let relocs = helper
        .relocs
        .into_iter()
        .map(|reloc| nanorust_backend::PrecompiledReloc {
            offset: reloc.offset as u64,
            symbol: reloc.symbol,
            addend: reloc.addend,
            kind: reloc_kind(reloc.kind),
        })
        .collect();
    let name = mcx.symbol_name(instance);
    mcx.precompiled.insert(
        name,
        nanorust_backend::Precompiled {
            code: helper.code,
            relocs,
            linkage,
            visibility,
            symbols: Vec::new(),
        },
    );
    Ok(())
}

fn normalize_global_asm_symbol(name: &str, macho: bool) -> String {
    if !macho {
        return name.to_string();
    }
    match name.strip_prefix('_') {
        Some(stripped) if !stripped.is_empty() => stripped.to_string(),
        _ => format!("\u{1}{name}"),
    }
}

pub fn lower_global_asm<'tcx>(mcx: &mut crate::module::ModuleCx<'tcx>, item_id: rustc_hir::ItemId) -> R<()> {
    let tcx = mcx.tcx;
    let item = tcx.hir_item(item_id);
    let rustc_hir::ItemKind::GlobalAsm { asm, .. } = item.kind else {
        return unsupported("global_asm! item kind");
    };
    let aarch64 = tcx.sess.target.arch == rustc_target::spec::Arch::AArch64;
    if tcx.sess.target.arch != rustc_target::spec::Arch::X86_64 && !aarch64 {
        return unsupported("global_asm! on this architecture");
    }
    let macho = tcx.sess.target.is_like_darwin;
    let mut specs = Vec::with_capacity(asm.operands.len());
    for (operand, _span) in asm.operands.iter() {
        let spec = match *operand {
            rustc_hir::InlineAsmOperand::Const { ref anon_const } => {
                let Ok(rustc_middle::mir::ConstValue::Scalar(rustc_middle::mir::interpret::Scalar::Int(int))) =
                    tcx.const_eval_poly(anon_const.def_id.to_def_id())
                else {
                    return unsupported("global_asm! const operand");
                };
                let ty = tcx.typeck_body(anon_const.body).node_type(anon_const.hir_id);
                let raw = int.to_bits(int.size());
                let bits = if crate::num::is_signed(ty) {
                    int.size().sign_extend(raw)
                } else {
                    raw as i128
                };
                nanorust_asm::Operand {
                    constant: Some(bits),
                    symbol: None,
                    ..sym_operand(String::new())
                }
            }
            rustc_hir::InlineAsmOperand::SymFn { expr } => {
                let ty = tcx.typeck(item_id.owner_id).expr_ty(expr);
                let rustc_middle::ty::FnDef(def_id, args) = *ty.kind() else {
                    return unsupported("global_asm! sym operand that is not a function");
                };
                let Some(args) = args.no_bound_vars() else {
                    return unsupported("global_asm! sym operand with bound variables");
                };
                let target =
                    rustc_middle::ty::Instance::resolve_for_fn_ptr(tcx, rustc_middle::ty::TypingEnv::fully_monomorphized(), def_id, args)
                        .ok_or_else(|| crate::lower::Unsupported("global_asm! sym operand that does not resolve".to_string()))?;
                let func = mcx.get_func(target)?;
                anchor(mcx, func)?;
                let raw = mcx.module.funcs[func.index()].name.clone();
                let rendered = if macho { format!("_{raw}") } else { raw };
                sym_operand(rendered)
            }
            rustc_hir::InlineAsmOperand::SymStatic { def_id, .. } => {
                if mcx.is_thread_local(def_id) {
                    return unsupported("global_asm! sym operand of a thread local");
                }
                let data = crate::constant::data_for_static(mcx, def_id)?;
                let raw = mcx.module.datas[data.index()].name.clone();
                let rendered = if macho { format!("_{raw}") } else { raw };
                sym_operand(rendered)
            }
            _ => return unsupported("global_asm! operand that is not const or sym"),
        };
        specs.push(spec);
    }
    let pieces = asm
        .template
        .iter()
        .map(|piece| match piece {
            InlineAsmTemplatePiece::String(s) => nanorust_asm::Piece::Text(s.to_string()),
            InlineAsmTemplatePiece::Placeholder { operand_idx, modifier, .. } => nanorust_asm::Piece::Placeholder {
                operand: *operand_idx,
                modifier: *modifier,
            },
        })
        .collect();
    let block = nanorust_asm::Block {
        pieces,
        operands: specs,
        att_syntax: asm.options.contains(InlineAsmOptions::ATT_SYNTAX),
        noreturn: false,
    };
    let assembled = if aarch64 {
        nanorust_asm::aarch64::assemble_global_block(&block, macho)
    } else {
        nanorust_asm::assemble_global_block(&block, macho)
    }
    .map_err(|error| crate::lower::Unsupported(error.to_string()))?;
    lower_global_asm_datas(mcx, &assembled, macho)?;
    if assembled.code.is_empty() && assembled.symbols.is_empty() {
        return Ok(());
    }
    let relocs = assembled
        .relocs
        .into_iter()
        .map(|reloc| nanorust_backend::PrecompiledReloc {
            offset: reloc.offset as u64,
            symbol: normalize_global_asm_symbol(&reloc.symbol, macho),
            addend: reloc.addend,
            kind: reloc_kind(reloc.kind),
        })
        .collect();
    let symbols = assembled
        .symbols
        .into_iter()
        .map(|sym| {
            let (linkage, visibility) = symbol_linkage(&sym);
            nanorust_backend::PrecompiledSymbol {
                name: normalize_global_asm_symbol(&sym.name, macho),
                offset: sym.offset as u64,
                size: sym.size as u64,
                linkage,
                visibility,
            }
        })
        .collect();
    let helper = nanorust_backend::Precompiled {
        code: assembled.code,
        relocs,
        linkage: Linkage::Local,
        visibility: Visibility::Default,
        symbols,
    };
    let name = format!("__nanorust_global_asm.{}{:016x}", mcx.local_prefix, content_hash(&helper));
    mcx.declare_func(&name, Signature::new(&[], &[]), Linkage::Import, Visibility::Default)?;
    mcx.precompiled.insert(name, helper);
    Ok(())
}

fn content_hash(helper: &nanorust_backend::Precompiled) -> u64 {
    const FNV_OFFSET: u64 = 0xcbf2_9ce4_8422_2325;
    const FNV_PRIME: u64 = 0x0000_0100_0000_01b3;
    let mut hash = FNV_OFFSET;
    let mut feed = |bytes: &[u8]| {
        for &byte in bytes {
            hash = (hash ^ u64::from(byte)).wrapping_mul(FNV_PRIME);
        }
    };
    feed(&(helper.code.len() as u64).to_le_bytes());
    feed(&helper.code);
    for reloc in &helper.relocs {
        feed(&reloc.offset.to_le_bytes());
        feed(&reloc.addend.to_le_bytes());
        feed(format!("{:?}", reloc.kind).as_bytes());
        feed(&(reloc.symbol.len() as u64).to_le_bytes());
        feed(reloc.symbol.as_bytes());
    }
    for symbol in &helper.symbols {
        feed(&symbol.offset.to_le_bytes());
        feed(&symbol.size.to_le_bytes());
        feed(format!("{:?} {:?}", symbol.linkage, symbol.visibility).as_bytes());
        feed(&(symbol.name.len() as u64).to_le_bytes());
        feed(symbol.name.as_bytes());
    }
    hash
}

fn symbol_linkage(sym: &nanorust_asm::GlobalSymbol) -> (Linkage, Visibility) {
    let linkage = if sym.weak {
        Linkage::Weak
    } else if sym.global {
        Linkage::Export
    } else {
        Linkage::Local
    };
    let visibility = if sym.hidden {
        Visibility::Hidden
    } else if sym.protected {
        Visibility::Protected
    } else {
        Visibility::Default
    };
    (linkage, visibility)
}

fn lower_global_asm_datas(mcx: &mut crate::module::ModuleCx<'_>, assembled: &nanorust_asm::GlobalAsm, macho: bool) -> R<()> {
    let mut ids = Vec::with_capacity(assembled.datas.len());
    for data in &assembled.datas {
        let Ok(align) = u32::try_from(data.align) else {
            return unsupported("global_asm! data alignment");
        };
        let (name, linkage, visibility) = match &data.label {
            Some(sym) => {
                let (linkage, visibility) = symbol_linkage(sym);
                (normalize_global_asm_symbol(&sym.name, macho), linkage, visibility)
            }
            None => (
                format!("__nanorust_global_asm_data.{}{}", mcx.local_prefix, mcx.module.datas.len()),
                Linkage::Local,
                Visibility::Default,
            ),
        };
        let init = if data.zero_fill {
            nanorust_ir::DataInit::Zeros(data.bytes.len() as u64)
        } else {
            nanorust_ir::DataInit::Bytes {
                bytes: data.bytes.clone(),
                relocs: Vec::new(),
            }
        };
        let declared = nanorust_ir::Data {
            name: name.clone(),
            linkage,
            visibility,
            align,
            mutable: data.writable,
            tls: false,
            section: Some(data.section.clone()),
            init: Some(init),
        };
        let id = match mcx.names.get(name.as_str()).copied() {
            None => mcx.declare_data(declared)?,
            Some(nanorust_ir::SymbolRef::Data(existing))
                if mcx.module.datas[existing.index()].init.is_none() && mcx.module.datas[existing.index()].linkage == Linkage::Import =>
            {
                mcx.module.datas[existing.index()] = declared;
                existing
            }
            Some(_) => return unsupported(format!("global_asm! data symbol {name} defined twice")),
        };
        ids.push(id);
    }
    for (data, id) in assembled.datas.iter().zip(ids) {
        let mut relocs = Vec::with_capacity(data.relocs.len());
        for reloc in &data.relocs {
            let Ok(offset) = u32::try_from(reloc.offset) else {
                return unsupported("global_asm! data relocation offset");
            };
            let target = global_asm_data_target(mcx, assembled, &normalize_global_asm_symbol(&reloc.symbol, macho), macho)?;
            relocs.push(nanorust_ir::Reloc {
                offset,
                target,
                addend: reloc.addend,
            });
        }
        if let Some(nanorust_ir::DataInit::Bytes { relocs: slot, .. }) = &mut mcx.module.datas[id.index()].init {
            *slot = relocs;
        }
    }
    Ok(())
}

fn global_asm_data_target<'tcx>(
    mcx: &mut crate::module::ModuleCx<'tcx>,
    assembled: &nanorust_asm::GlobalAsm,
    name: &str,
    macho: bool,
) -> R<nanorust_ir::SymbolRef> {
    if let Some(target) = mcx.names.get(name).copied() {
        return Ok(target);
    }
    let in_text = assembled
        .symbols
        .iter()
        .any(|sym| normalize_global_asm_symbol(&sym.name, macho) == name);
    if !in_text {
        let tcx = mcx.tcx;
        for unit in tcx.collect_and_partition_mono_items(()).codegen_units {
            for item in unit.items().keys() {
                match *item {
                    rustc_middle::mono::MonoItem::Fn(instance) if mcx.symbol_name_str(instance) == name => {
                        return Ok(nanorust_ir::SymbolRef::Func(mcx.get_func(instance)?));
                    }
                    rustc_middle::mono::MonoItem::Static(def_id)
                        if tcx.symbol_name(rustc_middle::ty::Instance::mono(tcx, def_id)).name == name =>
                    {
                        if mcx.is_thread_local(def_id) {
                            return unsupported("global_asm! data relocation to a thread local");
                        }
                        return Ok(nanorust_ir::SymbolRef::Data(crate::constant::data_for_static(mcx, def_id)?));
                    }
                    _ => {}
                }
            }
        }
    }
    let func = mcx.declare_func(name, Signature::new(&[], &[]), Linkage::Import, Visibility::Default)?;
    Ok(nanorust_ir::SymbolRef::Func(func))
}

fn anchor(mcx: &mut crate::module::ModuleCx<'_>, func: nanorust_ir::FuncId) -> R<()> {
    let name = format!("__nanorust_asm_anchor.{}{}", mcx.local_prefix, mcx.module.datas.len());
    let reloc = nanorust_ir::Reloc {
        offset: 0,
        target: nanorust_ir::SymbolRef::Func(func),
        addend: 0,
    };
    mcx.declare_data(nanorust_ir::Data {
        name,
        linkage: Linkage::Local,
        visibility: Visibility::Default,
        align: 8,
        mutable: false,
        tls: false,
        section: None,
        init: Some(nanorust_ir::DataInit::Bytes {
            bytes: vec![0; 8],
            relocs: vec![reloc],
        }),
    })?;
    Ok(())
}

fn reloc_kind(kind: nanorust_asm::RelocKind) -> nanorust_backend::ObjectRelocKind {
    use nanorust_asm::RelocKind as A;
    use nanorust_backend::ObjectRelocKind as O;
    match kind {
        A::X86Pc32 => O::Pc32,
        A::X86Plt32 => O::X86Plt32,
        A::A64Call26 => O::A64Call26,
        A::A64Jump26 => O::A64Jump26,
        A::A64AdrPage21 => O::A64AdrPage21,
        A::A64AddLo12 => O::A64AddLo12,
        A::A64Ldst8Lo12 => O::A64Ldst8Lo12,
        A::A64Ldst16Lo12 => O::A64Ldst16Lo12,
        A::A64Ldst32Lo12 => O::A64Ldst32Lo12,
        A::A64Ldst64Lo12 => O::A64Ldst64Lo12,
        A::A64Ldst128Lo12 => O::A64Ldst128Lo12,
    }
}

fn sym_operand(name: String) -> nanorust_asm::Operand {
    nanorust_asm::Operand {
        constraint: nanorust_asm::Constraint::Class(nanorust_asm::Class::Reg),
        input: false,
        output: false,
        late: false,
        clobber_only: false,
        constant: None,
        symbol: Some(name),
    }
}

fn lower_assembled<'tcx>(
    fx: &mut FunctionCx<'_, 'tcx>,
    template: &[InlineAsmTemplatePiece],
    operands: &[InlineAsmOperand<'tcx>],
    options: InlineAsmOptions,
    targets: &[BasicBlock],
) -> R<()> {
    let aarch64 = fx.tcx.sess.target.arch == rustc_target::spec::Arch::AArch64;
    if fx.tcx.sess.target.arch != rustc_target::spec::Arch::X86_64 && !aarch64 {
        return unsupported("inline assembly on this architecture");
    }
    let mut specs = Vec::with_capacity(operands.len());
    let mut inputs: Vec<(usize, CValue<'tcx>)> = Vec::new();
    let mut outputs: Vec<(usize, crate::place::CPlace<'tcx>)> = Vec::new();
    for (index, operand) in operands.iter().enumerate() {
        let spec = match operand {
            InlineAsmOperand::In { reg, value } => {
                let value = fx.lower_operand(value)?;
                operand_kind(fx, value.layout)?;
                inputs.push((index, value));
                nanorust_asm::Operand {
                    constraint: constraint(reg)?,
                    input: true,
                    output: false,
                    late: false,
                    clobber_only: false,
                    constant: None,
                    symbol: None,
                }
            }
            InlineAsmOperand::Out { reg, late, place } => {
                let clobber_only = place.is_none();
                if let Some(place) = place {
                    let place = fx.lower_place(*place)?;
                    operand_kind(fx, place.layout)?;
                    outputs.push((index, place));
                }
                let constraint = match (reg, clobber_only) {
                    (InlineAsmRegOrRegClass::Reg(reg), true) => nanorust_asm::Constraint::Explicit(reg.name().to_string()),
                    _ => constraint(reg)?,
                };
                nanorust_asm::Operand {
                    constraint,
                    input: false,
                    output: true,
                    late: *late,
                    clobber_only,
                    constant: None,
                    symbol: None,
                }
            }
            InlineAsmOperand::InOut {
                reg,
                late,
                in_value,
                out_place,
            } => {
                let value = fx.lower_operand(in_value)?;
                operand_kind(fx, value.layout)?;
                inputs.push((index, value));
                if let Some(place) = out_place {
                    let place = fx.lower_place(*place)?;
                    operand_kind(fx, place.layout)?;
                    outputs.push((index, place));
                }
                nanorust_asm::Operand {
                    constraint: constraint(reg)?,
                    input: true,
                    output: true,
                    late: *late,
                    clobber_only: out_place.is_none(),
                    constant: None,
                    symbol: None,
                }
            }
            InlineAsmOperand::Const { value } => {
                let evaluated = fx.monomorphize(value.const_);
                let Ok(rustc_middle::mir::ConstValue::Scalar(rustc_middle::mir::interpret::Scalar::Int(int))) =
                    evaluated.eval(fx.tcx, rustc_middle::ty::TypingEnv::fully_monomorphized(), value.span)
                else {
                    return unsupported("inline assembly const operand");
                };
                let raw = int.to_bits(int.size());
                let bits = if crate::num::is_signed(evaluated.ty()) {
                    int.size().sign_extend(raw)
                } else {
                    raw as i128
                };
                nanorust_asm::Operand {
                    constraint: nanorust_asm::Constraint::Class(nanorust_asm::Class::Reg),
                    input: false,
                    output: false,
                    late: false,
                    clobber_only: false,
                    constant: Some(bits),
                    symbol: None,
                }
            }
            InlineAsmOperand::SymFn { value } => {
                let constant = fx.monomorphize(value.const_);
                let rustc_middle::ty::FnDef(def_id, args) = *constant.ty().kind() else {
                    return unsupported("inline assembly sym operand that is not a function");
                };
                let Some(args) = args.no_bound_vars() else {
                    return unsupported("inline assembly sym operand with bound variables");
                };
                let instance = rustc_middle::ty::Instance::resolve_for_fn_ptr(
                    fx.tcx,
                    rustc_middle::ty::TypingEnv::fully_monomorphized(),
                    def_id,
                    args,
                )
                .ok_or_else(|| crate::lower::Unsupported("inline assembly sym operand that does not resolve".to_string()))?;
                let func = fx.mcx.get_func(instance)?;
                anchor(fx.mcx, func)?;
                sym_operand(fx.mcx.module.funcs[func.index()].name.clone())
            }
            InlineAsmOperand::SymStatic { def_id } => {
                if fx.mcx.is_thread_local(*def_id) {
                    return unsupported("inline assembly sym operand of a thread local");
                }
                let data = crate::constant::data_for_static(fx.mcx, *def_id)?;
                sym_operand(fx.mcx.module.datas[data.index()].name.clone())
            }
            InlineAsmOperand::Label { .. } => return unsupported("inline assembly with labels"),
        };
        specs.push(spec);
    }
    let pieces = template
        .iter()
        .map(|piece| match piece {
            InlineAsmTemplatePiece::String(s) => nanorust_asm::Piece::Text(s.to_string()),
            InlineAsmTemplatePiece::Placeholder { operand_idx, modifier, .. } => nanorust_asm::Piece::Placeholder {
                operand: *operand_idx,
                modifier: *modifier,
            },
        })
        .collect();
    let block = nanorust_asm::Block {
        pieces,
        operands: specs,
        att_syntax: options.contains(InlineAsmOptions::ATT_SYNTAX),
        noreturn: options.contains(InlineAsmOptions::NORETURN),
    };
    let assembled = if aarch64 {
        nanorust_asm::aarch64::assemble_helper(&block)
    } else {
        nanorust_asm::assemble_helper(&block)
    };
    let helper = match assembled {
        Ok(helper) => helper,
        Err(error) => return unsupported(error.to_string()),
    };
    let sig = Signature::new(&[Type::Ptr, Type::Ptr], &[]);
    let relocs = helper
        .relocs
        .into_iter()
        .map(|reloc| nanorust_backend::PrecompiledReloc {
            offset: reloc.offset as u64,
            symbol: reloc.symbol,
            addend: reloc.addend,
            kind: reloc_kind(reloc.kind),
        })
        .collect();
    let thunk = nanorust_backend::Precompiled {
        code: helper.code,
        relocs,
        linkage: Linkage::Local,
        visibility: Visibility::Default,
        symbols: Vec::new(),
    };
    let name = format!("{}.nanorust_asm.{:016x}", fx.mcx.symbol_name(fx.instance), content_hash(&thunk));
    let func = fx.mcx.declare_func(&name, sig, Linkage::Import, Visibility::Default)?;
    fx.mcx.precompiled.insert(name, thunk);
    let used = block
        .operands
        .iter()
        .enumerate()
        .filter(|(_, operand)| operand.input || (operand.output && !operand.clobber_only))
        .map(|(index, _)| index + 1)
        .max()
        .unwrap_or(1);
    let slots = (used * nanorust_asm::SLOT_BYTES) as u64;
    let input_buffer = fx.stack_slot(slots, 16)?;
    let output_buffer = fx.stack_slot(slots, 16)?;
    for (index, value) in inputs {
        store_input(fx, input_buffer, (index * nanorust_asm::SLOT_BYTES) as i32, value)?;
    }
    fx.b.call(func, &[input_buffer, output_buffer], &[]);
    if block.noreturn || targets.is_empty() {
        fx.b.unreachable();
        return Ok(());
    }
    for (index, place) in outputs {
        load_output(fx, output_buffer, (index * nanorust_asm::SLOT_BYTES) as i32, place)?;
    }
    let block = fx.block(targets[0]);
    fx.b.jump(block, &[]);
    Ok(())
}
