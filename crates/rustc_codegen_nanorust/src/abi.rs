use crate::lower::{FunctionCx, R, unsupported};
use crate::place::{CPlace, CPlaceInner, CValue, CValueInner, offset_align};
use nanorust_ir::{AbiParam, Block, CallConv, Callee, IntCC, MemFlags, ParamKind, Signature, Type, Value};
use rustc_abi::{BackendRepr, CanonAbi, ExternAbi, FieldIdx, Reg, RegKind, Size};
use rustc_index::{Idx, IndexVec};
use rustc_middle::mir::{self, Local, Operand, Place, RETURN_PLACE};
use rustc_middle::ty::layout::TyAndLayout;
use rustc_middle::ty::{self, Instance, InstanceKind, ShimKind, Ty, TyCtxt};
use rustc_span::Spanned;
use rustc_target::callconv::{ArgAbi, ArgAttribute, ArgAttributes, ArgExtension, CastTarget, FnAbi, IndirectMode, PassMode};

fn reg_type(reg: Reg) -> R<Type> {
    match (reg.kind, reg.size.bytes()) {
        (RegKind::Integer, 1) => Ok(Type::I8),
        (RegKind::Integer, 2) => Ok(Type::I16),
        (RegKind::Integer, 3..=4) => Ok(Type::I32),
        (RegKind::Integer, 5..=8) => Ok(Type::I64),
        (RegKind::Integer, 9..=16) => Ok(Type::I128),
        (RegKind::Float, 4) => Ok(Type::F32),
        (RegKind::Float, 8) => Ok(Type::F64),
        _ => unsupported(format!("ABI register {reg:?}")),
    }
}

fn kind_of(attrs: &ArgAttributes) -> ParamKind {
    match attrs.arg_ext {
        ArgExtension::None => ParamKind::Plain,
        ArgExtension::Zext => ParamKind::Zext,
        ArgExtension::Sext => ParamKind::Sext,
    }
}

fn param(ty: Type, attrs: &ArgAttributes) -> AbiParam {
    let kind = kind_of(attrs);
    let kind = if ty.is_int() && ty != Type::Ptr && ty.bits() < 32 {
        kind
    } else if ty == Type::Ptr && attrs.regular.contains(ArgAttribute::NoAlias) {
        ParamKind::NoAlias {
            bytes: u32::try_from(attrs.pointee_size.bytes()).unwrap_or(0),
        }
    } else {
        ParamKind::Plain
    };
    AbiParam { ty, kind }
}

pub fn cast_parts(cast: &CastTarget) -> R<Vec<(u64, Type)>> {
    if let Some(rest_offset) = cast.rest_offset {
        if cast.prefix.len() != 1 {
            return unsupported("cast target with an offset and several prefix registers");
        }
        return Ok(vec![
            (0, reg_type(cast.prefix[0])?),
            (rest_offset.bytes(), reg_type(cast.rest.unit)?),
        ]);
    }
    let unit_bytes = cast.rest.unit.size.bytes();
    let total = cast.rest.total.bytes();
    let count = total.checked_div(unit_bytes).unwrap_or(0);
    let remainder = total.checked_rem(unit_bytes).unwrap_or(0);
    let mut parts = Vec::new();
    let mut offset = 0u64;
    for reg in cast.prefix.iter().copied().chain((0..count).map(|_| cast.rest.unit)) {
        let ty = reg_type(reg)?;
        parts.push((offset, ty));
        offset += u64::from(ty.bytes());
    }
    if remainder != 0 {
        if cast.rest.unit.kind != RegKind::Integer {
            return unsupported("cast target with a partial float register");
        }
        parts.push((
            offset,
            reg_type(Reg {
                kind: RegKind::Integer,
                size: Size::from_bytes(remainder),
            })?,
        ));
    }
    Ok(parts)
}

fn arg_params<'tcx>(tcx: TyCtxt<'tcx>, arg: &ArgAbi<'tcx, Ty<'tcx>>) -> R<Vec<AbiParam>> {
    match &arg.mode {
        PassMode::Ignore => Ok(vec![]),
        PassMode::Direct(attrs) => match arg.layout.backend_repr {
            BackendRepr::Scalar(scalar) => Ok(vec![param(crate::module::scalar_type(tcx, scalar)?, attrs)]),
            BackendRepr::SimdVector { .. } => {
                let ty = crate::simd::vector_abi_type(tcx, arg.layout)?;
                let kind = if ty == Type::V128 { ParamKind::Plain } else { ParamKind::Vector };
                Ok(vec![AbiParam { ty, kind }])
            }
            _ => unsupported(format!("direct argument of {}", arg.layout.ty)),
        },
        PassMode::Pair(a_attrs, b_attrs) => match arg.layout.backend_repr {
            BackendRepr::ScalarPair { a, b, .. } => Ok(vec![
                param(crate::module::scalar_type(tcx, a)?, a_attrs),
                param(crate::module::scalar_type(tcx, b)?, b_attrs),
            ]),
            _ => unsupported(format!("pair argument of {}", arg.layout.ty)),
        },
        PassMode::Cast { cast, pad_i32_count } => {
            let mut params: Vec<AbiParam> = (0..*pad_i32_count).map(|_| AbiParam::new(Type::I32)).collect();
            for (_, ty) in cast_parts(cast)? {
                params.push(AbiParam::new(ty));
            }
            Ok(params)
        }
        PassMode::Indirect { attrs, mode, .. } => {
            if *mode == IndirectMode::OnStack {
                let size = u32::try_from(arg.layout.size.bytes()).or_else(|_| unsupported("byval argument over 4 GiB"))?;
                let align = attrs.pointee_align.unwrap_or(arg.layout.align).bytes() as u32;
                return Ok(vec![AbiParam {
                    ty: Type::Ptr,
                    kind: ParamKind::ByVal { size, align },
                }]);
            }
            Ok(vec![param(Type::Ptr, attrs)])
        }
        PassMode::IndirectUnsized { .. } => Ok(vec![AbiParam::new(Type::Ptr), AbiParam::new(Type::Ptr)]),
    }
}

pub fn signature<'tcx>(tcx: TyCtxt<'tcx>, fn_abi: &FnAbi<'tcx, Ty<'tcx>>) -> R<Signature> {
    let call_conv = match fn_abi.conv {
        CanonAbi::Rust | CanonAbi::RustCold | CanonAbi::C => CallConv::C,
        CanonAbi::X86(rustc_abi::X86Call::SysV64)
            if tcx.sess.target.arch == rustc_target::spec::Arch::X86_64 && !tcx.sess.target.is_like_windows =>
        {
            CallConv::C
        }
        other => return unsupported(format!("calling convention {other:?}")),
    };
    let mut params = Vec::new();
    let mut returns = Vec::new();
    match &fn_abi.ret.mode {
        PassMode::Indirect { .. } => params.push(AbiParam {
            ty: Type::Ptr,
            kind: ParamKind::Sret,
        }),
        PassMode::IndirectUnsized { .. } => return unsupported("unsized return value"),
        _ => {
            for mut ret in arg_params(tcx, &fn_abi.ret)? {
                if matches!(ret.kind, ParamKind::Sret | ParamKind::ByVal { .. }) {
                    ret.kind = ParamKind::Plain;
                }
                returns.push(ret);
            }
        }
    }
    let mut variadic = None;
    for (index, arg) in fn_abi.args.iter().enumerate() {
        if fn_abi.c_variadic && index == fn_abi.fixed_count as usize {
            variadic = Some(params.len() as u32);
        }
        params.extend(arg_params(tcx, arg)?);
    }
    if fn_abi.c_variadic && variadic.is_none() {
        variadic = Some(params.len() as u32);
    }
    Ok(Signature {
        call_conv,
        params,
        returns,
        variadic,
    })
}

fn param_value<'tcx>(
    fx: &mut FunctionCx<'_, 'tcx>,
    arg: &ArgAbi<'tcx, Ty<'tcx>>,
    params: &[Value],
    next: &mut usize,
) -> R<Option<CValue<'tcx>>> {
    let take = |next: &mut usize| {
        let value = params[*next];
        *next += 1;
        value
    };
    Ok(Some(match &arg.mode {
        PassMode::Ignore => return Ok(None),
        PassMode::Direct(_) if matches!(arg.layout.backend_repr, BackendRepr::SimdVector { .. }) => {
            let value = take(next);
            crate::simd::vector_from_abi(fx, value, arg.layout)?
        }
        PassMode::Direct(_) => CValue::by_val(take(next), arg.layout),
        PassMode::Pair(..) => {
            let a = take(next);
            let b = take(next);
            CValue::by_val_pair(a, b, arg.layout)
        }
        PassMode::Cast { cast, pad_i32_count } => {
            *next += *pad_i32_count as usize;
            let parts = cast_parts(cast)?;
            let values: Vec<Value> = parts.iter().map(|_| take(next)).collect();
            from_cast_parts(fx, &values, arg.layout, &parts)?
        }
        PassMode::Indirect { .. } => CValue::by_ref(take(next), arg.layout),
        PassMode::IndirectUnsized { .. } => return unsupported("unsized argument"),
    }))
}

fn cast_size(parts: &[(u64, Type)]) -> u64 {
    parts.iter().map(|(offset, ty)| offset + u64::from(ty.bytes())).max().unwrap_or(0)
}

fn from_cast_parts<'tcx>(
    fx: &mut FunctionCx<'_, 'tcx>,
    values: &[Value],
    layout: TyAndLayout<'tcx>,
    parts: &[(u64, Type)],
) -> R<CValue<'tcx>> {
    let size = cast_size(parts).max(layout.size.bytes());
    let align = layout.align.bytes().max(8);
    let slot = fx.stack_slot(size, align)?;
    for ((offset, _), value) in parts.iter().zip(values) {
        fx.b.store(
            MemFlags::aligned(offset_align(align, *offset).min(8) as u32),
            *value,
            slot,
            *offset as i32,
        );
    }
    Ok(CValue::by_ref(slot, layout))
}

fn to_cast_parts<'tcx>(fx: &mut FunctionCx<'_, 'tcx>, value: CValue<'tcx>, cast: &CastTarget) -> R<Vec<Value>> {
    let parts = cast_parts(cast)?;
    let size = cast_size(&parts).max(value.layout.size.bytes());
    let align = value.layout.align.bytes().max(8);
    let slot = fx.stack_slot(size, align)?;
    let place = CPlace::for_ptr(slot, value.layout);
    place.write_cvalue(fx, value)?;
    let mut values = Vec::with_capacity(parts.len());
    for (offset, ty) in parts {
        values.push(fx.b.load(
            ty,
            MemFlags::aligned(offset_align(align, offset).min(8) as u32),
            slot,
            offset as i32,
        ));
    }
    Ok(values)
}

pub fn prelude<'tcx>(
    fx: &mut FunctionCx<'_, 'tcx>,
    layouts: &IndexVec<Local, TyAndLayout<'tcx>>,
    needs_addr: &IndexVec<Local, bool>,
) -> R<()> {
    let entry = fx.b.entry_block();
    let params: Vec<Value> = fx.b.block_params(entry).to_vec();
    let mut next = 0usize;
    let fn_abi = fx.fn_abi;
    let ret_place = match fn_abi.ret.mode {
        PassMode::Indirect { .. } => {
            next = 1;
            CPlace::for_ptr(params[0], fn_abi.ret.layout)
        }
        _ => fx.make_local(layouts[RETURN_PLACE], needs_addr[RETURN_PLACE])?,
    };
    fx.locals.push(ret_place);
    let mut args = fn_abi.args.iter();
    for local in fx.mir.args_iter() {
        let layout = layouts[local];
        let place = if Some(local) == fx.mir.spread_arg {
            let ty::Tuple(fields) = layout.ty.kind() else {
                return unsupported("spread argument that is not a tuple");
            };
            let place = fx.make_local(layout, needs_addr[local])?;
            for index in 0..fields.len() {
                let Some(arg) = args.next() else {
                    return unsupported("spread argument count");
                };
                if let Some(value) = param_value(fx, arg, &params, &mut next)? {
                    let field = place.place_field(fx, FieldIdx::new(index))?;
                    field.write_cvalue(fx, value)?;
                }
            }
            place
        } else {
            let Some(arg) = args.next() else {
                return unsupported("argument count");
            };
            match param_value(fx, arg, &params, &mut next)? {
                Some(CValue {
                    inner: CValueInner::Ref(ptr, meta),
                    layout: value_layout,
                }) if matches!(arg.mode, PassMode::Indirect { .. }) => CPlace {
                    inner: CPlaceInner::Addr(ptr, meta),
                    layout: value_layout,
                },
                Some(value) => {
                    let place = fx.make_local(layout, needs_addr[local])?;
                    place.write_cvalue(fx, value)?;
                    place
                }
                None => fx.make_local(layout, needs_addr[local])?,
            }
        };
        fx.locals.push(place);
    }
    if fx.instance.def.requires_caller_location(fx.tcx) {
        let Some(arg) = args.next() else {
            return unsupported("missing caller location argument");
        };
        fx.caller_location = param_value(fx, arg, &params, &mut next)?;
    }
    if args.next().is_some() || next != params.len() {
        return unsupported("parameters left over after the prelude");
    }
    for local in fx.mir.vars_and_temps_iter() {
        if let Some(constant) = fx.const_locals.get(&local).copied() {
            let value = crate::constant::lower_constant(fx, constant)?;
            if let CValueInner::Ref(ptr, None) = value.inner {
                fx.locals.push(CPlace::for_ptr(ptr, layouts[local]));
                continue;
            }
            let place = fx.make_local(layouts[local], true)?;
            place.write_cvalue(fx, value)?;
            fx.locals.push(place);
            continue;
        }
        let place = fx.make_local(layouts[local], needs_addr[local])?;
        fx.locals.push(place);
    }
    Ok(())
}

pub fn lower_return(fx: &mut FunctionCx<'_, '_>) -> R<()> {
    let fn_abi = fx.fn_abi;
    let place = fx.local_place(RETURN_PLACE);
    let returns = fx.mcx.module.func(fx.mcx.instances[&fx.instance]).sig.return_types();
    match &fn_abi.ret.mode {
        PassMode::Ignore | PassMode::Indirect { .. } => fx.b.ret(&[]),
        PassMode::IndirectUnsized { .. } => return unsupported("unsized return"),
        PassMode::Direct(_) if matches!(fn_abi.ret.layout.backend_repr, BackendRepr::SimdVector { .. }) => {
            let value = place.to_cvalue(fx)?;
            let value = crate::simd::vector_to_abi(fx, value)?;
            fx.b.ret(&[value]);
        }
        PassMode::Direct(_) => {
            let value = place.to_cvalue(fx)?.load_scalar(fx)?;
            let value = fx.convert(value, returns[0])?;
            fx.b.ret(&[value]);
        }
        PassMode::Pair(..) => {
            let (a, b) = place.to_cvalue(fx)?.load_scalar_pair(fx)?;
            fx.b.ret(&[a, b]);
        }
        PassMode::Cast { cast, .. } => {
            let value = place.to_cvalue(fx)?;
            let values = to_cast_parts(fx, value, cast)?;
            fx.b.ret(&values);
        }
    }
    Ok(())
}

fn arg_values<'tcx>(fx: &mut FunctionCx<'_, 'tcx>, value: CValue<'tcx>, arg: &ArgAbi<'tcx, Ty<'tcx>>, owned: bool) -> R<Vec<Value>> {
    match &arg.mode {
        PassMode::Ignore => Ok(vec![]),
        PassMode::Direct(_) if matches!(arg.layout.backend_repr, BackendRepr::SimdVector { .. }) => {
            Ok(vec![crate::simd::vector_to_abi(fx, value)?])
        }
        PassMode::Direct(attrs) => {
            let scalar = value.load_scalar(fx)?;
            let BackendRepr::Scalar(abi_scalar) = arg.layout.backend_repr else {
                return unsupported("direct argument without a scalar layout");
            };
            let ty = param(crate::module::scalar_type(fx.tcx, abi_scalar)?, attrs).ty;
            Ok(vec![fx.convert(scalar, ty)?])
        }
        PassMode::Pair(..) => {
            let (a, b) = value.load_scalar_pair(fx)?;
            Ok(vec![a, b])
        }
        PassMode::Cast { cast, pad_i32_count } => {
            let mut values: Vec<Value> = (0..*pad_i32_count).map(|_| fx.b.iconst(Type::I32, 0)).collect();
            values.extend(to_cast_parts(fx, value, cast)?);
            Ok(values)
        }
        PassMode::Indirect {
            mode: IndirectMode::OnStack,
            ..
        } => {
            let (ptr, _) = value.force_stack(fx)?;
            Ok(vec![ptr])
        }
        PassMode::Indirect { .. } => {
            if owned && let CValueInner::Ref(ptr, None) = value.inner {
                return Ok(vec![ptr]);
            }
            let place = CPlace::new_stack_slot(fx, value.layout)?;
            place.write_cvalue(fx, value)?;
            let (ptr, _) = place.addr()?;
            Ok(vec![ptr])
        }
        PassMode::IndirectUnsized { .. } => match value.inner {
            CValueInner::Ref(ptr, Some(meta)) => Ok(vec![ptr, meta]),
            _ => unsupported("unsized argument"),
        },
    }
}

fn emit_call<'tcx>(fx: &mut FunctionCx<'_, 'tcx>, callee: Callee, sig: &Signature, args: &[Value], can_unwind: bool) -> R<Vec<Value>> {
    let returns = sig.return_types();
    if let (Some(pad), true) = (fx.unwind_to, can_unwind) {
        let next = fx.b.create_block();
        let results = fx.b.invoke(callee, args, &returns, (next, &[]), (pad, &[]));
        fx.b.switch_to_block(next);
        return Ok(results);
    }
    Ok(fx.b.call_with(callee, args, &returns))
}

pub fn lower_call<'tcx>(
    fx: &mut FunctionCx<'_, 'tcx>,
    source_info: mir::SourceInfo,
    func: &Operand<'tcx>,
    args: &[Spanned<Operand<'tcx>>],
    destination: Place<'tcx>,
    target: Option<Block>,
) -> R<()> {
    let callee_value = fx.lower_operand(func)?;
    let fn_ty = callee_value.layout.ty;
    let fn_sig = fn_ty.fn_sig(fx.tcx);
    let dest = fx.lower_place(destination)?;
    let instance = if let ty::FnDef(def_id, fn_args) = *fn_ty.kind() {
        let Some(fn_args) = fn_args.no_bound_vars() else {
            return unsupported("call with bound variables");
        };
        let instance = crate::module::query(|| {
            Instance::expect_resolve(fx.tcx, ty::TypingEnv::fully_monomorphized(), def_id, fn_args, source_info.span)
        });
        match instance.def {
            InstanceKind::Intrinsic(_) => match crate::intrinsics::lower_intrinsic(fx, instance, args, dest, target, source_info)? {
                None => return Ok(()),
                Some(fallback) => Some(fallback),
            },
            InstanceKind::LlvmIntrinsic(_) => {
                let name = fx.tcx.symbol_name(instance).name;
                if crate::simd::lower_llvm_intrinsic(fx, name, args, dest)? {
                    finish_call(fx, target);
                    return Ok(());
                }
                return unsupported(format!("LLVM intrinsic {name}"));
            }
            InstanceKind::Shim(ShimKind::DropGlue(_, None)) => {
                finish_call(fx, target);
                return Ok(());
            }
            _ => Some(instance),
        }
    } else {
        None
    };
    let fixed = fn_sig.inputs().skip_binder().len();
    let extra: Vec<Ty<'tcx>> = args[fixed.min(args.len())..]
        .iter()
        .map(|arg| fx.monomorphize(arg.node.ty(fx.mir, fx.tcx)))
        .collect();
    let extra = fx.tcx.mk_type_list(&extra);
    let fn_abi = match instance {
        Some(instance) => fx.fn_abi_of_instance(instance, extra),
        None => fx.fn_abi_of_fn_ptr(fn_sig, extra),
    };
    let mut values: Vec<(CValue<'tcx>, bool)> = Vec::new();
    if fn_sig.abi() == ExternAbi::RustCall {
        let (self_arg, pack) = match args {
            [pack] => (None, pack),
            [self_arg, pack] => (Some(self_arg), pack),
            _ => return unsupported("rust-call with more than two arguments"),
        };
        if let Some(self_arg) = self_arg {
            values.push((fx.lower_operand(&self_arg.node)?, matches!(self_arg.node, Operand::Move(_))));
        }
        let pack_value = fx.lower_operand(&pack.node)?;
        let ty::Tuple(fields) = pack_value.layout.ty.kind() else {
            return unsupported("rust-call argument pack is not a tuple");
        };
        for index in 0..fields.len() {
            values.push((
                pack_value.value_field(fx, FieldIdx::new(index))?,
                matches!(pack.node, Operand::Move(_)),
            ));
        }
    } else {
        for arg in args {
            values.push((fx.lower_operand(&arg.node)?, matches!(arg.node, Operand::Move(_))));
        }
    }
    if instance.is_some_and(|instance| instance.def.requires_caller_location(fx.tcx)) {
        let location = fx.caller_location(source_info)?;
        values.push((location, false));
    }
    if values.len() != fn_abi.args.len() {
        return unsupported(format!(
            "call with {} arguments for {} ABI arguments",
            values.len(),
            fn_abi.args.len()
        ));
    }
    let sig = signature(fx.tcx, fn_abi)?;
    let (callee, pointer, receiver) = match instance {
        Some(Instance {
            def: InstanceKind::Virtual(_, index),
            ..
        }) => {
            let (data, method) = method_of_dyn(fx, values[0].0, index)?;
            let sig_id = fx.mcx.module.add_sig(sig.clone());
            (Callee::Indirect(sig_id), Some(method), Some(data))
        }
        Some(instance) if fn_abi.c_variadic => {
            let func = fx.mcx.get_func(instance)?;
            let pointer = fx.b.func_addr(func);
            let sig_id = fx.mcx.module.add_sig(sig.clone());
            (Callee::Indirect(sig_id), Some(pointer), None)
        }
        Some(instance) => (Callee::Direct(fx.mcx.get_func(instance)?), None, None),
        None => {
            let pointer = callee_value.load_scalar(fx)?;
            let sig_id = fx.mcx.module.add_sig(sig.clone());
            (Callee::Indirect(sig_id), Some(pointer), None)
        }
    };
    let ret_abi = &fn_abi.ret;
    let mut call_args: Vec<Value> = Vec::new();
    if let Some(pointer) = pointer {
        call_args.push(pointer);
    }
    let mut ret_temp = None;
    let dest_in_args = args.iter().any(|arg| match &arg.node {
        Operand::Move(place) | Operand::Copy(place) => place.local == destination.local,
        Operand::Constant(_) | Operand::RuntimeChecks(_) => false,
    });
    if let PassMode::Indirect { .. } = ret_abi.mode {
        let ptr = match dest.inner {
            CPlaceInner::Addr(ptr, None) if !dest_in_args => ptr,
            _ => {
                let temp = CPlace::new_stack_slot(fx, ret_abi.layout)?;
                ret_temp = Some(temp);
                temp.addr()?.0
            }
        };
        call_args.push(ptr);
    }
    for (index, (value, owned)) in values.into_iter().enumerate() {
        if index == 0
            && let Some(data) = receiver
        {
            call_args.push(data);
            continue;
        }
        call_args.extend(arg_values(fx, value, &fn_abi.args[index], owned)?);
    }
    let results = emit_call(fx, callee, &sig, &call_args, fn_abi.can_unwind)?;
    match &ret_abi.mode {
        PassMode::Ignore => {}
        PassMode::Direct(_) if matches!(ret_abi.layout.backend_repr, BackendRepr::SimdVector { .. }) => {
            let value = crate::simd::vector_from_abi(fx, results[0], ret_abi.layout)?;
            dest.write_cvalue(fx, value)?;
        }
        PassMode::Direct(_) => {
            let BackendRepr::Scalar(scalar) = ret_abi.layout.backend_repr else {
                return unsupported("direct return without a scalar layout");
            };
            let ty = crate::module::scalar_type(fx.tcx, scalar)?;
            let value = fx.convert(results[0], ty)?;
            dest.write_cvalue(fx, CValue::by_val(value, ret_abi.layout))?;
        }
        PassMode::Pair(..) => dest.write_cvalue(fx, CValue::by_val_pair(results[0], results[1], ret_abi.layout))?,
        PassMode::Cast { cast, .. } => {
            let parts = cast_parts(cast)?;
            let value = from_cast_parts(fx, &results, ret_abi.layout, &parts)?;
            dest.write_cvalue(fx, value)?;
        }
        PassMode::Indirect { .. } => {
            if let Some(temp) = ret_temp {
                let value = temp.to_cvalue(fx)?;
                dest.write_cvalue(fx, value)?;
            }
        }
        PassMode::IndirectUnsized { .. } => return unsupported("unsized return"),
    }
    finish_call(fx, target);
    Ok(())
}

fn finish_call(fx: &mut FunctionCx<'_, '_>, target: Option<Block>) {
    match target {
        Some(block) => fx.b.jump(block, &[]),
        None => fx.b.trap(),
    }
}

fn method_of_dyn<'tcx>(fx: &mut FunctionCx<'_, 'tcx>, mut arg: CValue<'tcx>, index: usize) -> R<(Value, Value)> {
    if let BackendRepr::Scalar(_) = arg.layout.backend_repr {
        let mut steps = 0usize;
        while !arg.layout.ty.is_raw_ptr() && !arg.layout.ty.is_ref() {
            let Some((field, _)) = arg.layout.non_1zst_field(&fx.lcx) else {
                return unsupported("dyn receiver without a pointer field");
            };
            arg = arg.value_field(fx, field)?;
            steps += 1;
            if steps > 64 {
                return unsupported("dyn receiver nesting");
            }
        }
    }
    let (data, vtable) = match arg.layout.backend_repr {
        BackendRepr::ScalarPair { .. } => arg.load_scalar_pair(fx)?,
        _ => match arg.inner {
            CValueInner::Ref(ptr, Some(meta)) => (ptr, meta),
            _ => return unsupported(format!("dyn receiver {}", arg.layout.ty)),
        },
    };
    let method = fx.vtable_entry(vtable, index);
    Ok((data, method))
}

pub fn lower_drop<'tcx>(fx: &mut FunctionCx<'_, 'tcx>, source_info: mir::SourceInfo, place: CPlace<'tcx>, target: Block) -> R<()> {
    let ty = place.layout.ty;
    let place = if let CPlaceInner::Vars(_) = place.inner {
        let value = place.to_cvalue(fx)?;
        let temp = CPlace::new_stack_slot(fx, place.layout)?;
        temp.write_cvalue(fx, value)?;
        temp
    } else {
        place
    };
    let drop_instance = crate::module::query(|| Instance::resolve_drop_glue(fx.tcx, ty));
    if let InstanceKind::Shim(ShimKind::DropGlue(_, None)) = drop_instance.def {
        fx.b.jump(target, &[]);
        return Ok(());
    }
    match ty.kind() {
        ty::Dynamic(..) => {
            let (ptr, Some(vtable)) = place.addr()? else {
                return unsupported("drop of dyn without vtable");
            };
            let drop_fn = fx.vtable_entry(vtable, ty::COMMON_VTABLE_ENTRIES_DROPINPLACE);
            let null = fx.b.iconst(Type::Ptr, 0);
            let is_null = fx.b.icmp(IntCC::Eq, drop_fn, null);
            let call = fx.b.create_block();
            fx.b.brif(is_null, target, &[], call, &[]);
            fx.b.switch_to_block(call);
            let virtual_drop = Instance {
                def: InstanceKind::Virtual(drop_instance.def_id(), 0),
                args: drop_instance.args,
            };
            let fn_abi = fx.fn_abi_of_instance(virtual_drop, ty::List::empty());
            let sig = signature(fx.tcx, fn_abi)?;
            let sig_id = fx.mcx.module.add_sig(sig.clone());
            emit_call(fx, Callee::Indirect(sig_id), &sig, &[drop_fn, ptr], fn_abi.can_unwind)?;
            fx.b.jump(target, &[]);
            Ok(())
        }
        _ => {
            let fn_abi = fx.fn_abi_of_instance(drop_instance, ty::List::empty());
            let ref_layout = fx.layout_of(Ty::new_mut_ptr(fx.tcx, ty));
            let reference = place.place_ref(fx, ref_layout)?;
            let mut args = arg_values(fx, reference, &fn_abi.args[0], true)?;
            if drop_instance.def.requires_caller_location(fx.tcx) {
                let location = fx.caller_location(source_info)?;
                args.extend(arg_values(fx, location, &fn_abi.args[1], false)?);
            }
            let func = fx.mcx.get_func(drop_instance)?;
            let sig = fx.mcx.module.func(func).sig.clone();
            emit_call(fx, Callee::Direct(func), &sig, &args, fn_abi.can_unwind)?;
            fx.b.jump(target, &[]);
            Ok(())
        }
    }
}
