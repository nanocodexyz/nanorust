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
        let bytes = if attrs.regular.contains(ArgAttribute::NonNull) {
            u32::try_from(attrs.pointee_size.bytes()).unwrap_or(0)
        } else {
            0
        };
        ParamKind::NoAlias { bytes }
    } else {
        ParamKind::Plain
    };
    AbiParam { ty, kind }
}

const CAST_INLINE_CAP: usize = 8;

enum CastParts {
    Inline { buf: [(u64, Type); CAST_INLINE_CAP], len: usize },
    Heap(Vec<(u64, Type)>),
}

impl CastParts {
    #[inline]
    fn new() -> Self {
        Self::Inline {
            buf: [(0, Type::I64); CAST_INLINE_CAP],
            len: 0,
        }
    }

    #[inline]
    fn push(&mut self, item: (u64, Type)) {
        match self {
            Self::Inline { buf, len } if *len < CAST_INLINE_CAP => {
                buf[*len] = item;
                *len += 1;
            }
            Self::Inline { buf, len } => {
                let mut vec = Vec::with_capacity(*len + 4);
                vec.extend_from_slice(&buf[..*len]);
                vec.push(item);
                *self = Self::Heap(vec);
            }
            Self::Heap(vec) => vec.push(item),
        }
    }

    #[inline]
    fn as_slice(&self) -> &[(u64, Type)] {
        match self {
            Self::Inline { buf, len } => &buf[..*len],
            Self::Heap(vec) => vec.as_slice(),
        }
    }
}

fn is_aarch64(tcx: TyCtxt<'_>) -> bool {
    tcx.sess.target.arch == rustc_target::spec::Arch::AArch64
}

fn is_aarch64_darwin(tcx: TyCtxt<'_>) -> bool {
    crate::target_of(&tcx.sess.target.llvm_target) == Some(nanorust_backend::Target::Aarch64Darwin)
}

#[derive(Clone, Copy)]
struct A64ArgState {
    enabled: bool,
    darwin: bool,
    next_int: u32,
    next_float: u32,
}

#[derive(Clone, Copy, Default)]
struct A64CastPlan {
    pad_int: u32,
    pad_float: u32,
    byval_on_stack: bool,
}

impl A64ArgState {
    fn new(tcx: TyCtxt<'_>) -> Self {
        Self {
            enabled: is_aarch64(tcx),
            darwin: is_aarch64_darwin(tcx),
            next_int: 0,
            next_float: 0,
        }
    }

    fn advance_scalar(&mut self, ty: Type) {
        if !self.enabled {
            return;
        }
        match ty {
            Type::F32 | Type::F64 | Type::V128 => {
                if self.next_float < 8 {
                    self.next_float += 1;
                }
            }
            Type::I128 => {
                let start = if self.darwin {
                    self.next_int
                } else {
                    self.next_int.next_multiple_of(2)
                };
                if start + 2 <= 8 {
                    self.next_int = start + 2;
                } else {
                    self.next_int = 8;
                }
            }
            _ => {
                if self.next_int < 8 {
                    self.next_int += 1;
                }
            }
        }
    }

    fn plan_cast(&mut self, pad_i32_count: u8, parts: &[(u64, Type)], variadic_anon: bool) -> A64CastPlan {
        if !self.enabled {
            return A64CastPlan::default();
        }
        self.next_int = (self.next_int + u32::from(pad_i32_count)).min(8);
        if variadic_anon {
            return A64CastPlan::default();
        }
        let n = parts.len() as u32;
        if n >= 2 && parts.iter().all(|&(_, ty)| ty.is_float()) {
            if self.next_float + n <= 8 {
                self.next_float += n;
                return A64CastPlan::default();
            }
            let pad_float = 8u32.saturating_sub(self.next_float);
            self.next_float = 8;
            let byval_on_stack = !self.darwin && parts[0].1 == Type::F32;
            return A64CastPlan {
                pad_int: 0,
                pad_float,
                byval_on_stack,
            };
        }
        if n >= 2 && parts.iter().all(|&(_, ty)| !ty.is_float() && ty != Type::I128) {
            if self.next_int + n <= 8 {
                self.next_int += n;
                return A64CastPlan::default();
            }
            let pad_int = 8u32.saturating_sub(self.next_int);
            self.next_int = 8;
            return A64CastPlan {
                pad_int,
                pad_float: 0,
                byval_on_stack: false,
            };
        }
        for &(_, ty) in parts {
            self.advance_scalar(ty);
        }
        A64CastPlan::default()
    }

    fn advance_non_cast<'tcx>(&mut self, tcx: TyCtxt<'tcx>, arg: &ArgAbi<'tcx, Ty<'tcx>>, variadic_anon: bool) -> R<()> {
        if !self.enabled || variadic_anon {
            return Ok(());
        }
        match &arg.mode {
            PassMode::Ignore | PassMode::Cast { .. } => {}
            PassMode::Direct(_) => match arg.layout.backend_repr {
                BackendRepr::Scalar(scalar) => self.advance_scalar(crate::module::scalar_type(tcx, scalar)?),
                BackendRepr::SimdVector { .. } => self.advance_scalar(Type::V128),
                _ => {}
            },
            PassMode::Pair(..) => {
                if let BackendRepr::ScalarPair { a, b, .. } = arg.layout.backend_repr {
                    self.advance_scalar(crate::module::scalar_type(tcx, a)?);
                    self.advance_scalar(crate::module::scalar_type(tcx, b)?);
                }
            }
            PassMode::Indirect { mode, .. } => {
                if *mode != IndirectMode::OnStack {
                    self.advance_scalar(Type::Ptr);
                }
            }
            PassMode::IndirectUnsized { .. } => {
                self.advance_scalar(Type::Ptr);
                self.advance_scalar(Type::Ptr);
            }
        }
        Ok(())
    }
}

fn cast_parts_inline(cast: &CastTarget, aarch64: bool) -> R<CastParts> {
    let mut parts = CastParts::new();
    if let Some(rest_offset) = cast.rest_offset {
        if cast.prefix.len() != 1 {
            return unsupported("cast target with an offset and several prefix registers");
        }
        parts.push((0, reg_type(cast.prefix[0])?));
        parts.push((rest_offset.bytes(), reg_type(cast.rest.unit)?));
        return Ok(parts);
    }
    let unit_bytes = cast.rest.unit.size.bytes();
    let total = cast.rest.total.bytes();
    let count = total.checked_div(unit_bytes).unwrap_or(0);
    let remainder = total.checked_rem(unit_bytes).unwrap_or(0);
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
        let rem_reg = if aarch64 && cast.prefix.is_empty() && unit_bytes == 8 {
            cast.rest.unit
        } else {
            Reg {
                kind: RegKind::Integer,
                size: Size::from_bytes(remainder),
            }
        };
        parts.push((offset, reg_type(rem_reg)?));
    }
    Ok(parts)
}

pub fn cast_parts(tcx: TyCtxt<'_>, cast: &CastTarget) -> R<Vec<(u64, Type)>> {
    Ok(cast_parts_inline(cast, is_aarch64(tcx))?.as_slice().to_vec())
}

fn push_arg_params<'tcx>(
    tcx: TyCtxt<'tcx>,
    arg: &ArgAbi<'tcx, Ty<'tcx>>,
    state: Option<&mut A64ArgState>,
    variadic_anon: bool,
    out: &mut Vec<AbiParam>,
) -> R<()> {
    let aarch64 = is_aarch64(tcx);
    match &arg.mode {
        PassMode::Ignore => Ok(()),
        PassMode::Direct(attrs) => {
            if let Some(state) = state {
                state.advance_non_cast(tcx, arg, variadic_anon)?;
            }
            match arg.layout.backend_repr {
                BackendRepr::Scalar(scalar) => {
                    out.push(param(crate::module::scalar_type(tcx, scalar)?, attrs));
                    Ok(())
                }
                BackendRepr::SimdVector { .. } => {
                    let ty = crate::simd::vector_abi_type(tcx, arg.layout)?;
                    let kind = if ty == Type::V128 { ParamKind::Plain } else { ParamKind::Vector };
                    out.push(AbiParam { ty, kind });
                    Ok(())
                }
                _ => unsupported(rustc_middle::ty::print::with_no_trimmed_paths!(format!(
                    "direct argument of {}",
                    arg.layout.ty
                ))),
            }
        }
        PassMode::Pair(a_attrs, b_attrs) => {
            if let Some(state) = state {
                state.advance_non_cast(tcx, arg, variadic_anon)?;
            }
            match arg.layout.backend_repr {
                BackendRepr::ScalarPair { a, b, .. } => {
                    out.push(param(crate::module::scalar_type(tcx, a)?, a_attrs));
                    out.push(param(crate::module::scalar_type(tcx, b)?, b_attrs));
                    Ok(())
                }
                _ => unsupported(rustc_middle::ty::print::with_no_trimmed_paths!(format!(
                    "pair argument of {}",
                    arg.layout.ty
                ))),
            }
        }
        PassMode::Cast { cast, pad_i32_count } => {
            for _ in 0..*pad_i32_count {
                out.push(AbiParam::new(Type::I32));
            }
            let parts = cast_parts_inline(cast, aarch64)?;
            let slice = parts.as_slice();
            let plan = state.map_or_else(A64CastPlan::default, |s| s.plan_cast(*pad_i32_count, slice, variadic_anon));
            for _ in 0..plan.pad_int {
                out.push(AbiParam::new(Type::I64));
            }
            for _ in 0..plan.pad_float {
                out.push(AbiParam::new(Type::F32));
            }
            if plan.byval_on_stack {
                let size = u32::try_from(arg.layout.size.bytes()).or_else(|_| unsupported("byval argument over 4 GiB"))?;
                let align = arg.layout.align.bytes() as u32;
                out.push(AbiParam {
                    ty: Type::Ptr,
                    kind: ParamKind::ByVal { size, align },
                });
                return Ok(());
            }
            for &(_, ty) in slice {
                out.push(AbiParam::new(ty));
            }
            Ok(())
        }
        PassMode::Indirect { attrs, mode, .. } => {
            if let Some(state) = state {
                state.advance_non_cast(tcx, arg, variadic_anon)?;
            }
            if *mode == IndirectMode::OnStack {
                let size = u32::try_from(arg.layout.size.bytes()).or_else(|_| unsupported("byval argument over 4 GiB"))?;
                let align = attrs.pointee_align.unwrap_or(arg.layout.align).bytes() as u32;
                out.push(AbiParam {
                    ty: Type::Ptr,
                    kind: ParamKind::ByVal { size, align },
                });
                return Ok(());
            }
            out.push(param(Type::Ptr, attrs));
            Ok(())
        }
        PassMode::IndirectUnsized { attrs, .. } => {
            if let Some(state) = state {
                state.advance_non_cast(tcx, arg, variadic_anon)?;
            }
            out.push(param(Type::Ptr, attrs));
            out.push(AbiParam::new(Type::Ptr));
            Ok(())
        }
    }
}

pub fn signature<'tcx>(tcx: TyCtxt<'tcx>, fn_abi: &FnAbi<'tcx, Ty<'tcx>>) -> R<Signature> {
    let call_conv = match fn_abi.conv {
        CanonAbi::Rust | CanonAbi::C => CallConv::C,
        CanonAbi::RustCold => CallConv::PreserveMost,
        CanonAbi::RustPreserveNone => CallConv::PreserveNone,
        CanonAbi::X86(rustc_abi::X86Call::SysV64)
            if tcx.sess.target.arch == rustc_target::spec::Arch::X86_64 && !tcx.sess.target.is_like_windows =>
        {
            CallConv::C
        }
        other => return unsupported(format!("calling convention {other:?}")),
    };
    let has_sret = matches!(fn_abi.ret.mode, PassMode::Indirect { .. });
    let mut params = if fn_abi.args.is_empty() && !has_sret {
        Vec::new()
    } else {
        Vec::with_capacity(fn_abi.args.len() + usize::from(has_sret))
    };
    let mut returns = if matches!(fn_abi.ret.mode, PassMode::Ignore | PassMode::Indirect { .. }) {
        Vec::new()
    } else {
        Vec::with_capacity(2)
    };
    match &fn_abi.ret.mode {
        PassMode::Indirect { .. } => params.push(AbiParam {
            ty: Type::Ptr,
            kind: ParamKind::Sret,
        }),
        PassMode::IndirectUnsized { .. } => return unsupported("unsized return value"),
        _ => {
            push_arg_params(tcx, &fn_abi.ret, None, false, &mut returns)?;
            for ret in &mut returns {
                if matches!(ret.kind, ParamKind::Sret | ParamKind::ByVal { .. }) {
                    ret.kind = ParamKind::Plain;
                }
            }
        }
    }
    let mut a64_state = A64ArgState::new(tcx);
    let mut variadic = None;
    for (index, arg) in fn_abi.args.iter().enumerate() {
        let variadic_anon = fn_abi.c_variadic && index >= fn_abi.fixed_count as usize;
        if fn_abi.c_variadic && index == fn_abi.fixed_count as usize {
            variadic = Some(params.len() as u32);
        }
        push_arg_params(tcx, arg, Some(&mut a64_state), variadic_anon, &mut params)?;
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
    a64_state: &mut A64ArgState,
    params: &[Value],
    next: &mut usize,
) -> R<Option<CValue<'tcx>>> {
    let take = |next: &mut usize| {
        let value = params[*next];
        *next += 1;
        value
    };
    let aarch64 = is_aarch64(fx.tcx);
    Ok(Some(match &arg.mode {
        PassMode::Ignore => return Ok(None),
        PassMode::Direct(_) if matches!(arg.layout.backend_repr, BackendRepr::SimdVector { .. }) => {
            a64_state.advance_non_cast(fx.tcx, arg, false)?;
            let value = take(next);
            crate::simd::vector_from_abi(fx, value, arg.layout)?
        }
        PassMode::Direct(_) => {
            a64_state.advance_non_cast(fx.tcx, arg, false)?;
            CValue::by_val(take(next), arg.layout)
        }
        PassMode::Pair(..) => {
            a64_state.advance_non_cast(fx.tcx, arg, false)?;
            let a = take(next);
            let b = take(next);
            CValue::by_val_pair(a, b, arg.layout)
        }
        PassMode::Cast { cast, pad_i32_count } => {
            *next += *pad_i32_count as usize;
            let parts = cast_parts_inline(cast, aarch64)?;
            let slice = parts.as_slice();
            let plan = a64_state.plan_cast(*pad_i32_count, slice, false);
            *next += plan.pad_int as usize + plan.pad_float as usize;
            if plan.byval_on_stack {
                CValue::by_ref(take(next), arg.layout)
            } else if slice.len() <= CAST_INLINE_CAP {
                let mut values = [Value::new(0); CAST_INLINE_CAP];
                for slot in values.iter_mut().take(slice.len()) {
                    *slot = take(next);
                }
                from_cast_parts(fx, &values[..slice.len()], arg.layout, slice)?
            } else {
                let values: Vec<Value> = slice.iter().map(|_| take(next)).collect();
                from_cast_parts(fx, &values, arg.layout, slice)?
            }
        }
        PassMode::Indirect { .. } => {
            a64_state.advance_non_cast(fx.tcx, arg, false)?;
            CValue::by_ref(take(next), arg.layout)
        }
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
    if parts.len() == 1
        && parts[0].0 == 0
        && let BackendRepr::Scalar(scalar) = layout.backend_repr
        && crate::module::scalar_type(fx.tcx, scalar)? == parts[0].1
    {
        return Ok(CValue::by_val(values[0], layout));
    }
    if parts.len() == 2
        && parts[0].0 == 0
        && let BackendRepr::ScalarPair { a, b, b_offset } = layout.backend_repr
        && b_offset.bytes() == parts[1].0
        && crate::module::scalar_type(fx.tcx, a)? == parts[0].1
        && crate::module::scalar_type(fx.tcx, b)? == parts[1].1
    {
        return Ok(CValue::by_val_pair(values[0], values[1], layout));
    }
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

fn write_cast_parts_to_place<'tcx>(
    fx: &mut FunctionCx<'_, 'tcx>,
    dest: CPlace<'tcx>,
    values: &[Value],
    layout: TyAndLayout<'tcx>,
    parts: &[(u64, Type)],
) -> R<()> {
    if let CPlaceInner::Addr(ptr, None) = dest.inner
        && dest.layout.size.bytes() >= cast_size(parts)
    {
        let align = dest.layout.align.bytes();
        for ((offset, _), value) in parts.iter().zip(values) {
            fx.b.store(
                MemFlags::aligned(offset_align(align, *offset).min(8) as u32),
                *value,
                ptr,
                *offset as i32,
            );
        }
        return Ok(());
    }
    let value = from_cast_parts(fx, values, layout, parts)?;
    dest.write_cvalue(fx, value)
}

fn to_cast_parts_into<'tcx>(fx: &mut FunctionCx<'_, 'tcx>, value: CValue<'tcx>, cast: &CastTarget, out: &mut Vec<Value>) -> R<()> {
    let parts = cast_parts_inline(cast, is_aarch64(fx.tcx))?;
    let slice = parts.as_slice();
    let needed = cast_size(slice);
    match value.inner {
        CValueInner::Val(v) if slice.len() == 1 && slice[0].0 == 0 => {
            let vt = fx.b.body.value_type(v);
            if vt == slice[0].1 {
                out.push(v);
                return Ok(());
            }
            if !vt.is_float() && !slice[0].1.is_float() && vt.bytes() < slice[0].1.bytes() {
                out.push(fx.convert_int(v, slice[0].1, false)?);
                return Ok(());
            }
        }
        CValueInner::Pair(a, b)
            if slice.len() == 2
                && slice[0].0 == 0
                && let BackendRepr::ScalarPair { b_offset, .. } = value.layout.backend_repr
                && b_offset.bytes() == slice[1].0
                && fx.b.body.value_type(a) == slice[0].1
                && fx.b.body.value_type(b) == slice[1].1 =>
        {
            out.push(a);
            out.push(b);
            return Ok(());
        }
        CValueInner::Ref(ptr, None) if value.layout.size.bytes() >= needed => {
            let align = value.layout.align.bytes();
            out.reserve(slice.len());
            for &(offset, ty) in slice {
                out.push(fx.b.load(ty, MemFlags::aligned(offset_align(align, offset).min(8) as u32), ptr, offset as i32));
            }
            return Ok(());
        }
        _ => {}
    }
    let size = needed.max(value.layout.size.bytes());
    let align = value.layout.align.bytes().max(8);
    let slot = fx.stack_slot(size, align)?;
    let place = CPlace::for_ptr(slot, value.layout);
    place.write_cvalue(fx, value)?;
    out.reserve(slice.len());
    for &(offset, ty) in slice {
        out.push(fx.b.load(
            ty,
            MemFlags::aligned(offset_align(align, offset).min(8) as u32),
            slot,
            offset as i32,
        ));
    }
    Ok(())
}

pub fn prelude<'tcx>(
    fx: &mut FunctionCx<'_, 'tcx>,
    layouts: &IndexVec<Local, TyAndLayout<'tcx>>,
    needs_addr: &IndexVec<Local, bool>,
    local_used: &[bool],
    ssa_arg_disq: &[bool],
    slot_plan: &crate::lower::StackSlotPlan,
) -> R<()> {
    let entry = fx.b.entry_block();
    let mut params = std::mem::take(&mut fx.entry_params);
    params.clear();
    params.extend_from_slice(fx.b.block_params(entry));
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
    let mut a64_state = A64ArgState::new(fx.tcx);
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
                if let Some(value) = param_value(fx, arg, &mut a64_state, &params, &mut next)? {
                    let field = place.place_field(fx, FieldIdx::new(index))?;
                    field.write_cvalue(fx, value)?;
                }
            }
            place
        } else {
            let Some(arg) = args.next() else {
                return unsupported("argument count");
            };
            match param_value(fx, arg, &mut a64_state, &params, &mut next)? {
                Some(CValue {
                    inner: CValueInner::Ref(ptr, meta),
                    layout: value_layout,
                }) if matches!(arg.mode, PassMode::Indirect { .. }) || (matches!(arg.mode, PassMode::Cast { .. }) && needs_addr[local]) => {
                    CPlace {
                        inner: CPlaceInner::Addr(ptr, meta),
                        layout: value_layout,
                    }
                }
                Some(value) => {
                    if !needs_addr[local]
                        && !ssa_arg_disq[local.index()]
                        && matches!(value.inner, CValueInner::Val(_) | CValueInner::Pair(_, _))
                        && value.layout.ty == layout.ty
                    {
                        fx.ssa_args[local.index()] = Some(value);
                        CPlace {
                            inner: CPlaceInner::Vars([None, None]),
                            layout,
                        }
                    } else {
                        let place = fx.make_local(layout, needs_addr[local])?;
                        place.write_cvalue(fx, value)?;
                        place
                    }
                }
                None => fx.make_local(layout, needs_addr[local])?,
            }
        };
        fx.locals.push(place);
    }
    if fx.mcx.requires_caller_location(fx.instance.def) {
        let Some(arg) = args.next() else {
            return unsupported("missing caller location argument");
        };
        fx.caller_location = param_value(fx, arg, &mut a64_state, &params, &mut next)?;
    }
    let leftover = args.next().is_some() || next != params.len();
    fx.entry_params = params;
    if leftover {
        return unsupported("parameters left over after the prelude");
    }
    let mut shared_ptrs = std::mem::take(&mut fx.shared_ptrs);
    shared_ptrs.clear();
    shared_ptrs.reserve(slot_plan.shared.len());
    for &(size, align) in &slot_plan.shared {
        shared_ptrs.push(fx.stack_slot(size, align)?);
    }
    let ret_ptr = match ret_place.inner {
        CPlaceInner::Addr(ptr, None) => Some(ptr),
        _ => None,
    };
    for local in fx.mir.vars_and_temps_iter() {
        if !local_used[local.index()] {
            fx.locals.push(CPlace {
                inner: CPlaceInner::Vars([None, None]),
                layout: layouts[RETURN_PLACE],
            });
            continue;
        }
        if let Some(constant) = fx.const_locals.get(local.index()).copied().flatten() {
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
        let place = match slot_plan
            .locals
            .get(local.index())
            .copied()
            .unwrap_or(crate::lower::SlotKind::Default)
        {
            crate::lower::SlotKind::AliasReturn => {
                if let Some(ptr) = ret_ptr {
                    CPlace::for_ptr(ptr, layouts[local])
                } else {
                    fx.make_local(layouts[local], needs_addr[local])?
                }
            }
            crate::lower::SlotKind::Shared(group) => CPlace::for_ptr(shared_ptrs[group], layouts[local]),
            crate::lower::SlotKind::Default => fx.make_local(layouts[local], needs_addr[local])?,
        };
        fx.locals.push(place);
    }
    fx.shared_ptrs = shared_ptrs;
    Ok(())
}

pub fn lower_return(fx: &mut FunctionCx<'_, '_>) -> R<()> {
    let fn_abi = fx.fn_abi;
    let place = fx.local_place(RETURN_PLACE);
    match &fn_abi.ret.mode {
        PassMode::Ignore | PassMode::Indirect { .. } => fx.b.ret(&[]),
        PassMode::IndirectUnsized { .. } => return unsupported("unsized return"),
        PassMode::Direct(_) if matches!(fn_abi.ret.layout.backend_repr, BackendRepr::SimdVector { .. }) => {
            let value = place.to_cvalue(fx)?;
            let value = crate::simd::vector_to_abi(fx, value)?;
            fx.b.ret(&[value]);
        }
        PassMode::Direct(_) => {
            let ret_ty = fx.mcx.module.func(fx.func_id).sig.returns[0].ty;
            let value = place.to_cvalue(fx)?.load_scalar(fx)?;
            let value = fx.convert(value, ret_ty)?;
            fx.b.ret(&[value]);
        }
        PassMode::Pair(..) => {
            let (a, b) = place.to_cvalue(fx)?.load_scalar_pair(fx)?;
            fx.b.ret(&[a, b]);
        }
        PassMode::Cast { cast, .. } => {
            let value = place.to_cvalue(fx)?;
            let mut values = std::mem::take(&mut fx.call_args);
            values.clear();
            let res = to_cast_parts_into(fx, value, cast, &mut values);
            if res.is_ok() {
                fx.b.ret(&values);
            }
            fx.call_args = values;
            res?;
        }
    }
    Ok(())
}

fn value_is_local_stack(body: &nanorust_ir::Body, value: Value) -> bool {
    let mut cur = body.resolve(value);
    for _ in 0..16 {
        let nanorust_ir::ValueDef::Result(inst, _) = body.values[cur].def else {
            return false;
        };
        match body.insts[inst] {
            nanorust_ir::InstData::StackAddr { .. } => return true,
            nanorust_ir::InstData::Binary {
                op: nanorust_ir::BinaryOp::Iadd | nanorust_ir::BinaryOp::Isub,
                args: [base, _],
            } => {
                cur = body.resolve(base);
            }
            _ => return false,
        }
    }
    true
}

#[allow(clippy::too_many_arguments)]
fn push_arg_values<'tcx>(
    fx: &mut FunctionCx<'_, 'tcx>,
    value: CValue<'tcx>,
    arg: &ArgAbi<'tcx, Ty<'tcx>>,
    a64_state: &mut A64ArgState,
    variadic_anon: bool,
    owned: bool,
    is_tail: bool,
    out: &mut Vec<Value>,
) -> R<()> {
    match &arg.mode {
        PassMode::Ignore => Ok(()),
        PassMode::Direct(_) if matches!(arg.layout.backend_repr, BackendRepr::SimdVector { .. }) => {
            a64_state.advance_non_cast(fx.tcx, arg, variadic_anon)?;
            out.push(crate::simd::vector_to_abi(fx, value)?);
            Ok(())
        }
        PassMode::Direct(attrs) => {
            a64_state.advance_non_cast(fx.tcx, arg, variadic_anon)?;
            let scalar = value.load_scalar(fx)?;
            let BackendRepr::Scalar(abi_scalar) = arg.layout.backend_repr else {
                return unsupported("direct argument without a scalar layout");
            };
            let ty = param(crate::module::scalar_type(fx.tcx, abi_scalar)?, attrs).ty;
            out.push(fx.convert(scalar, ty)?);
            Ok(())
        }
        PassMode::Pair(..) => {
            a64_state.advance_non_cast(fx.tcx, arg, variadic_anon)?;
            let (a, b) = value.load_scalar_pair(fx)?;
            out.push(a);
            out.push(b);
            Ok(())
        }
        PassMode::Cast { cast, pad_i32_count } => {
            for _ in 0..*pad_i32_count {
                out.push(fx.b.iconst(Type::I32, 0));
            }
            let parts = cast_parts_inline(cast, is_aarch64(fx.tcx))?;
            let plan = a64_state.plan_cast(*pad_i32_count, parts.as_slice(), variadic_anon);
            for _ in 0..plan.pad_int {
                out.push(fx.b.iconst(Type::I64, 0));
            }
            for _ in 0..plan.pad_float {
                out.push(fx.b.fconst(Type::F32, 0));
            }
            if plan.byval_on_stack {
                let (ptr, _) = value.force_stack(fx)?;
                out.push(ptr);
                return Ok(());
            }
            to_cast_parts_into(fx, value, cast, out)?;
            Ok(())
        }
        PassMode::Indirect {
            mode: IndirectMode::OnStack,
            ..
        } => {
            let (ptr, _) = value.force_stack(fx)?;
            out.push(ptr);
            Ok(())
        }
        PassMode::Indirect { .. } => {
            a64_state.advance_non_cast(fx.tcx, arg, variadic_anon)?;
            if owned && let CValueInner::Ref(ptr, None) = value.inner {
                if is_tail && value_is_local_stack(&fx.b.body, ptr) {
                    return unsupported("tail call with indirect argument in caller stack frame");
                }
                out.push(ptr);
                return Ok(());
            }
            if is_tail {
                return unsupported("tail call with indirect argument in caller stack frame");
            }
            let place = CPlace::new_stack_slot(fx, value.layout)?;
            place.write_cvalue(fx, value)?;
            let (ptr, _) = place.addr()?;
            out.push(ptr);
            Ok(())
        }
        PassMode::IndirectUnsized { .. } => {
            a64_state.advance_non_cast(fx.tcx, arg, variadic_anon)?;
            match value.inner {
                CValueInner::Ref(ptr, Some(meta)) => {
                    out.push(ptr);
                    out.push(meta);
                    Ok(())
                }
                _ => unsupported("unsized argument"),
            }
        }
    }
}

fn emit_call_returns<'tcx>(
    fx: &mut FunctionCx<'_, 'tcx>,
    callee: Callee,
    returns: &[Type],
    args: &[Value],
    can_unwind: bool,
    out: &mut Vec<Value>,
) -> R<()> {
    let pad = if can_unwind { fx.resolve_unwind_pad()? } else { None };
    if let Some(pad) = pad {
        fx.invoke_into_exclusive(callee, args, returns, pad, out);
        return Ok(());
    }
    fx.b.call_with_into(callee, args, returns, out);
    Ok(())
}

fn return_types_inline(params: &[AbiParam]) -> ([Type; 4], usize, Option<Vec<Type>>) {
    if params.len() <= 4 {
        let mut buf = [Type::I64; 4];
        for (index, param) in params.iter().enumerate() {
            buf[index] = param.ty;
        }
        (buf, params.len(), None)
    } else {
        ([Type::I64; 4], 0, Some(params.iter().map(|param| param.ty).collect()))
    }
}

pub fn lower_tail_call<'tcx>(
    fx: &mut FunctionCx<'_, 'tcx>,
    source_info: mir::SourceInfo,
    func: &Operand<'tcx>,
    args: &[Spanned<Operand<'tcx>>],
) -> R<()> {
    lower_call_inner(fx, source_info, func, args, Place::return_place(), None, true)
}

pub fn lower_call<'tcx>(
    fx: &mut FunctionCx<'_, 'tcx>,
    source_info: mir::SourceInfo,
    func: &Operand<'tcx>,
    args: &[Spanned<Operand<'tcx>>],
    destination: Place<'tcx>,
    target: Option<Block>,
) -> R<()> {
    lower_call_inner(fx, source_info, func, args, destination, target, false)
}

fn lower_call_inner<'tcx>(
    fx: &mut FunctionCx<'_, 'tcx>,
    source_info: mir::SourceInfo,
    func: &Operand<'tcx>,
    args: &[Spanned<Operand<'tcx>>],
    destination: Place<'tcx>,
    target: Option<Block>,
    is_tail: bool,
) -> R<()> {
    let (callee_value, fn_ty) = match func {
        Operand::Constant(constant) if matches!(constant.const_.ty().kind(), ty::FnDef(..)) => {
            (None, fx.monomorphize_ty(constant.const_.ty()))
        }
        _ => {
            let value = fx.lower_operand(func)?;
            let ty = value.layout.ty;
            (Some(value), ty)
        }
    };
    let dest = fx.lower_place(destination)?;
    let mut pre_eval_values = false;
    let (instance, is_rust_call, extra, fn_ptr_sig) = if let ty::FnDef(def_id, fn_args) = *fn_ty.kind() {
        let Some(fn_args) = fn_args.no_bound_vars() else {
            return unsupported("call with bound variables");
        };
        let instance = fx.mcx.expect_resolve(def_id, fn_args, source_info.span);
        match instance.def {
            InstanceKind::Intrinsic(_) => {
                let intrinsic_target = if is_tail { Some(fx.b.create_block()) } else { target };
                let saved_block = if is_tail { fx.b.current_block() } else { None };
                match crate::intrinsics::lower_intrinsic(fx, instance, args, dest, intrinsic_target, source_info)? {
                    None => {
                        if let Some(next) = intrinsic_target
                            && is_tail
                        {
                            fx.b.switch_to_block(next);
                            return lower_return(fx);
                        }
                        return Ok(());
                    }
                    Some(fallback) => {
                        if let Some(next) = intrinsic_target
                            && is_tail
                        {
                            fx.b.switch_to_block(next);
                            fx.b.unreachable();
                            if let Some(cur) = saved_block {
                                fx.b.switch_to_block(cur);
                            }
                        }
                        let (c_variadic, is_rust_call, fixed) = fx.mcx.fn_sig_info(def_id);
                        let extra = if c_variadic && args.len() > fixed {
                            let extra: Vec<Ty<'tcx>> = args[fixed..]
                                .iter()
                                .map(|arg| fx.monomorphize_ty(arg.node.ty(fx.mir, fx.tcx)))
                                .collect();
                            fx.tcx.mk_type_list(&extra)
                        } else {
                            ty::List::empty()
                        };
                        (Some(fallback), is_rust_call, extra, None)
                    }
                }
            }
            InstanceKind::LlvmIntrinsic(_) => {
                let name = fx.mcx.symbol_name_str(instance);
                if crate::simd::lower_llvm_intrinsic(fx, name, args, dest)? {
                    if is_tail {
                        return lower_return(fx);
                    }
                    finish_call(fx, target);
                    return Ok(());
                }
                return unsupported(format!("LLVM intrinsic {name}"));
            }
            InstanceKind::Shim(ShimKind::DropGlue(_, None)) => {
                if is_tail {
                    return lower_return(fx);
                }
                finish_call(fx, target);
                return Ok(());
            }
            InstanceKind::Item(item_def_id) if args.len() == 3 => {
                let swap_kind = fx.mcx.swap_call_kind(item_def_id);
                let try_swap = match swap_kind {
                    crate::module::SwapCallKind::Bytes => true,
                    crate::module::SwapCallKind::Typed => !fx.tcx.sess.ub_checks(),
                    crate::module::SwapCallKind::None => false,
                };
                if try_swap {
                    let mut values = std::mem::take(&mut fx.call_values);
                    values.clear();
                    for arg in args {
                        let v = match fx.lower_operand(&arg.node) {
                            Ok(v) => v,
                            Err(e) => {
                                fx.call_values = values;
                                return Err(e);
                            }
                        };
                        values.push((v, matches!(arg.node, Operand::Move(_))));
                    }
                    let inline_info = match swap_kind {
                        crate::module::SwapCallKind::Bytes => match values[2].0.load_scalar(fx) {
                            Ok(len) => fx.const_u64(len).map(|bytes| (bytes, 1u64)),
                            Err(e) => {
                                fx.call_values = values;
                                return Err(e);
                            }
                        },
                        crate::module::SwapCallKind::Typed => {
                            let elem_layout = fx.layout_of(instance.args.type_at(0));
                            let elem_size = elem_layout.size.bytes();
                            let elem_align = elem_layout.align.bytes();
                            if elem_size == 0 {
                                Some((0, elem_align))
                            } else {
                                match values[2].0.load_scalar(fx) {
                                    Ok(count) => fx
                                        .const_u64(count)
                                        .and_then(|c| c.checked_mul(elem_size))
                                        .map(|bytes| (bytes, elem_align)),
                                    Err(e) => {
                                        fx.call_values = values;
                                        return Err(e);
                                    }
                                }
                            }
                        }
                        crate::module::SwapCallKind::None => None,
                    };
                    if let Some((bytes, align)) = inline_info
                        && bytes <= 64
                    {
                        let a = match values[0].0.load_scalar(fx) {
                            Ok(v) => v,
                            Err(e) => {
                                fx.call_values = values;
                                return Err(e);
                            }
                        };
                        let b = match values[1].0.load_scalar(fx) {
                            Ok(v) => v,
                            Err(e) => {
                                fx.call_values = values;
                                return Err(e);
                            }
                        };
                        fx.call_values = values;
                        crate::intrinsics::emit_inline_swap(fx, a, b, bytes, align);
                        if is_tail {
                            return lower_return(fx);
                        }
                        finish_call(fx, target);
                        return Ok(());
                    }
                    fx.call_values = values;
                    pre_eval_values = true;
                }
                let (c_variadic, is_rust_call, fixed) = fx.mcx.fn_sig_info(def_id);
                let extra = if c_variadic && args.len() > fixed {
                    let extra: Vec<Ty<'tcx>> = args[fixed..]
                        .iter()
                        .map(|arg| fx.monomorphize_ty(arg.node.ty(fx.mir, fx.tcx)))
                        .collect();
                    fx.tcx.mk_type_list(&extra)
                } else {
                    ty::List::empty()
                };
                (Some(instance), is_rust_call, extra, None)
            }
            InstanceKind::Item(item) if let Some(kernel) = crate::kernels::kernel_of(fx.tcx, item) => {
                if is_tail {
                    let next = fx.b.create_block();
                    crate::kernels::lower_call(fx, kernel, args, dest, Some(next))?;
                    fx.b.switch_to_block(next);
                    return lower_return(fx);
                }
                return crate::kernels::lower_call(fx, kernel, args, dest, target);
            }
            _ => {
                let (c_variadic, is_rust_call, fixed) = fx.mcx.fn_sig_info(def_id);
                let extra = if c_variadic && args.len() > fixed {
                    let extra: Vec<Ty<'tcx>> = args[fixed..]
                        .iter()
                        .map(|arg| fx.monomorphize_ty(arg.node.ty(fx.mir, fx.tcx)))
                        .collect();
                    fx.tcx.mk_type_list(&extra)
                } else {
                    ty::List::empty()
                };
                (Some(instance), is_rust_call, extra, None)
            }
        }
    } else {
        let fn_sig = fn_ty.fn_sig(fx.tcx);
        let fixed = fn_sig.inputs().skip_binder().len();
        let extra = if args.len() > fixed {
            let extra: Vec<Ty<'tcx>> = args[fixed..]
                .iter()
                .map(|arg| fx.monomorphize_ty(arg.node.ty(fx.mir, fx.tcx)))
                .collect();
            fx.tcx.mk_type_list(&extra)
        } else {
            ty::List::empty()
        };
        (None, fn_sig.abi() == ExternAbi::RustCall, extra, Some(fn_sig))
    };
    let fn_abi = match instance {
        Some(instance) => fx.fn_abi_of_instance(instance, extra),
        None => fx.fn_abi_of_fn_ptr(fn_ptr_sig.expect("fn ptr sig"), extra),
    };
    let mut values = std::mem::take(&mut fx.call_values);
    if !pre_eval_values {
        values.clear();
    }
    if pre_eval_values {
    } else if is_rust_call {
        let (self_arg, pack) = match args {
            [pack] => (None, pack),
            [self_arg, pack] => (Some(self_arg), pack),
            _ => {
                fx.call_values = values;
                return unsupported("rust-call with more than two arguments");
            }
        };
        if let Some(self_arg) = self_arg {
            let v = match fx.lower_operand(&self_arg.node) {
                Ok(v) => v,
                Err(e) => {
                    fx.call_values = values;
                    return Err(e);
                }
            };
            values.push((v, matches!(self_arg.node, Operand::Move(_))));
        }
        let pack_value = match fx.lower_operand(&pack.node) {
            Ok(v) => v,
            Err(e) => {
                fx.call_values = values;
                return Err(e);
            }
        };
        let ty::Tuple(fields) = pack_value.layout.ty.kind() else {
            fx.call_values = values;
            return unsupported("rust-call argument pack is not a tuple");
        };
        for index in 0..fields.len() {
            let f = match pack_value.value_field(fx, FieldIdx::new(index)) {
                Ok(f) => f,
                Err(e) => {
                    fx.call_values = values;
                    return Err(e);
                }
            };
            values.push((f, matches!(pack.node, Operand::Move(_))));
        }
    } else {
        for arg in args {
            let v = match fx.lower_operand(&arg.node) {
                Ok(v) => v,
                Err(e) => {
                    fx.call_values = values;
                    return Err(e);
                }
            };
            values.push((v, matches!(arg.node, Operand::Move(_))));
        }
    }
    if instance.is_some_and(|instance| fx.mcx.requires_caller_location(instance.def)) {
        let location = match fx.caller_location(source_info) {
            Ok(l) => l,
            Err(e) => {
                fx.call_values = values;
                return Err(e);
            }
        };
        values.push((location, false));
    }
    if values.len() != fn_abi.args.len() {
        let len = values.len();
        fx.call_values = values;
        return unsupported(format!("call with {} arguments for {} ABI arguments", len, fn_abi.args.len()));
    }
    let (callee, pointer, receiver, ret_inline, ret_len, ret_heap) = match instance {
        Some(Instance {
            def: InstanceKind::Virtual(_, index),
            ..
        }) => {
            let (data, method) = match method_of_dyn(fx, values[0].0, index) {
                Ok(pair) => pair,
                Err(e) => {
                    fx.call_values = values;
                    return Err(e);
                }
            };
            let sig_id = match fx.mcx.intern_sig_of(fn_abi) {
                Ok(id) => id,
                Err(e) => {
                    fx.call_values = values;
                    return Err(e);
                }
            };
            let (buf, len, heap) = return_types_inline(&fx.mcx.module.sig(sig_id).returns);
            (Callee::Indirect(sig_id), Some(method), Some(data), buf, len, heap)
        }
        Some(instance) if fn_abi.c_variadic => {
            let func = match fx.mcx.get_func(instance) {
                Ok(f) => f,
                Err(e) => {
                    fx.call_values = values;
                    return Err(e);
                }
            };
            let pointer = fx.b.func_addr(func);
            let sig_id = match fx.mcx.intern_sig_of(fn_abi) {
                Ok(id) => id,
                Err(e) => {
                    fx.call_values = values;
                    return Err(e);
                }
            };
            let (buf, len, heap) = return_types_inline(&fx.mcx.module.sig(sig_id).returns);
            (Callee::Indirect(sig_id), Some(pointer), None, buf, len, heap)
        }
        Some(instance) => {
            let func = match fx.mcx.get_func(instance) {
                Ok(f) => f,
                Err(e) => {
                    fx.call_values = values;
                    return Err(e);
                }
            };
            let (buf, len, heap) = return_types_inline(&fx.mcx.module.func(func).sig.returns);
            (Callee::Direct(func), None, None, buf, len, heap)
        }
        None => {
            let pointer = match callee_value.expect("indirect call callee").load_scalar(fx) {
                Ok(p) => p,
                Err(e) => {
                    fx.call_values = values;
                    return Err(e);
                }
            };
            let sig_id = match fx.mcx.intern_sig_of(fn_abi) {
                Ok(id) => id,
                Err(e) => {
                    fx.call_values = values;
                    return Err(e);
                }
            };
            let (buf, len, heap) = return_types_inline(&fx.mcx.module.sig(sig_id).returns);
            (Callee::Indirect(sig_id), Some(pointer), None, buf, len, heap)
        }
    };
    let ret_abi = &fn_abi.ret;
    if is_tail {
        if fn_abi.c_variadic {
            fx.call_values = values;
            return unsupported("variadic tail call");
        }
        let caller_sig = &fx.mcx.module.func(fx.func_id).sig;
        let callee_sig = match callee {
            Callee::Direct(func) => &fx.mcx.module.func(func).sig,
            Callee::Indirect(sig_id) => fx.mcx.module.sig(sig_id),
        };
        if caller_sig.call_conv != callee_sig.call_conv {
            fx.call_values = values;
            return unsupported("tail call across calling conventions");
        }
        if caller_sig.returns != callee_sig.returns {
            fx.call_values = values;
            return unsupported("tail call with mismatched return ABI");
        }
        if matches!(fx.fn_abi.ret.mode, PassMode::Indirect { .. }) != matches!(ret_abi.mode, PassMode::Indirect { .. }) {
            fx.call_values = values;
            return unsupported("tail call with mismatched sret");
        }
    }
    let mut call_args = std::mem::take(&mut fx.call_args);
    call_args.clear();
    if let Some(pointer) = pointer {
        call_args.push(pointer);
    }
    let mut ret_temp = None;
    let dest_in_args = (destination.is_indirect() && !args.is_empty())
        || args.iter().any(|arg| match &arg.node {
            Operand::Move(place) | Operand::Copy(place) => place.local == destination.local,
            Operand::Constant(_) | Operand::RuntimeChecks(_) => false,
        });
    if let PassMode::Indirect { .. } = ret_abi.mode {
        let ptr = match dest.inner {
            CPlaceInner::Addr(ptr, None)
                if !dest_in_args
                    && !values
                        .iter()
                        .any(|&(v, _)| matches!(v.inner, CValueInner::Ref(arg_ptr, _) if arg_ptr == ptr)) =>
            {
                ptr
            }
            _ => {
                if is_tail {
                    fx.call_values = values;
                    fx.call_args = call_args;
                    return unsupported("tail call with indirect return temp");
                }
                let temp = match CPlace::new_stack_slot(fx, ret_abi.layout) {
                    Ok(t) => t,
                    Err(e) => {
                        fx.call_values = values;
                        fx.call_args = call_args;
                        return Err(e);
                    }
                };
                ret_temp = Some(temp);
                match temp.addr() {
                    Ok((p, _)) => p,
                    Err(e) => {
                        fx.call_values = values;
                        fx.call_args = call_args;
                        return Err(e);
                    }
                }
            }
        };
        call_args.push(ptr);
    }
    let mut a64_state = A64ArgState::new(fx.tcx);
    for (index, &(value, owned)) in values.iter().enumerate() {
        let variadic_anon = fn_abi.c_variadic && index >= fn_abi.fixed_count as usize;
        if index == 0
            && let Some(data) = receiver
        {
            a64_state.advance_scalar(Type::Ptr);
            call_args.push(data);
            continue;
        }
        if let Err(e) = push_arg_values(
            fx,
            value,
            &fn_abi.args[index],
            &mut a64_state,
            variadic_anon,
            owned,
            is_tail,
            &mut call_args,
        ) {
            fx.call_values = values;
            fx.call_args = call_args;
            return Err(e);
        }
    }
    fx.call_values = values;
    if is_tail {
        fx.b.tail_call_with(callee, &call_args);
        fx.call_args = call_args;
        return Ok(());
    }
    let ret_slice: &[Type] = match &ret_heap {
        Some(v) => v.as_slice(),
        None => &ret_inline[..ret_len],
    };
    let mut results = std::mem::take(&mut fx.call_results);
    let call_res = emit_call_returns(fx, callee, ret_slice, &call_args, fn_abi.can_unwind, &mut results);
    fx.call_args = call_args;
    if let Err(e) = call_res {
        fx.call_results = results;
        return Err(e);
    }
    let write_res = match &ret_abi.mode {
        PassMode::Ignore => Ok(()),
        PassMode::Direct(_) if matches!(ret_abi.layout.backend_repr, BackendRepr::SimdVector { .. }) => {
            crate::simd::vector_from_abi(fx, results[0], ret_abi.layout).and_then(|value| dest.write_cvalue(fx, value))
        }
        PassMode::Direct(_) => match ret_abi.layout.backend_repr {
            BackendRepr::Scalar(scalar) => crate::module::scalar_type(fx.tcx, scalar)
                .and_then(|ty| fx.convert(results[0], ty))
                .and_then(|value| dest.write_cvalue(fx, CValue::by_val(value, ret_abi.layout))),
            _ => unsupported("direct return without a scalar layout"),
        },
        PassMode::Pair(..) => dest.write_cvalue(fx, CValue::by_val_pair(results[0], results[1], ret_abi.layout)),
        PassMode::Cast { cast, .. } => cast_parts_inline(cast, is_aarch64(fx.tcx))
            .and_then(|parts| write_cast_parts_to_place(fx, dest, &results, ret_abi.layout, parts.as_slice())),
        PassMode::Indirect { .. } => {
            if let Some(temp) = ret_temp {
                temp.to_cvalue(fx).and_then(|value| dest.write_cvalue(fx, value))
            } else {
                Ok(())
            }
        }
        PassMode::IndirectUnsized { .. } => unsupported("unsized return"),
    };
    fx.call_results = results;
    write_res?;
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
            _ => {
                return unsupported(rustc_middle::ty::print::with_no_trimmed_paths!(format!(
                    "dyn receiver {}",
                    arg.layout.ty
                )));
            }
        },
    };
    let method = fx.vtable_entry(vtable, index);
    Ok((data, method))
}

pub fn lower_drop<'tcx>(fx: &mut FunctionCx<'_, 'tcx>, source_info: mir::SourceInfo, place: CPlace<'tcx>, target: Block) -> R<()> {
    let ty = place.layout.ty;
    let drop_instance = fx.mcx.resolve_drop_glue(ty);
    if let InstanceKind::Shim(ShimKind::DropGlue(_, None)) = drop_instance.def {
        fx.b.jump(target, &[]);
        return Ok(());
    }
    let place = if let CPlaceInner::Vars(_) = place.inner {
        let value = place.to_cvalue(fx)?;
        let temp = CPlace::new_stack_slot(fx, place.layout)?;
        temp.write_cvalue(fx, value)?;
        temp
    } else {
        place
    };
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
            let sig_id = fx.mcx.intern_sig_of(fn_abi)?;
            let mut results = std::mem::take(&mut fx.call_results);
            let call_res = emit_call_returns(fx, Callee::Indirect(sig_id), &[], &[drop_fn, ptr], fn_abi.can_unwind, &mut results);
            fx.call_results = results;
            call_res?;
            fx.b.jump(target, &[]);
            Ok(())
        }
        _ => {
            let fn_abi = fx.fn_abi_of_instance(drop_instance, ty::List::empty());
            let ref_layout = fx.layout_of(Ty::new_mut_ptr(fx.tcx, ty));
            let reference = place.place_ref(fx, ref_layout)?;
            let mut call_args = std::mem::take(&mut fx.call_args);
            call_args.clear();
            let mut a64_state = A64ArgState::new(fx.tcx);
            if let Err(e) = push_arg_values(fx, reference, &fn_abi.args[0], &mut a64_state, false, true, false, &mut call_args) {
                fx.call_args = call_args;
                return Err(e);
            }
            if fx.mcx.requires_caller_location(drop_instance.def) {
                let location = match fx.caller_location(source_info) {
                    Ok(l) => l,
                    Err(e) => {
                        fx.call_args = call_args;
                        return Err(e);
                    }
                };
                if let Err(e) = push_arg_values(fx, location, &fn_abi.args[1], &mut a64_state, false, false, false, &mut call_args) {
                    fx.call_args = call_args;
                    return Err(e);
                }
            }
            let func = match fx.mcx.get_func(drop_instance) {
                Ok(f) => f,
                Err(e) => {
                    fx.call_args = call_args;
                    return Err(e);
                }
            };
            let mut results = std::mem::take(&mut fx.call_results);
            let call_res = emit_call_returns(fx, Callee::Direct(func), &[], &call_args, fn_abi.can_unwind, &mut results);
            fx.call_args = call_args;
            fx.call_results = results;
            call_res?;
            fx.b.jump(target, &[]);
            Ok(())
        }
    }
}
