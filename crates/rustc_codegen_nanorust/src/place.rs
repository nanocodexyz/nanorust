use crate::lower::{FunctionCx, R, unsupported};
use nanorust_ir::{BinaryOp, CastOp, IntCC, MemFlags, Type, UnaryOp, Value, Variable};
use rustc_abi::{BackendRepr, FieldIdx, Size, VariantIdx};
use rustc_middle::ty::layout::TyAndLayout;
use rustc_middle::ty::{self, Ty};

#[derive(Clone, Copy, Debug)]
pub enum CValueInner {
    Ref(Value, Option<Value>),
    Val(Value),
    Pair(Value, Value),
}

#[derive(Clone, Copy, Debug)]
pub struct CValue<'tcx> {
    pub inner: CValueInner,
    pub layout: TyAndLayout<'tcx>,
}

#[derive(Clone, Copy, Debug)]
pub struct VarPart {
    pub var: Variable,
    pub offset: u64,
    pub ty: Type,
}

#[derive(Clone, Copy, Debug)]
pub enum CPlaceInner {
    Vars([Option<VarPart>; 2]),
    Addr(Value, Option<Value>),
}

#[derive(Clone, Copy, Debug)]
pub struct CPlace<'tcx> {
    pub inner: CPlaceInner,
    pub layout: TyAndLayout<'tcx>,
}

pub fn is_simd128(tcx: rustc_middle::ty::TyCtxt<'_>, layout: TyAndLayout<'_>) -> bool {
    matches!(layout.backend_repr, BackendRepr::SimdVector { .. })
        && layout.size.bytes() == 16
        && matches!(
            tcx.sess.target.arch,
            rustc_target::spec::Arch::X86_64 | rustc_target::spec::Arch::AArch64
        )
}

pub fn align_flags(align: u64) -> MemFlags {
    let align = align.clamp(1, u64::from(nanorust_ir::ALIGN_BYTES_MAX));
    MemFlags::aligned(1u32 << (63 - align.leading_zeros()))
}

pub fn offset_align(align: u64, offset: u64) -> u64 {
    if offset == 0 {
        align
    } else {
        align.min(1u64 << offset.trailing_zeros())
    }
}

impl<'tcx> CValue<'tcx> {
    pub fn by_ref(ptr: Value, layout: TyAndLayout<'tcx>) -> CValue<'tcx> {
        CValue {
            inner: CValueInner::Ref(ptr, None),
            layout,
        }
    }

    pub fn by_val(value: Value, layout: TyAndLayout<'tcx>) -> CValue<'tcx> {
        CValue {
            inner: CValueInner::Val(value),
            layout,
        }
    }

    pub fn by_val_pair(a: Value, b: Value, layout: TyAndLayout<'tcx>) -> CValue<'tcx> {
        CValue {
            inner: CValueInner::Pair(a, b),
            layout,
        }
    }

    pub fn zst(fx: &mut FunctionCx<'_, 'tcx>, layout: TyAndLayout<'tcx>) -> CValue<'tcx> {
        let ptr = fx.dangling(layout.align.bytes());
        CValue::by_ref(ptr, layout)
    }

    pub fn transmute_layout(self, layout: TyAndLayout<'tcx>) -> CValue<'tcx> {
        CValue { inner: self.inner, layout }
    }

    pub fn const_val(fx: &mut FunctionCx<'_, 'tcx>, layout: TyAndLayout<'tcx>, bits: u128) -> R<CValue<'tcx>> {
        let BackendRepr::Scalar(scalar) = layout.backend_repr else {
            return unsupported(format!("scalar constant of non-scalar layout {}", layout.ty));
        };
        let ty = crate::module::scalar_type(fx.tcx, scalar)?;
        let value = fx.const_bits(ty, bits);
        Ok(CValue::by_val(value, layout))
    }

    pub fn load_scalar(self, fx: &mut FunctionCx<'_, 'tcx>) -> R<Value> {
        match self.inner {
            CValueInner::Val(value) => Ok(value),
            CValueInner::Ref(ptr, None) => {
                if is_simd128(fx.tcx, self.layout) {
                    return Ok(fx.b.load(Type::V128, align_flags(self.layout.align.bytes()), ptr, 0));
                }
                let BackendRepr::Scalar(scalar) = self.layout.backend_repr else {
                    return unsupported(format!("scalar load of {}", self.layout.ty));
                };
                let ty = crate::module::scalar_type(fx.tcx, scalar)?;
                let val = fx.b.load(ty, align_flags(self.layout.align.bytes()), ptr, 0);
                if !fx.mcx.fast_debug
                    && ty == Type::Ptr
                    && matches!(scalar, rustc_abi::Scalar::Initialized { valid_range, .. } if !valid_range.contains(0))
                {
                    fx.emit_assume_nonnull(val);
                }
                Ok(val)
            }
            CValueInner::Ref(_, Some(_)) => unsupported(format!("scalar load of unsized {}", self.layout.ty)),
            CValueInner::Pair(..) => unsupported(format!("scalar load of pair {}", self.layout.ty)),
        }
    }

    pub fn load_scalar_pair(self, fx: &mut FunctionCx<'_, 'tcx>) -> R<(Value, Value)> {
        match self.inner {
            CValueInner::Pair(a, b) => Ok((a, b)),
            CValueInner::Ref(ptr, None) => {
                let BackendRepr::ScalarPair { a, b, b_offset } = self.layout.backend_repr else {
                    return unsupported(format!("pair load of {}", self.layout.ty));
                };
                let align = self.layout.align.bytes();
                let a_ty = crate::module::scalar_type(fx.tcx, a)?;
                let b_ty = crate::module::scalar_type(fx.tcx, b)?;
                let a_value = fx.b.load(a_ty, align_flags(align), ptr, 0);
                let b_value = fx.b.load(
                    b_ty,
                    align_flags(offset_align(align, b_offset.bytes())),
                    ptr,
                    b_offset.bytes() as i32,
                );
                if !fx.mcx.fast_debug {
                    if a_ty == Type::Ptr && matches!(a, rustc_abi::Scalar::Initialized { valid_range, .. } if !valid_range.contains(0)) {
                        fx.emit_assume_nonnull(a_value);
                    }
                    if b_ty == Type::Ptr && matches!(b, rustc_abi::Scalar::Initialized { valid_range, .. } if !valid_range.contains(0)) {
                        fx.emit_assume_nonnull(b_value);
                    }
                }
                Ok((a_value, b_value))
            }
            _ => unsupported(format!("pair load of {}", self.layout.ty)),
        }
    }

    pub fn force_stack(self, fx: &mut FunctionCx<'_, 'tcx>) -> R<(Value, Option<Value>)> {
        if let CValueInner::Ref(ptr, meta) = self.inner {
            return Ok((ptr, meta));
        }
        let place = CPlace::new_stack_slot(fx, self.layout)?;
        place.write_cvalue(fx, self)?;
        let CPlaceInner::Addr(ptr, _) = place.inner else {
            unreachable!("stack slots are addressed");
        };
        Ok((ptr, None))
    }

    pub fn value_field(self, fx: &mut FunctionCx<'_, 'tcx>, field: FieldIdx) -> R<CValue<'tcx>> {
        let layout = self.layout;
        let field_layout = fx.mcx.field_layout(layout, field.index());
        let offset = layout.fields.offset(field.index());
        match self.inner {
            CValueInner::Ref(ptr, None) => {
                let addr = fx.ptr_offset(ptr, offset.bytes() as i64);
                Ok(CValue::by_ref(addr, field_layout))
            }
            CValueInner::Ref(_, Some(_)) => unsupported(format!("field of unsized value {}", layout.ty)),
            CValueInner::Val(value) => {
                if field_layout.is_zst() {
                    return Ok(CValue::zst(fx, field_layout));
                }
                if offset == Size::ZERO && field_layout.size == layout.size {
                    return Ok(CValue::by_val(value, field_layout));
                }
                let (ptr, _) = self.force_stack(fx)?;
                CValue::by_ref(ptr, layout).value_field(fx, field)
            }
            CValueInner::Pair(a, b) => {
                if field_layout.is_zst() {
                    return Ok(CValue::zst(fx, field_layout));
                }
                if let BackendRepr::ScalarPair { b_offset, .. } = layout.backend_repr {
                    if field_layout.size == layout.size && offset == Size::ZERO {
                        return Ok(CValue::by_val_pair(a, b, field_layout));
                    }
                    if let BackendRepr::Scalar(_) = field_layout.backend_repr {
                        let a_bytes = fx.b.body.value_type(a).bytes();
                        if offset == Size::ZERO && u64::from(a_bytes) == field_layout.size.bytes() {
                            return Ok(CValue::by_val(a, field_layout));
                        }
                        if offset == b_offset {
                            return Ok(CValue::by_val(b, field_layout));
                        }
                    }
                }
                let (ptr, _) = self.force_stack(fx)?;
                CValue::by_ref(ptr, layout).value_field(fx, field)
            }
        }
    }
}

impl<'tcx> CPlace<'tcx> {
    pub fn for_ptr(ptr: Value, layout: TyAndLayout<'tcx>) -> CPlace<'tcx> {
        CPlace {
            inner: CPlaceInner::Addr(ptr, None),
            layout,
        }
    }

    pub fn for_ptr_with_meta(ptr: Value, meta: Value, layout: TyAndLayout<'tcx>) -> CPlace<'tcx> {
        CPlace {
            inner: CPlaceInner::Addr(ptr, Some(meta)),
            layout,
        }
    }

    pub fn new_stack_slot(fx: &mut FunctionCx<'_, 'tcx>, layout: TyAndLayout<'tcx>) -> R<CPlace<'tcx>> {
        if layout.is_unsized() {
            return unsupported(format!("unsized local of {}", layout.ty));
        }
        if layout.is_zst() {
            let ptr = fx.dangling(layout.align.bytes());
            return Ok(CPlace::for_ptr(ptr, layout));
        }
        let ptr = fx.stack_slot(layout.size.bytes(), layout.align.bytes())?;
        Ok(CPlace::for_ptr(ptr, layout))
    }

    pub fn new_vars(fx: &mut FunctionCx<'_, 'tcx>, layout: TyAndLayout<'tcx>) -> R<CPlace<'tcx>> {
        let parts = match layout.backend_repr {
            BackendRepr::SimdVector { .. } if is_simd128(fx.tcx, layout) => [
                Some(VarPart {
                    var: fx.b.declare_var(Type::V128),
                    offset: 0,
                    ty: Type::V128,
                }),
                None,
            ],
            BackendRepr::Scalar(scalar) => {
                let ty = crate::module::scalar_type(fx.tcx, scalar)?;
                [
                    Some(VarPart {
                        var: fx.b.declare_var(ty),
                        offset: 0,
                        ty,
                    }),
                    None,
                ]
            }
            BackendRepr::ScalarPair { a, b, b_offset } => {
                let a_ty = crate::module::scalar_type(fx.tcx, a)?;
                let b_ty = crate::module::scalar_type(fx.tcx, b)?;
                [
                    Some(VarPart {
                        var: fx.b.declare_var(a_ty),
                        offset: 0,
                        ty: a_ty,
                    }),
                    Some(VarPart {
                        var: fx.b.declare_var(b_ty),
                        offset: b_offset.bytes(),
                        ty: b_ty,
                    }),
                ]
            }
            _ => return unsupported(format!("variable of layout {}", layout.ty)),
        };
        Ok(CPlace {
            inner: CPlaceInner::Vars(parts),
            layout,
        })
    }

    pub fn is_vars(&self) -> bool {
        matches!(self.inner, CPlaceInner::Vars(_))
    }

    pub fn addr(self) -> R<(Value, Option<Value>)> {
        match self.inner {
            CPlaceInner::Addr(ptr, meta) => Ok((ptr, meta)),
            CPlaceInner::Vars(_) => unsupported(format!("address of a register local of {}", self.layout.ty)),
        }
    }

    fn part_at(parts: &[Option<VarPart>; 2], offset: u64, bytes: u64) -> Option<VarPart> {
        parts
            .iter()
            .flatten()
            .find(|part| part.offset == offset && u64::from(part.ty.bytes()) == bytes)
            .copied()
    }

    pub fn to_cvalue(self, fx: &mut FunctionCx<'_, 'tcx>) -> R<CValue<'tcx>> {
        match self.inner {
            CPlaceInner::Addr(ptr, meta) => Ok(CValue {
                inner: CValueInner::Ref(ptr, meta),
                layout: self.layout,
            }),
            CPlaceInner::Vars(parts) => {
                if self.layout.is_zst() {
                    return Ok(CValue::zst(fx, self.layout));
                }
                match self.layout.backend_repr {
                    BackendRepr::SimdVector { .. } if is_simd128(fx.tcx, self.layout) => {
                        let Some(part) = CPlace::part_at(&parts, 0, 16) else {
                            return unsupported(format!("register view of {}", self.layout.ty));
                        };
                        let value = fx.b.use_var(part.var);
                        let value = fx.convert(value, Type::V128)?;
                        Ok(CValue::by_val(value, self.layout))
                    }
                    BackendRepr::Scalar(scalar) => {
                        let ty = crate::module::scalar_type(fx.tcx, scalar)?;
                        let Some(part) = CPlace::part_at(&parts, 0, u64::from(ty.bytes())) else {
                            return unsupported(format!("register view of {}", self.layout.ty));
                        };
                        let value = fx.b.use_var(part.var);
                        let value = fx.convert(value, ty)?;
                        Ok(CValue::by_val(value, self.layout))
                    }
                    BackendRepr::ScalarPair { a, b, b_offset } => {
                        let a_ty = crate::module::scalar_type(fx.tcx, a)?;
                        let b_ty = crate::module::scalar_type(fx.tcx, b)?;
                        let first = CPlace::part_at(&parts, 0, u64::from(a_ty.bytes()));
                        let second = CPlace::part_at(&parts, b_offset.bytes(), u64::from(b_ty.bytes()));
                        let (Some(first), Some(second)) = (first, second) else {
                            return unsupported(format!("register view of {}", self.layout.ty));
                        };
                        let a_value = fx.b.use_var(first.var);
                        let a_value = fx.convert(a_value, a_ty)?;
                        let b_value = fx.b.use_var(second.var);
                        let b_value = fx.convert(b_value, b_ty)?;
                        Ok(CValue::by_val_pair(a_value, b_value, self.layout))
                    }
                    _ => unsupported(format!("register read of {}", self.layout.ty)),
                }
            }
        }
    }

    pub fn write_cvalue(self, fx: &mut FunctionCx<'_, 'tcx>, from: CValue<'tcx>) -> R<()> {
        if self.layout.is_zst() {
            return Ok(());
        }
        if from.layout.size != self.layout.size {
            return unsupported(format!("write of {} into {} of another size", from.layout.ty, self.layout.ty));
        }
        match self.inner {
            CPlaceInner::Addr(_, Some(_)) => unsupported(format!("write into unsized place {}", self.layout.ty)),
            CPlaceInner::Addr(ptr, None) => {
                let align = self.layout.align.bytes();
                match from.inner {
                    CValueInner::Ref(src, None) => {
                        if ptr == src {
                            return Ok(());
                        }
                        let src_align = from.layout.align.bytes();
                        let bytes = self.layout.size.bytes();
                        match self.layout.backend_repr {
                            BackendRepr::Scalar(scalar) => {
                                let ty = crate::module::scalar_type(fx.tcx, scalar)?;
                                let value = fx.b.load(ty, align_flags(src_align), src, 0);
                                fx.b.store(align_flags(align), value, ptr, 0);
                            }
                            BackendRepr::ScalarPair { a, b, b_offset } => {
                                let ty_a = crate::module::scalar_type(fx.tcx, a)?;
                                let ty_b = crate::module::scalar_type(fx.tcx, b)?;
                                let off_b = b_offset.bytes();
                                let val_a = fx.b.load(ty_a, align_flags(src_align), src, 0);
                                let val_b = fx.b.load(ty_b, align_flags(offset_align(src_align, off_b)), src, off_b as i32);
                                fx.b.store(align_flags(align), val_a, ptr, 0);
                                fx.b.store(align_flags(offset_align(align, off_b)), val_b, ptr, off_b as i32);
                            }
                            _ if bytes <= if fx.mcx.fast_debug { 16 } else { 32 } => {
                                let mut vals = [Value::new(0); 6];
                                let mut offs = [0u64; 6];
                                let mut count = 0usize;
                                let mut off = 0u64;
                                while off < bytes {
                                    let rem = bytes - off;
                                    let (ty, step) = if rem >= 8 {
                                        (Type::I64, 8)
                                    } else if rem >= 4 {
                                        (Type::I32, 4)
                                    } else if rem >= 2 {
                                        (Type::I16, 2)
                                    } else {
                                        (Type::I8, 1)
                                    };
                                    vals[count] = fx.b.load(ty, align_flags(offset_align(src_align, off)), src, off as i32);
                                    offs[count] = off;
                                    count += 1;
                                    off += step;
                                }
                                for index in 0..count {
                                    let off = offs[index];
                                    fx.b.store(align_flags(offset_align(align, off)), vals[index], ptr, off as i32);
                                }
                            }
                            _ => {
                                let size = fx.b.iconst(Type::Ptr, u128::from(bytes));
                                fx.b.memcpy(ptr, src, size);
                            }
                        }
                    }
                    CValueInner::Ref(_, Some(_)) => return unsupported(format!("write of unsized value {}", from.layout.ty)),
                    CValueInner::Val(value) => fx.b.store(align_flags(align), value, ptr, 0),
                    CValueInner::Pair(a, b) => {
                        let BackendRepr::ScalarPair { b_offset, .. } = from.layout.backend_repr else {
                            return unsupported(format!("pair value of non-pair layout {}", from.layout.ty));
                        };
                        fx.b.store(align_flags(align), a, ptr, 0);
                        fx.b.store(align_flags(offset_align(align, b_offset.bytes())), b, ptr, b_offset.bytes() as i32);
                    }
                }
                Ok(())
            }
            CPlaceInner::Vars(parts) => {
                let (sources, count) = match from.inner {
                    CValueInner::Val(value) => ([(0u64, value), (0u64, value)], 1usize),
                    CValueInner::Pair(a, b) => match from.layout.backend_repr {
                        BackendRepr::ScalarPair { b_offset, .. } => ([(0u64, a), (b_offset.bytes(), b)], 2usize),
                        _ => return unsupported(format!("pair value of non-pair layout {}", from.layout.ty)),
                    },
                    CValueInner::Ref(ptr, None) => {
                        let align = from.layout.align.bytes().min(self.layout.align.bytes());
                        for part in parts.iter().flatten() {
                            let flags = align_flags(offset_align(align, part.offset));
                            let value = fx.b.load(part.ty, flags, ptr, part.offset as i32);
                            fx.b.def_var(part.var, value);
                            if !fx.mcx.fast_debug && part.ty == Type::Ptr {
                                let nonnull = match from.layout.backend_repr {
                                    BackendRepr::Scalar(s) if part.offset == 0 => {
                                        matches!(s, rustc_abi::Scalar::Initialized { valid_range, .. } if !valid_range.contains(0))
                                    }
                                    BackendRepr::ScalarPair { a, b, b_offset } => {
                                        if part.offset == 0 {
                                            matches!(a, rustc_abi::Scalar::Initialized { valid_range, .. } if !valid_range.contains(0))
                                        } else if part.offset == b_offset.bytes() {
                                            matches!(b, rustc_abi::Scalar::Initialized { valid_range, .. } if !valid_range.contains(0))
                                        } else {
                                            false
                                        }
                                    }
                                    _ => false,
                                };
                                if nonnull {
                                    fx.emit_assume_nonnull(value);
                                }
                            }
                        }
                        return Ok(());
                    }
                    CValueInner::Ref(_, Some(_)) => return unsupported(format!("write of unsized value {}", from.layout.ty)),
                };
                let sources = &sources[..count];
                let mut matched = true;
                let mut part_count = 0usize;
                for part in parts.iter().flatten() {
                    part_count += 1;
                    let found = sources
                        .iter()
                        .find(|(offset, value)| *offset == part.offset && fx.b.body.value_type(*value).bytes() == part.ty.bytes());
                    if found.is_none() {
                        matched = false;
                    }
                }
                if matched && count == part_count {
                    for part in parts.iter().flatten() {
                        let (_, value) = *sources.iter().find(|(offset, _)| *offset == part.offset).expect("matched above");
                        let value = fx.convert(value, part.ty)?;
                        fx.b.def_var(part.var, value);
                    }
                    return Ok(());
                }
                let (ptr, _) = from.force_stack(fx)?;
                self.write_cvalue(fx, CValue::by_ref(ptr, from.layout))
            }
        }
    }

    pub fn place_field(self, fx: &mut FunctionCx<'_, 'tcx>, field: FieldIdx) -> R<CPlace<'tcx>> {
        let layout = self.layout;
        let field_layout = fx.mcx.field_layout(layout, field.index());
        let offset = layout.fields.offset(field.index()).bytes();
        match self.inner {
            CPlaceInner::Addr(ptr, meta) => {
                if field_layout.is_unsized() {
                    let Some(meta) = meta else {
                        return unsupported(format!("unsized field of sized place {}", layout.ty));
                    };
                    let addr = fx.unsized_field_addr(ptr, meta, layout, field_layout, offset)?;
                    return Ok(CPlace::for_ptr_with_meta(addr, meta, field_layout));
                }
                let addr = fx.ptr_offset(ptr, offset as i64);
                Ok(CPlace::for_ptr(addr, field_layout))
            }
            CPlaceInner::Vars(parts) => {
                if field_layout.is_zst() {
                    let ptr = fx.dangling(field_layout.align.bytes());
                    return Ok(CPlace::for_ptr(ptr, field_layout));
                }
                let view = match field_layout.backend_repr {
                    BackendRepr::Scalar(_) | BackendRepr::SimdVector { .. } => {
                        CPlace::part_at(&parts, offset, field_layout.size.bytes()).map(|part| [Some(VarPart { offset: 0, ..part }), None])
                    }
                    BackendRepr::ScalarPair { a, b, b_offset } => {
                        let first = CPlace::part_at(&parts, offset, a.size(&fx.lcx).bytes());
                        let second = CPlace::part_at(&parts, offset + b_offset.bytes(), b.size(&fx.lcx).bytes());
                        match (first, second) {
                            (Some(first), Some(second)) => Some([
                                Some(VarPart { offset: 0, ..first }),
                                Some(VarPart {
                                    offset: b_offset.bytes(),
                                    ..second
                                }),
                            ]),
                            _ => None,
                        }
                    }
                    _ => None,
                };
                match view {
                    Some(parts) => Ok(CPlace {
                        inner: CPlaceInner::Vars(parts),
                        layout: field_layout,
                    }),
                    None => unsupported(format!("field {} of register local {}", field.index(), layout.ty)),
                }
            }
        }
    }

    pub fn downcast_variant(self, fx: &FunctionCx<'_, 'tcx>, variant: VariantIdx) -> CPlace<'tcx> {
        CPlace {
            inner: self.inner,
            layout: fx.mcx.variant_layout(self.layout, variant),
        }
    }

    pub fn transmute_type(self, fx: &FunctionCx<'_, 'tcx>, ty: Ty<'tcx>) -> CPlace<'tcx> {
        CPlace {
            inner: self.inner,
            layout: fx.layout_of(ty),
        }
    }

    pub fn place_index(self, fx: &mut FunctionCx<'_, 'tcx>, index: Value) -> R<CPlace<'tcx>> {
        let (elem_layout, base) = match self.layout.ty.kind() {
            ty::Array(elem, _) => (fx.layout_of(*elem), self.addr()?.0),
            ty::Slice(elem) => (fx.layout_of(*elem), self.addr()?.0),
            ty::Str => (fx.layout_of(fx.tcx.types.u8), self.addr()?.0),
            _ => return unsupported(format!("index into {}", self.layout.ty)),
        };
        let elem_bytes = elem_layout.size.bytes();
        if elem_bytes == 0 {
            return Ok(CPlace::for_ptr(base, elem_layout));
        }
        let index = fx.convert_int(index, Type::Ptr, false)?;
        let scaled = if elem_bytes == 1 {
            index
        } else if elem_bytes.is_power_of_two() {
            let shift = fx.b.iconst(Type::Ptr, u128::from(elem_bytes.trailing_zeros()));
            fx.b.binary(BinaryOp::Ishl, index, shift)
        } else {
            let size = fx.b.iconst(Type::Ptr, u128::from(elem_bytes));
            fx.b.binary(BinaryOp::Imul, index, size)
        };
        let addr = fx.b.binary(BinaryOp::Iadd, base, scaled);
        Ok(CPlace::for_ptr(addr, elem_layout))
    }

    pub fn place_constant_index(self, fx: &mut FunctionCx<'_, 'tcx>, index: u64) -> R<CPlace<'tcx>> {
        let (elem_layout, base) = match self.layout.ty.kind() {
            ty::Array(elem, _) => (fx.layout_of(*elem), self.addr()?.0),
            ty::Slice(elem) => (fx.layout_of(*elem), self.addr()?.0),
            ty::Str => (fx.layout_of(fx.tcx.types.u8), self.addr()?.0),
            _ => return unsupported(format!("index into {}", self.layout.ty)),
        };
        let offset = index.saturating_mul(elem_layout.size.bytes());
        let addr = if let Ok(signed) = i64::try_from(offset) {
            fx.ptr_offset(base, signed)
        } else {
            let off = fx.b.iconst(Type::Ptr, u128::from(offset));
            fx.b.binary(BinaryOp::Iadd, base, off)
        };
        Ok(CPlace::for_ptr(addr, elem_layout))
    }

    pub fn place_deref(self, fx: &mut FunctionCx<'_, 'tcx>) -> R<CPlace<'tcx>> {
        let Some(pointee) = self.layout.ty.builtin_deref(true) else {
            return unsupported(format!("deref of {}", self.layout.ty));
        };
        let pointee_layout = fx.layout_of(pointee);
        let value = self.to_cvalue(fx)?;
        if fx.has_metadata(pointee) {
            let (ptr, meta) = value.load_scalar_pair(fx)?;
            return Ok(CPlace::for_ptr_with_meta(ptr, meta, pointee_layout));
        }
        let ptr = value.load_scalar(fx)?;
        Ok(CPlace::for_ptr(ptr, pointee_layout))
    }

    pub fn place_ref(self, _fx: &mut FunctionCx<'_, 'tcx>, layout: TyAndLayout<'tcx>) -> R<CValue<'tcx>> {
        match self.addr()? {
            (ptr, None) => Ok(CValue::by_val(ptr, layout)),
            (ptr, Some(meta)) => Ok(CValue::by_val_pair(ptr, meta, layout)),
        }
    }
}

impl<'tcx> FunctionCx<'_, 'tcx> {
    pub fn unsized_field_addr(
        &mut self,
        base: Value,
        meta: Value,
        layout: TyAndLayout<'tcx>,
        field_layout: TyAndLayout<'tcx>,
        offset: u64,
    ) -> R<Value> {
        let tail = self.mcx.struct_tail(field_layout.ty);
        if matches!(tail.kind(), ty::Slice(..) | ty::Str) || offset == 0 {
            return Ok(self.ptr_offset(base, offset as i64));
        }
        let (_, mut align) = self.size_and_align_of(field_layout, Some(meta))?;
        if let ty::Adt(def, _) = layout.ty.kind()
            && let Some(packed) = def.repr().pack
        {
            let packed = self.b.iconst(Type::I64, u128::from(packed.bytes()));
            let smaller = self.b.icmp(IntCC::Ult, align, packed);
            align = self.b.select(smaller, align, packed);
        }
        let one = self.b.iconst(Type::I64, 1);
        let mask = self.b.binary(BinaryOp::Isub, align, one);
        let start = self.b.iconst(Type::I64, u128::from(offset));
        let bumped = self.b.binary(BinaryOp::Iadd, start, mask);
        let negated = self.b.unary(UnaryOp::Ineg, align);
        let aligned = self.b.binary(BinaryOp::Band, bumped, negated);
        let aligned = self.convert(aligned, Type::Ptr)?;
        Ok(self.b.binary(BinaryOp::Iadd, base, aligned))
    }

    pub fn convert(&mut self, value: Value, ty: Type) -> R<Value> {
        let from = self.b.body.value_type(value);
        if from == ty {
            return Ok(value);
        }
        if from.bytes() == ty.bytes() {
            return Ok(self.b.cast(CastOp::Bitcast, ty, value));
        }
        unsupported(format!("value of type {from} used as {ty}"))
    }

    pub fn convert_int(&mut self, value: Value, ty: Type, signed: bool) -> R<Value> {
        let from = self.b.body.value_type(value);
        if from == ty {
            return Ok(value);
        }
        if !from.is_int() || !ty.is_int() {
            return unsupported(format!("integer conversion {from} to {ty}"));
        }
        if from.bits() == ty.bits() {
            return Ok(self.b.cast(CastOp::Bitcast, ty, value));
        }
        let op = if from.bits() > ty.bits() {
            CastOp::Trunc
        } else if signed {
            CastOp::Sext
        } else {
            CastOp::Zext
        };
        let (from_int, to_int) = (from == Type::Ptr, ty == Type::Ptr);
        let value = if from_int {
            self.b.cast(CastOp::Bitcast, Type::I64, value)
        } else {
            value
        };
        if to_int {
            let wide = if from_int { value } else { self.b.cast(op, Type::I64, value) };
            return Ok(self.b.cast(CastOp::Bitcast, Type::Ptr, wide));
        }
        if from_int && ty.bits() == 64 {
            return Ok(value);
        }
        Ok(self.b.cast(op, ty, value))
    }
}
