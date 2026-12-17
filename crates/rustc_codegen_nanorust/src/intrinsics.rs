use crate::lower::{FunctionCx, R, unsupported};
use crate::num::is_signed;
use crate::place::{CPlace, CValue, align_flags};
use nanorust_ir::{AtomicOrdering, BinaryOp, Block, CastOp, IntCC, MemFlags, RmwOp, Type, UnaryOp, Value};
use rustc_abi::BackendRepr;
use rustc_middle::mir::{self, BinOp, Operand};
use rustc_middle::ty::layout::ValidityRequirement;
use rustc_middle::ty::print::{with_no_trimmed_paths, with_no_visible_paths};
use rustc_middle::ty::{self, Instance};
use rustc_span::Spanned;

fn ordering<'tcx>(args: ty::GenericArgs<'tcx>, index: usize) -> AtomicOrdering {
    let discr = args.const_at(index).to_value().to_branch()[0].to_leaf();
    match discr.to_atomic_ordering() {
        ty::AtomicOrdering::Relaxed => AtomicOrdering::Relaxed,
        ty::AtomicOrdering::Release => AtomicOrdering::Release,
        ty::AtomicOrdering::Acquire => AtomicOrdering::Acquire,
        ty::AtomicOrdering::AcqRel => AtomicOrdering::AcqRel,
        ty::AtomicOrdering::SeqCst => AtomicOrdering::SeqCst,
    }
}

fn finish(fx: &mut FunctionCx<'_, '_>, target: Option<Block>) {
    match target {
        Some(block) => fx.b.jump(block, &[]),
        None => fx.b.trap(),
    }
}

enum SmallSlice<T: Copy, const N: usize> {
    Inline([T; N], usize),
    Heap(Vec<T>),
}

impl<T: Copy, const N: usize> std::ops::Deref for SmallSlice<T, N> {
    type Target = [T];

    #[inline]
    fn deref(&self) -> &[T] {
        match self {
            Self::Inline(buf, len) => &buf[..*len],
            Self::Heap(vec) => vec,
        }
    }
}

fn operands<'tcx>(fx: &mut FunctionCx<'_, 'tcx>, args: &[Spanned<Operand<'tcx>>]) -> R<SmallSlice<CValue<'tcx>, 4>> {
    if args.is_empty() {
        return Ok(SmallSlice::Heap(Vec::new()));
    }
    if args.len() <= 4 {
        let first = fx.lower_operand(&args[0].node)?;
        let mut buf = [first; 4];
        for (slot, arg) in buf[1..args.len()].iter_mut().zip(&args[1..]) {
            *slot = fx.lower_operand(&arg.node)?;
        }
        return Ok(SmallSlice::Inline(buf, args.len()));
    }
    let mut values = Vec::with_capacity(args.len());
    for arg in args {
        values.push(fx.lower_operand(&arg.node)?);
    }
    Ok(SmallSlice::Heap(values))
}

fn scalars<'tcx>(fx: &mut FunctionCx<'_, 'tcx>, values: &[CValue<'tcx>]) -> R<SmallSlice<Value, 4>> {
    if values.len() <= 4 {
        let mut buf = [Value::new(0); 4];
        for (slot, value) in buf[..values.len()].iter_mut().zip(values) {
            *slot = value.load_scalar(fx)?;
        }
        return Ok(SmallSlice::Inline(buf, values.len()));
    }
    let mut out = Vec::with_capacity(values.len());
    for value in values {
        out.push(value.load_scalar(fx)?);
    }
    Ok(SmallSlice::Heap(out))
}

pub fn lower_intrinsic<'tcx>(
    fx: &mut FunctionCx<'_, 'tcx>,
    instance: Instance<'tcx>,
    args: &[Spanned<Operand<'tcx>>],
    dest: CPlace<'tcx>,
    target: Option<Block>,
    source_info: mir::SourceInfo,
) -> R<Option<Instance<'tcx>>> {
    let name = fx.mcx.item_name(instance.def_id());
    let generic = instance.args;
    let layout = dest.layout;
    let ptr_size = |fx: &mut FunctionCx<'_, 'tcx>, index: usize| fx.layout_of(generic.type_at(index)).size.bytes();
    if name.as_str().starts_with("simd_") {
        crate::simd::lower_simd(fx, name.as_str(), args, dest)?;
        finish(fx, target);
        return Ok(None);
    }
    let result: Option<Value> = match name.as_str() {
        "abort" | "abort_immediate" => {
            let current = fx.b.current_block().expect("inside a block");
            fx.b.set_cold(current);
            fx.b.trap();
            return Ok(None);
        }
        "unreachable" => {
            fx.b.unreachable();
            return Ok(None);
        }
        "cold_path" => {
            let current = fx.b.current_block().expect("inside a block");
            fx.b.set_cold(current);
            None
        }
        "assume" => None,
        "float_to_int_unchecked" => {
            let values = operands(fx, args)?;
            let result = crate::num::cast(fx, values[0], layout)?;
            dest.write_cvalue(fx, result)?;
            None
        }
        "assert_inhabited" | "assert_zero_valid" | "assert_mem_uninitialized_valid" => {
            let ty = generic.type_at(0);
            let uninhabited = fx.layout_of(ty).is_uninhabited();
            if uninhabited {
                let message = with_no_visible_paths!(with_no_trimmed_paths!(format!("attempted to instantiate uninhabited type `{ty}`")));
                fx.panic_nounwind(&message, source_info.span)?;
                return Ok(None);
            }
            let Some(requirement) = ValidityRequirement::from_intrinsic(name) else {
                return unsupported(format!("validity intrinsic {name}"));
            };
            let valid = fx.mcx.check_validity_requirement(requirement, ty);
            if !valid {
                let message = with_no_visible_paths!({
                    with_no_trimmed_paths!({
                        match requirement {
                            ValidityRequirement::Inhabited => format!("attempted to instantiate uninhabited type `{ty}`"),
                            ValidityRequirement::Zero => format!("attempted to zero-initialize type `{ty}`, which is invalid"),
                            _ => format!("attempted to leave type `{ty}` uninitialized, which is invalid"),
                        }
                    })
                });
                fx.panic_nounwind(&message, source_info.span)?;
                return Ok(None);
            }
            None
        }
        "fadd_algebraic" | "fadd_fast" | "fsub_algebraic" | "fsub_fast" | "fmul_algebraic" | "fmul_fast" | "fdiv_algebraic"
        | "fdiv_fast" | "frem_algebraic" | "frem_fast" => {
            let values = operands(fx, args)?;
            let v = scalars(fx, &values)?;
            let op = match name.as_str() {
                "fadd_algebraic" | "fadd_fast" => BinaryOp::Fadd,
                "fsub_algebraic" | "fsub_fast" => BinaryOp::Fsub,
                "fmul_algebraic" | "fmul_fast" => BinaryOp::Fmul,
                "fdiv_algebraic" | "fdiv_fast" => BinaryOp::Fdiv,
                _ => BinaryOp::Frem,
            };
            Some(fx.b.binary(op, v[0], v[1]))
        }
        "likely" | "unlikely" => {
            let values = operands(fx, args)?;
            dest.write_cvalue(fx, values[0])?;
            None
        }
        "black_box" => {
            let values = operands(fx, args)?;
            if layout.is_zst() {
                dest.write_cvalue(fx, values[0])?;
            } else {
                let slot = CPlace::new_stack_slot(fx, layout)?;
                slot.write_cvalue(fx, values[0])?;
                let (slot_ptr, _) = slot.addr()?;
                let size = layout.size.bytes();
                if size <= 64 {
                    let mut off = 0u64;
                    while off < size {
                        let rem = size - off;
                        let (ty, step) = if rem >= 8 {
                            (Type::I64, 8)
                        } else if rem >= 4 {
                            (Type::I32, 4)
                        } else if rem >= 2 {
                            (Type::I16, 2)
                        } else {
                            (Type::I8, 1)
                        };
                        let mut vflags = MemFlags::aligned(1);
                        vflags.volatile = true;
                        let loaded = fx.b.load(ty, vflags, slot_ptr, off as i32);
                        fx.b.store(vflags, loaded, slot_ptr, off as i32);
                        off += step;
                    }
                } else {
                    let esc_ptr = fx.stack_slot(8, 8)?;
                    let mut vflags = MemFlags::aligned(8);
                    vflags.volatile = true;
                    fx.b.store(vflags, slot_ptr, esc_ptr, 0);
                    fx.b.fence(AtomicOrdering::Compiler);
                }
                let result = slot.to_cvalue(fx)?;
                dest.write_cvalue(fx, result)?;
            }
            None
        }
        "copy_nonoverlapping" | "copy" => {
            let values = operands(fx, args)?;
            let v = scalars(fx, &values)?;
            let elem = ptr_size(fx, 0);
            let count = fx.convert_int(v[2], Type::Ptr, false)?;
            if let Some(c) = fx.const_u64(count)
                && let Some(total) = c.checked_mul(elem)
                && emit_inline_copy(fx, v[0], v[1], total)
            {
                None
            } else {
                let bytes = if elem == 0 {
                    fx.b.iconst(Type::Ptr, 0)
                } else if elem == 1 {
                    count
                } else if elem.is_power_of_two() {
                    let shift = fx.b.iconst(Type::Ptr, u128::from(elem.trailing_zeros()));
                    fx.b.binary(BinaryOp::Ishl, count, shift)
                } else {
                    let size = fx.b.iconst(Type::Ptr, u128::from(elem));
                    fx.b.binary(BinaryOp::Imul, count, size)
                };
                if name.as_str() == "copy" {
                    fx.b.memmove(v[1], v[0], bytes);
                } else {
                    fx.b.memcpy(v[1], v[0], bytes);
                }
                None
            }
        }
        "typed_swap_nonoverlapping" => {
            let elem_layout = fx.layout_of(generic.type_at(0));
            let size = elem_layout.size.bytes();
            let align = elem_layout.align.bytes();
            if size == 0 {
                let _ = operands(fx, args)?;
                None
            } else if size <= 64 {
                let values = operands(fx, args)?;
                let v = scalars(fx, &values)?;
                emit_inline_swap(fx, v[0], v[1], size, align);
                None
            } else {
                return Ok(Some(Instance::new_raw(instance.def_id(), instance.args)));
            }
        }
        "write_bytes" => {
            let values = operands(fx, args)?;
            let v = scalars(fx, &values)?;
            let elem = ptr_size(fx, 0);
            let count = fx.convert_int(v[2], Type::Ptr, false)?;
            if elem != 0 {
                if let Some(c) = fx.const_u64(count)
                    && let Some(total) = c.checked_mul(elem)
                    && let Some(fill_bits) = fx.const_u64(v[1])
                    && total <= if fx.mcx.fast_debug { 16 } else { 32 }
                {
                    if total > 0 {
                        let fill_byte = fill_bits as u8;
                        let fill64 = u64::from_ne_bytes([fill_byte; 8]);
                        let mut off = 0u64;
                        while off < total {
                            let rem = total - off;
                            let (ty, step, bits) = if rem >= 8 {
                                (Type::I64, 8, u128::from(fill64))
                            } else if rem >= 4 {
                                (Type::I32, 4, u128::from(fill64 as u32))
                            } else if rem >= 2 {
                                (Type::I16, 2, u128::from(fill64 as u16))
                            } else {
                                (Type::I8, 1, u128::from(fill_byte))
                            };
                            let val = fx.b.iconst(ty, bits);
                            fx.b.store(MemFlags::aligned(1), val, v[0], off as i32);
                            off += step;
                        }
                    }
                } else {
                    let bytes = if elem == 1 {
                        count
                    } else if elem.is_power_of_two() {
                        let shift = fx.b.iconst(Type::Ptr, u128::from(elem.trailing_zeros()));
                        fx.b.binary(BinaryOp::Ishl, count, shift)
                    } else {
                        let size = fx.b.iconst(Type::Ptr, u128::from(elem));
                        fx.b.binary(BinaryOp::Imul, count, size)
                    };
                    fx.b.memset(v[0], v[1], bytes);
                }
            }
            None
        }
        "size_of_val" | "align_of_val" => {
            let values = operands(fx, args)?;
            let pointee = fx.layout_of(generic.type_at(0));
            let meta = match values[0].inner {
                crate::place::CValueInner::Pair(_, meta) => Some(meta),
                _ if pointee.is_unsized() => Some(values[0].load_scalar_pair(fx)?.1),
                _ => None,
            };
            let (size, align) = fx.size_and_align_of(pointee, meta)?;
            Some(if name.as_str() == "size_of_val" { size } else { align })
        }
        "vtable_size" | "vtable_align" => {
            let values = operands(fx, args)?;
            let vtable = values[0].load_scalar(fx)?;
            let index = if name.as_str() == "vtable_size" {
                ty::COMMON_VTABLE_ENTRIES_SIZE
            } else {
                ty::COMMON_VTABLE_ENTRIES_ALIGN
            };
            Some(fx.vtable_usize(vtable, index))
        }
        "ctpop" | "ctlz" | "cttz" | "ctlz_nonzero" | "cttz_nonzero" | "bswap" | "bitreverse" => {
            let values = operands(fx, args)?;
            let value = values[0].load_scalar(fx)?;
            let op = match name.as_str() {
                "ctpop" => UnaryOp::Popcnt,
                "ctlz" | "ctlz_nonzero" => UnaryOp::Clz,
                "cttz" | "cttz_nonzero" => UnaryOp::Ctz,
                "bswap" => UnaryOp::Bswap,
                _ => UnaryOp::Bitrev,
            };
            let counted = fx.b.unary(op, value);
            if matches!(name.as_str(), "bswap" | "bitreverse") {
                Some(counted)
            } else {
                let to = fx.b.body.value_type(counted);
                let _ = to;
                Some(fx.convert_int(counted, Type::I32, false)?)
            }
        }
        "rotate_left" | "rotate_right" => {
            let values = operands(fx, args)?;
            let v = scalars(fx, &values)?;
            Some(fx.b.binary(
                if name.as_str() == "rotate_left" {
                    BinaryOp::Rotl
                } else {
                    BinaryOp::Rotr
                },
                v[0],
                v[1],
            ))
        }
        "exact_div" => {
            let values = operands(fx, args)?;
            let v = scalars(fx, &values)?;
            let signed = is_signed(values[0].layout.ty);
            Some(fx.b.binary(if signed { BinaryOp::Sdiv } else { BinaryOp::Udiv }, v[0], v[1]))
        }
        "saturating_add" | "saturating_sub" => {
            let values = operands(fx, args)?;
            let v = scalars(fx, &values)?;
            let signed = is_signed(values[0].layout.ty);
            let ty = fx.b.body.value_type(v[0]);
            let add = name.as_str() == "saturating_add";
            let op = match (add, signed) {
                (true, false) => nanorust_ir::OverflowOp::Uadd,
                (true, true) => nanorust_ir::OverflowOp::Sadd,
                (false, false) => nanorust_ir::OverflowOp::Usub,
                (false, true) => nanorust_ir::OverflowOp::Ssub,
            };
            let (value, overflow) = fx.b.overflow(op, v[0], v[1]);
            let clamp = if signed {
                let max = fx.b.iconst(ty, ty.mask() >> 1);
                let min = fx.b.iconst(ty, (ty.mask() >> 1) + 1);
                let zero = fx.b.iconst(ty, 0);
                let negative = fx.b.icmp(IntCC::Slt, v[1], zero);
                if add {
                    fx.b.select(negative, min, max)
                } else {
                    fx.b.select(negative, max, min)
                }
            } else if add {
                fx.b.iconst(ty, ty.mask())
            } else {
                fx.b.iconst(ty, 0)
            };
            Some(fx.b.select(overflow, clamp, value))
        }
        "ptr_offset_from" | "ptr_offset_from_unsigned" => {
            let values = operands(fx, args)?;
            let v = scalars(fx, &values)?;
            let size = ptr_size(fx, 0);
            let diff = fx.b.binary(BinaryOp::Isub, v[0], v[1]);
            let divisor = fx.b.iconst(Type::Ptr, u128::from(size.max(1)));
            let signed = name.as_str() == "ptr_offset_from";
            let quotient = fx.b.binary(if signed { BinaryOp::Sdiv } else { BinaryOp::Udiv }, diff, divisor);
            Some(quotient)
        }
        "arith_offset" => {
            let values = operands(fx, args)?;
            let v = scalars(fx, &values)?;
            let size = ptr_size(fx, 0);
            let count = fx.convert_int(v[1], Type::Ptr, true)?;
            let scale = fx.b.iconst(Type::Ptr, u128::from(size));
            let bytes = fx.b.binary(BinaryOp::Imul, count, scale);
            Some(fx.b.binary(BinaryOp::Iadd, v[0], bytes))
        }
        "ptr_mask" => {
            let values = operands(fx, args)?;
            let v = scalars(fx, &values)?;
            Some(fx.b.binary(BinaryOp::Band, v[0], v[1]))
        }
        "volatile_load" | "unaligned_volatile_load" => {
            let values = operands(fx, args)?;
            let pointer = values[0].load_scalar(fx)?;
            let align = if name.as_str() == "unaligned_volatile_load" {
                1u64
            } else {
                layout.align.bytes()
            };
            let mut flags = align_flags(align);
            flags.volatile = true;
            let size = layout.size.bytes();
            match layout.backend_repr {
                BackendRepr::Scalar(scalar) => {
                    let ty = crate::module::scalar_type(fx.tcx, scalar)?;
                    let loaded = fx.b.load(ty, flags, pointer, 0);
                    dest.write_cvalue(fx, CValue::by_val(loaded, layout))?;
                }
                BackendRepr::ScalarPair { a, b, b_offset } => {
                    let a_ty = crate::module::scalar_type(fx.tcx, a)?;
                    let b_ty = crate::module::scalar_type(fx.tcx, b)?;
                    let off_b = b_offset.bytes();
                    let a_flags = flags;
                    let mut b_flags = align_flags(crate::place::offset_align(align, off_b));
                    b_flags.volatile = true;
                    let val_a = fx.b.load(a_ty, a_flags, pointer, 0);
                    let val_b = fx.b.load(b_ty, b_flags, pointer, off_b as i32);
                    dest.write_cvalue(fx, CValue::by_val_pair(val_a, val_b, layout))?;
                }
                _ if crate::place::is_simd128(fx.tcx, layout) => {
                    let loaded = fx.b.load(Type::V128, flags, pointer, 0);
                    dest.write_cvalue(fx, CValue::by_val(loaded, layout))?;
                }
                _ => {
                    let temp = CPlace::new_stack_slot(fx, layout)?;
                    let (temp_ptr, _) = temp.addr()?;
                    let mut off = 0u64;
                    while off < size {
                        let rem = size - off;
                        let (ty, step) = if rem >= 8 {
                            (Type::I64, 8)
                        } else if rem >= 4 {
                            (Type::I32, 4)
                        } else if rem >= 2 {
                            (Type::I16, 2)
                        } else {
                            (Type::I8, 1)
                        };
                        let mut chunk_flags = align_flags(crate::place::offset_align(align, off));
                        chunk_flags.volatile = true;
                        let loaded = fx.b.load(ty, chunk_flags, pointer, off as i32);
                        fx.b.store(
                            align_flags(crate::place::offset_align(layout.align.bytes(), off)),
                            loaded,
                            temp_ptr,
                            off as i32,
                        );
                        off += step;
                    }
                    let temp_val = temp.to_cvalue(fx)?;
                    dest.write_cvalue(fx, temp_val)?;
                }
            }
            None
        }
        "volatile_store" | "unaligned_volatile_store" => {
            let values = operands(fx, args)?;
            let pointer = values[0].load_scalar(fx)?;
            let val_layout = values[1].layout;
            let align = if name.as_str() == "unaligned_volatile_store" {
                1u64
            } else {
                val_layout.align.bytes()
            };
            let mut flags = align_flags(align);
            flags.volatile = true;
            let size = val_layout.size.bytes();
            match val_layout.backend_repr {
                BackendRepr::Scalar(_) => {
                    let value = values[1].load_scalar(fx)?;
                    fx.b.store(flags, value, pointer, 0);
                }
                BackendRepr::ScalarPair { b_offset, .. } => {
                    let (a, b) = values[1].load_scalar_pair(fx)?;
                    let off_b = b_offset.bytes();
                    let mut b_flags = align_flags(crate::place::offset_align(align, off_b));
                    b_flags.volatile = true;
                    fx.b.store(flags, a, pointer, 0);
                    fx.b.store(b_flags, b, pointer, off_b as i32);
                }
                _ if crate::place::is_simd128(fx.tcx, val_layout) => {
                    let v = values[1].load_scalar(fx)?;
                    fx.b.store(flags, v, pointer, 0);
                }
                _ => {
                    let (src, _) = values[1].force_stack(fx)?;
                    let src_align = val_layout.align.bytes();
                    let mut off = 0u64;
                    while off < size {
                        let rem = size - off;
                        let (ty, step) = if rem >= 8 {
                            (Type::I64, 8)
                        } else if rem >= 4 {
                            (Type::I32, 4)
                        } else if rem >= 2 {
                            (Type::I16, 2)
                        } else {
                            (Type::I8, 1)
                        };
                        let loaded =
                            fx.b.load(ty, align_flags(crate::place::offset_align(src_align, off)), src, off as i32);
                        let mut chunk_flags = align_flags(crate::place::offset_align(align, off));
                        chunk_flags.volatile = true;
                        fx.b.store(chunk_flags, loaded, pointer, off as i32);
                        off += step;
                    }
                }
            }
            None
        }
        "raw_eq" | "compare_bytes" => {
            let values = operands(fx, args)?;
            let v = scalars(fx, &values)?;
            if name.as_str() == "raw_eq" {
                let elem_layout = fx.layout_of(generic.type_at(0));
                let size = elem_layout.size.bytes();
                let align = elem_layout.align.bytes();
                if size == 0 {
                    Some(fx.b.iconst(Type::I8, 1))
                } else if matches!(size, 1 | 2 | 4 | 8) {
                    let load_ty = match size {
                        1 => Type::I8,
                        2 => Type::I16,
                        4 => Type::I32,
                        _ => Type::I64,
                    };
                    let flags = align_flags(align);
                    let a = fx.b.load(load_ty, flags, v[0], 0);
                    let b = fx.b.load(load_ty, flags, v[1], 0);
                    Some(fx.b.icmp(IntCC::Eq, a, b))
                } else if size == 16 {
                    let flags0 = align_flags(align);
                    let flags8 = align_flags(crate::place::offset_align(align, 8));
                    let a0 = fx.b.load(Type::I64, flags0, v[0], 0);
                    let b0 = fx.b.load(Type::I64, flags0, v[1], 0);
                    let a1 = fx.b.load(Type::I64, flags8, v[0], 8);
                    let b1 = fx.b.load(Type::I64, flags8, v[1], 8);
                    let d0 = fx.b.binary(BinaryOp::Bxor, a0, b0);
                    let d1 = fx.b.binary(BinaryOp::Bxor, a1, b1);
                    let diff = fx.b.binary(BinaryOp::Bor, d0, d1);
                    let zero = fx.b.iconst(Type::I64, 0);
                    Some(fx.b.icmp(IntCC::Eq, diff, zero))
                } else {
                    let len = fx.b.iconst(Type::Ptr, u128::from(size));
                    let memcmp = fx.mcx.lib_func("memcmp", &[Type::Ptr, Type::Ptr, Type::Ptr], &[Type::I32])?;
                    let compared = fx.b.call(memcmp, &[v[0], v[1], len], &[Type::I32])[0];
                    let zero = fx.b.iconst(Type::I32, 0);
                    Some(fx.b.icmp(IntCC::Eq, compared, zero))
                }
            } else {
                let len = fx.convert_int(v[2], Type::Ptr, false)?;
                let memcmp = fx.mcx.lib_func("memcmp", &[Type::Ptr, Type::Ptr, Type::Ptr], &[Type::I32])?;
                let compared = fx.b.call(memcmp, &[v[0], v[1], len], &[Type::I32])[0];
                Some(compared)
            }
        }
        "disjoint_bitor" => {
            let values = operands(fx, args)?;
            let v = scalars(fx, &values)?;
            Some(fx.b.binary(BinaryOp::Bor, v[0], v[1]))
        }
        "unchecked_add" | "unchecked_sub" | "unchecked_mul" | "unchecked_div" | "unchecked_rem" | "unchecked_shl" | "unchecked_shr" => {
            let values = operands(fx, args)?;
            let v = scalars(fx, &values)?;
            let signed = values[0].layout.ty.is_signed();
            let op = match name.as_str() {
                "unchecked_add" => BinaryOp::Iadd,
                "unchecked_sub" => BinaryOp::Isub,
                "unchecked_mul" => BinaryOp::Imul,
                "unchecked_div" => {
                    if signed {
                        BinaryOp::Sdiv
                    } else {
                        BinaryOp::Udiv
                    }
                }
                "unchecked_rem" => {
                    if signed {
                        BinaryOp::Srem
                    } else {
                        BinaryOp::Urem
                    }
                }
                "unchecked_shl" => BinaryOp::Ishl,
                _ => {
                    if signed {
                        BinaryOp::Sshr
                    } else {
                        BinaryOp::Ushr
                    }
                }
            };
            let rhs = if matches!(op, BinaryOp::Ishl | BinaryOp::Sshr | BinaryOp::Ushr) {
                let lhs_ty = fx.b.body.value_type(v[0]);
                fx.convert_int(v[1], lhs_ty, false)?
            } else {
                v[1]
            };
            Some(fx.b.binary(op, v[0], rhs))
        }
        "is_val_statically_known" => {
            let _ = operands(fx, args)?;
            Some(fx.b.iconst(Type::I8, 0))
        }
        "select_unpredictable" => {
            let values = operands(fx, args)?;
            let cond = values[0].load_scalar(fx)?;
            let then_block = fx.b.create_block();
            let else_block = fx.b.create_block();
            let join = fx.b.create_block();
            fx.b.brif(cond, then_block, &[], else_block, &[]);
            fx.b.switch_to_block(then_block);
            dest.write_cvalue(fx, values[1])?;
            fx.b.jump(join, &[]);
            fx.b.switch_to_block(else_block);
            dest.write_cvalue(fx, values[2])?;
            fx.b.jump(join, &[]);
            fx.b.switch_to_block(join);
            None
        }
        "caller_location" => {
            let location = fx.caller_location(source_info)?;
            dest.write_cvalue(fx, location)?;
            None
        }
        "catch_unwind" => {
            if fx.mcx.unwind {
                let values = operands(fx, args)?;
                let v = scalars(fx, &values)?;
                let try_sig = fx.mcx.module.add_sig(nanorust_ir::Signature::new(&[Type::Ptr], &[]));
                let catch_sig = fx.mcx.module.add_sig(nanorust_ir::Signature::new(&[Type::Ptr, Type::Ptr], &[]));
                let normal = fx.b.create_block();
                let pad = fx.b.create_block();
                assert_ne!(normal, pad);
                let exception = fx.b.append_block_param(pad, Type::Ptr);
                fx.b.set_cold(pad);
                fx.b.set_catch(pad);
                let join = fx.b.create_block();
                let caught = fx.b.append_block_param(join, Type::I32);
                fx.b.invoke(
                    nanorust_ir::Callee::Indirect(try_sig),
                    &[v[0], v[1]],
                    &[],
                    (normal, &[]),
                    (pad, &[]),
                );
                fx.b.switch_to_block(normal);
                let zero = fx.b.iconst(Type::I32, 0);
                fx.b.jump(join, &[zero]);
                fx.b.switch_to_block(pad);
                fx.b.call_indirect(catch_sig, v[2], &[v[1], exception], &[]);
                let one = fx.b.iconst(Type::I32, 1);
                fx.b.jump(join, &[one]);
                fx.b.switch_to_block(join);
                Some(caught)
            } else {
                let values = operands(fx, args)?;
                let v = scalars(fx, &values)?;
                let sig = nanorust_ir::Signature::new(&[Type::Ptr], &[]);
                let sig = fx.mcx.module.add_sig(sig);
                fx.b.call_indirect(sig, v[0], &[v[1]], &[]);
                Some(fx.b.iconst(Type::I32, 0))
            }
        }
        "atomic_fence" => {
            let order = ordering(generic, 0);
            if order != AtomicOrdering::Relaxed {
                fx.b.fence(order);
            }
            None
        }
        "atomic_singlethreadfence" => {
            let order = ordering(generic, 0);
            if order != AtomicOrdering::Relaxed {
                fx.b.fence(AtomicOrdering::Compiler);
            }
            None
        }
        "atomic_load" => {
            let values = operands(fx, args)?;
            let pointer = values[0].load_scalar(fx)?;
            let ty = atomic_type(fx, layout)?;
            let mut order = ordering(generic, 1);
            if matches!(order, AtomicOrdering::Release | AtomicOrdering::AcqRel) {
                order = AtomicOrdering::SeqCst;
            }
            let loaded = fx.b.atomic_load(ty, order, pointer);
            Some(loaded)
        }
        "atomic_store" => {
            let values = operands(fx, args)?;
            let pointer = values[0].load_scalar(fx)?;
            let value = values[1].load_scalar(fx)?;
            let ty = atomic_type(fx, values[1].layout)?;
            let value = fx.convert(value, ty)?;
            let mut order = ordering(generic, 1);
            if matches!(order, AtomicOrdering::Acquire | AtomicOrdering::AcqRel) {
                order = AtomicOrdering::SeqCst;
            }
            fx.b.atomic_store(order, value, pointer);
            None
        }
        "atomic_xchg" | "atomic_xadd" | "atomic_xsub" | "atomic_and" | "atomic_nand" | "atomic_or" | "atomic_xor" | "atomic_max"
        | "atomic_min" | "atomic_umax" | "atomic_umin" => {
            let values = operands(fx, args)?;
            let pointer = values[0].load_scalar(fx)?;
            let value = values[1].load_scalar(fx)?;
            let ty = atomic_type(fx, layout)?;
            let value = if fx.b.body.value_type(value) == ty {
                value
            } else {
                fx.convert_int_or_bits(value, ty)?
            };
            let op = match name.as_str() {
                "atomic_xchg" => RmwOp::Xchg,
                "atomic_xadd" => RmwOp::Add,
                "atomic_xsub" => RmwOp::Sub,
                "atomic_and" => RmwOp::And,
                "atomic_nand" => RmwOp::Nand,
                "atomic_or" => RmwOp::Or,
                "atomic_xor" => RmwOp::Xor,
                "atomic_max" => RmwOp::Smax,
                "atomic_min" => RmwOp::Smin,
                "atomic_umax" => RmwOp::Umax,
                _ => RmwOp::Umin,
            };
            let order = ordering(generic, generic.len() - 1);
            Some(fx.b.atomic_rmw(op, order, pointer, value))
        }
        "atomic_cxchg" | "atomic_cxchgweak" => {
            let values = operands(fx, args)?;
            let v = scalars(fx, &values)?;
            let value_layout = values[1].layout;
            let ty = atomic_type(fx, value_layout)?;
            let expected = fx.convert(v[1], ty)?;
            let replacement = fx.convert(v[2], ty)?;
            let success = ordering(generic, 1);
            let mut failure = ordering(generic, 2);
            if matches!(failure, AtomicOrdering::Release | AtomicOrdering::AcqRel) {
                failure = AtomicOrdering::Relaxed;
            }
            let (old, ok) = fx.b.atomic_cas(success, failure, v[0], expected, replacement);
            let BackendRepr::Scalar(scalar) = value_layout.backend_repr else {
                return unsupported("compare-exchange of a non-scalar");
            };
            let old_ty = crate::module::scalar_type(fx.tcx, scalar)?;
            let old = fx.convert(old, old_ty)?;
            dest.write_cvalue(fx, CValue::by_val_pair(old, ok, layout))?;
            None
        }
        other => {
            if let Some(value) = float_intrinsic(fx, other, args, layout)? {
                Some(value)
            } else {
                let Some(def) = fx.mcx.intrinsic_def(instance.def_id()) else {
                    return unsupported(format!("intrinsic {other}"));
                };
                if def.must_be_overridden {
                    return unsupported(format!("intrinsic {other}"));
                }
                return Ok(Some(Instance::new_raw(instance.def_id(), instance.args)));
            }
        }
    };
    if let Some(value) = result {
        let BackendRepr::Scalar(scalar) = layout.backend_repr else {
            return unsupported(format!("intrinsic {name} result layout"));
        };
        let ty = crate::module::scalar_type(fx.tcx, scalar)?;
        let value = fx.convert_int_or_bits(value, ty)?;
        dest.write_cvalue(fx, CValue::by_val(value, layout))?;
    }
    finish(fx, target);
    let _ = (BinOp::Add, MemFlags::aligned(1), CastOp::Zext, align_flags(1));
    Ok(None)
}

fn atomic_type<'tcx>(fx: &FunctionCx<'_, 'tcx>, layout: rustc_middle::ty::layout::TyAndLayout<'tcx>) -> R<Type> {
    let BackendRepr::Scalar(scalar) = layout.backend_repr else {
        return unsupported(format!("atomic on {}", layout.ty));
    };
    let ty = crate::module::scalar_type(fx.tcx, scalar)?;
    if ty.is_float() {
        return unsupported("atomic on a float");
    }
    Ok(ty)
}

fn float_intrinsic<'tcx>(
    fx: &mut FunctionCx<'_, 'tcx>,
    name: &str,
    args: &[Spanned<Operand<'tcx>>],
    layout: rustc_middle::ty::layout::TyAndLayout<'tcx>,
) -> R<Option<Value>> {
    let (base, ty) = if let Some(base) = name.strip_suffix("f64") {
        (base, Type::F64)
    } else if let Some(base) = name.strip_suffix("f32") {
        (base, Type::F32)
    } else if matches!(
        name,
        "sqrt"
            | "floor"
            | "ceil"
            | "trunc"
            | "round"
            | "roundeven"
            | "round_ties_even"
            | "rint"
            | "nearbyint"
            | "fabs"
            | "copysign"
            | "minnum"
            | "maxnum"
            | "fma"
            | "fmuladd"
            | "sin"
            | "cos"
            | "tan"
            | "exp"
            | "exp2"
            | "log"
            | "log2"
            | "log10"
            | "pow"
            | "powf"
            | "powi"
    ) {
        let BackendRepr::Scalar(scalar) = layout.backend_repr else {
            return Ok(None);
        };
        let ty = crate::module::scalar_type(fx.tcx, scalar)?;
        if !matches!(ty, Type::F32 | Type::F64) {
            return Ok(None);
        }
        (name, ty)
    } else {
        return Ok(None);
    };
    let unary = match base {
        "sqrt" => Some(UnaryOp::Sqrt),
        "floor" => Some(UnaryOp::Floor),
        "ceil" => Some(UnaryOp::Ceil),
        "trunc" => Some(UnaryOp::Ftrunc),
        "round_ties_even" | "roundeven" | "rint" | "nearbyint" => Some(UnaryOp::Nearest),
        "fabs" => Some(UnaryOp::Fabs),
        _ => None,
    };
    if let Some(op) = unary {
        let values = operands(fx, args)?;
        let value = values[0].load_scalar(fx)?;
        return Ok(Some(fx.b.unary(op, value)));
    }
    let binary = match base {
        "copysign" => Some(BinaryOp::Fcopysign),
        "minnum" => Some(BinaryOp::Fmin),
        "maxnum" => Some(BinaryOp::Fmax),
        _ => None,
    };
    if let Some(op) = binary {
        let values = operands(fx, args)?;
        let v = scalars(fx, &values)?;
        return Ok(Some(fx.b.binary(op, v[0], v[1])));
    }
    if matches!(base, "fma" | "fmuladd") && fx.tcx.sess.target.arch == rustc_target::spec::Arch::AArch64 {
        let values = operands(fx, args)?;
        if values.len() != 3 {
            return unsupported(format!("float intrinsic {name} arity"));
        }
        let v = scalars(fx, &values)?;
        let op = if ty == Type::F32 {
            nanorust_ir::X86Op::Fmadd32
        } else {
            nanorust_ir::X86Op::Fmadd64
        };
        return Ok(Some(fx.b.x86(op, &v, 0)));
    }
    let is_f32 = ty == Type::F32;
    let (libm, arity): (&'static str, usize) = match base {
        "sin" => (if is_f32 { "sinf" } else { "sin" }, 1),
        "cos" => (if is_f32 { "cosf" } else { "cos" }, 1),
        "tan" => (if is_f32 { "tanf" } else { "tan" }, 1),
        "exp" => (if is_f32 { "expf" } else { "exp" }, 1),
        "exp2" => (if is_f32 { "exp2f" } else { "exp2" }, 1),
        "log" => (if is_f32 { "logf" } else { "log" }, 1),
        "log2" => (if is_f32 { "log2f" } else { "log2" }, 1),
        "log10" => (if is_f32 { "log10f" } else { "log10" }, 1),
        "round" => (if is_f32 { "roundf" } else { "round" }, 1),
        "pow" | "powf" => (if is_f32 { "powf" } else { "pow" }, 2),
        "fma" | "fmuladd" => (if is_f32 { "fmaf" } else { "fma" }, 3),
        "powi" => {
            let values = operands(fx, args)?;
            let v = scalars(fx, &values)?;
            let name = if is_f32 { "__powisf2" } else { "__powidf2" };
            let func = fx.mcx.lib_func(name, &[ty, Type::I32], &[ty])?;
            return Ok(Some(fx.b.call(func, &v, &[ty])[0]));
        }
        _ => return Ok(None),
    };
    let values = operands(fx, args)?;
    if values.len() != arity {
        return unsupported(format!("float intrinsic {name} arity"));
    }
    let v = scalars(fx, &values)?;
    let params = [ty; 3];
    let func = fx.mcx.lib_func(libm, &params[..arity], &[ty])?;
    Ok(Some(fx.b.call(func, &v, &[ty])[0]))
}

pub fn emit_inline_copy(fx: &mut FunctionCx<'_, '_>, src: Value, dst: Value, total: u64) -> bool {
    if total == 0 {
        return true;
    }
    let has_v128 = matches!(
        fx.tcx.sess.target.arch,
        rustc_target::spec::Arch::X86_64 | rustc_target::spec::Arch::AArch64
    );
    if has_v128 && matches!(total, 16 | 32 | 48 | 64) {
        let chunks = (total / 16) as usize;
        let flags = MemFlags::aligned(1);
        let mut loaded = [Value::new(0); 4];
        for (chunk, slot) in loaded.iter_mut().take(chunks).enumerate() {
            *slot = fx.b.load(Type::V128, flags, src, (chunk * 16) as i32);
        }
        for (chunk, &val) in loaded.iter().take(chunks).enumerate() {
            fx.b.store(flags, val, dst, (chunk * 16) as i32);
        }
        return true;
    }
    let max_scalar = if fx.mcx.fast_debug { 16 } else { 32 };
    if total <= max_scalar {
        let flags = MemFlags::aligned(1);
        let mut loaded = [Value::new(0); 6];
        let mut offs = [0i32; 6];
        let mut count = 0usize;
        let mut off = 0u64;
        while off < total {
            let rem = total - off;
            let (ty, step) = if rem >= 8 {
                (Type::I64, 8)
            } else if rem >= 4 {
                (Type::I32, 4)
            } else if rem >= 2 {
                (Type::I16, 2)
            } else {
                (Type::I8, 1)
            };
            loaded[count] = fx.b.load(ty, flags, src, off as i32);
            offs[count] = off as i32;
            count += 1;
            off += step;
        }
        for i in 0..count {
            fx.b.store(flags, loaded[i], dst, offs[i]);
        }
        return true;
    }
    false
}

pub fn emit_inline_swap(fx: &mut FunctionCx<'_, '_>, a: Value, b: Value, size: u64, align: u64) {
    if size == 0 {
        return;
    }
    let use_v128 = matches!(
        fx.tcx.sess.target.arch,
        rustc_target::spec::Arch::X86_64 | rustc_target::spec::Arch::AArch64
    );
    let mut chunks = [(Type::I8, 0i32, MemFlags::aligned(1)); 12];
    let mut count = 0usize;
    let mut off = 0u64;
    while off < size {
        let rem = size - off;
        let (ty, step) = if use_v128 && rem >= 16 {
            (Type::V128, 16)
        } else if rem >= 8 {
            (Type::I64, 8)
        } else if rem >= 4 {
            (Type::I32, 4)
        } else if rem >= 2 {
            (Type::I16, 2)
        } else {
            (Type::I8, 1)
        };
        let flags = align_flags(crate::place::offset_align(align, off));
        chunks[count] = (ty, off as i32, flags);
        count += 1;
        off += step;
    }
    let mut vals_a = [Value::new(0); 12];
    let mut vals_b = [Value::new(0); 12];
    for i in 0..count {
        let (ty, disp, flags) = chunks[i];
        vals_a[i] = fx.b.load(ty, flags, a, disp);
    }
    for i in 0..count {
        let (ty, disp, flags) = chunks[i];
        vals_b[i] = fx.b.load(ty, flags, b, disp);
    }
    for i in 0..count {
        let (_, disp, flags) = chunks[i];
        fx.b.store(flags, vals_b[i], a, disp);
    }
    for i in 0..count {
        let (_, disp, flags) = chunks[i];
        fx.b.store(flags, vals_a[i], b, disp);
    }
}
