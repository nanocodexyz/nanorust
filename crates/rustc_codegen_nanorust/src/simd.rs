use crate::lower::{FunctionCx, R, unsupported};
use crate::place::{CPlace, CValue, CValueInner};
use nanorust_ir::{BinaryOp, CastOp, FloatCC, IntCC, MemFlags, OverflowOp, Type, UnaryOp, Value};
use rustc_abi::BackendRepr;
use rustc_middle::mir::interpret::GlobalAlloc;
use rustc_middle::mir::{ConstValue, Operand};
use rustc_middle::ty::layout::TyAndLayout;
use rustc_middle::ty::{self, Ty};
use rustc_span::Spanned;

pub const SIMD_LANES_MAX: u64 = 64;

struct Lanes<'tcx> {
    ptr: Value,
    count: u64,
    ty: Type,
    bytes: u64,
    elem: Ty<'tcx>,
}

fn lane_flags(bytes: u64) -> MemFlags {
    MemFlags::aligned(bytes.min(8) as u32)
}

fn lanes_of<'tcx>(fx: &mut FunctionCx<'_, 'tcx>, value: CValue<'tcx>) -> R<Lanes<'tcx>> {
    let (count, elem) = shape(fx, value.layout.ty)?;
    let (ptr, _) = value.force_stack(fx)?;
    let ty = elem_type(fx, elem)?;
    Ok(Lanes {
        ptr,
        count,
        ty,
        bytes: u64::from(ty.bytes()),
        elem,
    })
}

fn shape<'tcx>(fx: &FunctionCx<'_, 'tcx>, ty: Ty<'tcx>) -> R<(u64, Ty<'tcx>)> {
    if !ty.is_simd() {
        return unsupported(format!("SIMD operation on {ty}"));
    }
    let (count, elem) = ty.simd_size_and_type(fx.tcx);
    if count == 0 || count > SIMD_LANES_MAX {
        return unsupported(format!("SIMD vector of {count} lanes"));
    }
    Ok((count, elem))
}

fn elem_type<'tcx>(fx: &FunctionCx<'_, 'tcx>, elem: Ty<'tcx>) -> R<Type> {
    let layout = fx.layout_of(elem);
    let BackendRepr::Scalar(scalar) = layout.backend_repr else {
        return unsupported(format!("SIMD lane of {elem}"));
    };
    crate::module::scalar_type(fx.tcx, scalar)
}

fn dest_lanes<'tcx>(fx: &mut FunctionCx<'_, 'tcx>, dest: CPlace<'tcx>) -> R<Lanes<'tcx>> {
    let (count, elem) = shape(fx, dest.layout.ty)?;
    let (ptr, _) = dest.addr()?;
    let ty = elem_type(fx, elem)?;
    Ok(Lanes {
        ptr,
        count,
        ty,
        bytes: u64::from(ty.bytes()),
        elem,
    })
}

fn load_lane(fx: &mut FunctionCx<'_, '_>, lanes: &Lanes<'_>, index: u64) -> Value {
    fx.b.load(lanes.ty, lane_flags(lanes.bytes), lanes.ptr, (index * lanes.bytes) as i32)
}

fn store_lane(fx: &mut FunctionCx<'_, '_>, lanes: &Lanes<'_>, index: u64, value: Value) {
    fx.b.store(lane_flags(lanes.bytes), value, lanes.ptr, (index * lanes.bytes) as i32);
}

fn signed(ty: Ty<'_>) -> bool {
    matches!(ty.kind(), ty::Int(_))
}

fn mask_of(fx: &mut FunctionCx<'_, '_>, flag: Value, ty: Type) -> R<Value> {
    let int = if ty.is_float() {
        Type::int_of_bytes(ty.bytes()).expect("float lanes have int sizes")
    } else {
        ty
    };
    let wide = fx.convert_int(flag, int, false)?;
    let mask = fx.b.unary(UnaryOp::Ineg, wide);
    fx.convert(mask, ty)
}

pub fn const_u32s<'tcx>(fx: &mut FunctionCx<'_, 'tcx>, operand: &Operand<'tcx>) -> R<Vec<u32>> {
    let Operand::Constant(constant) = operand else {
        return unsupported("SIMD shuffle indices that are not a constant");
    };
    let value = fx.monomorphize(constant.const_);
    let ty = value.ty();
    let Ok(evaluated) = value.eval(fx.tcx, ty::TypingEnv::fully_monomorphized(), constant.span) else {
        return unsupported("SIMD shuffle indices that fail to evaluate");
    };
    let count = match ty.kind() {
        ty::Array(_, len) => len.try_to_target_usize(fx.tcx).unwrap_or(0),
        _ if ty.is_simd() => ty.simd_size_and_type(fx.tcx).0,
        _ => return unsupported(format!("SIMD shuffle indices of type {ty}")),
    };
    let ConstValue::Indirect { alloc_id, offset } = evaluated else {
        return unsupported("SIMD shuffle indices without memory");
    };
    let GlobalAlloc::Memory(alloc) = fx.tcx.global_alloc(alloc_id) else {
        return unsupported("SIMD shuffle indices outside memory");
    };
    let alloc = alloc.inner();
    let start = offset.bytes() as usize;
    let bytes = alloc.inspect_with_uninit_and_ptr_outside_interpreter(start..start + count as usize * 4);
    Ok(bytes
        .chunks(4)
        .map(|chunk| u32::from_le_bytes([chunk[0], chunk[1], chunk[2], chunk[3]]))
        .collect())
}

fn lane_binary(fx: &mut FunctionCx<'_, '_>, name: &str, a: Value, b: Value, ty: Type, is_signed: bool) -> R<Value> {
    if ty.is_float() {
        let op = match name {
            "simd_add" => BinaryOp::Fadd,
            "simd_sub" => BinaryOp::Fsub,
            "simd_mul" => BinaryOp::Fmul,
            "simd_div" => BinaryOp::Fdiv,
            "simd_rem" => BinaryOp::Frem,
            "simd_fmin" | "simd_minimum_number_nsz" => BinaryOp::Fmin,
            "simd_fmax" | "simd_maximum_number_nsz" => BinaryOp::Fmax,
            other => return unsupported(format!("float lane operation {other}")),
        };
        return Ok(fx.b.binary(op, a, b));
    }
    let op = match name {
        "simd_add" => BinaryOp::Iadd,
        "simd_sub" => BinaryOp::Isub,
        "simd_mul" => BinaryOp::Imul,
        "simd_div" if is_signed => BinaryOp::Sdiv,
        "simd_div" => BinaryOp::Udiv,
        "simd_rem" if is_signed => BinaryOp::Srem,
        "simd_rem" => BinaryOp::Urem,
        "simd_and" => BinaryOp::Band,
        "simd_or" => BinaryOp::Bor,
        "simd_xor" => BinaryOp::Bxor,
        "simd_shl" => BinaryOp::Ishl,
        "simd_shr" if is_signed => BinaryOp::Sshr,
        "simd_shr" => BinaryOp::Ushr,
        "simd_saturating_add" | "simd_saturating_sub" => {
            let add = name == "simd_saturating_add";
            let op = match (add, is_signed) {
                (true, false) => OverflowOp::Uadd,
                (true, true) => OverflowOp::Sadd,
                (false, false) => OverflowOp::Usub,
                (false, true) => OverflowOp::Ssub,
            };
            let (value, overflow) = fx.b.overflow(op, a, b);
            let clamp = if is_signed {
                let max = fx.b.iconst(ty, ty.mask() >> 1);
                let min = fx.b.iconst(ty, (ty.mask() >> 1) + 1);
                let zero = fx.b.iconst(ty, 0);
                let negative = fx.b.icmp(IntCC::Slt, b, zero);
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
            return Ok(fx.b.select(overflow, clamp, value));
        }
        other => return unsupported(format!("integer lane operation {other}")),
    };
    Ok(fx.b.binary(op, a, b))
}

fn lane_compare(fx: &mut FunctionCx<'_, '_>, name: &str, a: Value, b: Value, ty: Type, is_signed: bool) -> R<Value> {
    if ty.is_float() {
        let cc = match name {
            "simd_eq" => FloatCC::Oeq,
            "simd_ne" => FloatCC::Une,
            "simd_lt" => FloatCC::Olt,
            "simd_le" => FloatCC::Ole,
            "simd_gt" => FloatCC::Ogt,
            _ => FloatCC::Oge,
        };
        return Ok(fx.b.fcmp(cc, a, b));
    }
    let cc = match (name, is_signed) {
        ("simd_eq", _) => IntCC::Eq,
        ("simd_ne", _) => IntCC::Ne,
        ("simd_lt", true) => IntCC::Slt,
        ("simd_lt", false) => IntCC::Ult,
        ("simd_le", true) => IntCC::Sle,
        ("simd_le", false) => IntCC::Ule,
        ("simd_gt", true) => IntCC::Sgt,
        ("simd_gt", false) => IntCC::Ugt,
        ("simd_ge", true) => IntCC::Sge,
        _ => IntCC::Uge,
    };
    Ok(fx.b.icmp(cc, a, b))
}

fn lane_cast(fx: &mut FunctionCx<'_, '_>, value: Value, from_signed: bool, to: Type, to_signed: bool) -> R<Value> {
    let from = fx.b.body.value_type(value);
    Ok(match (from.is_float(), to.is_float()) {
        (false, false) => fx.convert_int(value, to, from_signed)?,
        (false, true) => fx.b.cast(if from_signed { CastOp::StoF } else { CastOp::UtoF }, to, value),
        (true, false) => fx.b.cast(if to_signed { CastOp::FtoSSat } else { CastOp::FtoUSat }, to, value),
        (true, true) if from == to => value,
        (true, true) if from == Type::F32 => fx.b.cast(CastOp::Fpromote, to, value),
        (true, true) => fx.b.cast(CastOp::Fdemote, to, value),
    })
}

fn write_scalar<'tcx>(fx: &mut FunctionCx<'_, 'tcx>, dest: CPlace<'tcx>, value: Value) -> R<()> {
    match dest.layout.backend_repr {
        BackendRepr::Scalar(scalar) => {
            let ty = crate::module::scalar_type(fx.tcx, scalar)?;
            let value = fx.convert_int_or_bits(value, ty)?;
            dest.write_cvalue(fx, CValue::by_val(value, dest.layout))
        }
        _ => {
            let (ptr, _) = dest.addr()?;
            let bytes = dest.layout.size.bytes();
            let Some(ty) = Type::int_of_bytes(bytes as u32) else {
                return unsupported(format!("SIMD scalar result of {} bytes", bytes));
            };
            let value = fx.convert_int_or_bits(value, ty)?;
            fx.b.store(MemFlags::aligned(1), value, ptr, 0);
            Ok(())
        }
    }
}

pub fn lower_simd<'tcx>(fx: &mut FunctionCx<'_, 'tcx>, name: &str, args: &[Spanned<Operand<'tcx>>], dest: CPlace<'tcx>) -> R<()> {
    let mut values = Vec::with_capacity(args.len());
    for arg in args {
        values.push(fx.lower_operand(&arg.node)?);
    }
    match name {
        "simd_add"
        | "simd_sub"
        | "simd_mul"
        | "simd_div"
        | "simd_rem"
        | "simd_and"
        | "simd_or"
        | "simd_xor"
        | "simd_shl"
        | "simd_shr"
        | "simd_fmin"
        | "simd_fmax"
        | "simd_minimum_number_nsz"
        | "simd_maximum_number_nsz"
        | "simd_saturating_add"
        | "simd_saturating_sub" => {
            let a = lanes_of(fx, values[0])?;
            let b = lanes_of(fx, values[1])?;
            let out = dest_lanes(fx, dest)?;
            let is_signed = signed(a.elem);
            for index in 0..a.count {
                let x = load_lane(fx, &a, index);
                let y = load_lane(fx, &b, index);
                let r = lane_binary(fx, name, x, y, a.ty, is_signed)?;
                store_lane(fx, &out, index, r);
            }
            Ok(())
        }
        "simd_eq" | "simd_ne" | "simd_lt" | "simd_le" | "simd_gt" | "simd_ge" => {
            let a = lanes_of(fx, values[0])?;
            let b = lanes_of(fx, values[1])?;
            let out = dest_lanes(fx, dest)?;
            let is_signed = signed(a.elem);
            for index in 0..a.count {
                let x = load_lane(fx, &a, index);
                let y = load_lane(fx, &b, index);
                let flag = lane_compare(fx, name, x, y, a.ty, is_signed)?;
                let mask = mask_of(fx, flag, out.ty)?;
                store_lane(fx, &out, index, mask);
            }
            Ok(())
        }
        "simd_neg"
        | "simd_fabs"
        | "simd_fsqrt"
        | "simd_ctpop"
        | "simd_ctlz"
        | "simd_cttz"
        | "simd_bswap"
        | "simd_bitreverse"
        | "simd_floor"
        | "simd_ceil"
        | "simd_trunc"
        | "simd_round_ties_even" => {
            let a = lanes_of(fx, values[0])?;
            let out = dest_lanes(fx, dest)?;
            for index in 0..a.count {
                let x = load_lane(fx, &a, index);
                let op = match (name, a.ty.is_float()) {
                    ("simd_neg", true) => UnaryOp::Fneg,
                    ("simd_neg", false) => UnaryOp::Ineg,
                    ("simd_fabs", _) => UnaryOp::Fabs,
                    ("simd_fsqrt", _) => UnaryOp::Sqrt,
                    ("simd_ctpop", _) => UnaryOp::Popcnt,
                    ("simd_ctlz", _) => UnaryOp::Clz,
                    ("simd_cttz", _) => UnaryOp::Ctz,
                    ("simd_bswap", _) => UnaryOp::Bswap,
                    ("simd_floor", _) => UnaryOp::Floor,
                    ("simd_ceil", _) => UnaryOp::Ceil,
                    ("simd_trunc", _) => UnaryOp::Ftrunc,
                    ("simd_round_ties_even", _) => UnaryOp::Nearest,
                    _ => UnaryOp::Bitrev,
                };
                let r = fx.b.unary(op, x);
                store_lane(fx, &out, index, r);
            }
            Ok(())
        }
        "simd_bitmask" => {
            let a = lanes_of(fx, values[0])?;
            if a.ty.is_float() || a.count > 64 {
                return unsupported("simd_bitmask of float lanes");
            }
            let mut acc = fx.b.iconst(Type::I64, 0);
            for index in 0..a.count {
                let x = load_lane(fx, &a, index);
                let zero = fx.b.iconst(a.ty, 0);
                let negative = fx.b.icmp(IntCC::Slt, x, zero);
                let bit = fx.convert_int(negative, Type::I64, false)?;
                let shift = fx.b.iconst(Type::I64, u128::from(index));
                let shifted = fx.b.binary(BinaryOp::Ishl, bit, shift);
                acc = fx.b.binary(BinaryOp::Bor, acc, shifted);
            }
            write_scalar(fx, dest, acc)
        }
        "simd_select" | "simd_select_bitmask" => {
            let a = lanes_of(fx, values[1])?;
            let b = lanes_of(fx, values[2])?;
            let out = dest_lanes(fx, dest)?;
            let mask = if name == "simd_select" {
                Some(lanes_of(fx, values[0])?)
            } else {
                None
            };
            let bits = if name == "simd_select_bitmask" {
                let raw = match values[0].layout.backend_repr {
                    BackendRepr::Scalar(_) => values[0].load_scalar(fx)?,
                    _ => {
                        let (ptr, _) = values[0].force_stack(fx)?;
                        let bytes = values[0].layout.size.bytes() as u32;
                        let Some(ty) = Type::int_of_bytes(bytes) else {
                            return unsupported("simd_select_bitmask mask size");
                        };
                        fx.b.load(ty, MemFlags::aligned(1), ptr, 0)
                    }
                };
                Some(fx.convert_int(raw, Type::I64, false)?)
            } else {
                None
            };
            for index in 0..a.count {
                let flag = match (&mask, bits) {
                    (Some(mask), _) => load_lane(fx, mask, index),
                    (None, Some(bits)) => {
                        let shift = fx.b.iconst(Type::I64, u128::from(index));
                        let shifted = fx.b.binary(BinaryOp::Ushr, bits, shift);
                        let one = fx.b.iconst(Type::I64, 1);
                        fx.b.binary(BinaryOp::Band, shifted, one)
                    }
                    _ => unreachable!("select has a mask"),
                };
                let x = load_lane(fx, &a, index);
                let y = load_lane(fx, &b, index);
                let r = fx.b.select(flag, x, y);
                store_lane(fx, &out, index, r);
            }
            Ok(())
        }
        "simd_extract" | "simd_extract_dyn" => {
            let a = lanes_of(fx, values[0])?;
            let index = values[1].load_scalar(fx)?;
            let index = fx.convert_int(index, Type::Ptr, false)?;
            let size = fx.b.iconst(Type::Ptr, u128::from(a.bytes));
            let offset = fx.b.binary(BinaryOp::Imul, index, size);
            let addr = fx.b.binary(BinaryOp::Iadd, a.ptr, offset);
            let value = fx.b.load(a.ty, lane_flags(a.bytes), addr, 0);
            write_scalar(fx, dest, value)
        }
        "simd_insert" | "simd_insert_dyn" => {
            let (ptr, _) = dest.addr()?;
            dest.write_cvalue(fx, values[0])?;
            let out = dest_lanes(fx, dest)?;
            let index = values[1].load_scalar(fx)?;
            let index = fx.convert_int(index, Type::Ptr, false)?;
            let size = fx.b.iconst(Type::Ptr, u128::from(out.bytes));
            let offset = fx.b.binary(BinaryOp::Imul, index, size);
            let addr = fx.b.binary(BinaryOp::Iadd, ptr, offset);
            let value = values[2].load_scalar(fx)?;
            let value = fx.convert(value, out.ty)?;
            fx.b.store(lane_flags(out.bytes), value, addr, 0);
            Ok(())
        }
        "simd_splat" => {
            let out = dest_lanes(fx, dest)?;
            let value = values[0].load_scalar(fx)?;
            let value = fx.convert(value, out.ty)?;
            for index in 0..out.count {
                store_lane(fx, &out, index, value);
            }
            Ok(())
        }
        "simd_shuffle" => {
            let indices = const_u32s(fx, &args[2].node)?;
            let a = lanes_of(fx, values[0])?;
            let b = lanes_of(fx, values[1])?;
            let out = dest_lanes(fx, dest)?;
            for (position, source) in indices.iter().enumerate() {
                let source = u64::from(*source);
                let value = if source < a.count {
                    load_lane(fx, &a, source)
                } else if source < a.count * 2 {
                    load_lane(fx, &b, source - a.count)
                } else {
                    return unsupported("simd_shuffle index out of range");
                };
                store_lane(fx, &out, position as u64, value);
            }
            Ok(())
        }
        "simd_cast" | "simd_as" => {
            let a = lanes_of(fx, values[0])?;
            let out = dest_lanes(fx, dest)?;
            let (from_signed, to_signed) = (signed(a.elem), signed(out.elem));
            for index in 0..a.count {
                let x = load_lane(fx, &a, index);
                let r = lane_cast(fx, x, from_signed, out.ty, to_signed)?;
                store_lane(fx, &out, index, r);
            }
            Ok(())
        }
        "simd_reduce_add_ordered"
        | "simd_reduce_add_unordered"
        | "simd_reduce_mul_ordered"
        | "simd_reduce_mul_unordered"
        | "simd_reduce_and"
        | "simd_reduce_or"
        | "simd_reduce_xor"
        | "simd_reduce_min"
        | "simd_reduce_max"
        | "simd_reduce_any"
        | "simd_reduce_all" => {
            let a = lanes_of(fx, values[0])?;
            let is_signed = signed(a.elem);
            let mut acc = load_lane(fx, &a, 0);
            for index in 1..a.count {
                let x = load_lane(fx, &a, index);
                acc = match name {
                    "simd_reduce_add_ordered" | "simd_reduce_add_unordered" => lane_binary(fx, "simd_add", acc, x, a.ty, is_signed)?,
                    "simd_reduce_mul_ordered" | "simd_reduce_mul_unordered" => lane_binary(fx, "simd_mul", acc, x, a.ty, is_signed)?,
                    "simd_reduce_and" | "simd_reduce_all" => lane_binary(fx, "simd_and", acc, x, a.ty, is_signed)?,
                    "simd_reduce_or" | "simd_reduce_any" => lane_binary(fx, "simd_or", acc, x, a.ty, is_signed)?,
                    "simd_reduce_xor" => lane_binary(fx, "simd_xor", acc, x, a.ty, is_signed)?,
                    _ if a.ty.is_float() => lane_binary(
                        fx,
                        if name == "simd_reduce_min" { "simd_fmin" } else { "simd_fmax" },
                        acc,
                        x,
                        a.ty,
                        is_signed,
                    )?,
                    _ => {
                        let cc = match (name == "simd_reduce_min", is_signed) {
                            (true, true) => IntCC::Slt,
                            (true, false) => IntCC::Ult,
                            (false, true) => IntCC::Sgt,
                            (false, false) => IntCC::Ugt,
                        };
                        let keep = fx.b.icmp(cc, acc, x);
                        fx.b.select(keep, acc, x)
                    }
                };
            }
            if matches!(name, "simd_reduce_add_ordered" | "simd_reduce_mul_ordered") && values.len() > 1 {
                let start = values[1].load_scalar(fx)?;
                let op = if name == "simd_reduce_add_ordered" {
                    "simd_add"
                } else {
                    "simd_mul"
                };
                acc = lane_binary(fx, op, start, acc, a.ty, is_signed)?;
            }
            if matches!(name, "simd_reduce_any" | "simd_reduce_all") {
                let zero = fx.b.iconst(a.ty, 0);
                acc = fx.b.icmp(IntCC::Ne, acc, zero);
            }
            write_scalar(fx, dest, acc)
        }
        other => unsupported(format!("SIMD intrinsic {other}")),
    }
}

pub fn vector_abi_type(layout: TyAndLayout<'_>) -> R<Type> {
    match layout.size.bytes() {
        8 => Ok(Type::I64),
        16 => Ok(Type::I128),
        other => unsupported(format!("SIMD vector of {other} bytes at a call boundary")),
    }
}

pub fn vector_to_abi<'tcx>(fx: &mut FunctionCx<'_, 'tcx>, value: CValue<'tcx>) -> R<Value> {
    let ty = vector_abi_type(value.layout)?;
    if let CValueInner::Val(scalar) = value.inner {
        return fx.convert(scalar, ty);
    }
    let (ptr, _) = value.force_stack(fx)?;
    Ok(fx.b.load(ty, MemFlags::aligned(1), ptr, 0))
}

pub fn vector_from_abi<'tcx>(fx: &mut FunctionCx<'_, 'tcx>, value: Value, layout: TyAndLayout<'tcx>) -> R<CValue<'tcx>> {
    let slot = fx.stack_slot(layout.size.bytes(), layout.align.bytes())?;
    fx.b.store(MemFlags::aligned(1), value, slot, 0);
    Ok(CValue::by_ref(slot, layout))
}
