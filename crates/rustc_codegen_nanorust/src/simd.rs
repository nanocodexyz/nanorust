use crate::lower::{FunctionCx, R, unsupported};
use crate::place::{CPlace, CValue, CValueInner};
use nanorust_ir::{
    BinaryOp, CastOp, FloatCC, IntCC, Lanes as VLanes, MemFlags, OverflowOp, Type, UnaryOp, Value, VectorOp, VectorReduceOp, X86Op,
};
use nanorust_sim_core::{Canary, armed};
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
    let GlobalAlloc::Memory(alloc) = fx.mcx.global_alloc(alloc_id) else {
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
        if matches!(
            name,
            "simd_fmin" | "simd_minimum_number_nsz" | "simd_fmax" | "simd_maximum_number_nsz"
        ) {
            let op = if matches!(name, "simd_fmin" | "simd_minimum_number_nsz") {
                BinaryOp::Fmin
            } else {
                BinaryOp::Fmax
            };
            let a_ord = fx.b.fcmp(FloatCC::Ord, a, a);
            let b_ord = fx.b.fcmp(FloatCC::Ord, b, b);
            let both = fx.b.binary(op, a, b);
            let a_ok = fx.b.select(b_ord, both, a);
            let qnan = fx.b.binary(BinaryOp::Fadd, a, b);
            let a_nan = fx.b.select(b_ord, b, qnan);
            return Ok(fx.b.select(a_ord, a_ok, a_nan));
        }
        let op = match name {
            "simd_add" => BinaryOp::Fadd,
            "simd_sub" => BinaryOp::Fsub,
            "simd_mul" => BinaryOp::Fmul,
            "simd_div" => BinaryOp::Fdiv,
            "simd_rem" => BinaryOp::Frem,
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

pub(crate) fn write_scalar<'tcx>(fx: &mut FunctionCx<'_, 'tcx>, dest: CPlace<'tcx>, value: Value) -> R<()> {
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
    if try_v128(fx, name, args, &values, dest)? || try_v64(fx, name, &values, dest)? {
        return Ok(());
    }
    if dest.is_vars() {
        let temp = CPlace::new_stack_slot(fx, dest.layout)?;
        lower_simd_lanes(fx, name, args, values, temp)?;
        let value = temp.to_cvalue(fx)?;
        return dest.write_cvalue(fx, value);
    }
    lower_simd_lanes(fx, name, args, values, dest)
}

fn lower_simd_lanes<'tcx>(
    fx: &mut FunctionCx<'_, 'tcx>,
    name: &str,
    args: &[Spanned<Operand<'tcx>>],
    values: Vec<CValue<'tcx>>,
    dest: CPlace<'tcx>,
) -> R<()> {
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
        "simd_round" => {
            let a = lanes_of(fx, values[0])?;
            let out = dest_lanes(fx, dest)?;
            let callee = fx
                .mcx
                .lib_func(if a.ty == Type::F32 { "roundf" } else { "round" }, &[a.ty], &[a.ty])?;
            for index in 0..a.count {
                let x = load_lane(fx, &a, index);
                let r = fx.b.call(callee, &[x], &[a.ty])[0];
                store_lane(fx, &out, index, r);
            }
            Ok(())
        }
        "simd_fma" | "simd_relaxed_fma" => {
            let a = lanes_of(fx, values[0])?;
            let b = lanes_of(fx, values[1])?;
            let c = lanes_of(fx, values[2])?;
            let out = dest_lanes(fx, dest)?;
            if fx.tcx.sess.target.arch == rustc_target::spec::Arch::AArch64 {
                let op = if a.ty == Type::F32 { X86Op::Fmadd32 } else { X86Op::Fmadd64 };
                for index in 0..a.count {
                    let x = load_lane(fx, &a, index);
                    let y = load_lane(fx, &b, index);
                    let z = load_lane(fx, &c, index);
                    let r = fx.b.x86(op, &[x, y, z], 0);
                    store_lane(fx, &out, index, r);
                }
            } else {
                let callee = fx
                    .mcx
                    .lib_func(if a.ty == Type::F32 { "fmaf" } else { "fma" }, &[a.ty, a.ty, a.ty], &[a.ty])?;
                for index in 0..a.count {
                    let x = load_lane(fx, &a, index);
                    let y = load_lane(fx, &b, index);
                    let z = load_lane(fx, &c, index);
                    let r = fx.b.call(callee, &[x, y, z], &[a.ty])[0];
                    store_lane(fx, &out, index, r);
                }
            }
            Ok(())
        }
        "simd_cast_ptr" => {
            let a = lanes_of(fx, values[0])?;
            let out = dest_lanes(fx, dest)?;
            for index in 0..a.count {
                let x = load_lane(fx, &a, index);
                let converted = fx.convert(x, out.ty)?;
                store_lane(fx, &out, index, converted);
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
        "simd_funnel_shl" | "simd_funnel_shr" => {
            let a = lanes_of(fx, values[0])?;
            let b = lanes_of(fx, values[1])?;
            let c = lanes_of(fx, values[2])?;
            let out = dest_lanes(fx, dest)?;
            let bits = u128::from(a.ty.bits());
            for index in 0..a.count {
                let x = load_lane(fx, &a, index);
                let y = load_lane(fx, &b, index);
                let shift = load_lane(fx, &c, index);
                let modulus = fx.b.iconst(a.ty, bits - 1);
                let shift = fx.b.binary(BinaryOp::Band, shift, modulus);
                let width = fx.b.iconst(a.ty, bits);
                let complement = fx.b.binary(BinaryOp::Isub, width, shift);
                let zero = fx.b.iconst(a.ty, 0);
                let is_zero = fx.b.icmp(IntCC::Eq, shift, zero);
                let result = if name == "simd_funnel_shl" {
                    let high = fx.b.binary(BinaryOp::Ishl, x, shift);
                    let low = fx.b.binary(BinaryOp::Ushr, y, complement);
                    let merged = fx.b.binary(BinaryOp::Bor, high, low);
                    fx.b.select(is_zero, x, merged)
                } else {
                    let low = fx.b.binary(BinaryOp::Ushr, y, shift);
                    let high = fx.b.binary(BinaryOp::Ishl, x, complement);
                    let merged = fx.b.binary(BinaryOp::Bor, high, low);
                    fx.b.select(is_zero, y, merged)
                };
                store_lane(fx, &out, index, result);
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
        "simd_masked_store" => {
            let mask = lanes_of(fx, values[0])?;
            let pointer = values[1].load_scalar(fx)?;
            let data = lanes_of(fx, values[2])?;
            if mask.count != data.count {
                return unsupported("simd_masked_store lane counts");
            }
            let scratch = fx.stack_slot(data.bytes, data.bytes)?;
            for index in 0..data.count {
                let flag = load_lane(fx, &mask, index);
                let zero = fx.b.iconst(mask.ty, 0);
                let active = fx.b.icmp(IntCC::Slt, flag, zero);
                let offset = fx.b.iconst(Type::Ptr, u128::from(index * data.bytes));
                let lane = fx.b.binary(BinaryOp::Iadd, pointer, offset);
                let addr = fx.b.select(active, lane, scratch);
                let value = load_lane(fx, &data, index);
                fx.b.store(MemFlags::aligned(1), value, addr, 0);
            }
            Ok(())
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

pub fn vector_abi_type(tcx: ty::TyCtxt<'_>, layout: TyAndLayout<'_>) -> R<Type> {
    match layout.size.bytes() {
        8 => Ok(Type::I64),
        16 if crate::place::is_simd128(tcx, layout) => Ok(Type::V128),
        16 => Ok(Type::I128),
        other => unsupported(format!("SIMD vector of {other} bytes at a call boundary")),
    }
}

pub fn vector_to_abi<'tcx>(fx: &mut FunctionCx<'_, 'tcx>, value: CValue<'tcx>) -> R<Value> {
    let ty = vector_abi_type(fx.tcx, value.layout)?;
    if let CValueInner::Val(scalar) = value.inner {
        return fx.convert(scalar, ty);
    }
    let (ptr, _) = value.force_stack(fx)?;
    Ok(fx.b.load(ty, MemFlags::aligned(1), ptr, 0))
}

pub fn vector_from_abi<'tcx>(fx: &mut FunctionCx<'_, 'tcx>, value: Value, layout: TyAndLayout<'tcx>) -> R<CValue<'tcx>> {
    if crate::place::is_simd128(fx.tcx, layout) {
        let value = fx.convert(value, Type::V128)?;
        return Ok(CValue::by_val(value, layout));
    }
    let slot = fx.stack_slot(layout.size.bytes(), layout.align.bytes())?;
    fx.b.store(MemFlags::aligned(1), value, slot, 0);
    Ok(CValue::by_ref(slot, layout))
}

fn vec_ptr<'tcx>(fx: &mut FunctionCx<'_, 'tcx>, value: CValue<'tcx>) -> R<Value> {
    let (ptr, _) = value.force_stack(fx)?;
    Ok(ptr)
}

fn ld(fx: &mut FunctionCx<'_, '_>, ptr: Value, ty: Type, offset: u64) -> Value {
    fx.b.load(ty, MemFlags::aligned(1), ptr, offset as i32)
}

fn st(fx: &mut FunctionCx<'_, '_>, ptr: Value, offset: u64, value: Value) {
    fx.b.store(MemFlags::aligned(1), value, ptr, offset as i32);
}

fn imm(fx: &mut FunctionCx<'_, '_>, ty: Type, value: u128) -> Value {
    fx.b.iconst(ty, value)
}

fn rotr32(fx: &mut FunctionCx<'_, '_>, x: Value, amount: u128) -> Value {
    let shift = imm(fx, Type::I32, amount);
    fx.b.binary(BinaryOp::Rotr, x, shift)
}

fn shr32(fx: &mut FunctionCx<'_, '_>, x: Value, amount: u128) -> Value {
    let shift = imm(fx, Type::I32, amount);
    fx.b.binary(BinaryOp::Ushr, x, shift)
}

fn xor3(fx: &mut FunctionCx<'_, '_>, a: Value, b: Value, c: Value) -> Value {
    let ab = fx.b.binary(BinaryOp::Bxor, a, b);
    fx.b.binary(BinaryOp::Bxor, ab, c)
}

fn sigma(fx: &mut FunctionCx<'_, '_>, x: Value, r1: u128, r2: u128, s: u128) -> Value {
    let a = rotr32(fx, x, r1);
    let b = rotr32(fx, x, r2);
    let c = shr32(fx, x, s);
    xor3(fx, a, b, c)
}

fn big_sigma(fx: &mut FunctionCx<'_, '_>, x: Value, r1: u128, r2: u128, r3: u128) -> Value {
    let a = rotr32(fx, x, r1);
    let b = rotr32(fx, x, r2);
    let c = rotr32(fx, x, r3);
    xor3(fx, a, b, c)
}

fn add(fx: &mut FunctionCx<'_, '_>, values: &[Value]) -> Value {
    let mut acc = values[0];
    for value in &values[1..] {
        acc = fx.b.binary(BinaryOp::Iadd, acc, *value);
    }
    acc
}

fn clmul64(fx: &mut FunctionCx<'_, '_>, a: Value, b: Value) -> Value {
    let a = fx.b.cast(CastOp::Zext, Type::I128, a);
    let mut acc = imm(fx, Type::I128, 0);
    for bit in 0..64u128 {
        let shift = imm(fx, Type::I64, bit);
        let shifted = fx.b.binary(BinaryOp::Ushr, b, shift);
        let one = imm(fx, Type::I64, 1);
        let set = fx.b.binary(BinaryOp::Band, shifted, one);
        let wide = fx.b.cast(CastOp::Zext, Type::I128, set);
        let mask = fx.b.unary(UnaryOp::Ineg, wide);
        let amount = imm(fx, Type::I128, bit);
        let term = fx.b.binary(BinaryOp::Ishl, a, amount);
        let term = fx.b.binary(BinaryOp::Band, term, mask);
        acc = fx.b.binary(BinaryOp::Bxor, acc, term);
    }
    acc
}

fn saturate(fx: &mut FunctionCx<'_, '_>, value: Value, min: i128, max: i128, from: Type, to: Type) -> R<Value> {
    let low = imm(fx, from, (min as u128) & from.mask());
    let high = imm(fx, from, (max as u128) & from.mask());
    let below = fx.b.icmp(IntCC::Slt, value, low);
    let clamped = fx.b.select(below, low, value);
    let above = fx.b.icmp(IntCC::Sgt, clamped, high);
    let clamped = fx.b.select(above, high, clamped);
    fx.convert_int(clamped, to, true)
}

pub fn lower_llvm_intrinsic<'tcx>(
    fx: &mut FunctionCx<'_, 'tcx>,
    name: &str,
    args: &[Spanned<Operand<'tcx>>],
    dest: CPlace<'tcx>,
) -> R<bool> {
    let mut values = Vec::with_capacity(args.len());
    for arg in args {
        values.push(fx.lower_operand(&arg.node)?);
    }
    if try_x86(fx, name, args, &values, dest)? {
        return Ok(true);
    }
    if crate::neon::lower_arm_intrinsic(fx, name, &values, dest)? {
        return Ok(true);
    }
    if name.starts_with(crate::neon::NEON_PREFIX) {
        return crate::neon::lower_neon(fx, name, &values, dest);
    }
    if crate::neon::lower_vector_float_to_int(fx, name, &values, dest)? {
        return Ok(true);
    }
    if dest.is_vars() && crate::place::is_simd128(fx.tcx, dest.layout) {
        let temp = CPlace::new_stack_slot(fx, dest.layout)?;
        if !lower_llvm_intrinsic_values(fx, name, values, temp)? {
            return Ok(false);
        }
        let value = temp.to_cvalue(fx)?;
        dest.write_cvalue(fx, value)?;
        return Ok(true);
    }
    lower_llvm_intrinsic_values(fx, name, values, dest)
}

fn lower_llvm_intrinsic_values<'tcx>(fx: &mut FunctionCx<'_, 'tcx>, name: &str, values: Vec<CValue<'tcx>>, dest: CPlace<'tcx>) -> R<bool> {
    match name {
        "llvm.x86.sse2.pause" | "llvm.aarch64.isb" | "llvm.x86.avx.vzeroupper" | "llvm.x86.avx.vzeroall" => Ok(true),
        "llvm.x86.xgetbv" => {
            let zero = imm(fx, Type::I64, 0);
            write_scalar(fx, dest, zero)?;
            Ok(true)
        }
        "llvm.x86.ssse3.pshuf.b.128" | "llvm.x86.avx2.pshuf.b" | "llvm.x86.avx512.pshuf.b.512" => {
            let bytes = values[0].layout.size.bytes();
            let a = vec_ptr(fx, values[0])?;
            let b = vec_ptr(fx, values[1])?;
            let (out, _) = dest.addr()?;
            for index in 0..bytes {
                let lane = index / 16 * 16;
                let control = ld(fx, b, Type::I8, index);
                let low = imm(fx, Type::I8, 0x0f);
                let selector = fx.b.binary(BinaryOp::Band, control, low);
                let selector = fx.convert_int(selector, Type::Ptr, false)?;
                let base = fx.ptr_offset(a, lane as i64);
                let addr = fx.b.binary(BinaryOp::Iadd, base, selector);
                let picked = ld(fx, addr, Type::I8, 0);
                let zero = imm(fx, Type::I8, 0);
                let negative = fx.b.icmp(IntCC::Slt, control, zero);
                let result = fx.b.select(negative, zero, picked);
                st(fx, out, index, result);
            }
            Ok(true)
        }
        "llvm.x86.sse2.packssdw.128"
        | "llvm.x86.avx2.packssdw"
        | "llvm.x86.sse2.packsswb.128"
        | "llvm.x86.avx2.packsswb"
        | "llvm.x86.sse2.packuswb.128"
        | "llvm.x86.avx2.packuswb"
        | "llvm.x86.sse41.packusdw"
        | "llvm.x86.avx2.packusdw"
        | "llvm.x86.avx512.packssdw.512"
        | "llvm.x86.avx512.packsswb.512"
        | "llvm.x86.avx512.packuswb.512"
        | "llvm.x86.avx512.packusdw.512" => {
            let (from, to, unsigned) = match name {
                "llvm.x86.sse2.packssdw.128" | "llvm.x86.avx2.packssdw" | "llvm.x86.avx512.packssdw.512" => (Type::I32, Type::I16, false),
                "llvm.x86.sse41.packusdw" | "llvm.x86.avx2.packusdw" | "llvm.x86.avx512.packusdw.512" => (Type::I32, Type::I16, true),
                "llvm.x86.sse2.packsswb.128" | "llvm.x86.avx2.packsswb" | "llvm.x86.avx512.packsswb.512" => (Type::I16, Type::I8, false),
                _ => (Type::I16, Type::I8, true),
            };
            let (min, max) = if unsigned {
                (0i128, to.mask() as i128)
            } else {
                (-((to.mask() >> 1) as i128) - 1, (to.mask() >> 1) as i128)
            };
            let bytes = values[0].layout.size.bytes();
            let a = vec_ptr(fx, values[0])?;
            let b = vec_ptr(fx, values[1])?;
            let (out, _) = dest.addr()?;
            let per_lane = 16 / u64::from(from.bytes());
            let mut position = 0u64;
            for lane in 0..bytes / 16 {
                for source in [a, b] {
                    for index in 0..per_lane {
                        let value = ld(fx, source, from, lane * 16 + index * u64::from(from.bytes()));
                        let packed = saturate(fx, value, min, max, from, to)?;
                        st(fx, out, position, packed);
                        position += u64::from(to.bytes());
                    }
                }
            }
            Ok(true)
        }
        "llvm.x86.sse2.psad.bw" | "llvm.x86.avx2.psad.bw" | "llvm.x86.avx512.psad.bw.512" => {
            let bytes = values[0].layout.size.bytes();
            let a = vec_ptr(fx, values[0])?;
            let b = vec_ptr(fx, values[1])?;
            let (out, _) = dest.addr()?;
            for group in 0..bytes / 8 {
                let mut sum = imm(fx, Type::I64, 0);
                for index in 0..8 {
                    let x = ld(fx, a, Type::I8, group * 8 + index);
                    let y = ld(fx, b, Type::I8, group * 8 + index);
                    let x = fx.convert_int(x, Type::I64, false)?;
                    let y = fx.convert_int(y, Type::I64, false)?;
                    let less = fx.b.icmp(IntCC::Ult, x, y);
                    let forward = fx.b.binary(BinaryOp::Isub, x, y);
                    let backward = fx.b.binary(BinaryOp::Isub, y, x);
                    let diff = fx.b.select(less, backward, forward);
                    sum = fx.b.binary(BinaryOp::Iadd, sum, diff);
                }
                st(fx, out, group * 8, sum);
            }
            Ok(true)
        }
        "llvm.x86.pclmulqdq" | "llvm.x86.pclmulqdq.256" | "llvm.x86.pclmulqdq.512" => {
            let selector = values[2].load_scalar(fx)?;
            let selector = fx.convert_int(selector, Type::I32, false)?;
            let low_bit = imm(fx, Type::I32, 0x01);
            let high_bit = imm(fx, Type::I32, 0x10);
            let pick_a = fx.b.binary(BinaryOp::Band, selector, low_bit);
            let pick_b = fx.b.binary(BinaryOp::Band, selector, high_bit);
            let bytes = values[0].layout.size.bytes();
            let a = vec_ptr(fx, values[0])?;
            let b = vec_ptr(fx, values[1])?;
            let (out, _) = dest.addr()?;
            for lane in 0..bytes / 16 {
                let a_low = ld(fx, a, Type::I64, lane * 16);
                let a_high = ld(fx, a, Type::I64, lane * 16 + 8);
                let x = fx.b.select(pick_a, a_high, a_low);
                let b_low = ld(fx, b, Type::I64, lane * 16);
                let b_high = ld(fx, b, Type::I64, lane * 16 + 8);
                let y = fx.b.select(pick_b, b_high, b_low);
                let product = clmul64(fx, x, y);
                st(fx, out, lane * 16, product);
            }
            Ok(true)
        }
        "llvm.x86.avx2.psrlv.d"
        | "llvm.x86.avx2.psrlv.d.256"
        | "llvm.x86.avx2.psrlv.q"
        | "llvm.x86.avx2.psrlv.q.256"
        | "llvm.x86.avx2.psllv.d"
        | "llvm.x86.avx2.psllv.d.256"
        | "llvm.x86.avx2.psllv.q"
        | "llvm.x86.avx2.psllv.q.256"
        | "llvm.x86.avx512.psrlv.d.512"
        | "llvm.x86.avx512.psrlv.q.512"
        | "llvm.x86.avx512.psllv.d.512"
        | "llvm.x86.avx512.psllv.q.512"
        | "llvm.x86.avx512.psrlv.w.128"
        | "llvm.x86.avx512.psrlv.w.256"
        | "llvm.x86.avx512.psrlv.w.512"
        | "llvm.x86.avx512.psllv.w.128"
        | "llvm.x86.avx512.psllv.w.256"
        | "llvm.x86.avx512.psllv.w.512" => {
            let ty = if name.contains("v.w") {
                Type::I16
            } else if name.contains("v.d") {
                Type::I32
            } else {
                Type::I64
            };
            let left = name.contains("psllv");
            let bytes = values[0].layout.size.bytes();
            let a = vec_ptr(fx, values[0])?;
            let b = vec_ptr(fx, values[1])?;
            let (out, _) = dest.addr()?;
            for index in 0..bytes / u64::from(ty.bytes()) {
                let offset = index * u64::from(ty.bytes());
                let x = ld(fx, a, ty, offset);
                let count = ld(fx, b, ty, offset);
                let shifted = fx.b.binary(if left { BinaryOp::Ishl } else { BinaryOp::Ushr }, x, count);
                let limit = imm(fx, ty, u128::from(ty.bits()));
                let in_range = fx.b.icmp(IntCC::Ult, count, limit);
                let zero = imm(fx, ty, 0);
                let result = fx.b.select(in_range, shifted, zero);
                st(fx, out, offset, result);
            }
            Ok(true)
        }
        "llvm.prefetch.p0" => Ok(true),
        "llvm.x86.avx512.pternlog.d.128"
        | "llvm.x86.avx512.pternlog.d.256"
        | "llvm.x86.avx512.pternlog.d.512"
        | "llvm.x86.avx512.pternlog.q.128"
        | "llvm.x86.avx512.pternlog.q.256"
        | "llvm.x86.avx512.pternlog.q.512" => {
            let table = values[3].load_scalar(fx)?;
            let table = fx.convert_int(table, Type::I64, false)?;
            let bytes = dest.layout.size.bytes();
            let a = vec_ptr(fx, values[0])?;
            let b = vec_ptr(fx, values[1])?;
            let c = vec_ptr(fx, values[2])?;
            let (out, _) = dest.addr()?;
            for chunk in 0..bytes / 8 {
                let x = ld(fx, a, Type::I64, chunk * 8);
                let y = ld(fx, b, Type::I64, chunk * 8);
                let z = ld(fx, c, Type::I64, chunk * 8);
                let inverted = [x, y, z].map(|value| fx.b.unary(UnaryOp::Bnot, value));
                let mut acc = imm(fx, Type::I64, 0);
                for minterm in 0..8u32 {
                    let pick = |bit: u32, plain: Value, flipped: Value| if minterm >> bit & 1 != 0 { plain } else { flipped };
                    let xy = fx.b.binary(BinaryOp::Band, pick(2, x, inverted[0]), pick(1, y, inverted[1]));
                    let term = fx.b.binary(BinaryOp::Band, xy, pick(0, z, inverted[2]));
                    let shift = imm(fx, Type::I64, u128::from(minterm));
                    let bit = fx.b.binary(BinaryOp::Ushr, table, shift);
                    let one = imm(fx, Type::I64, 1);
                    let bit = fx.b.binary(BinaryOp::Band, bit, one);
                    let mask = fx.b.unary(UnaryOp::Ineg, bit);
                    let term = fx.b.binary(BinaryOp::Band, term, mask);
                    acc = fx.b.binary(BinaryOp::Bor, acc, term);
                }
                st(fx, out, chunk * 8, acc);
            }
            Ok(true)
        }
        "llvm.x86.avx512.permvar.qi.128"
        | "llvm.x86.avx512.permvar.qi.256"
        | "llvm.x86.avx512.permvar.qi.512"
        | "llvm.x86.avx512.permvar.hi.128"
        | "llvm.x86.avx512.permvar.hi.256"
        | "llvm.x86.avx512.permvar.hi.512"
        | "llvm.x86.avx512.permvar.si.128"
        | "llvm.x86.avx512.permvar.si.256"
        | "llvm.x86.avx512.permvar.si.512"
        | "llvm.x86.avx512.permvar.sf.128"
        | "llvm.x86.avx512.permvar.sf.256"
        | "llvm.x86.avx512.permvar.sf.512"
        | "llvm.x86.avx512.permvar.di.128"
        | "llvm.x86.avx512.permvar.di.256"
        | "llvm.x86.avx512.permvar.di.512"
        | "llvm.x86.avx512.permvar.df.128"
        | "llvm.x86.avx512.permvar.df.256"
        | "llvm.x86.avx512.permvar.df.512"
        | "llvm.x86.avx512.vpermi2var.qi.128"
        | "llvm.x86.avx512.vpermi2var.qi.256"
        | "llvm.x86.avx512.vpermi2var.qi.512"
        | "llvm.x86.avx512.vpermi2var.hi.128"
        | "llvm.x86.avx512.vpermi2var.hi.256"
        | "llvm.x86.avx512.vpermi2var.hi.512"
        | "llvm.x86.avx512.vpermi2var.d.128"
        | "llvm.x86.avx512.vpermi2var.d.256"
        | "llvm.x86.avx512.vpermi2var.d.512"
        | "llvm.x86.avx512.vpermi2var.ps.128"
        | "llvm.x86.avx512.vpermi2var.ps.256"
        | "llvm.x86.avx512.vpermi2var.ps.512"
        | "llvm.x86.avx512.vpermi2var.q.128"
        | "llvm.x86.avx512.vpermi2var.q.256"
        | "llvm.x86.avx512.vpermi2var.q.512"
        | "llvm.x86.avx512.vpermi2var.pd.128"
        | "llvm.x86.avx512.vpermi2var.pd.256"
        | "llvm.x86.avx512.vpermi2var.pd.512" => {
            let two_tables = name.contains("vpermi2var");
            let lane_ty = if name.contains(".qi.") {
                Type::I8
            } else if name.contains(".hi.") {
                Type::I16
            } else if name.contains(".si.") || name.contains(".sf.") || name.contains(".d.") || name.contains(".ps.") {
                Type::I32
            } else {
                Type::I64
            };
            let lane_bytes = u64::from(lane_ty.bytes());
            let count = dest.layout.size.bytes() / lane_bytes;
            let a = vec_ptr(fx, values[0])?;
            let idx = vec_ptr(fx, values[1])?;
            let b = if two_tables { vec_ptr(fx, values[2])? } else { a };
            let (out, _) = dest.addr()?;
            let mut lanes = Vec::with_capacity(count as usize);
            let low_mask = imm(fx, lane_ty, u128::from(count - 1));
            let high_mask = imm(fx, lane_ty, u128::from(count));
            let scale = imm(fx, Type::Ptr, u128::from(lane_bytes));
            for index in 0..count {
                let selector = ld(fx, idx, lane_ty, index * lane_bytes);
                let low = fx.b.binary(BinaryOp::Band, selector, low_mask);
                let table = if two_tables {
                    let high = fx.b.binary(BinaryOp::Band, selector, high_mask);
                    fx.b.select(high, b, a)
                } else {
                    a
                };
                let low_ptr = fx.convert_int(low, Type::Ptr, false)?;
                let offset = if lane_bytes == 1 {
                    low_ptr
                } else {
                    fx.b.binary(BinaryOp::Imul, low_ptr, scale)
                };
                let addr = fx.b.binary(BinaryOp::Iadd, table, offset);
                lanes.push(ld(fx, addr, lane_ty, 0));
            }
            for (index, value) in lanes.into_iter().enumerate() {
                st(fx, out, index as u64 * lane_bytes, value);
            }
            Ok(true)
        }
        "llvm.x86.vgf2p8affineqb.128" | "llvm.x86.vgf2p8affineqb.256" | "llvm.x86.vgf2p8affineqb.512" => {
            let bytes = dest.layout.size.bytes();
            let blocks = bytes / 8;
            let a = vec_ptr(fx, values[0])?;
            let b = vec_ptr(fx, values[1])?;
            let imm_val = values[2].load_scalar(fx)?;
            let imm_byte = fx.convert_int(imm_val, Type::I8, false)?;
            let (out, _) = dest.addr()?;
            let one = imm(fx, Type::I8, 1);
            let two = imm(fx, Type::I8, 2);
            let four = imm(fx, Type::I8, 4);
            let mut results = Vec::with_capacity(bytes as usize);
            for block in 0..blocks {
                let base = block * 8;
                let mut rows = [one; 8];
                for bit in 0..8usize {
                    rows[bit] = ld(fx, b, Type::I8, base + (7 - bit) as u64);
                }
                for lane in 0..8u64 {
                    let x = ld(fx, a, Type::I8, base + lane);
                    let mut res = imm_byte;
                    for (bit, &row) in rows.iter().enumerate() {
                        let p = fx.b.binary(BinaryOp::Band, x, row);
                        let s4 = fx.b.binary(BinaryOp::Ushr, p, four);
                        let p = fx.b.binary(BinaryOp::Bxor, p, s4);
                        let s2 = fx.b.binary(BinaryOp::Ushr, p, two);
                        let p = fx.b.binary(BinaryOp::Bxor, p, s2);
                        let s1 = fx.b.binary(BinaryOp::Ushr, p, one);
                        let p = fx.b.binary(BinaryOp::Bxor, p, s1);
                        let p = fx.b.binary(BinaryOp::Band, p, one);
                        let term = if bit == 0 {
                            p
                        } else {
                            let sh = imm(fx, Type::I8, bit as u128);
                            fx.b.binary(BinaryOp::Ishl, p, sh)
                        };
                        res = fx.b.binary(BinaryOp::Bxor, res, term);
                    }
                    results.push(res);
                }
            }
            for (index, value) in results.into_iter().enumerate() {
                st(fx, out, index as u64, value);
            }
            Ok(true)
        }
        "llvm.x86.avx512.mask.compress.w.512" => {
            let a = vec_ptr(fx, values[0])?;
            let src = vec_ptr(fx, values[1])?;
            let mask = values[2].load_scalar(fx)?;
            let mask = fx.convert_int(mask, Type::I64, false)?;
            let (out, _) = dest.addr()?;
            let data: Vec<Value> = (0..32).map(|index| ld(fx, a, Type::I16, index * 2)).collect();
            let fill: Vec<Value> = (0..32).map(|index| ld(fx, src, Type::I16, index * 2)).collect();
            for (index, value) in fill.into_iter().enumerate() {
                st(fx, out, index as u64 * 2, value);
            }
            let mut position = imm(fx, Type::Ptr, 0);
            for (index, value) in data.into_iter().enumerate() {
                let shift = imm(fx, Type::I64, index as u128);
                let bit = fx.b.binary(BinaryOp::Ushr, mask, shift);
                let one = imm(fx, Type::I64, 1);
                let bit = fx.b.binary(BinaryOp::Band, bit, one);
                let two = imm(fx, Type::Ptr, 2);
                let offset = fx.b.binary(BinaryOp::Imul, position, two);
                let addr = fx.b.binary(BinaryOp::Iadd, out, offset);
                let current = ld(fx, addr, Type::I16, 0);
                let chosen = fx.b.select(bit, value, current);
                st(fx, addr, 0, chosen);
                let step = fx.convert_int(bit, Type::Ptr, false)?;
                position = fx.b.binary(BinaryOp::Iadd, position, step);
            }
            Ok(true)
        }
        "llvm.x86.avx2.gather.q.q" | "llvm.x86.avx2.gather.q.q.256" => {
            let src = vec_ptr(fx, values[0])?;
            let base = values[1].load_scalar(fx)?;
            let offsets = vec_ptr(fx, values[2])?;
            let mask = vec_ptr(fx, values[3])?;
            let scale = values[4].load_scalar(fx)?;
            let scale = fx.convert_int(scale, Type::I64, true)?;
            let (out, _) = dest.addr()?;
            let mut lanes = Vec::with_capacity(4);
            for index in 0..dest.layout.size.bytes() / 8 {
                let offset = ld(fx, offsets, Type::I64, index * 8);
                let scaled = fx.b.binary(BinaryOp::Imul, offset, scale);
                let scaled = fx.convert_int(scaled, Type::Ptr, false)?;
                let gathered = fx.b.binary(BinaryOp::Iadd, base, scaled);
                let fallback_offset = imm(fx, Type::Ptr, u128::from(index * 8));
                let fallback = fx.b.binary(BinaryOp::Iadd, src, fallback_offset);
                let flag = ld(fx, mask, Type::I64, index * 8);
                let zero = imm(fx, Type::I64, 0);
                let active = fx.b.icmp(IntCC::Slt, flag, zero);
                let addr = fx.b.select(active, gathered, fallback);
                lanes.push(ld(fx, addr, Type::I64, 0));
            }
            for (index, value) in lanes.into_iter().enumerate() {
                st(fx, out, index as u64 * 8, value);
            }
            Ok(true)
        }
        "llvm.x86.avx.ldu.dq.256" | "llvm.x86.sse3.ldu.dq" => {
            let pointer = values[0].load_scalar(fx)?;
            let (out, _) = dest.addr()?;
            let size = fx.b.iconst(Type::Ptr, u128::from(dest.layout.size.bytes()));
            fx.b.memcpy(out, pointer, size);
            Ok(true)
        }
        "llvm.x86.sse2.pmadd.wd" | "llvm.x86.avx2.pmadd.wd" | "llvm.x86.avx512.pmaddw.d.512" => {
            let bytes = values[0].layout.size.bytes();
            let a = vec_ptr(fx, values[0])?;
            let b = vec_ptr(fx, values[1])?;
            let (out, _) = dest.addr()?;
            for pair in 0..bytes / 4 {
                let mut sum = imm(fx, Type::I32, 0);
                for half in 0..2 {
                    let x = ld(fx, a, Type::I16, pair * 4 + half * 2);
                    let y = ld(fx, b, Type::I16, pair * 4 + half * 2);
                    let x = fx.convert_int(x, Type::I32, true)?;
                    let y = fx.convert_int(y, Type::I32, true)?;
                    let product = fx.b.binary(BinaryOp::Imul, x, y);
                    sum = fx.b.binary(BinaryOp::Iadd, sum, product);
                }
                st(fx, out, pair * 4, sum);
            }
            Ok(true)
        }
        "llvm.x86.rdtsc" => {
            let slot = fx.stack_slot(16, 8)?;
            let clock = fx.mcx.lib_func("clock_gettime", &[Type::I32, Type::Ptr], &[Type::I32])?;
            let monotonic = imm(fx, Type::I32, 1);
            fx.b.call(clock, &[monotonic, slot], &[Type::I32]);
            let seconds = ld(fx, slot, Type::I64, 0);
            let nanos = ld(fx, slot, Type::I64, 8);
            let billion = imm(fx, Type::I64, 1_000_000_000);
            let scaled = fx.b.binary(BinaryOp::Imul, seconds, billion);
            let ticks = fx.b.binary(BinaryOp::Iadd, scaled, nanos);
            write_scalar(fx, dest, ticks)?;
            Ok(true)
        }
        "llvm.x86.sse2.pmulhu.w"
        | "llvm.x86.avx2.pmulhu.w"
        | "llvm.x86.avx512.pmulhu.w.512"
        | "llvm.x86.sse2.pmulh.w"
        | "llvm.x86.avx2.pmulh.w"
        | "llvm.x86.avx512.pmulh.w.512" => {
            let signed = !name.contains("pmulhu");
            let bytes = values[0].layout.size.bytes();
            let a = vec_ptr(fx, values[0])?;
            let b = vec_ptr(fx, values[1])?;
            let (out, _) = dest.addr()?;
            for index in 0..bytes / 2 {
                let x = ld(fx, a, Type::I16, index * 2);
                let y = ld(fx, b, Type::I16, index * 2);
                let x = fx.convert_int(x, Type::I32, signed)?;
                let y = fx.convert_int(y, Type::I32, signed)?;
                let product = fx.b.binary(BinaryOp::Imul, x, y);
                let sixteen = imm(fx, Type::I32, 16);
                let high = fx.b.binary(BinaryOp::Ushr, product, sixteen);
                let high = fx.convert_int(high, Type::I16, false)?;
                st(fx, out, index * 2, high);
            }
            Ok(true)
        }
        "llvm.x86.avx2.permd" | "llvm.x86.avx2.permps" => {
            let a = vec_ptr(fx, values[0])?;
            let b = vec_ptr(fx, values[1])?;
            let (out, _) = dest.addr()?;
            for index in 0..8 {
                let selector = ld(fx, b, Type::I32, index * 4);
                let seven = imm(fx, Type::I32, 7);
                let lane = fx.b.binary(BinaryOp::Band, selector, seven);
                let four = imm(fx, Type::I32, 4);
                let offset = fx.b.binary(BinaryOp::Imul, lane, four);
                let offset = fx.convert_int(offset, Type::Ptr, false)?;
                let addr = fx.b.binary(BinaryOp::Iadd, a, offset);
                let value = ld(fx, addr, Type::I32, 0);
                st(fx, out, index * 4, value);
            }
            Ok(true)
        }
        "llvm.x86.avx.cmp.ps.256" | "llvm.x86.avx.cmp.pd.256" | "llvm.x86.sse.cmp.ps" | "llvm.x86.sse2.cmp.pd" => {
            let ty = if name.contains(".ps") { Type::F32 } else { Type::F64 };
            let int = if ty == Type::F32 { Type::I32 } else { Type::I64 };
            let lane = u64::from(ty.bytes());
            let bytes = values[0].layout.size.bytes();
            let a = vec_ptr(fx, values[0])?;
            let b = vec_ptr(fx, values[1])?;
            let predicate = values[2].load_scalar(fx)?;
            let predicate = fx.convert_int(predicate, Type::I32, false)?;
            let fifteen = imm(fx, Type::I32, 15);
            let predicate = fx.b.binary(BinaryOp::Band, predicate, fifteen);
            let (out, _) = dest.addr()?;
            let conditions: [Option<FloatCC>; 16] = [
                Some(FloatCC::Oeq),
                Some(FloatCC::Olt),
                Some(FloatCC::Ole),
                Some(FloatCC::Uno),
                Some(FloatCC::Une),
                Some(FloatCC::Uge),
                Some(FloatCC::Ugt),
                Some(FloatCC::Ord),
                Some(FloatCC::Ueq),
                Some(FloatCC::Ult),
                Some(FloatCC::Ule),
                None,
                Some(FloatCC::One),
                Some(FloatCC::Oge),
                Some(FloatCC::Ogt),
                None,
            ];
            for index in 0..bytes / lane {
                let x = ld(fx, a, ty, index * lane);
                let y = ld(fx, b, ty, index * lane);
                let mut result = imm(fx, Type::I8, 0);
                for (code, condition) in conditions.iter().enumerate() {
                    let flag = match condition {
                        Some(cc) => fx.b.fcmp(*cc, x, y),
                        None => imm(fx, Type::I8, if code == 15 { 1 } else { 0 }),
                    };
                    let code_value = imm(fx, Type::I32, code as u128);
                    let selected = fx.b.icmp(IntCC::Eq, predicate, code_value);
                    result = fx.b.select(selected, flag, result);
                }
                let wide = fx.convert_int(result, int, false)?;
                let mask = fx.b.unary(UnaryOp::Ineg, wide);
                st(fx, out, index * lane, mask);
            }
            Ok(true)
        }
        "llvm.x86.avx2.pmadd.ub.sw" | "llvm.x86.ssse3.pmadd.ub.sw.128" | "llvm.x86.avx512.pmaddubs.w.512" => {
            let bytes = values[0].layout.size.bytes();
            let a = vec_ptr(fx, values[0])?;
            let b = vec_ptr(fx, values[1])?;
            let (out, _) = dest.addr()?;
            for pair in 0..bytes / 2 {
                let mut sum = imm(fx, Type::I32, 0);
                for half in 0..2 {
                    let x = ld(fx, a, Type::I8, pair * 2 + half);
                    let y = ld(fx, b, Type::I8, pair * 2 + half);
                    let x = fx.convert_int(x, Type::I32, false)?;
                    let y = fx.convert_int(y, Type::I32, true)?;
                    let product = fx.b.binary(BinaryOp::Imul, x, y);
                    sum = fx.b.binary(BinaryOp::Iadd, sum, product);
                }
                let clamped = saturate(fx, sum, -32768, 32767, Type::I32, Type::I16)?;
                st(fx, out, pair * 2, clamped);
            }
            Ok(true)
        }
        "llvm.x86.sse2.pavg.b"
        | "llvm.x86.avx2.pavg.b"
        | "llvm.x86.avx512.pavg.b.512"
        | "llvm.x86.sse2.pavg.w"
        | "llvm.x86.avx2.pavg.w"
        | "llvm.x86.avx512.pavg.w.512" => {
            let ty = if name.contains("pavg.b") { Type::I8 } else { Type::I16 };
            let step = u64::from(ty.bytes());
            let bytes = values[0].layout.size.bytes();
            let a = vec_ptr(fx, values[0])?;
            let b = vec_ptr(fx, values[1])?;
            let (out, _) = dest.addr()?;
            for index in 0..bytes / step {
                let x = ld(fx, a, ty, index * step);
                let y = ld(fx, b, ty, index * step);
                let x = fx.convert_int(x, Type::I32, false)?;
                let y = fx.convert_int(y, Type::I32, false)?;
                let one = imm(fx, Type::I32, 1);
                let sum = add(fx, &[x, y, one]);
                let half = fx.b.binary(BinaryOp::Ushr, sum, one);
                let half = fx.convert_int(half, ty, false)?;
                st(fx, out, index * step, half);
            }
            Ok(true)
        }
        "llvm.x86.addcarry.32" | "llvm.x86.addcarry.64" | "llvm.x86.subborrow.32" | "llvm.x86.subborrow.64" => {
            let ty = if name.ends_with("64") { Type::I64 } else { Type::I32 };
            let carry_in = values[0].load_scalar(fx)?;
            let a = values[1].load_scalar(fx)?;
            let b = values[2].load_scalar(fx)?;
            let zero = imm(fx, Type::I8, 0);
            let carry_in = fx.b.icmp(IntCC::Ne, carry_in, zero);
            let carry_in = fx.convert_int(carry_in, Type::I128, false)?;
            let a = fx.convert_int(a, Type::I128, false)?;
            let b = fx.convert_int(b, Type::I128, false)?;
            let wide = if name.contains("addcarry") {
                let sum = fx.b.binary(BinaryOp::Iadd, a, b);
                fx.b.binary(BinaryOp::Iadd, sum, carry_in)
            } else {
                let difference = fx.b.binary(BinaryOp::Isub, a, b);
                fx.b.binary(BinaryOp::Isub, difference, carry_in)
            };
            let result = fx.convert_int(wide, ty, false)?;
            let shift = imm(fx, Type::I128, u128::from(ty.bits()));
            let high = fx.b.binary(BinaryOp::Ushr, wide, shift);
            let one = imm(fx, Type::I128, 1);
            let carry = fx.b.binary(BinaryOp::Band, high, one);
            let carry = fx.convert_int(carry, Type::I8, false)?;
            let carry_place = dest.place_field(fx, rustc_abi::FieldIdx::from_u32(0))?;
            let result_place = dest.place_field(fx, rustc_abi::FieldIdx::from_u32(1))?;
            carry_place.write_cvalue(fx, CValue::by_val(carry, carry_place.layout))?;
            result_place.write_cvalue(fx, CValue::by_val(result, result_place.layout))?;
            Ok(true)
        }
        "llvm.x86.rdtscp" => {
            let slot = fx.stack_slot(16, 8)?;
            let clock = fx.mcx.lib_func("clock_gettime", &[Type::I32, Type::Ptr], &[Type::I32])?;
            let monotonic = imm(fx, Type::I32, 1);
            fx.b.call(clock, &[monotonic, slot], &[Type::I32]);
            let seconds = ld(fx, slot, Type::I64, 0);
            let nanos = ld(fx, slot, Type::I64, 8);
            let billion = imm(fx, Type::I64, 1_000_000_000);
            let scaled = fx.b.binary(BinaryOp::Imul, seconds, billion);
            let ticks = fx.b.binary(BinaryOp::Iadd, scaled, nanos);
            let tsc = dest.place_field(fx, rustc_abi::FieldIdx::from_u32(0))?;
            let aux = dest.place_field(fx, rustc_abi::FieldIdx::from_u32(1))?;
            let ticks = fx.convert_int_or_bits(ticks, operand_scalar(fx, tsc.layout)?)?;
            tsc.write_cvalue(fx, CValue::by_val(ticks, tsc.layout))?;
            let zero = imm(fx, operand_scalar(fx, aux.layout)?, 0);
            aux.write_cvalue(fx, CValue::by_val(zero, aux.layout))?;
            Ok(true)
        }
        "llvm.x86.sha1msg1" => {
            let a = vec_ptr(fx, values[0])?;
            let b = vec_ptr(fx, values[1])?;
            let (out, _) = dest.addr()?;
            let w0 = ld(fx, a, Type::I32, 12);
            let w1 = ld(fx, a, Type::I32, 8);
            let w2 = ld(fx, a, Type::I32, 4);
            let w3 = ld(fx, a, Type::I32, 0);
            let w4 = ld(fx, b, Type::I32, 12);
            let w5 = ld(fx, b, Type::I32, 8);
            for (lane, (x, y)) in [(w5, w3), (w4, w2), (w3, w1), (w2, w0)].into_iter().enumerate() {
                let value = fx.b.binary(BinaryOp::Bxor, x, y);
                st(fx, out, lane as u64 * 4, value);
            }
            Ok(true)
        }
        "llvm.x86.sha1msg2" => {
            let a = vec_ptr(fx, values[0])?;
            let b = vec_ptr(fx, values[1])?;
            let (out, _) = dest.addr()?;
            let w13 = ld(fx, b, Type::I32, 8);
            let w14 = ld(fx, b, Type::I32, 4);
            let w15 = ld(fx, b, Type::I32, 0);
            let rol1 = |fx: &mut FunctionCx<'_, 'tcx>, x: Value, y: Value| {
                let mixed = fx.b.binary(BinaryOp::Bxor, x, y);
                let one = imm(fx, Type::I32, 1);
                fx.b.binary(BinaryOp::Rotl, mixed, one)
            };
            let a3 = ld(fx, a, Type::I32, 12);
            let a2 = ld(fx, a, Type::I32, 8);
            let a1 = ld(fx, a, Type::I32, 4);
            let a0 = ld(fx, a, Type::I32, 0);
            let w16 = rol1(fx, a3, w13);
            let w17 = rol1(fx, a2, w14);
            let w18 = rol1(fx, a1, w15);
            let w19 = rol1(fx, a0, w16);
            for (lane, value) in [w19, w18, w17, w16].into_iter().enumerate() {
                st(fx, out, lane as u64 * 4, value);
            }
            Ok(true)
        }
        "llvm.x86.sha1nexte" => {
            let a = vec_ptr(fx, values[0])?;
            let b = vec_ptr(fx, values[1])?;
            let (out, _) = dest.addr()?;
            let a3 = ld(fx, a, Type::I32, 12);
            let thirty = imm(fx, Type::I32, 30);
            let rotated = fx.b.binary(BinaryOp::Rotl, a3, thirty);
            for lane in 0..4u64 {
                let value = ld(fx, b, Type::I32, lane * 4);
                let value = if lane == 3 {
                    fx.b.binary(BinaryOp::Iadd, value, rotated)
                } else {
                    value
                };
                st(fx, out, lane * 4, value);
            }
            Ok(true)
        }
        "llvm.x86.sha1rnds4" => {
            let abcd = vec_ptr(fx, values[0])?;
            let we = vec_ptr(fx, values[1])?;
            let selector = values[2].load_scalar(fx)?;
            let selector = fx.convert_int(selector, Type::I32, false)?;
            let three = imm(fx, Type::I32, 3);
            let selector = fx.b.binary(BinaryOp::Band, selector, three);
            let (out, _) = dest.addr()?;
            let mut a = ld(fx, abcd, Type::I32, 12);
            let mut b = ld(fx, abcd, Type::I32, 8);
            let mut c = ld(fx, abcd, Type::I32, 4);
            let mut d = ld(fx, abcd, Type::I32, 0);
            let mut e: Option<Value> = None;
            let words: Vec<Value> = [12u64, 8, 4, 0].iter().map(|offset| ld(fx, we, Type::I32, *offset)).collect();
            let constants = [0x5a82_7999u128, 0x6ed9_eba1, 0x8f1b_bcdc, 0xca62_c1d6];
            let mut k = imm(fx, Type::I32, constants[0]);
            for (index, constant) in constants.iter().enumerate().skip(1) {
                let value = imm(fx, Type::I32, *constant);
                let code = imm(fx, Type::I32, index as u128);
                let pick = fx.b.icmp(IntCC::Eq, selector, code);
                k = fx.b.select(pick, value, k);
            }
            for word in words {
                let bc = fx.b.binary(BinaryOp::Band, b, c);
                let not_b = fx.b.unary(UnaryOp::Bnot, b);
                let nbd = fx.b.binary(BinaryOp::Band, not_b, d);
                let choose = fx.b.binary(BinaryOp::Bxor, bc, nbd);
                let parity = xor3(fx, b, c, d);
                let bd = fx.b.binary(BinaryOp::Band, b, d);
                let cd = fx.b.binary(BinaryOp::Band, c, d);
                let majority = xor3(fx, bc, bd, cd);
                let mut f = choose;
                for (code, candidate) in [(1u128, parity), (2, majority), (3, parity)] {
                    let code = imm(fx, Type::I32, code);
                    let pick = fx.b.icmp(IntCC::Eq, selector, code);
                    f = fx.b.select(pick, candidate, f);
                }
                let five = imm(fx, Type::I32, 5);
                let rotated = fx.b.binary(BinaryOp::Rotl, a, five);
                let mut terms = vec![f, rotated, word, k];
                if let Some(e) = e {
                    terms.push(e);
                }
                let next_a = add(fx, &terms);
                let thirty = imm(fx, Type::I32, 30);
                let next_c = fx.b.binary(BinaryOp::Rotl, b, thirty);
                e = Some(d);
                d = c;
                c = next_c;
                b = a;
                a = next_a;
            }
            st(fx, out, 12, a);
            st(fx, out, 8, b);
            st(fx, out, 4, c);
            st(fx, out, 0, d);
            Ok(true)
        }
        "llvm.x86.avx.cvtt.ps2dq.256" | "llvm.x86.sse2.cvttps2dq" | "llvm.x86.avx.cvt.ps2dq.256" | "llvm.x86.sse2.cvtps2dq" => {
            let truncate = name.contains("cvtt");
            let bytes = values[0].layout.size.bytes();
            let a = vec_ptr(fx, values[0])?;
            let (out, _) = dest.addr()?;
            for index in 0..bytes / 4 {
                let x = ld(fx, a, Type::F32, index * 4);
                let x = if truncate { x } else { fx.b.unary(UnaryOp::Nearest, x) };
                let wide = fx.b.cast(CastOp::Fpromote, Type::F64, x);
                let low = fx.b.fconst(Type::F64, (-2147483648.0f64).to_bits());
                let high = fx.b.fconst(Type::F64, 2147483648.0f64.to_bits());
                let below = fx.b.fcmp(FloatCC::Uge, wide, low);
                let above = fx.b.fcmp(FloatCC::Olt, wide, high);
                let in_range = fx.b.binary(BinaryOp::Band, below, above);
                let ordered = fx.b.fcmp(FloatCC::Ord, wide, wide);
                let valid = fx.b.binary(BinaryOp::Band, in_range, ordered);
                let converted = fx.b.cast(CastOp::FtoSSat, Type::I32, x);
                let indefinite = imm(fx, Type::I32, 0x8000_0000);
                let result = fx.b.select(valid, converted, indefinite);
                st(fx, out, index * 4, result);
            }
            Ok(true)
        }
        "llvm.x86.sha256msg1" => {
            let a = vec_ptr(fx, values[0])?;
            let b = vec_ptr(fx, values[1])?;
            let (out, _) = dest.addr()?;
            let w: Vec<Value> = (0..4).map(|index| ld(fx, a, Type::I32, index * 4)).collect();
            let w4 = ld(fx, b, Type::I32, 0);
            let next = [w[1], w[2], w[3], w4];
            for index in 0..4 {
                let s = sigma(fx, next[index], 7, 18, 3);
                let sum = add(fx, &[w[index], s]);
                st(fx, out, index as u64 * 4, sum);
            }
            Ok(true)
        }
        "llvm.x86.sha256msg2" => {
            let a = vec_ptr(fx, values[0])?;
            let b = vec_ptr(fx, values[1])?;
            let (out, _) = dest.addr()?;
            let w14 = ld(fx, b, Type::I32, 8);
            let w15 = ld(fx, b, Type::I32, 12);
            let a0 = ld(fx, a, Type::I32, 0);
            let a1 = ld(fx, a, Type::I32, 4);
            let a2 = ld(fx, a, Type::I32, 8);
            let a3 = ld(fx, a, Type::I32, 12);
            let s14 = sigma(fx, w14, 17, 19, 10);
            let w16 = add(fx, &[a0, s14]);
            let s15 = sigma(fx, w15, 17, 19, 10);
            let w17 = add(fx, &[a1, s15]);
            let s16 = sigma(fx, w16, 17, 19, 10);
            let w18 = add(fx, &[a2, s16]);
            let s17 = sigma(fx, w17, 17, 19, 10);
            let w19 = add(fx, &[a3, s17]);
            for (index, value) in [w16, w17, w18, w19].into_iter().enumerate() {
                st(fx, out, index as u64 * 4, value);
            }
            Ok(true)
        }
        "llvm.x86.sha256rnds2" => {
            let cdgh = vec_ptr(fx, values[0])?;
            let abef = vec_ptr(fx, values[1])?;
            let wk = vec_ptr(fx, values[2])?;
            let (out, _) = dest.addr()?;
            let mut a = ld(fx, abef, Type::I32, 12);
            let mut b = ld(fx, abef, Type::I32, 8);
            let mut c = ld(fx, cdgh, Type::I32, 12);
            let mut d = ld(fx, cdgh, Type::I32, 8);
            let mut e = ld(fx, abef, Type::I32, 4);
            let mut f = ld(fx, abef, Type::I32, 0);
            let mut g = ld(fx, cdgh, Type::I32, 4);
            let mut h = ld(fx, cdgh, Type::I32, 0);
            for round in 0..2u64 {
                let k = ld(fx, wk, Type::I32, round * 4);
                let ef = fx.b.binary(BinaryOp::Band, e, f);
                let not_e = fx.b.unary(UnaryOp::Bnot, e);
                let neg = fx.b.binary(BinaryOp::Band, not_e, g);
                let ch = fx.b.binary(BinaryOp::Bxor, ef, neg);
                let ab = fx.b.binary(BinaryOp::Band, a, b);
                let ac = fx.b.binary(BinaryOp::Band, a, c);
                let bc = fx.b.binary(BinaryOp::Band, b, c);
                let maj = xor3(fx, ab, ac, bc);
                let s1 = big_sigma(fx, e, 6, 11, 25);
                let s0 = big_sigma(fx, a, 2, 13, 22);
                let t = add(fx, &[ch, s1, k, h]);
                let new_a = add(fx, &[t, maj, s0]);
                let new_e = add(fx, &[t, d]);
                h = g;
                g = f;
                f = e;
                e = new_e;
                d = c;
                c = b;
                b = a;
                a = new_a;
            }
            st(fx, out, 12, a);
            st(fx, out, 8, b);
            st(fx, out, 4, e);
            st(fx, out, 0, f);
            Ok(true)
        }
        "llvm.x86.sse42.crc32.32.8" | "llvm.x86.sse42.crc32.32.16" | "llvm.x86.sse42.crc32.32.32" | "llvm.x86.sse42.crc32.64.64" => {
            let Some((_, _, bits)) = x86_crc32_op(name) else {
                return Ok(false);
            };
            let crc = values[0].load_scalar(fx)?;
            let mut crc = fx.convert_int(crc, Type::I32, false)?;
            let data = values[1].load_scalar(fx)?;
            let mut data = fx.convert_int(data, Type::I64, false)?;
            let poly = imm(fx, Type::I32, 0x82f6_3b78);
            let zero = imm(fx, Type::I32, 0);
            let one32 = imm(fx, Type::I32, 1);
            let one64 = imm(fx, Type::I64, 1);
            for _ in 0..bits {
                let data_lo = fx.b.cast(CastOp::Trunc, Type::I32, data);
                let xor = fx.b.binary(BinaryOp::Bxor, crc, data_lo);
                let lsb = fx.b.binary(BinaryOp::Band, xor, one32);
                let mask = fx.b.binary(BinaryOp::Isub, zero, lsb);
                let term = fx.b.binary(BinaryOp::Band, mask, poly);
                let shifted = fx.b.binary(BinaryOp::Ushr, crc, one32);
                crc = fx.b.binary(BinaryOp::Bxor, shifted, term);
                data = fx.b.binary(BinaryOp::Ushr, data, one64);
            }
            write_scalar(fx, dest, crc)?;
            Ok(true)
        }
        "llvm.x86.avx512.vpmadd52l.uq.128"
        | "llvm.x86.avx512.vpmadd52l.uq.256"
        | "llvm.x86.avx512.vpmadd52l.uq.512"
        | "llvm.x86.avx512.vpmadd52h.uq.128"
        | "llvm.x86.avx512.vpmadd52h.uq.256"
        | "llvm.x86.avx512.vpmadd52h.uq.512" => {
            let high = name.contains("vpmadd52h");
            let lanes = values[0].layout.size.bytes() / 8;
            let acc_ptr = vec_ptr(fx, values[0])?;
            let a_ptr = vec_ptr(fx, values[1])?;
            let b_ptr = vec_ptr(fx, values[2])?;
            let (out, _) = dest.addr()?;
            let mask52 = imm(fx, Type::I64, 0x000f_ffff_ffff_ffff);
            let shift52 = imm(fx, Type::I128, 52);
            for index in 0..lanes {
                let offset = index * 8;
                let acc = ld(fx, acc_ptr, Type::I64, offset);
                let a = ld(fx, a_ptr, Type::I64, offset);
                let b = ld(fx, b_ptr, Type::I64, offset);
                let a = fx.b.binary(BinaryOp::Band, a, mask52);
                let b = fx.b.binary(BinaryOp::Band, b, mask52);
                let a128 = fx.b.cast(CastOp::Zext, Type::I128, a);
                let b128 = fx.b.cast(CastOp::Zext, Type::I128, b);
                let prod = fx.b.binary(BinaryOp::Imul, a128, b128);
                let term = if high {
                    let hi = fx.b.binary(BinaryOp::Ushr, prod, shift52);
                    fx.b.cast(CastOp::Trunc, Type::I64, hi)
                } else {
                    let lo = fx.b.cast(CastOp::Trunc, Type::I64, prod);
                    fx.b.binary(BinaryOp::Band, lo, mask52)
                };
                let sum = fx.b.binary(BinaryOp::Iadd, acc, term);
                st(fx, out, offset, sum);
            }
            Ok(true)
        }
        "llvm.x86.sse41.ptestz"
        | "llvm.x86.sse41.ptestc"
        | "llvm.x86.sse41.ptestnzc"
        | "llvm.x86.avx.ptestz.256"
        | "llvm.x86.avx.ptestc.256"
        | "llvm.x86.avx.ptestnzc.256" => {
            let lanes = values[0].layout.size.bytes() / 8;
            let a_ptr = vec_ptr(fx, values[0])?;
            let b_ptr = vec_ptr(fx, values[1])?;
            let zero64 = imm(fx, Type::I64, 0);
            let mut and_or = zero64;
            let mut andn_or = zero64;
            for index in 0..lanes {
                let offset = index * 8;
                let a = ld(fx, a_ptr, Type::I64, offset);
                let b = ld(fx, b_ptr, Type::I64, offset);
                let ab = fx.b.binary(BinaryOp::Band, a, b);
                and_or = fx.b.binary(BinaryOp::Bor, and_or, ab);
                let not_a = fx.b.unary(UnaryOp::Bnot, a);
                let nab = fx.b.binary(BinaryOp::Band, not_a, b);
                andn_or = fx.b.binary(BinaryOp::Bor, andn_or, nab);
            }
            let flag = if name.contains("ptestnzc") {
                let nz = fx.b.icmp(IntCC::Ne, and_or, zero64);
                let nc = fx.b.icmp(IntCC::Ne, andn_or, zero64);
                fx.b.binary(BinaryOp::Band, nz, nc)
            } else if name.contains("ptestc") {
                fx.b.icmp(IntCC::Eq, andn_or, zero64)
            } else {
                fx.b.icmp(IntCC::Eq, and_or, zero64)
            };
            let result = fx.b.cast(CastOp::Zext, Type::I32, flag);
            write_scalar(fx, dest, result)?;
            Ok(true)
        }
        _ => Ok(false),
    }
}

fn x86_crc32_op(name: &str) -> Option<(X86Op, Type, u32)> {
    Some(match name {
        "llvm.x86.sse42.crc32.32.8" => (X86Op::Crc32U8, Type::I8, 8),
        "llvm.x86.sse42.crc32.32.16" => (X86Op::Crc32U16, Type::I16, 16),
        "llvm.x86.sse42.crc32.32.32" => (X86Op::Crc32U32, Type::I32, 32),
        "llvm.x86.sse42.crc32.64.64" => (X86Op::Crc32U64, Type::I64, 64),
        _ => return None,
    })
}

fn operand_scalar<'tcx>(fx: &FunctionCx<'_, 'tcx>, layout: rustc_middle::ty::layout::TyAndLayout<'tcx>) -> R<Type> {
    let BackendRepr::Scalar(scalar) = layout.backend_repr else {
        return unsupported(format!("non-scalar intrinsic result field {}", layout.ty));
    };
    crate::module::scalar_type(fx.tcx, scalar)
}

fn vlanes_for<'tcx>(fx: &FunctionCx<'_, 'tcx>, ty: Ty<'tcx>) -> Option<VLanes> {
    if !ty.is_simd() {
        return None;
    }
    let (count, elem) = ty.simd_size_and_type(fx.tcx);
    let BackendRepr::Scalar(scalar) = fx.layout_of(elem).backend_repr else {
        return None;
    };
    let lane = crate::module::scalar_type(fx.tcx, scalar).ok()?;
    match (lane, count) {
        (Type::I8, 16) => Some(VLanes::I8x16),
        (Type::I16, 8) => Some(VLanes::I16x8),
        (Type::I32, 4) => Some(VLanes::I32x4),
        (Type::I64, 2) | (Type::Ptr, 2) => Some(VLanes::I64x2),
        (Type::F32, 4) => Some(VLanes::F32x4),
        (Type::F64, 2) => Some(VLanes::F64x2),
        _ => None,
    }
}

pub(crate) fn v128<'tcx>(fx: &mut FunctionCx<'_, 'tcx>, value: CValue<'tcx>) -> R<Value> {
    let scalar = value.load_scalar(fx)?;
    fx.convert(scalar, Type::V128)
}

fn vsplat_int(fx: &mut FunctionCx<'_, '_>, lanes: VLanes, imm: u128) -> Value {
    let lane = lanes.lane();
    let value = fx.b.iconst(lane, imm);
    fx.b.splat(lanes, value)
}

fn vsign_bias(fx: &mut FunctionCx<'_, '_>, lanes: VLanes) -> Value {
    vsplat_int(fx, lanes, 1u128 << (lanes.lane_bits() - 1))
}

fn vnot(fx: &mut FunctionCx<'_, '_>, value: Value) -> Value {
    let ones = vsplat_int(fx, VLanes::I64x2, u128::from(u64::MAX));
    fx.b.vector(VectorOp::Xor, VLanes::I64x2, value, ones)
}

fn const_index<'tcx>(fx: &mut FunctionCx<'_, 'tcx>, operand: &Operand<'tcx>) -> Option<u128> {
    let Operand::Constant(constant) = operand else {
        return None;
    };
    let value = fx.monomorphize(constant.const_);
    match value.eval(fx.tcx, ty::TypingEnv::fully_monomorphized(), constant.span).ok()? {
        ConstValue::Scalar(rustc_middle::mir::interpret::Scalar::Int(int)) => Some(int.to_bits(int.size())),
        _ => None,
    }
}

fn const_imm<'tcx>(fx: &mut FunctionCx<'_, 'tcx>, operand: &Operand<'tcx>) -> Option<u128> {
    if let Some(value) = const_index(fx, operand) {
        return Some(value);
    }
    let (Operand::Copy(place) | Operand::Move(place)) = operand else {
        return None;
    };
    if !place.projection.is_empty() {
        return None;
    }
    let mut found: Option<&'tcx Operand<'tcx>> = None;
    for block in fx.mir.basic_blocks.iter() {
        for statement in &block.statements {
            let rustc_middle::mir::StatementKind::Assign(assign) = &statement.kind else {
                continue;
            };
            let (target, rvalue) = &**assign;
            if target.local != place.local {
                continue;
            }
            let source = match rvalue {
                rustc_middle::mir::Rvalue::Use(source @ Operand::Constant(_), _)
                | rustc_middle::mir::Rvalue::Cast(rustc_middle::mir::CastKind::IntToInt, source @ Operand::Constant(_), _) => source,
                _ => return None,
            };
            if found.is_some() || !target.projection.is_empty() {
                return None;
            }
            found = Some(source);
        }
    }
    const_index(fx, found?)
}

fn function_features(fx: &FunctionCx<'_, '_>) -> u64 {
    match fx.mcx.instances.get(&fx.instance) {
        Some(id) => fx.mcx.module.func(*id).target_features,
        None => 0,
    }
}

fn is_simd64(layout: TyAndLayout<'_>) -> bool {
    matches!(layout.backend_repr, BackendRepr::SimdVector { .. }) && layout.size.bytes() == 8 && layout.ty.is_simd()
}

fn half_lanes<'tcx>(fx: &FunctionCx<'_, 'tcx>, ty: Ty<'tcx>) -> Option<(VLanes, bool)> {
    let (count, elem) = ty.simd_size_and_type(fx.tcx);
    let lane = elem_type(fx, elem).ok()?;
    let lanes = match (lane, count) {
        (Type::I8, 8) => VLanes::I8x16,
        (Type::I16, 4) => VLanes::I16x8,
        (Type::I32, 2) => VLanes::I32x4,
        (Type::F32, 2) => VLanes::F32x4,
        _ => return None,
    };
    Some((lanes, signed(elem)))
}

fn v64<'tcx>(fx: &mut FunctionCx<'_, 'tcx>, value: CValue<'tcx>) -> R<Value> {
    let (ptr, _) = value.force_stack(fx)?;
    let raw = fx.b.load(Type::I64, MemFlags::aligned(1), ptr, 0);
    let wide = fx.b.splat(VLanes::I64x2, raw);
    let zero = fx.b.iconst(Type::I64, 0);
    Ok(fx.b.insert_lane(VLanes::I64x2, wide, zero, 1))
}

fn write_v64<'tcx>(fx: &mut FunctionCx<'_, 'tcx>, dest: CPlace<'tcx>, result: Value) -> R<()> {
    let lane = if armed(Canary::Simd64HighLane) { 1 } else { 0 };
    let narrow = fx.b.extract_lane(VLanes::I64x2, result, lane);
    let target = if dest.is_vars() {
        CPlace::new_stack_slot(fx, dest.layout)?
    } else {
        dest
    };
    let (ptr, _) = target.addr()?;
    fx.b.store(MemFlags::aligned(1), narrow, ptr, 0);
    if dest.is_vars() {
        let value = target.to_cvalue(fx)?;
        dest.write_cvalue(fx, value)?;
    }
    Ok(())
}

fn try_v64<'tcx>(fx: &mut FunctionCx<'_, 'tcx>, name: &str, values: &[CValue<'tcx>], dest: CPlace<'tcx>) -> R<bool> {
    if name == "simd_splat" && is_simd64(dest.layout) && values.len() == 1 {
        let Some((lanes, _)) = half_lanes(fx, dest.layout.ty) else {
            return Ok(false);
        };
        let scalar = values[0].load_scalar(fx)?;
        let scalar = fx.convert(scalar, lanes.lane())?;
        let result = fx.b.splat(lanes, scalar);
        write_v64(fx, dest, result)?;
        return Ok(true);
    }
    if !is_simd64(dest.layout) || values.len() != 2 || !values.iter().all(|value| is_simd64(value.layout)) {
        return Ok(false);
    }
    let (Some((lanes, is_signed)), Some((out, _))) = (half_lanes(fx, values[0].layout.ty), half_lanes(fx, dest.layout.ty)) else {
        return Ok(false);
    };
    let compare = matches!(name, "simd_eq" | "simd_ne" | "simd_gt" | "simd_lt" | "simd_ge" | "simd_le");
    if compare && (out.lane_bits() != lanes.lane_bits() || out.is_float() || lanes.is_float()) {
        return Ok(false);
    }
    let op = match (name, lanes.is_float(), is_signed) {
        ("simd_add", _, _) => VectorOp::Add,
        ("simd_sub", _, _) => VectorOp::Sub,
        ("simd_mul", _, _) => VectorOp::Mul,
        ("simd_and", _, _) => VectorOp::And,
        ("simd_or", _, _) => VectorOp::Or,
        ("simd_xor", _, _) => VectorOp::Xor,
        ("simd_saturating_add", false, true) => VectorOp::AddSatS,
        ("simd_saturating_add", false, false) => VectorOp::AddSatU,
        ("simd_saturating_sub", false, true) => VectorOp::SubSatS,
        ("simd_saturating_sub", false, false) => VectorOp::SubSatU,
        ("simd_eq" | "simd_ne", false, _) => VectorOp::CmpEq,
        ("simd_gt" | "simd_lt" | "simd_ge" | "simd_le", false, _) => VectorOp::CmpGtS,
        _ => return Ok(false),
    };
    if !op.legal(lanes) {
        return Ok(false);
    }
    let mut a = v64(fx, values[0])?;
    let mut b = v64(fx, values[1])?;
    if op == VectorOp::CmpGtS && !is_signed {
        let bias = vsign_bias(fx, lanes);
        a = fx.b.vector(VectorOp::Xor, lanes, a, bias);
        b = fx.b.vector(VectorOp::Xor, lanes, b, bias);
    }
    if matches!(name, "simd_lt" | "simd_ge") {
        std::mem::swap(&mut a, &mut b);
    }
    let mut result = fx.b.vector(op, lanes, a, b);
    if matches!(name, "simd_ne" | "simd_le" | "simd_ge") {
        result = vnot(fx, result);
    }
    write_v64(fx, dest, result)?;
    Ok(true)
}

fn try_v128<'tcx>(
    fx: &mut FunctionCx<'_, 'tcx>,
    name: &str,
    args: &[Spanned<Operand<'tcx>>],
    values: &[CValue<'tcx>],
    dest: CPlace<'tcx>,
) -> R<bool> {
    let Some(first) = values.first() else {
        return Ok(false);
    };
    let dest_vector = crate::place::is_simd128(fx.tcx, dest.layout);
    if !crate::place::is_simd128(fx.tcx, first.layout) && !(name == "simd_splat" && dest_vector) {
        return Ok(false);
    }
    let source_lanes = vlanes_for(fx, first.layout.ty);
    let dest_lanes = if dest_vector { vlanes_for(fx, dest.layout.ty) } else { None };
    let result = match name {
        "simd_add"
        | "simd_sub"
        | "simd_mul"
        | "simd_and"
        | "simd_or"
        | "simd_xor"
        | "simd_div"
        | "simd_saturating_add"
        | "simd_saturating_sub" => {
            let Some(lanes) = source_lanes else {
                return Ok(false);
            };
            if !dest_vector || values.len() != 2 || !crate::place::is_simd128(fx.tcx, values[1].layout) {
                return Ok(false);
            }
            let is_signed = signed(first.layout.ty.simd_size_and_type(fx.tcx).1);
            let op = match (name, lanes.is_float(), is_signed) {
                ("simd_add", _, _) => VectorOp::Add,
                ("simd_sub", _, _) => VectorOp::Sub,
                ("simd_mul", _, _) => VectorOp::Mul,
                ("simd_and", _, _) => VectorOp::And,
                ("simd_or", _, _) => VectorOp::Or,
                ("simd_xor", _, _) => VectorOp::Xor,
                ("simd_div", true, _) => VectorOp::Div,
                ("simd_saturating_add", false, true) => VectorOp::AddSatS,
                ("simd_saturating_add", false, false) => VectorOp::AddSatU,
                ("simd_saturating_sub", false, true) => VectorOp::SubSatS,
                ("simd_saturating_sub", false, false) => VectorOp::SubSatU,
                _ => return Ok(false),
            };
            if !op.legal(lanes) {
                return Ok(false);
            }
            let a = v128(fx, values[0])?;
            let b = v128(fx, values[1])?;
            fx.b.vector(op, lanes, a, b)
        }
        "simd_eq" | "simd_ne" | "simd_lt" | "simd_le" | "simd_gt" | "simd_ge" => {
            let (Some(lanes), Some(out)) = (source_lanes, dest_lanes) else {
                return Ok(false);
            };
            if out.lane_bits() != lanes.lane_bits() || out.is_float() {
                return Ok(false);
            }
            let mut a = v128(fx, values[0])?;
            let mut b = v128(fx, values[1])?;
            if lanes.is_float() {
                match name {
                    "simd_eq" => fx.b.vector(VectorOp::CmpEq, lanes, a, b),
                    "simd_ne" => {
                        let equal = fx.b.vector(VectorOp::CmpEq, lanes, a, b);
                        vnot(fx, equal)
                    }
                    "simd_lt" => fx.b.vector(VectorOp::CmpLt, lanes, a, b),
                    "simd_le" => fx.b.vector(VectorOp::CmpLe, lanes, a, b),
                    "simd_gt" => fx.b.vector(VectorOp::CmpLt, lanes, b, a),
                    _ => fx.b.vector(VectorOp::CmpLe, lanes, b, a),
                }
            } else {
                if !signed(first.layout.ty.simd_size_and_type(fx.tcx).1) && !matches!(name, "simd_eq" | "simd_ne") {
                    let bias = vsign_bias(fx, lanes);
                    a = fx.b.vector(VectorOp::Xor, lanes, a, bias);
                    b = fx.b.vector(VectorOp::Xor, lanes, b, bias);
                }
                match name {
                    "simd_eq" => fx.b.vector(VectorOp::CmpEq, lanes, a, b),
                    "simd_ne" => {
                        let equal = fx.b.vector(VectorOp::CmpEq, lanes, a, b);
                        vnot(fx, equal)
                    }
                    "simd_gt" => fx.b.vector(VectorOp::CmpGtS, lanes, a, b),
                    "simd_lt" => fx.b.vector(VectorOp::CmpGtS, lanes, b, a),
                    "simd_le" => {
                        let greater = fx.b.vector(VectorOp::CmpGtS, lanes, a, b);
                        vnot(fx, greater)
                    }
                    _ => {
                        let less = fx.b.vector(VectorOp::CmpGtS, lanes, b, a);
                        vnot(fx, less)
                    }
                }
            }
        }
        "simd_splat" => {
            let Some(lanes) = dest_lanes else {
                return Ok(false);
            };
            let scalar = values[0].load_scalar(fx)?;
            let scalar = fx.convert(scalar, lanes.lane())?;
            fx.b.splat(lanes, scalar)
        }
        "simd_select" => {
            if !dest_vector
                || values.len() != 3
                || !crate::place::is_simd128(fx.tcx, values[1].layout)
                || !crate::place::is_simd128(fx.tcx, values[2].layout)
            {
                return Ok(false);
            }
            let Some(mask_lanes) = source_lanes else {
                return Ok(false);
            };
            if mask_lanes.is_float() || dest_lanes.map(|out| out.lane_bits()) != Some(mask_lanes.lane_bits()) {
                return Ok(false);
            }
            let mask = v128(fx, values[0])?;
            let a = v128(fx, values[1])?;
            let b = v128(fx, values[2])?;
            let take = fx.b.vector(VectorOp::And, VLanes::I64x2, mask, a);
            let keep = fx.b.vector(VectorOp::AndNot, VLanes::I64x2, mask, b);
            fx.b.vector(VectorOp::Or, VLanes::I64x2, take, keep)
        }
        "simd_bitmask" => {
            let Some(lanes) = source_lanes else {
                return Ok(false);
            };
            if !matches!(lanes, VLanes::I8x16 | VLanes::I32x4 | VLanes::I64x2) {
                return Ok(false);
            }
            let a = v128(fx, values[0])?;
            let mask = fx.b.movemask(lanes, a);
            write_scalar(fx, dest, mask)?;
            return Ok(true);
        }
        "simd_extract" => {
            let Some(lanes) = source_lanes else {
                return Ok(false);
            };
            let Some(index) = const_index(fx, &args[1].node) else {
                return Ok(false);
            };
            if index >= u128::from(lanes.count()) || !matches!(dest.layout.backend_repr, BackendRepr::Scalar(_)) {
                return Ok(false);
            }
            let a = v128(fx, values[0])?;
            let lane = fx.b.extract_lane(lanes, a, index as u8);
            let BackendRepr::Scalar(scalar) = dest.layout.backend_repr else {
                return Ok(false);
            };
            let ty = crate::module::scalar_type(fx.tcx, scalar)?;
            let lane = fx.convert(lane, ty)?;
            dest.write_cvalue(fx, CValue::by_val(lane, dest.layout))?;
            return Ok(true);
        }
        "simd_insert" => {
            let Some(lanes) = source_lanes else {
                return Ok(false);
            };
            let Some(index) = const_index(fx, &args[1].node) else {
                return Ok(false);
            };
            if !dest_vector || index >= u128::from(lanes.count()) {
                return Ok(false);
            }
            let a = v128(fx, values[0])?;
            let scalar = values[2].load_scalar(fx)?;
            let scalar = fx.convert(scalar, lanes.lane())?;
            fx.b.insert_lane(lanes, a, scalar, index as u8)
        }
        "simd_shuffle" => {
            let (Some(lanes), Some(out)) = (source_lanes, dest_lanes) else {
                return Ok(false);
            };
            if lanes.lane_bits() != out.lane_bits() || !crate::place::is_simd128(fx.tcx, values[1].layout) {
                return Ok(false);
            }
            let Ok(indices) = rustc_middle::ty::print::with_no_trimmed_paths!(const_u32s(fx, &args[2].node)) else {
                return Ok(false);
            };
            let width = (lanes.lane_bits() / 8) as usize;
            if indices.len() * width != 16 {
                return Ok(false);
            }
            let mut mask = [0u8; 16];
            for (position, source) in indices.iter().enumerate() {
                let source = *source as usize;
                if source >= 2 * lanes.count() as usize {
                    return Ok(false);
                }
                for byte in 0..width {
                    mask[position * width + byte] = (source * width + byte) as u8;
                }
            }
            let a = v128(fx, values[0])?;
            let b = v128(fx, values[1])?;
            fx.b.shuffle(a, b, mask)
        }
        "simd_reduce_add_ordered"
        | "simd_reduce_add_unordered"
        | "simd_reduce_and"
        | "simd_reduce_or"
        | "simd_reduce_xor"
        | "simd_reduce_min"
        | "simd_reduce_max"
        | "simd_reduce_any"
        | "simd_reduce_all" => {
            let Some(lanes) = source_lanes else {
                return Ok(false);
            };
            let elem = first.layout.ty.simd_size_and_type(fx.tcx).1;
            if lanes.is_float() || dest_vector || !matches!(elem.kind(), ty::Int(_) | ty::Uint(_)) {
                return Ok(false);
            }
            let is_signed = signed(elem);
            let op = match name {
                "simd_reduce_add_ordered" | "simd_reduce_add_unordered" => VectorReduceOp::Add,
                "simd_reduce_and" | "simd_reduce_all" => VectorReduceOp::And,
                "simd_reduce_or" | "simd_reduce_any" => VectorReduceOp::Or,
                "simd_reduce_xor" => VectorReduceOp::Xor,
                "simd_reduce_min" if is_signed => VectorReduceOp::MinS,
                "simd_reduce_min" => VectorReduceOp::MinU,
                _ if is_signed => VectorReduceOp::MaxS,
                _ => VectorReduceOp::MaxU,
            };
            let a = v128(fx, values[0])?;
            let mut acc = fx.b.vector_reduce(op, lanes, a);
            if name == "simd_reduce_add_ordered" && values.len() > 1 {
                let start = values[1].load_scalar(fx)?;
                acc = fx.b.binary(BinaryOp::Iadd, start, acc);
            }
            if matches!(name, "simd_reduce_any" | "simd_reduce_all") {
                let zero = fx.b.iconst(lanes.lane(), 0);
                acc = fx.b.icmp(IntCC::Ne, acc, zero);
            }
            write_scalar(fx, dest, acc)?;
            return Ok(true);
        }
        _ => return Ok(false),
    };
    dest.write_cvalue(fx, CValue::by_val(result, dest.layout))?;
    Ok(true)
}

fn try_x86<'tcx>(
    fx: &mut FunctionCx<'_, 'tcx>,
    name: &str,
    args: &[Spanned<Operand<'tcx>>],
    values: &[CValue<'tcx>],
    dest: CPlace<'tcx>,
) -> R<bool> {
    if let Some((op, data_ty, _)) = x86_crc32_op(name) {
        if fx.tcx.sess.target.arch == rustc_target::spec::Arch::X86_64
            && values.len() == 2
            && function_features(fx) & op.feature() == op.feature()
        {
            let crc = values[0].load_scalar(fx)?;
            let crc = fx.convert_int(crc, Type::I32, false)?;
            let data = values[1].load_scalar(fx)?;
            let data = fx.convert_int(data, data_ty, false)?;
            let result = fx.b.x86(op, &[crc, data], 0);
            write_scalar(fx, dest, result)?;
            return Ok(true);
        }
        return Ok(false);
    }
    if let Some((op, chunks)) = wide_x86_op(name) {
        return lower_x86_chunks(fx, op, chunks, values, dest);
    }
    let Some(op) = x86_op(name) else {
        return Ok(false);
    };
    let (vectors, imm) = if op.takes_imm() {
        let Some((_, rest)) = values.split_last() else {
            return Ok(false);
        };
        let Some(imm) = args.last().and_then(|arg| const_imm(fx, &arg.node)) else {
            return Ok(false);
        };
        (rest, imm as u8)
    } else {
        (values, 0)
    };
    if !crate::place::is_simd128(fx.tcx, dest.layout) || !vectors.iter().all(|value| crate::place::is_simd128(fx.tcx, value.layout)) {
        return Ok(false);
    }
    if vectors.len() != op.arity() || function_features(fx) & op.feature() != op.feature() {
        return Ok(false);
    }
    let mut operands = Vec::with_capacity(vectors.len());
    for value in vectors {
        operands.push(v128(fx, *value)?);
    }
    let result = fx.b.x86(op, &operands, imm);
    dest.write_cvalue(fx, CValue::by_val(result, dest.layout))?;
    Ok(true)
}

fn wide_x86_op(name: &str) -> Option<(X86Op, u64)> {
    let (base, chunks) = if let Some(base) = name.strip_suffix(".256") {
        (base, 2)
    } else {
        (name.strip_suffix(".512")?, 4)
    };
    let op = match base {
        "llvm.x86.aesni.aesenc" => X86Op::Aesenc,
        "llvm.x86.aesni.aesenclast" => X86Op::Aesenclast,
        "llvm.x86.aesni.aesdec" => X86Op::Aesdec,
        "llvm.x86.aesni.aesdeclast" => X86Op::Aesdeclast,
        _ => return None,
    };
    Some((op, chunks))
}

fn lower_x86_chunks<'tcx>(fx: &mut FunctionCx<'_, 'tcx>, op: X86Op, chunks: u64, values: &[CValue<'tcx>], dest: CPlace<'tcx>) -> R<bool> {
    if fx.tcx.sess.target.arch != rustc_target::spec::Arch::X86_64 || function_features(fx) & op.feature() != op.feature() {
        return Ok(false);
    }
    if values.len() != op.arity() || dest.layout.size.bytes() != chunks * 16 || dest.is_vars() {
        return Ok(false);
    }
    let mut pointers = Vec::with_capacity(values.len());
    for value in values {
        if value.layout.size.bytes() != chunks * 16 {
            return Ok(false);
        }
        pointers.push(vec_ptr(fx, *value)?);
    }
    let (out, _) = dest.addr()?;
    for chunk in 0..chunks {
        let operands: Vec<Value> = pointers.iter().map(|pointer| ld(fx, *pointer, Type::V128, chunk * 16)).collect();
        let result = fx.b.x86(op, &operands, 0);
        st(fx, out, chunk * 16, result);
    }
    Ok(true)
}

fn x86_op(name: &str) -> Option<X86Op> {
    Some(match name {
        "llvm.x86.sha256rnds2" => X86Op::Sha256Rnds2,
        "llvm.x86.sha256msg1" => X86Op::Sha256Msg1,
        "llvm.x86.sha256msg2" => X86Op::Sha256Msg2,
        "llvm.x86.ssse3.pshuf.b.128" => X86Op::Pshufb,
        "llvm.x86.sse2.pmadd.wd" => X86Op::Pmaddwd,
        "llvm.x86.sse2.psad.bw" => X86Op::Psadbw,
        "llvm.x86.aesni.aesenc" => X86Op::Aesenc,
        "llvm.x86.aesni.aesenclast" => X86Op::Aesenclast,
        "llvm.x86.aesni.aesdec" => X86Op::Aesdec,
        "llvm.x86.aesni.aesdeclast" => X86Op::Aesdeclast,
        "llvm.x86.aesni.aesimc" => X86Op::Aesimc,
        "llvm.x86.aesni.aeskeygenassist" => X86Op::Aeskeygenassist,
        "llvm.x86.pclmulqdq" => X86Op::Pclmulqdq,
        _ => return None,
    })
}
