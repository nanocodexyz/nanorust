use crate::lower::{FunctionCx, R, unsupported};
use crate::place::{CPlace, CValue, is_simd128};
use nanorust_ir::{ArmOp, BinaryOp, CastOp, IntCC, Lanes, MemFlags, Type, Value, VectorOp};

pub const NEON_PREFIX: &str = "llvm.aarch64.neon.";

#[derive(Clone, Copy)]
struct Shape {
    count: u64,
    ty: Type,
}

fn shape(text: &str) -> Option<Shape> {
    let body = text.strip_prefix('v')?;
    let split = body.find(['i', 'f'])?;
    let count: u64 = body[..split].parse().ok()?;
    let ty = match &body[split..] {
        "i8" => Type::I8,
        "i16" => Type::I16,
        "i32" => Type::I32,
        "i64" => Type::I64,
        "f32" => Type::F32,
        "f64" => Type::F64,
        _ => return None,
    };
    if count == 0 || count * u64::from(ty.bytes()) > 16 {
        return None;
    }
    Some(Shape { count, ty })
}

fn int_shape(text: &str) -> Option<Shape> {
    let s = shape(text)?;
    if s.ty.is_float() {
        return None;
    }
    Some(s)
}

fn mem_shape(text: &str) -> Option<Shape> {
    let body = text.strip_prefix('v')?;
    let split = body.find(['i', 'f'])?;
    let count: u64 = body[..split].parse().ok()?;
    let ty = match &body[split..] {
        "i8" => Type::I8,
        "i16" => Type::I16,
        "i32" => Type::I32,
        "i64" => Type::I64,
        "f32" => Type::F32,
        "f64" => Type::F64,
        _ => return None,
    };
    let total = count * u64::from(ty.bytes());
    if count == 0 || (total != 8 && total != 16) {
        return None;
    }
    Some(Shape { count, ty })
}

fn scalar_type(text: &str) -> Option<Type> {
    match text {
        "i32" => Some(Type::I32),
        "i64" => Some(Type::I64),
        _ => None,
    }
}

fn scalar_float_type(text: &str) -> Option<Type> {
    match text {
        "f32" => Some(Type::F32),
        "f64" => Some(Type::F64),
        _ => None,
    }
}

fn vector_lanes(shape: Shape) -> Option<Lanes> {
    match (shape.ty, shape.count) {
        (Type::I8, 16) => Some(Lanes::I8x16),
        (Type::I16, 8) => Some(Lanes::I16x8),
        (Type::I32, 4) => Some(Lanes::I32x4),
        (Type::I64, 2) => Some(Lanes::I64x2),
        (Type::F32, 4) => Some(Lanes::F32x4),
        (Type::F64, 2) => Some(Lanes::F64x2),
        _ => None,
    }
}

fn wide_type(ty: Type) -> Type {
    if ty == Type::I64 { Type::I128 } else { Type::I64 }
}

fn bounds(ty: Type, signed: bool) -> (i128, i128) {
    let bits = ty.bits();
    if signed {
        (-(1i128 << (bits - 1)), (1i128 << (bits - 1)) - 1)
    } else {
        (0, (1i128 << bits) - 1)
    }
}

fn ld(fx: &mut FunctionCx<'_, '_>, ptr: Value, ty: Type, index: u64) -> Value {
    let offset = index * u64::from(ty.bytes());
    fx.b.load(ty, MemFlags::aligned(1), ptr, offset as i32)
}

fn st(fx: &mut FunctionCx<'_, '_>, ptr: Value, index: u64, value: Value) {
    let ty = fx.b.body.value_type(value);
    let offset = index * u64::from(ty.bytes());
    fx.b.store(MemFlags::aligned(1), value, ptr, offset as i32);
}

fn imm(fx: &mut FunctionCx<'_, '_>, ty: Type, value: i128) -> Value {
    fx.b.iconst(ty, (value as u128) & ty.mask())
}

fn clamp(fx: &mut FunctionCx<'_, '_>, wide: Value, ty: Type, signed: bool) -> R<Value> {
    let wide_ty = fx.b.body.value_type(wide);
    let (min, max) = bounds(ty, signed);
    let low = imm(fx, wide_ty, min);
    let high = imm(fx, wide_ty, max);
    let below = fx.b.icmp(IntCC::Slt, wide, low);
    let clamped = fx.b.select(below, low, wide);
    let above = fx.b.icmp(IntCC::Sgt, clamped, high);
    let clamped = fx.b.select(above, high, clamped);
    fx.convert_int(clamped, ty, false)
}

fn ptr_of<'tcx>(fx: &mut FunctionCx<'_, 'tcx>, value: CValue<'tcx>) -> R<Value> {
    let (ptr, _) = value.force_stack(fx)?;
    Ok(ptr)
}

fn vector_fast<'tcx>(fx: &mut FunctionCx<'_, 'tcx>, op: &str, shape: Shape, values: &[CValue<'tcx>], dest: CPlace<'tcx>) -> R<bool> {
    let Some(lanes) = vector_lanes(shape) else {
        return Ok(false);
    };
    let vector_op = match op {
        "urhadd" => VectorOp::AvgU,
        "uqadd" => VectorOp::AddSatU,
        "sqadd" => VectorOp::AddSatS,
        "uqsub" => VectorOp::SubSatU,
        "sqsub" => VectorOp::SubSatS,
        "smax" => VectorOp::MaxS,
        "smin" => VectorOp::MinS,
        "umax" => VectorOp::MaxU,
        "umin" => VectorOp::MinU,
        _ => return Ok(false),
    };
    if values.len() != 2 || !vector_op.legal(lanes) || !is_simd128(fx.tcx, dest.layout) {
        return Ok(false);
    }
    if !values.iter().all(|value| is_simd128(fx.tcx, value.layout)) {
        return Ok(false);
    }
    let a = values[0].load_scalar(fx)?;
    let a = fx.convert(a, Type::V128)?;
    let b = values[1].load_scalar(fx)?;
    let b = fx.convert(b, Type::V128)?;
    let result = fx.b.vector(vector_op, lanes, a, b);
    dest.write_cvalue(fx, CValue::by_val(result, dest.layout))?;
    Ok(true)
}

fn ieee_fminmax_nan_prop(fx: &mut FunctionCx<'_, '_>, is_max: bool, a: Value, b: Value) -> Value {
    let base = fx.b.binary(if is_max { BinaryOp::Fmax } else { BinaryOp::Fmin }, a, b);
    let uno = fx.b.fcmp(nanorust_ir::FloatCC::Uno, a, b);
    let nan = fx.b.binary(BinaryOp::Fadd, a, b);
    fx.b.select(uno, nan, base)
}

fn lane_float_binary(fx: &mut FunctionCx<'_, '_>, op: &str, ty: Type, a: Value, b: Value) -> Option<Value> {
    Some(match op {
        "fmaxnm" | "fmaxnmp" => fx.b.binary(BinaryOp::Fmax, a, b),
        "fminnm" | "fminnmp" => fx.b.binary(BinaryOp::Fmin, a, b),
        "fmax" | "fmaxp" => ieee_fminmax_nan_prop(fx, true, a, b),
        "fmin" | "fminp" => ieee_fminmax_nan_prop(fx, false, a, b),
        "fadd" | "faddp" => fx.b.binary(BinaryOp::Fadd, a, b),
        "fabd" => {
            let diff = fx.b.binary(BinaryOp::Fsub, a, b);
            fx.b.unary(nanorust_ir::UnaryOp::Fabs, diff)
        }
        "fmulx" => fx.b.binary(BinaryOp::Fmul, a, b),
        "frecps" => {
            let two_bits = if ty == Type::F32 {
                u64::from(2.0f32.to_bits())
            } else {
                2.0f64.to_bits()
            };
            let two = fx.b.fconst(ty, two_bits);
            let prod = fx.b.binary(BinaryOp::Fmul, a, b);
            fx.b.binary(BinaryOp::Fsub, two, prod)
        }
        "frsqrts" => {
            let (three_bits, half_bits) = if ty == Type::F32 {
                (u64::from(3.0f32.to_bits()), u64::from(0.5f32.to_bits()))
            } else {
                (3.0f64.to_bits(), 0.5f64.to_bits())
            };
            let three = fx.b.fconst(ty, three_bits);
            let half = fx.b.fconst(ty, half_bits);
            let prod = fx.b.binary(BinaryOp::Fmul, a, b);
            let diff = fx.b.binary(BinaryOp::Fsub, three, prod);
            fx.b.binary(BinaryOp::Fmul, diff, half)
        }
        _ => return None,
    })
}

fn lane_binary(fx: &mut FunctionCx<'_, '_>, op: &str, ty: Type, a: Value, b: Value) -> R<Option<Value>> {
    if ty.is_float() {
        return Ok(lane_float_binary(fx, op, ty, a, b));
    }
    let signed = op.starts_with('s');
    let wide_ty = wide_type(ty);
    let widen = |fx: &mut FunctionCx<'_, '_>, value: Value| fx.convert_int(value, wide_ty, signed);
    Ok(Some(match op {
        "uhadd" | "shadd" | "urhadd" | "srhadd" => {
            let (x, y) = (widen(fx, a)?, widen(fx, b)?);
            let mut sum = fx.b.binary(BinaryOp::Iadd, x, y);
            if op.ends_with("rhadd") {
                let one = imm(fx, wide_ty, 1);
                sum = fx.b.binary(BinaryOp::Iadd, sum, one);
            }
            let one = imm(fx, wide_ty, 1);
            let half = fx.b.binary(if signed { BinaryOp::Sshr } else { BinaryOp::Ushr }, sum, one);
            fx.convert_int(half, ty, false)?
        }
        "uqadd" | "sqadd" | "uqsub" | "sqsub" => {
            let (x, y) = (widen(fx, a)?, widen(fx, b)?);
            let combine = if op.ends_with("add") { BinaryOp::Iadd } else { BinaryOp::Isub };
            let raw = fx.b.binary(combine, x, y);
            clamp(fx, raw, ty, signed)?
        }
        "smax" | "smin" | "umax" | "umin" | "smaxp" | "sminp" | "umaxp" | "uminp" => {
            let cc = if signed { IntCC::Sgt } else { IntCC::Ugt };
            let greater = fx.b.icmp(cc, a, b);
            if op.contains("max") {
                fx.b.select(greater, a, b)
            } else {
                fx.b.select(greater, b, a)
            }
        }
        "uabd" | "sabd" => {
            let (x, y) = (widen(fx, a)?, widen(fx, b)?);
            let cc = if signed { IntCC::Sgt } else { IntCC::Ugt };
            let greater = fx.b.icmp(cc, x, y);
            let forward = fx.b.binary(BinaryOp::Isub, x, y);
            let backward = fx.b.binary(BinaryOp::Isub, y, x);
            let distance = fx.b.select(greater, forward, backward);
            fx.convert_int(distance, ty, false)?
        }
        "addp" => fx.b.binary(BinaryOp::Iadd, a, b),
        "sqdmulh" | "sqrdmulh" => {
            let x = fx.convert_int(a, Type::I128, true)?;
            let y = fx.convert_int(b, Type::I128, true)?;
            let product = fx.b.binary(BinaryOp::Imul, x, y);
            let two = imm(fx, Type::I128, 2);
            let mut doubled = fx.b.binary(BinaryOp::Imul, product, two);
            if op == "sqrdmulh" {
                let half = imm(fx, Type::I128, 1i128 << (ty.bits() - 1));
                doubled = fx.b.binary(BinaryOp::Iadd, doubled, half);
            }
            let bits = imm(fx, Type::I128, i128::from(ty.bits()));
            let high = fx.b.binary(BinaryOp::Sshr, doubled, bits);
            clamp(fx, high, ty, true)?
        }
        "ushl" | "sshl" => {
            let byte = fx.convert_int(b, Type::I8, false)?;
            let count = fx.convert_int(byte, Type::I64, true)?;
            let bits = i128::from(ty.bits());
            let zero64 = imm(fx, Type::I64, 0);
            let left = fx.b.icmp(IntCC::Sge, count, zero64);
            let negated = fx.b.binary(BinaryOp::Isub, zero64, count);
            let limit = imm(fx, Type::I64, bits - 1);
            let left_big = fx.b.icmp(IntCC::Sgt, count, limit);
            let right_big = fx.b.icmp(IntCC::Sgt, negated, limit);
            let left_amount = fx.b.select(left_big, limit, count);
            let right_amount = fx.b.select(right_big, limit, negated);
            let left_amount = fx.convert_int(left_amount, ty, false)?;
            let right_amount = fx.convert_int(right_amount, ty, false)?;
            let zero = imm(fx, ty, 0);
            let shifted_left = fx.b.binary(BinaryOp::Ishl, a, left_amount);
            let shifted_left = fx.b.select(left_big, zero, shifted_left);
            let shifted_right = if signed {
                fx.b.binary(BinaryOp::Sshr, a, right_amount)
            } else {
                let raw = fx.b.binary(BinaryOp::Ushr, a, right_amount);
                fx.b.select(right_big, zero, raw)
            };
            fx.b.select(left, shifted_left, shifted_right)
        }
        "shsub" | "uhsub" => {
            let (x, y) = (widen(fx, a)?, widen(fx, b)?);
            let diff = fx.b.binary(BinaryOp::Isub, x, y);
            let one = imm(fx, wide_ty, 1);
            let half = fx.b.binary(BinaryOp::Sshr, diff, one);
            fx.convert_int(half, ty, false)?
        }
        "suqadd" | "usqadd" => {
            let dst_signed = op == "suqadd";
            let x = fx.convert_int(a, wide_ty, dst_signed)?;
            let y = fx.convert_int(b, wide_ty, !dst_signed)?;
            let sum = fx.b.binary(BinaryOp::Iadd, x, y);
            clamp(fx, sum, ty, dst_signed)?
        }
        "sqshl" | "uqshl" | "sqshlu" | "srshl" | "urshl" | "sqrshl" | "uqrshl" => {
            let is_sqshlu = op == "sqshlu";
            let src_signed = op.starts_with('s');
            let dst_signed = src_signed && !is_sqshlu;
            let sat = matches!(op, "sqshl" | "uqshl" | "sqshlu" | "sqrshl" | "uqrshl");
            let round = matches!(op, "srshl" | "urshl" | "sqrshl" | "uqrshl");
            let byte = fx.convert_int(b, Type::I8, false)?;
            let count = fx.convert_int(byte, Type::I128, true)?;
            let zero128 = imm(fx, Type::I128, 0);
            let one128 = imm(fx, Type::I128, 1);
            let bits_val = imm(fx, Type::I128, i128::from(ty.bits()));
            let max_shift = imm(fx, Type::I128, i128::from(ty.bits() - 1));
            let left = fx.b.icmp(IntCC::Sge, count, zero128);
            let a128 = fx.convert_int(a, Type::I128, src_signed)?;

            let left_oob = fx.b.icmp(IntCC::Sge, count, bits_val);
            let left_clamped = fx.b.select(left_oob, zero128, count);
            let shl = fx.b.binary(BinaryOp::Ishl, a128, left_clamped);
            let left_res = if !sat {
                let raw = fx.b.select(left_oob, zero128, shl);
                fx.convert_int(raw, ty, false)?
            } else if dst_signed {
                let (smin, smax) = bounds(ty, true);
                let smin_v = imm(fx, Type::I128, smin);
                let smax_v = imm(fx, Type::I128, smax);
                let a_zero = fx.b.icmp(IntCC::Eq, a128, zero128);
                let a_pos = fx.b.icmp(IntCC::Sgt, a128, zero128);
                let oob_nz = fx.b.select(a_pos, smax_v, smin_v);
                let oob_v = fx.b.select(a_zero, zero128, oob_nz);
                let raw = fx.b.select(left_oob, oob_v, shl);
                clamp(fx, raw, ty, true)?
            } else {
                let (_, umax) = bounds(ty, false);
                let umax_v = imm(fx, Type::I128, umax);
                let a_pos = fx.b.icmp(IntCC::Sgt, a128, zero128);
                let oob_v = fx.b.select(a_pos, umax_v, zero128);
                let raw = fx.b.select(left_oob, oob_v, shl);
                clamp(fx, raw, ty, false)?
            };

            let r = fx.b.binary(BinaryOp::Isub, zero128, count);
            let right_res = if round {
                let r_oob = if src_signed {
                    fx.b.icmp(IntCC::Sge, r, bits_val)
                } else {
                    fx.b.icmp(IntCC::Sgt, r, bits_val)
                };
                let r_safe = fx.b.select(r_oob, one128, r);
                let rm1 = fx.b.binary(BinaryOp::Isub, r_safe, one128);
                let half = fx.b.binary(BinaryOp::Ishl, one128, rm1);
                let sum = fx.b.binary(BinaryOp::Iadd, a128, half);
                let shifted = fx.b.binary(if src_signed { BinaryOp::Sshr } else { BinaryOp::Ushr }, sum, r_safe);
                let raw = fx.b.select(r_oob, zero128, shifted);
                fx.convert_int(raw, ty, false)?
            } else if src_signed {
                let r_oob = fx.b.icmp(IntCC::Sge, r, bits_val);
                let r_clamped = fx.b.select(r_oob, max_shift, r);
                let shifted = fx.b.binary(BinaryOp::Sshr, a128, r_clamped);
                if is_sqshlu {
                    clamp(fx, shifted, ty, false)?
                } else {
                    fx.convert_int(shifted, ty, false)?
                }
            } else {
                let r_oob = fx.b.icmp(IntCC::Sge, r, bits_val);
                let r_clamped = fx.b.select(r_oob, zero128, r);
                let shifted = fx.b.binary(BinaryOp::Ushr, a128, r_clamped);
                let raw = fx.b.select(r_oob, zero128, shifted);
                fx.convert_int(raw, ty, false)?
            };
            fx.b.select(left, left_res, right_res)
        }
        _ => return Ok(None),
    }))
}

fn finish<'tcx>(fx: &mut FunctionCx<'_, 'tcx>, dest: CPlace<'tcx>, temp: Option<CPlace<'tcx>>) -> R<()> {
    if let Some(temp) = temp {
        let value = temp.to_cvalue(fx)?;
        dest.write_cvalue(fx, value)?;
    }
    Ok(())
}

fn load_v64<'tcx>(fx: &mut FunctionCx<'_, 'tcx>, value: CValue<'tcx>) -> R<Value> {
    let low = if value.layout.size.bytes() == 8 && matches!(value.layout.backend_repr, rustc_abi::BackendRepr::Scalar(_)) {
        let raw = value.load_scalar(fx)?;
        fx.convert_int_or_bits(raw, Type::I64)?
    } else {
        let ptr = ptr_of(fx, value)?;
        ld(fx, ptr, Type::I64, 0)
    };
    let splat = fx.b.splat(Lanes::I64x2, low);
    let zero = fx.b.iconst(Type::I64, 0);
    Ok(fx.b.insert_lane(Lanes::I64x2, splat, zero, 1))
}

fn write_v64<'tcx>(fx: &mut FunctionCx<'_, 'tcx>, dest: CPlace<'tcx>, vec: Value) -> R<()> {
    let low = fx.b.extract_lane(Lanes::I64x2, vec, 0);
    if dest.layout.size.bytes() == 8 && matches!(dest.layout.backend_repr, rustc_abi::BackendRepr::Scalar(_)) {
        crate::simd::write_scalar(fx, dest, low)
    } else {
        let (out, temp) = out_ptr(fx, dest)?;
        fx.b.store(MemFlags::aligned(1), low, out, 0);
        finish(fx, dest, temp)
    }
}

fn out_ptr<'tcx>(fx: &mut FunctionCx<'_, 'tcx>, dest: CPlace<'tcx>) -> R<(Value, Option<CPlace<'tcx>>)> {
    if dest.is_vars() {
        let temp = CPlace::new_stack_slot(fx, dest.layout)?;
        let (ptr, _) = temp.addr()?;
        return Ok((ptr, Some(temp)));
    }
    let (ptr, _) = dest.addr()?;
    Ok((ptr, None))
}

pub fn float_shape_pub(text: &str) -> Option<(u64, Type)> {
    float_shape(text)
}

fn float_shape(text: &str) -> Option<(u64, Type)> {
    let body = text.strip_prefix('v')?;
    let split = body.find('f')?;
    let count: u64 = body[..split].parse().ok()?;
    let ty = match &body[split..] {
        "f32" => Type::F32,
        "f64" => Type::F64,
        _ => return None,
    };
    (count > 0 && count * u64::from(ty.bytes()) <= 32).then_some((count, ty))
}

pub fn lower_vector_float_to_int<'tcx>(fx: &mut FunctionCx<'_, 'tcx>, name: &str, values: &[CValue<'tcx>], dest: CPlace<'tcx>) -> R<bool> {
    let (signed, rest) = if let Some(rest) = name.strip_prefix("llvm.fptosi.sat.") {
        (true, rest)
    } else if let Some(rest) = name.strip_prefix("llvm.fptoui.sat.") {
        (false, rest)
    } else {
        return Ok(false);
    };
    let Some((result, source)) = rest.split_once('.') else {
        return Ok(false);
    };
    let (Some(result_shape), Some((count, float_ty))) = (shape_any(result), float_shape(source)) else {
        return Ok(false);
    };
    if values.len() != 1 || result_shape.count != count {
        return Ok(false);
    }
    let op = if signed { CastOp::FtoSSat } else { CastOp::FtoUSat };
    let ptr = ptr_of(fx, values[0])?;
    let (out, temp) = out_ptr(fx, dest)?;
    for index in 0..count {
        let lane = ld(fx, ptr, float_ty, index);
        let converted = fx.b.cast(op, result_shape.ty, lane);
        st(fx, out, index, converted);
    }
    finish(fx, dest, temp)?;
    Ok(true)
}

fn shape_any(text: &str) -> Option<Shape> {
    let body = text.strip_prefix('v')?;
    let split = body.find('i')?;
    let count: u64 = body[..split].parse().ok()?;
    let ty = match &body[split..] {
        "i8" => Type::I8,
        "i16" => Type::I16,
        "i32" => Type::I32,
        "i64" => Type::I64,
        _ => return None,
    };
    (count > 0 && count * u64::from(ty.bytes()) <= 32).then_some(Shape { count, ty })
}

fn arm_op(name: &str) -> Option<ArmOp> {
    Some(match name {
        "llvm.aarch64.crypto.aese" => ArmOp::Aese,
        "llvm.aarch64.crypto.aesd" => ArmOp::Aesd,
        "llvm.aarch64.crypto.aesmc" => ArmOp::Aesmc,
        "llvm.aarch64.crypto.aesimc" => ArmOp::Aesimc,
        "llvm.aarch64.crypto.sha1c" => ArmOp::Sha1c,
        "llvm.aarch64.crypto.sha1p" => ArmOp::Sha1p,
        "llvm.aarch64.crypto.sha1m" => ArmOp::Sha1m,
        "llvm.aarch64.crypto.sha1h" => ArmOp::Sha1h,
        "llvm.aarch64.crypto.sha1su0" => ArmOp::Sha1su0,
        "llvm.aarch64.crypto.sha1su1" => ArmOp::Sha1su1,
        "llvm.aarch64.crypto.sha256h" => ArmOp::Sha256h,
        "llvm.aarch64.crypto.sha256h2" => ArmOp::Sha256h2,
        "llvm.aarch64.crypto.sha256su0" => ArmOp::Sha256su0,
        "llvm.aarch64.crypto.sha256su1" => ArmOp::Sha256su1,
        "llvm.aarch64.crypto.sha512h" => ArmOp::Sha512h,
        "llvm.aarch64.crypto.sha512h2" => ArmOp::Sha512h2,
        "llvm.aarch64.crypto.sha512su0" => ArmOp::Sha512su0,
        "llvm.aarch64.crypto.sha512su1" => ArmOp::Sha512su1,
        "llvm.aarch64.crypto.bcax" => ArmOp::Bcax,
        "llvm.aarch64.crypto.eor3" => ArmOp::Eor3,
        "llvm.aarch64.crypto.rax1" => ArmOp::Rax1,
        "llvm.aarch64.crypto.xar" => ArmOp::Xar,
        "llvm.aarch64.neon.pmull64" => ArmOp::Pmull64,
        "llvm.aarch64.crc32b" => ArmOp::Crc32b,
        "llvm.aarch64.crc32h" => ArmOp::Crc32h,
        "llvm.aarch64.crc32w" => ArmOp::Crc32w,
        "llvm.aarch64.crc32x" => ArmOp::Crc32x,
        "llvm.aarch64.crc32cb" => ArmOp::Crc32cb,
        "llvm.aarch64.crc32ch" => ArmOp::Crc32ch,
        "llvm.aarch64.crc32cw" => ArmOp::Crc32cw,
        "llvm.aarch64.crc32cx" => ArmOp::Crc32cx,
        "llvm.roundeven.v4f32" => ArmOp::Frintn32,
        "llvm.roundeven.v2f64" => ArmOp::Frintn64,
        _ if name.starts_with("llvm.aarch64.crypto.bcaxu.") || name.starts_with("llvm.aarch64.crypto.bcaxs.") => ArmOp::Bcax,
        _ if name.starts_with("llvm.aarch64.crypto.eor3u.") || name.starts_with("llvm.aarch64.crypto.eor3s.") => ArmOp::Eor3,
        _ if name.starts_with("llvm.aarch64.crypto.rax1.") => ArmOp::Rax1,
        _ if name.starts_with("llvm.aarch64.crypto.xar.") => ArmOp::Xar,
        _ => return None,
    })
}

pub fn lower_arm_intrinsic<'tcx>(fx: &mut FunctionCx<'_, 'tcx>, name: &str, values: &[CValue<'tcx>], dest: CPlace<'tcx>) -> R<bool> {
    if matches!(name, "llvm.roundeven.f32" | "llvm.roundeven.f64") && values.len() == 1 {
        let arg = values[0].load_scalar(fx)?;
        let res = fx.b.unary(nanorust_ir::UnaryOp::Nearest, arg);
        crate::simd::write_scalar(fx, dest, res)?;
        return Ok(true);
    }
    if name == "llvm.roundeven.v2f32"
        && fx.tcx.sess.target.arch == rustc_target::spec::Arch::AArch64
        && values.len() == 1
        && dest.layout.size.bytes() == 8
    {
        let v = load_v64(fx, values[0])?;
        let r = fx.b.arm(ArmOp::Frintn32, &[v]);
        write_v64(fx, dest, r)?;
        return Ok(true);
    }
    if let Some(suffix) = name.strip_prefix("llvm.nearbyint.")
        && values.len() == 1
    {
        if let Some(ty) = scalar_float_type(suffix) {
            let arg = values[0].load_scalar(fx)?;
            let res = if fx.tcx.sess.target.arch == rustc_target::spec::Arch::AArch64 {
                let arm = if ty == Type::F32 { ArmOp::FrintiS32 } else { ArmOp::FrintiD64 };
                fx.b.arm(arm, &[arg])
            } else {
                fx.b.unary(nanorust_ir::UnaryOp::Nearest, arg)
            };
            crate::simd::write_scalar(fx, dest, res)?;
            return Ok(true);
        }
        if let Some((count, ty)) = float_shape(suffix) {
            let bytes = count * u64::from(ty.bytes());
            if fx.tcx.sess.target.arch == rustc_target::spec::Arch::AArch64 {
                let arm = if ty == Type::F32 { ArmOp::Frinti32 } else { ArmOp::Frinti64 };
                if bytes == 16 && is_simd128(fx.tcx, values[0].layout) && is_simd128(fx.tcx, dest.layout) {
                    let v = crate::simd::v128(fx, values[0])?;
                    let r = fx.b.arm(arm, &[v]);
                    dest.write_cvalue(fx, CValue::by_val(r, dest.layout))?;
                    return Ok(true);
                }
                if bytes == 8 && dest.layout.size.bytes() == 8 {
                    let v = load_v64(fx, values[0])?;
                    let r = fx.b.arm(arm, &[v]);
                    write_v64(fx, dest, r)?;
                    return Ok(true);
                }
            }
            let ptr = ptr_of(fx, values[0])?;
            let (out, temp) = out_ptr(fx, dest)?;
            for index in 0..count {
                let lane = ld(fx, ptr, ty, index);
                let rounded = fx.b.unary(nanorust_ir::UnaryOp::Nearest, lane);
                st(fx, out, index, rounded);
            }
            finish(fx, dest, temp)?;
            return Ok(true);
        }
    }
    let Some(op) = arm_op(name) else {
        return Ok(false);
    };
    if fx.tcx.sess.target.arch != rustc_target::spec::Arch::AArch64 || values.len() != op.arity() {
        return Ok(false);
    }
    let types = op.operand_types();
    let mut operands = Vec::with_capacity(values.len());
    for (value, ty) in values.iter().zip(types) {
        if ty == Type::V128 {
            if !is_simd128(fx.tcx, value.layout) {
                return Ok(false);
            }
            operands.push(crate::simd::v128(fx, *value)?);
        } else {
            let scalar = value.load_scalar(fx)?;
            operands.push(fx.convert_int(scalar, ty, false)?);
        }
    }
    if op.result_type() == Type::V128 && !is_simd128(fx.tcx, dest.layout) {
        return Ok(false);
    }
    let result = fx.b.arm(op, &operands);
    if op.result_type() == Type::V128 {
        dest.write_cvalue(fx, CValue::by_val(result, dest.layout))?;
    } else {
        crate::simd::write_scalar(fx, dest, result)?;
    }
    Ok(true)
}

fn neon_binary_arm_op(op: &str, shape: Shape) -> Option<ArmOp> {
    let bytes = shape.count * u64::from(shape.ty.bytes());
    let is_pairwise = op.ends_with('p');
    if bytes != 16 && !(bytes == 8 && !is_pairwise) {
        return None;
    }
    Some(match (op, shape.ty) {
        ("sqshl", Type::I8) => ArmOp::Sqshl8,
        ("sqshl", Type::I16) => ArmOp::Sqshl16,
        ("sqshl", Type::I32) => ArmOp::Sqshl32,
        ("sqshl", Type::I64) => ArmOp::Sqshl64,
        ("uqshl", Type::I8) => ArmOp::Uqshl8,
        ("uqshl", Type::I16) => ArmOp::Uqshl16,
        ("uqshl", Type::I32) => ArmOp::Uqshl32,
        ("uqshl", Type::I64) => ArmOp::Uqshl64,
        ("srshl", Type::I8) => ArmOp::Srshl8,
        ("srshl", Type::I16) => ArmOp::Srshl16,
        ("srshl", Type::I32) => ArmOp::Srshl32,
        ("srshl", Type::I64) => ArmOp::Srshl64,
        ("urshl", Type::I8) => ArmOp::Urshl8,
        ("urshl", Type::I16) => ArmOp::Urshl16,
        ("urshl", Type::I32) => ArmOp::Urshl32,
        ("urshl", Type::I64) => ArmOp::Urshl64,
        ("sqrshl", Type::I8) => ArmOp::Sqrshl8,
        ("sqrshl", Type::I16) => ArmOp::Sqrshl16,
        ("sqrshl", Type::I32) => ArmOp::Sqrshl32,
        ("sqrshl", Type::I64) => ArmOp::Sqrshl64,
        ("uqrshl", Type::I8) => ArmOp::Uqrshl8,
        ("uqrshl", Type::I16) => ArmOp::Uqrshl16,
        ("uqrshl", Type::I32) => ArmOp::Uqrshl32,
        ("uqrshl", Type::I64) => ArmOp::Uqrshl64,
        ("shsub", Type::I8) => ArmOp::Shsub8,
        ("shsub", Type::I16) => ArmOp::Shsub16,
        ("shsub", Type::I32) => ArmOp::Shsub32,
        ("uhsub", Type::I8) => ArmOp::Uhsub8,
        ("uhsub", Type::I16) => ArmOp::Uhsub16,
        ("uhsub", Type::I32) => ArmOp::Uhsub32,
        ("umaxp", Type::I8) => ArmOp::Umaxp8,
        ("umaxp", Type::I16) => ArmOp::Umaxp16,
        ("umaxp", Type::I32) => ArmOp::Umaxp32,
        ("smaxp", Type::I8) => ArmOp::Smaxp8,
        ("smaxp", Type::I16) => ArmOp::Smaxp16,
        ("smaxp", Type::I32) => ArmOp::Smaxp32,
        ("uminp", Type::I8) => ArmOp::Uminp8,
        ("uminp", Type::I16) => ArmOp::Uminp16,
        ("uminp", Type::I32) => ArmOp::Uminp32,
        ("sminp", Type::I8) => ArmOp::Sminp8,
        ("sminp", Type::I16) => ArmOp::Sminp16,
        ("sminp", Type::I32) => ArmOp::Sminp32,
        ("uabd", Type::I8) => ArmOp::Uabd8,
        ("uabd", Type::I16) => ArmOp::Uabd16,
        ("uabd", Type::I32) => ArmOp::Uabd32,
        ("sabd", Type::I8) => ArmOp::Sabd8,
        ("sabd", Type::I16) => ArmOp::Sabd16,
        ("sabd", Type::I32) => ArmOp::Sabd32,
        ("uhadd", Type::I8) => ArmOp::Uhadd8,
        ("uhadd", Type::I16) => ArmOp::Uhadd16,
        ("uhadd", Type::I32) => ArmOp::Uhadd32,
        ("shadd", Type::I8) => ArmOp::Shadd8,
        ("shadd", Type::I16) => ArmOp::Shadd16,
        ("shadd", Type::I32) => ArmOp::Shadd32,
        ("sqdmulh", Type::I16) => ArmOp::Sqdmulh16,
        ("sqdmulh", Type::I32) => ArmOp::Sqdmulh32,
        _ => return None,
    })
}

fn neon_reduction_arm_op(op: &str, shape: Shape) -> Option<ArmOp> {
    if shape.count * u64::from(shape.ty.bytes()) != 16 {
        return None;
    }
    Some(match (op, shape.ty) {
        ("umaxv", Type::I8) => ArmOp::Umaxv8,
        ("umaxv", Type::I16) => ArmOp::Umaxv16,
        ("umaxv", Type::I32) => ArmOp::Umaxv32,
        ("smaxv", Type::I8) => ArmOp::Smaxv8,
        ("smaxv", Type::I16) => ArmOp::Smaxv16,
        ("smaxv", Type::I32) => ArmOp::Smaxv32,
        ("uminv", Type::I8) => ArmOp::Uminv8,
        ("uminv", Type::I16) => ArmOp::Uminv16,
        ("uminv", Type::I32) => ArmOp::Uminv32,
        ("sminv", Type::I8) => ArmOp::Sminv8,
        ("sminv", Type::I16) => ArmOp::Sminv16,
        ("sminv", Type::I32) => ArmOp::Sminv32,
        ("uaddlv", Type::I8) => ArmOp::Uaddlv8,
        ("uaddlv", Type::I16) => ArmOp::Uaddlv16,
        ("uaddlv", Type::I32) => ArmOp::Uaddlv32,
        ("saddlv", Type::I8) => ArmOp::Saddlv8,
        ("saddlv", Type::I16) => ArmOp::Saddlv16,
        ("saddlv", Type::I32) => ArmOp::Saddlv32,
        _ => return None,
    })
}

pub fn lower_neon<'tcx>(fx: &mut FunctionCx<'_, 'tcx>, name: &str, values: &[CValue<'tcx>], dest: CPlace<'tcx>) -> R<bool> {
    let Some(rest) = name.strip_prefix(NEON_PREFIX) else {
        return Ok(false);
    };
    let parts: Vec<&str> = rest.split('.').collect();
    let op = parts[0];
    match (op, &parts[1..]) {
        ("pmull", ["v8i16"]) => {
            if fx.tcx.sess.target.arch != rustc_target::spec::Arch::AArch64 || values.len() != 2 || !is_simd128(fx.tcx, dest.layout) {
                return Ok(false);
            }
            let a = ptr_of(fx, values[0])?;
            let b = ptr_of(fx, values[1])?;
            let lhs = ld(fx, a, Type::I64, 0);
            let rhs = ld(fx, b, Type::I64, 0);
            let result = fx.b.arm(ArmOp::Pmull8, &[lhs, rhs]);
            dest.write_cvalue(fx, CValue::by_val(result, dest.layout))?;
            Ok(true)
        }
        ("pmull2", ["v8i16"]) => {
            if fx.tcx.sess.target.arch != rustc_target::spec::Arch::AArch64 || values.len() != 2 || !is_simd128(fx.tcx, dest.layout) {
                return Ok(false);
            }
            let a = ptr_of(fx, values[0])?;
            let b = ptr_of(fx, values[1])?;
            let lhs = ld(fx, a, Type::I64, 1);
            let rhs = ld(fx, b, Type::I64, 1);
            let result = fx.b.arm(ArmOp::Pmull8, &[lhs, rhs]);
            dest.write_cvalue(fx, CValue::by_val(result, dest.layout))?;
            Ok(true)
        }
        ("pmul", ["v8i8"]) => {
            if fx.tcx.sess.target.arch != rustc_target::spec::Arch::AArch64 || values.len() != 2 {
                return Ok(false);
            }
            let a = ptr_of(fx, values[0])?;
            let b = ptr_of(fx, values[1])?;
            let lhs = ld(fx, a, Type::I64, 0);
            let rhs = ld(fx, b, Type::I64, 0);
            let wide = fx.b.arm(ArmOp::Pmull8, &[lhs, rhs]);
            let packed = fx.b.shuffle(wide, wide, [0, 2, 4, 6, 8, 10, 12, 14, 0, 2, 4, 6, 8, 10, 12, 14]);
            let low = fx.b.extract_lane(Lanes::I64x2, packed, 0);
            let (out, temp) = out_ptr(fx, dest)?;
            st(fx, out, 0, low);
            finish(fx, dest, temp)?;
            Ok(true)
        }
        ("pmul", ["v16i8"]) => {
            if fx.tcx.sess.target.arch != rustc_target::spec::Arch::AArch64 || values.len() != 2 || !is_simd128(fx.tcx, dest.layout) {
                return Ok(false);
            }
            let a = ptr_of(fx, values[0])?;
            let b = ptr_of(fx, values[1])?;
            let a0 = ld(fx, a, Type::I64, 0);
            let b0 = ld(fx, b, Type::I64, 0);
            let a1 = ld(fx, a, Type::I64, 1);
            let b1 = ld(fx, b, Type::I64, 1);
            let lo = fx.b.arm(ArmOp::Pmull8, &[a0, b0]);
            let hi = fx.b.arm(ArmOp::Pmull8, &[a1, b1]);
            let packed = fx.b.shuffle(lo, hi, [0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30]);
            dest.write_cvalue(fx, CValue::by_val(packed, dest.layout))?;
            Ok(true)
        }
        ("umaxv" | "uminv" | "smaxv" | "sminv" | "uaddlv" | "saddlv", [result, vector]) => {
            let (Some(result_ty), Some(shape)) = (scalar_type(result), int_shape(vector)) else {
                return Ok(false);
            };
            if values.len() != 1 {
                return Ok(false);
            }
            if let Some(arm) = neon_reduction_arm_op(op, shape)
                && is_simd128(fx.tcx, values[0].layout)
            {
                let v = crate::simd::v128(fx, values[0])?;
                let scalar = fx.b.arm(arm, &[v]);
                let converted = fx.convert_int(scalar, result_ty, false)?;
                crate::simd::write_scalar(fx, dest, converted)?;
                return Ok(true);
            }
            let signed = op.starts_with('s');
            let ptr = ptr_of(fx, values[0])?;
            let mut acc = ld(fx, ptr, shape.ty, 0);
            if op.ends_with("addlv") {
                acc = fx.convert_int(acc, Type::I64, signed)?;
            }
            for index in 1..shape.count {
                let lane = ld(fx, ptr, shape.ty, index);
                acc = if op.ends_with("addlv") {
                    let lane = fx.convert_int(lane, Type::I64, signed)?;
                    fx.b.binary(BinaryOp::Iadd, acc, lane)
                } else {
                    let cc = if signed { IntCC::Sgt } else { IntCC::Ugt };
                    let greater = fx.b.icmp(cc, lane, acc);
                    if op.contains("max") {
                        fx.b.select(greater, lane, acc)
                    } else {
                        fx.b.select(greater, acc, lane)
                    }
                };
            }
            let value = fx.convert_int(acc, result_ty, signed)?;
            crate::simd::write_scalar(fx, dest, value)?;
            Ok(true)
        }
        ("sqxtn" | "uqxtn" | "sqxtun", [narrow]) => {
            let Some(shape) = int_shape(narrow) else {
                return Ok(false);
            };
            if values.len() != 1 || shape.ty == Type::I64 {
                return Ok(false);
            }
            if shape.count * u64::from(shape.ty.bytes()) == 8 && is_simd128(fx.tcx, values[0].layout) && dest.layout.size.bytes() == 8 {
                let arm = match (op, shape.ty) {
                    ("sqxtn", Type::I8) => ArmOp::Sqxtn16,
                    ("sqxtn", Type::I16) => ArmOp::Sqxtn32,
                    ("sqxtn", _) => ArmOp::Sqxtn64,
                    ("uqxtn", Type::I8) => ArmOp::Uqxtn16,
                    ("uqxtn", Type::I16) => ArmOp::Uqxtn32,
                    ("uqxtn", _) => ArmOp::Uqxtn64,
                    ("sqxtun", Type::I8) => ArmOp::Sqxtun16,
                    ("sqxtun", Type::I16) => ArmOp::Sqxtun32,
                    _ => ArmOp::Sqxtun64,
                };
                let src = crate::simd::v128(fx, values[0])?;
                let narrowed = fx.b.arm(arm, &[src]);
                write_v64(fx, dest, narrowed)?;
                return Ok(true);
            }
            let source_ty = match shape.ty {
                Type::I8 => Type::I16,
                Type::I16 => Type::I32,
                _ => Type::I64,
            };
            let source_signed = op.starts_with('s');
            let result_signed = op == "sqxtn";
            let ptr = ptr_of(fx, values[0])?;
            let (out, temp) = out_ptr(fx, dest)?;
            for index in 0..shape.count {
                let lane = ld(fx, ptr, source_ty, index);
                let wide = fx.convert_int(lane, Type::I128, source_signed)?;
                let narrowed = clamp(fx, wide, shape.ty, result_signed)?;
                st(fx, out, index, narrowed);
            }
            finish(fx, dest, temp)?;
            Ok(true)
        }
        ("sqshrn" | "uqshrn" | "sqshrun" | "sqrshrn" | "uqrshrn" | "sqrshrun", [narrow]) => {
            let Some(shape) = int_shape(narrow) else {
                return Ok(false);
            };
            if values.len() != 2 || shape.ty == Type::I64 {
                return Ok(false);
            }
            let source_ty = match shape.ty {
                Type::I8 => Type::I16,
                Type::I16 => Type::I32,
                _ => Type::I64,
            };
            let source_signed = op.starts_with('s');
            let result_signed = source_signed && !op.ends_with("un");
            let rounding = op.contains("rshr");
            let amount = values[1].load_scalar(fx)?;
            let amount = fx.convert_int(amount, Type::I128, false)?;
            let ptr = ptr_of(fx, values[0])?;
            let (out, temp) = out_ptr(fx, dest)?;
            for index in 0..shape.count {
                let lane = ld(fx, ptr, source_ty, index);
                let mut wide = fx.convert_int(lane, Type::I128, source_signed)?;
                if rounding {
                    let one = imm(fx, Type::I128, 1);
                    let less = fx.b.binary(BinaryOp::Isub, amount, one);
                    let half = fx.b.binary(BinaryOp::Ishl, one, less);
                    wide = fx.b.binary(BinaryOp::Iadd, wide, half);
                }
                let shifted = fx.b.binary(BinaryOp::Sshr, wide, amount);
                let narrowed = clamp(fx, shifted, shape.ty, result_signed)?;
                st(fx, out, index, narrowed);
            }
            finish(fx, dest, temp)?;
            Ok(true)
        }
        ("vsli" | "vsri", [vector]) => {
            let Some(shape) = int_shape(vector) else {
                return Ok(false);
            };
            if values.len() != 3 {
                return Ok(false);
            }
            if op == "vsli"
                && shape.count * u64::from(shape.ty.bytes()) == 16
                && is_simd128(fx.tcx, values[0].layout)
                && is_simd128(fx.tcx, values[1].layout)
                && is_simd128(fx.tcx, dest.layout)
            {
                let arm = match shape.ty {
                    Type::I8 => ArmOp::Sli8,
                    Type::I16 => ArmOp::Sli16,
                    Type::I32 => ArmOp::Sli32,
                    _ => ArmOp::Sli64,
                };
                let a = crate::simd::v128(fx, values[0])?;
                let b = crate::simd::v128(fx, values[1])?;
                let shift = values[2].load_scalar(fx)?;
                let shift32 = fx.convert_int(shift, Type::I32, false)?;
                let r = fx.b.arm(arm, &[a, b, shift32]);
                dest.write_cvalue(fx, CValue::by_val(r, dest.layout))?;
                return Ok(true);
            }
            let a = ptr_of(fx, values[0])?;
            let b = ptr_of(fx, values[1])?;
            let shift = values[2].load_scalar(fx)?;
            let (out, temp) = out_ptr(fx, dest)?;
            if op == "vsli" {
                let shift64 = fx.convert_int(shift, Type::I64, false)?;
                let shift_lane = fx.convert_int(shift64, shape.ty, false)?;
                let one64 = imm(fx, Type::I64, 1);
                let shifted_one = fx.b.binary(BinaryOp::Ishl, one64, shift64);
                let mask64 = fx.b.binary(BinaryOp::Isub, shifted_one, one64);
                let mask = fx.convert_int(mask64, shape.ty, false)?;
                for index in 0..shape.count {
                    let x = ld(fx, a, shape.ty, index);
                    let y = ld(fx, b, shape.ty, index);
                    let kept = fx.b.binary(BinaryOp::Band, x, mask);
                    let shifted = fx.b.binary(BinaryOp::Ishl, y, shift_lane);
                    let r = fx.b.binary(BinaryOp::Bor, shifted, kept);
                    st(fx, out, index, r);
                }
            } else {
                let shift128 = fx.convert_int(shift, Type::I128, false)?;
                let bits = u128::from(shape.ty.bits());
                let lane_mask = fx.b.iconst(Type::I128, (1u128 << bits) - 1);
                let keep_lo = fx.b.binary(BinaryOp::Ushr, lane_mask, shift128);
                let keep_mask = fx.b.binary(BinaryOp::Bxor, lane_mask, keep_lo);
                for index in 0..shape.count {
                    let raw_x = ld(fx, a, shape.ty, index);
                    let raw_y = ld(fx, b, shape.ty, index);
                    let x = fx.convert_int(raw_x, Type::I128, false)?;
                    let y = fx.convert_int(raw_y, Type::I128, false)?;
                    let kept = fx.b.binary(BinaryOp::Band, x, keep_mask);
                    let shifted = fx.b.binary(BinaryOp::Ushr, y, shift128);
                    let combined = fx.b.binary(BinaryOp::Bor, shifted, kept);
                    let r = fx.convert_int(combined, shape.ty, false)?;
                    st(fx, out, index, r);
                }
            }
            finish(fx, dest, temp)?;
            Ok(true)
        }
        ("uaddlp" | "saddlp", [result, source]) => {
            let (Some(result_shape), Some(source_shape)) = (int_shape(result), int_shape(source)) else {
                return Ok(false);
            };
            if values.len() != 1 || source_shape.count != 2 * result_shape.count {
                return Ok(false);
            }
            if source_shape.count * u64::from(source_shape.ty.bytes()) == 16
                && is_simd128(fx.tcx, values[0].layout)
                && is_simd128(fx.tcx, dest.layout)
            {
                let arm = match (op, source_shape.ty) {
                    ("uaddlp", Type::I8) => ArmOp::Uaddlp8,
                    ("uaddlp", Type::I16) => ArmOp::Uaddlp16,
                    ("uaddlp", _) => ArmOp::Uaddlp32,
                    ("saddlp", Type::I8) => ArmOp::Saddlp8,
                    ("saddlp", Type::I16) => ArmOp::Saddlp16,
                    _ => ArmOp::Saddlp32,
                };
                let src = crate::simd::v128(fx, values[0])?;
                let r = fx.b.arm(arm, &[src]);
                dest.write_cvalue(fx, CValue::by_val(r, dest.layout))?;
                return Ok(true);
            }
            let signed = op == "saddlp";
            let ptr = ptr_of(fx, values[0])?;
            let (out, temp) = out_ptr(fx, dest)?;
            for index in 0..result_shape.count {
                let x = ld(fx, ptr, source_shape.ty, 2 * index);
                let y = ld(fx, ptr, source_shape.ty, 2 * index + 1);
                let x = fx.convert_int(x, result_shape.ty, signed)?;
                let y = fx.convert_int(y, result_shape.ty, signed)?;
                let sum = fx.b.binary(BinaryOp::Iadd, x, y);
                st(fx, out, index, sum);
            }
            finish(fx, dest, temp)?;
            Ok(true)
        }
        ("umull" | "smull", [wide]) => {
            let Some(shape) = int_shape(wide) else {
                return Ok(false);
            };
            if values.len() != 2 || shape.ty == Type::I8 {
                return Ok(false);
            }
            if shape.count * u64::from(shape.ty.bytes()) == 16
                && values[0].layout.size.bytes() == 8
                && values[1].layout.size.bytes() == 8
                && is_simd128(fx.tcx, dest.layout)
            {
                let arm = match (op, shape.ty) {
                    ("umull", Type::I16) => ArmOp::Umull8,
                    ("umull", Type::I32) => ArmOp::Umull16,
                    ("umull", _) => ArmOp::Umull32,
                    ("smull", Type::I16) => ArmOp::Smull8,
                    ("smull", Type::I32) => ArmOp::Smull16,
                    _ => ArmOp::Smull32,
                };
                let a = load_v64(fx, values[0])?;
                let b = load_v64(fx, values[1])?;
                let r = fx.b.arm(arm, &[a, b]);
                dest.write_cvalue(fx, CValue::by_val(r, dest.layout))?;
                return Ok(true);
            }
            let narrow_ty = match shape.ty {
                Type::I16 => Type::I8,
                Type::I32 => Type::I16,
                _ => Type::I32,
            };
            let signed = op == "smull";
            let a = ptr_of(fx, values[0])?;
            let b = ptr_of(fx, values[1])?;
            let (out, temp) = out_ptr(fx, dest)?;
            for index in 0..shape.count {
                let x = ld(fx, a, narrow_ty, index);
                let y = ld(fx, b, narrow_ty, index);
                let x = fx.convert_int(x, shape.ty, signed)?;
                let y = fx.convert_int(y, shape.ty, signed)?;
                let product = fx.b.binary(BinaryOp::Imul, x, y);
                st(fx, out, index, product);
            }
            finish(fx, dest, temp)?;
            Ok(true)
        }
        ("st1x2" | "st1x3" | "st1x4", [vector, "p0"]) => {
            let Some(shape) = mem_shape(vector) else {
                return Ok(false);
            };
            let count = usize::from(op.as_bytes()[4] - b'0');
            if values.len() != count + 1 {
                return Ok(false);
            }
            let vec_bytes = shape.count * u64::from(shape.ty.bytes());
            let ptr = values[count].load_scalar(fx)?;
            for (index, &value) in values[..count].iter().enumerate() {
                let offset = (index as u64 * vec_bytes) as i32;
                if vec_bytes == 16 && is_simd128(fx.tcx, value.layout) {
                    let v = crate::simd::v128(fx, value)?;
                    fx.b.store(MemFlags::aligned(1), v, ptr, offset);
                } else if vec_bytes == 8 {
                    let src = ptr_of(fx, value)?;
                    let v = ld(fx, src, Type::I64, 0);
                    fx.b.store(MemFlags::aligned(1), v, ptr, offset);
                } else {
                    let src = ptr_of(fx, value)?;
                    let lo = ld(fx, src, Type::I64, 0);
                    let hi = ld(fx, src, Type::I64, 1);
                    fx.b.store(MemFlags::aligned(1), lo, ptr, offset);
                    fx.b.store(MemFlags::aligned(1), hi, ptr, offset + 8);
                }
            }
            Ok(true)
        }
        ("ld1x2" | "ld1x3" | "ld1x4", [vector, "p0"]) => {
            let Some(shape) = mem_shape(vector) else {
                return Ok(false);
            };
            let count = usize::from(op.as_bytes()[4] - b'0');
            let vec_bytes = shape.count * u64::from(shape.ty.bytes());
            if values.len() != 1 || dest.layout.size.bytes() != count as u64 * vec_bytes {
                return Ok(false);
            }
            let ptr = values[0].load_scalar(fx)?;
            let (out, temp) = out_ptr(fx, dest)?;
            for index in 0..count {
                let offset = (index as u64 * vec_bytes) as i32;
                if vec_bytes == 16 {
                    let v = fx.b.load(Type::V128, MemFlags::aligned(1), ptr, offset);
                    fx.b.store(MemFlags::aligned(1), v, out, offset);
                } else {
                    let v = fx.b.load(Type::I64, MemFlags::aligned(1), ptr, offset);
                    fx.b.store(MemFlags::aligned(1), v, out, offset);
                }
            }
            finish(fx, dest, temp)?;
            Ok(true)
        }
        ("st2" | "st3" | "st4", [vector, "p0"]) => {
            let Some(shape) = mem_shape(vector) else {
                return Ok(false);
            };
            let count = usize::from(op.as_bytes()[2] - b'0');
            if values.len() != count + 1 {
                return Ok(false);
            }
            let ptr = values[count].load_scalar(fx)?;
            if count == 2
                && shape.count * u64::from(shape.ty.bytes()) == 16
                && is_simd128(fx.tcx, values[0].layout)
                && is_simd128(fx.tcx, values[1].layout)
            {
                let (zip1_op, zip2_op) = match shape.ty.bytes() {
                    1 => (ArmOp::Zip1_8, ArmOp::Zip2_8),
                    2 => (ArmOp::Zip1_16, ArmOp::Zip2_16),
                    4 => (ArmOp::Zip1_32, ArmOp::Zip2_32),
                    _ => (ArmOp::Zip1_64, ArmOp::Zip2_64),
                };
                let a = crate::simd::v128(fx, values[0])?;
                let b = crate::simd::v128(fx, values[1])?;
                let lo = fx.b.arm(zip1_op, &[a, b]);
                let hi = fx.b.arm(zip2_op, &[a, b]);
                fx.b.store(MemFlags::aligned(1), lo, ptr, 0);
                fx.b.store(MemFlags::aligned(1), hi, ptr, 16);
                return Ok(true);
            }
            let mut srcs = Vec::with_capacity(count);
            for &value in &values[..count] {
                srcs.push(ptr_of(fx, value)?);
            }
            for lane in 0..shape.count {
                for (reg_index, &src) in srcs.iter().enumerate() {
                    let v = ld(fx, src, shape.ty, lane);
                    st(fx, ptr, lane * count as u64 + reg_index as u64, v);
                }
            }
            Ok(true)
        }
        ("ld2" | "ld3" | "ld4", [vector, "p0"]) => {
            let Some(shape) = mem_shape(vector) else {
                return Ok(false);
            };
            let count = usize::from(op.as_bytes()[2] - b'0');
            let vec_bytes = shape.count * u64::from(shape.ty.bytes());
            if values.len() != 1 || dest.layout.size.bytes() != count as u64 * vec_bytes {
                return Ok(false);
            }
            let ptr = values[0].load_scalar(fx)?;
            let (out, temp) = out_ptr(fx, dest)?;
            if count == 2 && vec_bytes == 16 {
                let (uzp1_op, uzp2_op) = match shape.ty.bytes() {
                    1 => (ArmOp::Uzp1_8, ArmOp::Uzp2_8),
                    2 => (ArmOp::Uzp1_16, ArmOp::Uzp2_16),
                    4 => (ArmOp::Uzp1_32, ArmOp::Uzp2_32),
                    _ => (ArmOp::Uzp1_64, ArmOp::Uzp2_64),
                };
                let v0 = fx.b.load(Type::V128, MemFlags::aligned(1), ptr, 0);
                let v1 = fx.b.load(Type::V128, MemFlags::aligned(1), ptr, 16);
                let even = fx.b.arm(uzp1_op, &[v0, v1]);
                let odd = fx.b.arm(uzp2_op, &[v0, v1]);
                fx.b.store(MemFlags::aligned(1), even, out, 0);
                fx.b.store(MemFlags::aligned(1), odd, out, 16);
                finish(fx, dest, temp)?;
                return Ok(true);
            }
            for reg_index in 0..count {
                for lane in 0..shape.count {
                    let v = ld(fx, ptr, shape.ty, lane * count as u64 + reg_index as u64);
                    st(fx, out, reg_index as u64 * shape.count + lane, v);
                }
            }
            finish(fx, dest, temp)?;
            Ok(true)
        }
        (table_op, [result]) if table_op.len() == 4 && (table_op.starts_with("tbl") || table_op.starts_with("tbx")) => {
            let Some(shape) = int_shape(result) else {
                return Ok(false);
            };
            let extended = table_op.starts_with("tbx");
            let tables = usize::from(table_op.as_bytes()[3].wrapping_sub(b'0'));
            if !(1..=4).contains(&tables) || values.len() != tables + 1 + usize::from(extended) || shape.ty != Type::I8 {
                return Ok(false);
            }
            let first = usize::from(extended);
            let all_tables_128 = values[first..first + tables].iter().all(|v| is_simd128(fx.tcx, v.layout));
            if all_tables_128 && (shape.count == 16 || shape.count == 8) {
                let arm = match (extended, tables) {
                    (false, 1) => ArmOp::Tbl1,
                    (false, 2) => ArmOp::Tbl2,
                    (false, 3) => ArmOp::Tbl3,
                    (false, _) => ArmOp::Tbl4,
                    (true, 1) => ArmOp::Tbx1,
                    (true, 2) => ArmOp::Tbx2,
                    (true, 3) => ArmOp::Tbx3,
                    (true, _) => ArmOp::Tbx4,
                };
                let mut args = Vec::with_capacity(values.len());
                if extended {
                    if shape.count == 16 && is_simd128(fx.tcx, values[0].layout) {
                        args.push(crate::simd::v128(fx, values[0])?);
                    } else if shape.count == 8 && values[0].layout.size.bytes() == 8 {
                        args.push(load_v64(fx, values[0])?);
                    }
                }
                if !extended || args.len() == 1 {
                    for &tv in &values[first..first + tables] {
                        args.push(crate::simd::v128(fx, tv)?);
                    }
                    let idx_val = values[first + tables];
                    let ok = if shape.count == 16 && is_simd128(fx.tcx, idx_val.layout) && is_simd128(fx.tcx, dest.layout) {
                        args.push(crate::simd::v128(fx, idx_val)?);
                        let r = fx.b.arm(arm, &args);
                        dest.write_cvalue(fx, CValue::by_val(r, dest.layout))?;
                        true
                    } else if shape.count == 8 && idx_val.layout.size.bytes() == 8 && dest.layout.size.bytes() == 8 {
                        args.push(load_v64(fx, idx_val)?);
                        let r = fx.b.arm(arm, &args);
                        write_v64(fx, dest, r)?;
                        true
                    } else {
                        false
                    };
                    if ok {
                        return Ok(true);
                    }
                }
            }
            let first = usize::from(extended);
            let mut table_ptrs = Vec::with_capacity(tables);
            for value in &values[first..first + tables] {
                table_ptrs.push(ptr_of(fx, *value)?);
            }
            let indices = ptr_of(fx, values[first + tables])?;
            let fallback = if extended { Some(ptr_of(fx, values[0])?) } else { None };
            let (out, temp) = out_ptr(fx, dest)?;
            for index in 0..shape.count {
                let selector = ld(fx, indices, Type::I8, index);
                let mut value = match fallback {
                    Some(fallback) => ld(fx, fallback, Type::I8, index),
                    None => imm(fx, Type::I8, 0),
                };
                for (table, &table_ptr) in table_ptrs.iter().enumerate() {
                    let base_index = imm(fx, Type::I8, 16 * table as i128);
                    let local = fx.b.binary(BinaryOp::Isub, selector, base_index);
                    let limit = imm(fx, Type::I8, 16);
                    let inside = fx.b.icmp(IntCC::Ult, local, limit);
                    let zero8 = imm(fx, Type::I8, 0);
                    let safe = fx.b.select(inside, local, zero8);
                    let offset = fx.b.cast(CastOp::Zext, Type::I64, safe);
                    let base = fx.b.cast(CastOp::Bitcast, Type::I64, table_ptr);
                    let addr = fx.b.binary(BinaryOp::Iadd, base, offset);
                    let addr = fx.b.cast(CastOp::Bitcast, Type::Ptr, addr);
                    let picked = ld(fx, addr, Type::I8, 0);
                    value = fx.b.select(inside, picked, value);
                }
                st(fx, out, index, value);
            }
            finish(fx, dest, temp)?;
            Ok(true)
        }
        ("fmaxnmv" | "fminnmv" | "fmaxv" | "fminv" | "faddv", [result_str, vector_str]) => {
            let result_ty = match *result_str {
                "f32" => Type::F32,
                "f64" => Type::F64,
                _ => match float_shape(result_str) {
                    Some((_, ty)) => ty,
                    None => return Ok(false),
                },
            };
            let Some(shape) = shape(vector_str) else {
                return Ok(false);
            };
            if values.len() != 1 || !shape.ty.is_float() || shape.ty != result_ty {
                return Ok(false);
            }
            if op == "faddv" && fx.tcx.sess.target.arch == rustc_target::spec::Arch::AArch64 {
                if shape.ty == Type::F32 && shape.count == 4 && is_simd128(fx.tcx, values[0].layout) {
                    let src = crate::simd::v128(fx, values[0])?;
                    let r = fx.b.arm(ArmOp::Faddv32, &[src]);
                    crate::simd::write_scalar(fx, dest, r)?;
                    return Ok(true);
                }
                if shape.ty == Type::F32 && shape.count == 2 && values[0].layout.size.bytes() == 8 {
                    let src = load_v64(fx, values[0])?;
                    let r = fx.b.arm(ArmOp::Faddv32x2, &[src]);
                    crate::simd::write_scalar(fx, dest, r)?;
                    return Ok(true);
                }
                if shape.ty == Type::F64 && shape.count == 2 && is_simd128(fx.tcx, values[0].layout) {
                    let src = crate::simd::v128(fx, values[0])?;
                    let r = fx.b.arm(ArmOp::Faddv64, &[src]);
                    crate::simd::write_scalar(fx, dest, r)?;
                    return Ok(true);
                }
            }
            if shape.ty == Type::F32 && shape.count == 4 && is_simd128(fx.tcx, values[0].layout) && op != "faddv" {
                let arm = match op {
                    "fmaxnmv" => ArmOp::Fmaxnmv32,
                    "fminnmv" => ArmOp::Fminnmv32,
                    "fmaxv" => ArmOp::Fmaxv32,
                    _ => ArmOp::Fminv32,
                };
                let src = crate::simd::v128(fx, values[0])?;
                let r = fx.b.arm(arm, &[src]);
                crate::simd::write_scalar(fx, dest, r)?;
                return Ok(true);
            }
            let ptr = ptr_of(fx, values[0])?;
            let acc = if op == "faddv" && shape.count == 4 {
                let a0 = ld(fx, ptr, shape.ty, 0);
                let a1 = ld(fx, ptr, shape.ty, 1);
                let a2 = ld(fx, ptr, shape.ty, 2);
                let a3 = ld(fx, ptr, shape.ty, 3);
                let p0 = fx.b.binary(BinaryOp::Fadd, a0, a1);
                let p1 = fx.b.binary(BinaryOp::Fadd, a2, a3);
                fx.b.binary(BinaryOp::Fadd, p0, p1)
            } else {
                let mut acc = ld(fx, ptr, shape.ty, 0);
                for index in 1..shape.count {
                    let lane = ld(fx, ptr, shape.ty, index);
                    acc = match op {
                        "faddv" => fx.b.binary(BinaryOp::Fadd, acc, lane),
                        "fmaxnmv" => fx.b.binary(BinaryOp::Fmax, acc, lane),
                        "fminnmv" => fx.b.binary(BinaryOp::Fmin, acc, lane),
                        "fmaxv" => ieee_fminmax_nan_prop(fx, true, acc, lane),
                        _ => ieee_fminmax_nan_prop(fx, false, acc, lane),
                    };
                }
                acc
            };
            crate::simd::write_scalar(fx, dest, acc)?;
            Ok(true)
        }
        ("addv", [result_str, vector_str]) => {
            let Some(result_ty) = scalar_type(result_str) else {
                return Ok(false);
            };
            let Some(shape) = shape(vector_str) else {
                return Ok(false);
            };
            if values.len() != 1 || shape.ty.is_float() {
                return Ok(false);
            }
            if shape.count * u64::from(shape.ty.bytes()) == 16 && is_simd128(fx.tcx, values[0].layout) {
                let arm = match shape.ty {
                    Type::I8 => Some(ArmOp::Addv8),
                    Type::I16 => Some(ArmOp::Addv16),
                    Type::I32 => Some(ArmOp::Addv32),
                    _ => None,
                };
                if let Some(arm) = arm {
                    let src = crate::simd::v128(fx, values[0])?;
                    let sum = fx.b.arm(arm, &[src]);
                    let value = fx.convert_int(sum, result_ty, false)?;
                    crate::simd::write_scalar(fx, dest, value)?;
                    return Ok(true);
                }
            }
            let ptr = ptr_of(fx, values[0])?;
            let mut acc = ld(fx, ptr, shape.ty, 0);
            for index in 1..shape.count {
                let lane = ld(fx, ptr, shape.ty, index);
                acc = fx.b.binary(BinaryOp::Iadd, acc, lane);
            }
            let value = fx.convert_int(acc, result_ty, false)?;
            crate::simd::write_scalar(fx, dest, value)?;
            Ok(true)
        }
        ("frecpe" | "frsqrte", [vector_str]) => {
            if let Some(ty) = scalar_float_type(vector_str) {
                if values.len() != 1 {
                    return Ok(false);
                }
                let arg = values[0].load_scalar(fx)?;
                if fx.tcx.sess.target.arch == rustc_target::spec::Arch::AArch64 {
                    let arm = match (op, ty) {
                        ("frecpe", Type::F32) => ArmOp::FrecpeS32,
                        ("frecpe", Type::F64) => ArmOp::FrecpeD64,
                        (_, Type::F32) => ArmOp::FrsqrteS32,
                        _ => ArmOp::FrsqrteD64,
                    };
                    let r = fx.b.arm(arm, &[arg]);
                    crate::simd::write_scalar(fx, dest, r)?;
                    return Ok(true);
                }
                let one_bits = if ty == Type::F32 {
                    f32::to_bits(1.0) as u64
                } else {
                    f64::to_bits(1.0)
                };
                let one = fx.b.fconst(ty, one_bits);
                let result = if op == "frecpe" {
                    fx.b.binary(BinaryOp::Fdiv, one, arg)
                } else {
                    let sq = fx.b.unary(nanorust_ir::UnaryOp::Sqrt, arg);
                    fx.b.binary(BinaryOp::Fdiv, one, sq)
                };
                crate::simd::write_scalar(fx, dest, result)?;
                return Ok(true);
            }
            let Some(shape) = shape(vector_str) else {
                return Ok(false);
            };
            if values.len() != 1 || !shape.ty.is_float() {
                return Ok(false);
            }
            let arm = match (op, shape.ty) {
                ("frecpe", Type::F32) => ArmOp::Frecpe32,
                ("frecpe", Type::F64) => ArmOp::Frecpe64,
                (_, Type::F32) => ArmOp::Frsqrte32,
                _ => ArmOp::Frsqrte64,
            };
            let bytes = shape.count * u64::from(shape.ty.bytes());
            if fx.tcx.sess.target.arch == rustc_target::spec::Arch::AArch64 {
                if bytes == 16 && is_simd128(fx.tcx, values[0].layout) && is_simd128(fx.tcx, dest.layout) {
                    let v = crate::simd::v128(fx, values[0])?;
                    let r = fx.b.arm(arm, &[v]);
                    dest.write_cvalue(fx, CValue::by_val(r, dest.layout))?;
                    return Ok(true);
                }
                if bytes == 8 && dest.layout.size.bytes() == 8 {
                    let v = load_v64(fx, values[0])?;
                    let r = fx.b.arm(arm, &[v]);
                    write_v64(fx, dest, r)?;
                    return Ok(true);
                }
            }
            let one_bits = if shape.ty == Type::F32 {
                f32::to_bits(1.0) as u64
            } else {
                f64::to_bits(1.0)
            };
            let ptr = ptr_of(fx, values[0])?;
            let (out, temp) = out_ptr(fx, dest)?;
            for index in 0..shape.count {
                let lane = ld(fx, ptr, shape.ty, index);
                let result = if op == "frecpe" {
                    let one = fx.b.fconst(shape.ty, one_bits);
                    fx.b.binary(BinaryOp::Fdiv, one, lane)
                } else {
                    let one = fx.b.fconst(shape.ty, one_bits);
                    let sq = fx.b.unary(nanorust_ir::UnaryOp::Sqrt, lane);
                    fx.b.binary(BinaryOp::Fdiv, one, sq)
                };
                st(fx, out, index, result);
            }
            finish(fx, dest, temp)?;
            Ok(true)
        }
        (
            "fcvtns" | "fcvtnu" | "fcvtps" | "fcvtpu" | "fcvtms" | "fcvtmu" | "fcvtzs" | "fcvtzu" | "fcvtas" | "fcvtau",
            [result_str, source_str],
        ) => {
            if let (Some(result_ty), Some(source_ty)) = (scalar_type(result_str), scalar_float_type(source_str)) {
                if values.len() != 1 {
                    return Ok(false);
                }
                let arg = values[0].load_scalar(fx)?;
                if fx.tcx.sess.target.arch == rustc_target::spec::Arch::AArch64 && result_ty.bytes() == source_ty.bytes() {
                    let arm = match (op, source_ty) {
                        ("fcvtns", Type::F32) => Some(ArmOp::FcvtnsS32),
                        ("fcvtns", Type::F64) => Some(ArmOp::FcvtnsD64),
                        ("fcvtnu", Type::F32) => Some(ArmOp::FcvtnuS32),
                        ("fcvtnu", Type::F64) => Some(ArmOp::FcvtnuD64),
                        ("fcvtps", Type::F32) => Some(ArmOp::FcvtpsS32),
                        ("fcvtps", Type::F64) => Some(ArmOp::FcvtpsD64),
                        ("fcvtpu", Type::F32) => Some(ArmOp::FcvtpuS32),
                        ("fcvtpu", Type::F64) => Some(ArmOp::FcvtpuD64),
                        ("fcvtms", Type::F32) => Some(ArmOp::FcvtmsS32),
                        ("fcvtms", Type::F64) => Some(ArmOp::FcvtmsD64),
                        ("fcvtmu", Type::F32) => Some(ArmOp::FcvtmuS32),
                        ("fcvtmu", Type::F64) => Some(ArmOp::FcvtmuD64),
                        ("fcvtzs", Type::F32) => Some(ArmOp::FcvtzsS32),
                        ("fcvtzs", Type::F64) => Some(ArmOp::FcvtzsD64),
                        ("fcvtzu", Type::F32) => Some(ArmOp::FcvtzuS32),
                        ("fcvtzu", Type::F64) => Some(ArmOp::FcvtzuD64),
                        ("fcvtas", Type::F32) => Some(ArmOp::FcvtasS32),
                        ("fcvtas", Type::F64) => Some(ArmOp::FcvtasD64),
                        ("fcvtau", Type::F32) => Some(ArmOp::FcvtauS32),
                        ("fcvtau", Type::F64) => Some(ArmOp::FcvtauD64),
                        _ => None,
                    };
                    if let Some(arm) = arm {
                        let r = fx.b.arm(arm, &[arg]);
                        crate::simd::write_scalar(fx, dest, r)?;
                        return Ok(true);
                    }
                }
                let rounded = match op {
                    "fcvtns" | "fcvtnu" => fx.b.unary(nanorust_ir::UnaryOp::Nearest, arg),
                    "fcvtps" | "fcvtpu" => fx.b.unary(nanorust_ir::UnaryOp::Ceil, arg),
                    "fcvtms" | "fcvtmu" => fx.b.unary(nanorust_ir::UnaryOp::Floor, arg),
                    "fcvtzs" | "fcvtzu" => fx.b.unary(nanorust_ir::UnaryOp::Ftrunc, arg),
                    _ => arg,
                };
                let cast_op = if op.ends_with('s') { CastOp::FtoSSat } else { CastOp::FtoUSat };
                let converted = fx.b.cast(cast_op, result_ty, rounded);
                crate::simd::write_scalar(fx, dest, converted)?;
                return Ok(true);
            }
            let Some(result_shape) = shape(result_str) else {
                return Ok(false);
            };
            let Some(source_shape) = shape(source_str) else {
                return Ok(false);
            };
            if values.len() != 1 || !source_shape.ty.is_float() || result_shape.count != source_shape.count {
                return Ok(false);
            }
            if fx.tcx.sess.target.arch == rustc_target::spec::Arch::AArch64 && result_shape.ty.bytes() == source_shape.ty.bytes() {
                let arm = match (op, source_shape.ty) {
                    ("fcvtns", Type::F32) => Some(ArmOp::Fcvtns32),
                    ("fcvtns", Type::F64) => Some(ArmOp::Fcvtns64),
                    ("fcvtnu", Type::F32) => Some(ArmOp::Fcvtnu32),
                    ("fcvtnu", Type::F64) => Some(ArmOp::Fcvtnu64),
                    ("fcvtps", Type::F32) => Some(ArmOp::Fcvtps32),
                    ("fcvtps", Type::F64) => Some(ArmOp::Fcvtps64),
                    ("fcvtpu", Type::F32) => Some(ArmOp::Fcvtpu32),
                    ("fcvtpu", Type::F64) => Some(ArmOp::Fcvtpu64),
                    ("fcvtms", Type::F32) => Some(ArmOp::Fcvtms32),
                    ("fcvtms", Type::F64) => Some(ArmOp::Fcvtms64),
                    ("fcvtmu", Type::F32) => Some(ArmOp::Fcvtmu32),
                    ("fcvtmu", Type::F64) => Some(ArmOp::Fcvtmu64),
                    ("fcvtzs", Type::F32) => Some(ArmOp::Fcvtzs32),
                    ("fcvtzs", Type::F64) => Some(ArmOp::Fcvtzs64),
                    ("fcvtzu", Type::F32) => Some(ArmOp::Fcvtzu32),
                    ("fcvtzu", Type::F64) => Some(ArmOp::Fcvtzu64),
                    ("fcvtas", Type::F32) => Some(ArmOp::Fcvtas32),
                    ("fcvtas", Type::F64) => Some(ArmOp::Fcvtas64),
                    ("fcvtau", Type::F32) => Some(ArmOp::Fcvtau32),
                    ("fcvtau", Type::F64) => Some(ArmOp::Fcvtau64),
                    _ => None,
                };
                if let Some(arm) = arm {
                    let bytes = source_shape.count * u64::from(source_shape.ty.bytes());
                    if bytes == 16 && is_simd128(fx.tcx, values[0].layout) && is_simd128(fx.tcx, dest.layout) {
                        let v = crate::simd::v128(fx, values[0])?;
                        let r = fx.b.arm(arm, &[v]);
                        dest.write_cvalue(fx, CValue::by_val(r, dest.layout))?;
                        return Ok(true);
                    }
                    if bytes == 8 && dest.layout.size.bytes() == 8 {
                        let v = load_v64(fx, values[0])?;
                        let r = fx.b.arm(arm, &[v]);
                        write_v64(fx, dest, r)?;
                        return Ok(true);
                    }
                }
            }
            let signed = op.ends_with('s');
            let cast_op = if signed { CastOp::FtoSSat } else { CastOp::FtoUSat };
            let ptr = ptr_of(fx, values[0])?;
            let (out, temp) = out_ptr(fx, dest)?;
            for index in 0..source_shape.count {
                let lane = ld(fx, ptr, source_shape.ty, index);
                let converted = fx.b.cast(cast_op, result_shape.ty, lane);
                st(fx, out, index, converted);
            }
            finish(fx, dest, temp)?;
            Ok(true)
        }
        ("rbit", ["v16i8"]) => {
            if values.len() != 1 {
                return Ok(false);
            }
            if is_simd128(fx.tcx, values[0].layout) && is_simd128(fx.tcx, dest.layout) {
                let v = crate::simd::v128(fx, values[0])?;
                let r = fx.b.arm(ArmOp::Rbit8, &[v]);
                dest.write_cvalue(fx, CValue::by_val(r, dest.layout))?;
                return Ok(true);
            }
            Ok(false)
        }
        ("rbit", ["v8i8"]) => {
            if values.len() != 1 {
                return Ok(false);
            }
            let v = load_v64(fx, values[0])?;
            let r = fx.b.arm(ArmOp::Rbit8, &[v]);
            write_v64(fx, dest, r)?;
            Ok(true)
        }
        ("clz", [vector]) => {
            let Some(shape) = int_shape(vector) else {
                return Ok(false);
            };
            if values.len() != 1 || shape.ty == Type::I64 {
                return Ok(false);
            }
            let arm = match shape.ty {
                Type::I8 => ArmOp::Clz8,
                Type::I16 => ArmOp::Clz16,
                _ => ArmOp::Clz32,
            };
            let bytes = shape.count * u64::from(shape.ty.bytes());
            if bytes == 16 && is_simd128(fx.tcx, values[0].layout) && is_simd128(fx.tcx, dest.layout) {
                let v = crate::simd::v128(fx, values[0])?;
                let r = fx.b.arm(arm, &[v]);
                dest.write_cvalue(fx, CValue::by_val(r, dest.layout))?;
                return Ok(true);
            }
            if bytes == 8 && dest.layout.size.bytes() == 8 {
                let v = load_v64(fx, values[0])?;
                let r = fx.b.arm(arm, &[v]);
                write_v64(fx, dest, r)?;
                return Ok(true);
            }
            if shape.count * u64::from(shape.ty.bytes()) == 8 && dest.layout.size.bytes() == 8 {
                let v = load_v64(fx, values[0])?;
                let r = fx.b.arm(arm, &[v]);
                write_v64(fx, dest, r)?;
                return Ok(true);
            }
            Ok(false)
        }
        ("fsqrt", [vector]) => {
            let Some(shape) = shape(vector) else {
                return Ok(false);
            };
            if values.len() != 1 || !shape.ty.is_float() {
                return Ok(false);
            }
            let arm = match shape.ty {
                Type::F32 => ArmOp::Fsqrt32,
                _ => ArmOp::Fsqrt64,
            };
            if shape.count * u64::from(shape.ty.bytes()) == 16 && is_simd128(fx.tcx, values[0].layout) && is_simd128(fx.tcx, dest.layout) {
                let v = crate::simd::v128(fx, values[0])?;
                let r = fx.b.arm(arm, &[v]);
                dest.write_cvalue(fx, CValue::by_val(r, dest.layout))?;
                return Ok(true);
            }
            Ok(false)
        }
        ("fmla", [vector]) => {
            let Some(shape) = shape(vector) else {
                return Ok(false);
            };
            if values.len() != 3 || !shape.ty.is_float() {
                return Ok(false);
            }
            let arm = match shape.ty {
                Type::F32 => ArmOp::Fmla32,
                _ => ArmOp::Fmla64,
            };
            if shape.count * u64::from(shape.ty.bytes()) == 16
                && values.iter().all(|v| is_simd128(fx.tcx, v.layout))
                && is_simd128(fx.tcx, dest.layout)
            {
                let a = crate::simd::v128(fx, values[0])?;
                let b = crate::simd::v128(fx, values[1])?;
                let c = crate::simd::v128(fx, values[2])?;
                let r = fx.b.arm(arm, &[a, b, c]);
                dest.write_cvalue(fx, CValue::by_val(r, dest.layout))?;
                return Ok(true);
            }
            Ok(false)
        }
        ("cls", [vector]) => {
            let Some(shape) = int_shape(vector) else {
                return Ok(false);
            };
            if values.len() != 1 || shape.ty == Type::I64 {
                return Ok(false);
            }
            let bytes = shape.count * u64::from(shape.ty.bytes());
            if fx.tcx.sess.target.arch == rustc_target::spec::Arch::AArch64 {
                let arm = match shape.ty {
                    Type::I8 => ArmOp::Cls8,
                    Type::I16 => ArmOp::Cls16,
                    _ => ArmOp::Cls32,
                };
                if bytes == 16 && is_simd128(fx.tcx, values[0].layout) && is_simd128(fx.tcx, dest.layout) {
                    let v = crate::simd::v128(fx, values[0])?;
                    let r = fx.b.arm(arm, &[v]);
                    dest.write_cvalue(fx, CValue::by_val(r, dest.layout))?;
                    return Ok(true);
                }
                if bytes == 8 && dest.layout.size.bytes() == 8 {
                    let v = load_v64(fx, values[0])?;
                    let r = fx.b.arm(arm, &[v]);
                    write_v64(fx, dest, r)?;
                    return Ok(true);
                }
            }
            let ptr = ptr_of(fx, values[0])?;
            let (out, temp) = out_ptr(fx, dest)?;
            let shift_amt = imm(fx, shape.ty, i128::from(shape.ty.bits() - 1));
            let one = imm(fx, shape.ty, 1);
            for index in 0..shape.count {
                let x = ld(fx, ptr, shape.ty, index);
                let sign = fx.b.binary(BinaryOp::Sshr, x, shift_amt);
                let diff = fx.b.binary(BinaryOp::Bxor, x, sign);
                let lz = fx.b.unary(nanorust_ir::UnaryOp::Clz, diff);
                let res = fx.b.binary(BinaryOp::Isub, lz, one);
                st(fx, out, index, res);
            }
            finish(fx, dest, temp)?;
            Ok(true)
        }
        ("sqabs" | "sqneg", [arg_str]) => {
            if values.len() != 1 {
                return Ok(false);
            }
            let is_abs = op == "sqabs";
            if let Some(ty) = scalar_type(arg_str) {
                let x = values[0].load_scalar(fx)?;
                let wty = wide_type(ty);
                let w = fx.convert_int(x, wty, true)?;
                let zero = imm(fx, wty, 0);
                let neg = fx.b.binary(BinaryOp::Isub, zero, w);
                let raw = if is_abs {
                    let is_neg = fx.b.icmp(IntCC::Slt, w, zero);
                    fx.b.select(is_neg, neg, w)
                } else {
                    neg
                };
                let res = clamp(fx, raw, ty, true)?;
                crate::simd::write_scalar(fx, dest, res)?;
                return Ok(true);
            }
            let Some(shape) = int_shape(arg_str) else {
                return Ok(false);
            };
            let bytes = shape.count * u64::from(shape.ty.bytes());
            if fx.tcx.sess.target.arch == rustc_target::spec::Arch::AArch64 {
                let arm = match (is_abs, shape.ty) {
                    (true, Type::I8) => ArmOp::Sqabs8,
                    (true, Type::I16) => ArmOp::Sqabs16,
                    (true, Type::I32) => ArmOp::Sqabs32,
                    (true, _) => ArmOp::Sqabs64,
                    (false, Type::I8) => ArmOp::Sqneg8,
                    (false, Type::I16) => ArmOp::Sqneg16,
                    (false, Type::I32) => ArmOp::Sqneg32,
                    (false, _) => ArmOp::Sqneg64,
                };
                if bytes == 16 && is_simd128(fx.tcx, values[0].layout) && is_simd128(fx.tcx, dest.layout) {
                    let v = crate::simd::v128(fx, values[0])?;
                    let r = fx.b.arm(arm, &[v]);
                    dest.write_cvalue(fx, CValue::by_val(r, dest.layout))?;
                    return Ok(true);
                }
                if bytes == 8 && dest.layout.size.bytes() == 8 {
                    let v = load_v64(fx, values[0])?;
                    let r = fx.b.arm(arm, &[v]);
                    write_v64(fx, dest, r)?;
                    return Ok(true);
                }
            }
            let ptr = ptr_of(fx, values[0])?;
            let (out, temp) = out_ptr(fx, dest)?;
            let wty = wide_type(shape.ty);
            let zero = imm(fx, wty, 0);
            for index in 0..shape.count {
                let lane = ld(fx, ptr, shape.ty, index);
                let w = fx.convert_int(lane, wty, true)?;
                let neg = fx.b.binary(BinaryOp::Isub, zero, w);
                let raw = if is_abs {
                    let is_neg = fx.b.icmp(IntCC::Slt, w, zero);
                    fx.b.select(is_neg, neg, w)
                } else {
                    neg
                };
                let res = clamp(fx, raw, shape.ty, true)?;
                st(fx, out, index, res);
            }
            finish(fx, dest, temp)?;
            Ok(true)
        }
        ("sqdmulls", ["scalar"]) => {
            if values.len() != 2 {
                return Ok(false);
            }
            let a = values[0].load_scalar(fx)?;
            let b = values[1].load_scalar(fx)?;
            let x = fx.convert_int(a, Type::I128, true)?;
            let y = fx.convert_int(b, Type::I128, true)?;
            let prod = fx.b.binary(BinaryOp::Imul, x, y);
            let two = imm(fx, Type::I128, 2);
            let doubled = fx.b.binary(BinaryOp::Imul, prod, two);
            let res = clamp(fx, doubled, Type::I64, true)?;
            crate::simd::write_scalar(fx, dest, res)?;
            Ok(true)
        }
        ("sqdmull", [wide]) => {
            let Some(shape) = int_shape(wide) else {
                return Ok(false);
            };
            if values.len() != 2 || !matches!(shape.ty, Type::I32 | Type::I64) {
                return Ok(false);
            }
            if fx.tcx.sess.target.arch == rustc_target::spec::Arch::AArch64
                && shape.count * u64::from(shape.ty.bytes()) == 16
                && values[0].layout.size.bytes() == 8
                && values[1].layout.size.bytes() == 8
                && is_simd128(fx.tcx, dest.layout)
            {
                let arm = if shape.ty == Type::I32 {
                    ArmOp::Sqdmull16
                } else {
                    ArmOp::Sqdmull32
                };
                let a = load_v64(fx, values[0])?;
                let b = load_v64(fx, values[1])?;
                let r = fx.b.arm(arm, &[a, b]);
                dest.write_cvalue(fx, CValue::by_val(r, dest.layout))?;
                return Ok(true);
            }
            let narrow_ty = if shape.ty == Type::I32 { Type::I16 } else { Type::I32 };
            let a = ptr_of(fx, values[0])?;
            let b = ptr_of(fx, values[1])?;
            let (out, temp) = out_ptr(fx, dest)?;
            let two = imm(fx, Type::I128, 2);
            for index in 0..shape.count {
                let rx = ld(fx, a, narrow_ty, index);
                let ry = ld(fx, b, narrow_ty, index);
                let x = fx.convert_int(rx, Type::I128, true)?;
                let y = fx.convert_int(ry, Type::I128, true)?;
                let prod = fx.b.binary(BinaryOp::Imul, x, y);
                let doubled = fx.b.binary(BinaryOp::Imul, prod, two);
                let clamped = clamp(fx, doubled, shape.ty, true)?;
                st(fx, out, index, clamped);
            }
            finish(fx, dest, temp)?;
            Ok(true)
        }
        ("rshrn", [narrow]) => {
            let Some(shape) = int_shape(narrow) else {
                return Ok(false);
            };
            if values.len() != 2 || shape.ty == Type::I64 {
                return Ok(false);
            }
            let amount_raw = values[1].load_scalar(fx)?;
            if fx.tcx.sess.target.arch == rustc_target::spec::Arch::AArch64
                && shape.count * u64::from(shape.ty.bytes()) == 8
                && is_simd128(fx.tcx, values[0].layout)
                && dest.layout.size.bytes() == 8
                && let Some(c) = fx.const_u64(amount_raw)
                && c >= 1
                && c <= u64::from(shape.ty.bits())
            {
                let arm = match shape.ty {
                    Type::I8 => ArmOp::Rshrn16,
                    Type::I16 => ArmOp::Rshrn32,
                    _ => ArmOp::Rshrn64,
                };
                let src = crate::simd::v128(fx, values[0])?;
                let amt32 = fx.b.iconst(Type::I32, u128::from(c));
                let r = fx.b.arm(arm, &[src, amt32]);
                write_v64(fx, dest, r)?;
                return Ok(true);
            }
            let source_ty = match shape.ty {
                Type::I8 => Type::I16,
                Type::I16 => Type::I32,
                _ => Type::I64,
            };
            let amount = fx.convert_int(amount_raw, Type::I128, false)?;
            let one = imm(fx, Type::I128, 1);
            let less = fx.b.binary(BinaryOp::Isub, amount, one);
            let half = fx.b.binary(BinaryOp::Ishl, one, less);
            let ptr = ptr_of(fx, values[0])?;
            let (out, temp) = out_ptr(fx, dest)?;
            for index in 0..shape.count {
                let lane = ld(fx, ptr, source_ty, index);
                let wide = fx.convert_int(lane, Type::I128, false)?;
                let sum = fx.b.binary(BinaryOp::Iadd, wide, half);
                let shifted = fx.b.binary(BinaryOp::Ushr, sum, amount);
                let narrowed = fx.convert_int(shifted, shape.ty, false)?;
                st(fx, out, index, narrowed);
            }
            finish(fx, dest, temp)?;
            Ok(true)
        }
        ("raddhn" | "rsubhn", [narrow]) => {
            let Some(shape) = int_shape(narrow) else {
                return Ok(false);
            };
            if values.len() != 2 || shape.ty == Type::I64 {
                return Ok(false);
            }
            let is_add = op == "raddhn";
            if fx.tcx.sess.target.arch == rustc_target::spec::Arch::AArch64
                && shape.count * u64::from(shape.ty.bytes()) == 8
                && is_simd128(fx.tcx, values[0].layout)
                && is_simd128(fx.tcx, values[1].layout)
                && dest.layout.size.bytes() == 8
            {
                let arm = match (is_add, shape.ty) {
                    (true, Type::I8) => ArmOp::Raddhn16,
                    (true, Type::I16) => ArmOp::Raddhn32,
                    (true, _) => ArmOp::Raddhn64,
                    (false, Type::I8) => ArmOp::Rsubhn16,
                    (false, Type::I16) => ArmOp::Rsubhn32,
                    (false, _) => ArmOp::Rsubhn64,
                };
                let a = crate::simd::v128(fx, values[0])?;
                let b = crate::simd::v128(fx, values[1])?;
                let r = fx.b.arm(arm, &[a, b]);
                write_v64(fx, dest, r)?;
                return Ok(true);
            }
            let source_ty = match shape.ty {
                Type::I8 => Type::I16,
                Type::I16 => Type::I32,
                _ => Type::I64,
            };
            let w = i128::from(shape.ty.bits());
            let half = imm(fx, Type::I128, 1i128 << (w - 1));
            let shift = imm(fx, Type::I128, w);
            let a = ptr_of(fx, values[0])?;
            let b = ptr_of(fx, values[1])?;
            let (out, temp) = out_ptr(fx, dest)?;
            for index in 0..shape.count {
                let rx = ld(fx, a, source_ty, index);
                let ry = ld(fx, b, source_ty, index);
                let x = fx.convert_int(rx, Type::I128, false)?;
                let y = fx.convert_int(ry, Type::I128, false)?;
                let base = fx.b.binary(if is_add { BinaryOp::Iadd } else { BinaryOp::Isub }, x, y);
                let rounded = fx.b.binary(BinaryOp::Iadd, base, half);
                let shifted = fx.b.binary(BinaryOp::Ushr, rounded, shift);
                let narrowed = fx.convert_int(shifted, shape.ty, false)?;
                st(fx, out, index, narrowed);
            }
            finish(fx, dest, temp)?;
            Ok(true)
        }
        ("fcvtxn", ["v2f32", "v2f64"]) => {
            if values.len() != 1 {
                return Ok(false);
            }
            if fx.tcx.sess.target.arch == rustc_target::spec::Arch::AArch64
                && is_simd128(fx.tcx, values[0].layout)
                && dest.layout.size.bytes() == 8
            {
                let v = crate::simd::v128(fx, values[0])?;
                let r = fx.b.arm(ArmOp::Fcvtxn64, &[v]);
                write_v64(fx, dest, r)?;
                return Ok(true);
            }
            let ptr = ptr_of(fx, values[0])?;
            let (out, temp) = out_ptr(fx, dest)?;
            for index in 0..2u64 {
                let lane = ld(fx, ptr, Type::F64, index);
                let narrowed = fx.b.cast(CastOp::Fdemote, Type::F32, lane);
                st(fx, out, index, narrowed);
            }
            finish(fx, dest, temp)?;
            Ok(true)
        }
        ("facge" | "facgt", [result_str, source_str]) => {
            if values.len() != 2 {
                return Ok(false);
            }
            let cc = if op == "facge" {
                nanorust_ir::FloatCC::Oge
            } else {
                nanorust_ir::FloatCC::Ogt
            };
            if let (Some(result_ty), Some(_source_ty)) = (scalar_type(result_str), scalar_float_type(source_str)) {
                let ra = values[0].load_scalar(fx)?;
                let rb = values[1].load_scalar(fx)?;
                let a = fx.b.unary(nanorust_ir::UnaryOp::Fabs, ra);
                let b = fx.b.unary(nanorust_ir::UnaryOp::Fabs, rb);
                let cmp = fx.b.fcmp(cc, a, b);
                let wide = fx.convert_int(cmp, result_ty, false)?;
                let mask = fx.b.unary(nanorust_ir::UnaryOp::Ineg, wide);
                crate::simd::write_scalar(fx, dest, mask)?;
                return Ok(true);
            }
            let (Some(result_shape), Some(source_shape)) = (int_shape(result_str), shape(source_str)) else {
                return Ok(false);
            };
            if !source_shape.ty.is_float() || result_shape.count != source_shape.count || result_shape.ty.bytes() != source_shape.ty.bytes()
            {
                return Ok(false);
            }
            let bytes = source_shape.count * u64::from(source_shape.ty.bytes());
            if fx.tcx.sess.target.arch == rustc_target::spec::Arch::AArch64 {
                let arm = match (op, source_shape.ty) {
                    ("facge", Type::F32) => ArmOp::Facge32,
                    ("facge", _) => ArmOp::Facge64,
                    (_, Type::F32) => ArmOp::Facgt32,
                    _ => ArmOp::Facgt64,
                };
                if bytes == 16 && values.iter().all(|v| is_simd128(fx.tcx, v.layout)) && is_simd128(fx.tcx, dest.layout) {
                    let a = crate::simd::v128(fx, values[0])?;
                    let b = crate::simd::v128(fx, values[1])?;
                    let r = fx.b.arm(arm, &[a, b]);
                    dest.write_cvalue(fx, CValue::by_val(r, dest.layout))?;
                    return Ok(true);
                }
                if bytes == 8 && dest.layout.size.bytes() == 8 {
                    let a = load_v64(fx, values[0])?;
                    let b = load_v64(fx, values[1])?;
                    let r = fx.b.arm(arm, &[a, b]);
                    write_v64(fx, dest, r)?;
                    return Ok(true);
                }
            }
            let a = ptr_of(fx, values[0])?;
            let b = ptr_of(fx, values[1])?;
            let (out, temp) = out_ptr(fx, dest)?;
            for index in 0..source_shape.count {
                let rx = ld(fx, a, source_shape.ty, index);
                let ry = ld(fx, b, source_shape.ty, index);
                let x = fx.b.unary(nanorust_ir::UnaryOp::Fabs, rx);
                let y = fx.b.unary(nanorust_ir::UnaryOp::Fabs, ry);
                let cmp = fx.b.fcmp(cc, x, y);
                let wide = fx.convert_int(cmp, result_shape.ty, false)?;
                let mask = fx.b.unary(nanorust_ir::UnaryOp::Ineg, wide);
                st(fx, out, index, mask);
            }
            finish(fx, dest, temp)?;
            Ok(true)
        }
        ("vcvtfp2fxs" | "vcvtfp2fxu" | "vcvtfxs2fp" | "vcvtfxu2fp", [result_str, source_str]) => {
            if values.len() != 2 {
                return Ok(false);
            }
            let fp_to_int = matches!(op, "vcvtfp2fxs" | "vcvtfp2fxu");
            let signed = matches!(op, "vcvtfp2fxs" | "vcvtfxs2fp");
            let fbits_raw = values[1].load_scalar(fx)?;
            let const_fbits = fx.const_u64(fbits_raw);
            if fp_to_int {
                if let (Some(result_ty), Some(source_ty)) = (scalar_type(result_str), scalar_float_type(source_str)) {
                    let arg = values[0].load_scalar(fx)?;
                    if fx.tcx.sess.target.arch == rustc_target::spec::Arch::AArch64
                        && result_ty.bytes() == source_ty.bytes()
                        && let Some(c) = const_fbits
                        && c >= 1
                        && c <= u64::from(result_ty.bits())
                    {
                        let arm = match (signed, source_ty) {
                            (true, Type::F32) => ArmOp::FcvtzsFixedS32,
                            (true, _) => ArmOp::FcvtzsFixedD64,
                            (false, Type::F32) => ArmOp::FcvtzuFixedS32,
                            (false, _) => ArmOp::FcvtzuFixedD64,
                        };
                        let amt32 = fx.b.iconst(Type::I32, u128::from(c));
                        let r = fx.b.arm(arm, &[arg, amt32]);
                        crate::simd::write_scalar(fx, dest, r)?;
                        return Ok(true);
                    }
                    let fbits64 = fx.convert_int(fbits_raw, Type::I64, false)?;
                    let bias = imm(fx, Type::I64, 1023);
                    let exp = fx.b.binary(BinaryOp::Iadd, bias, fbits64);
                    let sh52 = imm(fx, Type::I64, 52);
                    let scale_bits = fx.b.binary(BinaryOp::Ishl, exp, sh52);
                    let scale = fx.b.cast(CastOp::Bitcast, Type::F64, scale_bits);
                    let x64 = if source_ty == Type::F32 {
                        fx.b.cast(CastOp::Fpromote, Type::F64, arg)
                    } else {
                        arg
                    };
                    let scaled = fx.b.binary(BinaryOp::Fmul, x64, scale);
                    let cast_op = if signed { CastOp::FtoSSat } else { CastOp::FtoUSat };
                    let res = fx.b.cast(cast_op, result_ty, scaled);
                    crate::simd::write_scalar(fx, dest, res)?;
                    return Ok(true);
                }
                let (Some(result_shape), Some(source_shape)) = (int_shape(result_str), shape(source_str)) else {
                    return Ok(false);
                };
                if !source_shape.ty.is_float()
                    || result_shape.count != source_shape.count
                    || result_shape.ty.bytes() != source_shape.ty.bytes()
                {
                    return Ok(false);
                }
                let bytes = source_shape.count * u64::from(source_shape.ty.bytes());
                if fx.tcx.sess.target.arch == rustc_target::spec::Arch::AArch64
                    && let Some(c) = const_fbits
                    && c >= 1
                    && c <= u64::from(result_shape.ty.bits())
                {
                    let arm = match (signed, source_shape.ty) {
                        (true, Type::F32) => ArmOp::FcvtzsFixed32,
                        (true, _) => ArmOp::FcvtzsFixed64,
                        (false, Type::F32) => ArmOp::FcvtzuFixed32,
                        (false, _) => ArmOp::FcvtzuFixed64,
                    };
                    let amt32 = fx.b.iconst(Type::I32, u128::from(c));
                    if bytes == 16 && is_simd128(fx.tcx, values[0].layout) && is_simd128(fx.tcx, dest.layout) {
                        let v = crate::simd::v128(fx, values[0])?;
                        let r = fx.b.arm(arm, &[v, amt32]);
                        dest.write_cvalue(fx, CValue::by_val(r, dest.layout))?;
                        return Ok(true);
                    }
                    if bytes == 8 && dest.layout.size.bytes() == 8 {
                        let v = load_v64(fx, values[0])?;
                        let r = fx.b.arm(arm, &[v, amt32]);
                        write_v64(fx, dest, r)?;
                        return Ok(true);
                    }
                }
                let fbits64 = fx.convert_int(fbits_raw, Type::I64, false)?;
                let bias = imm(fx, Type::I64, 1023);
                let exp = fx.b.binary(BinaryOp::Iadd, bias, fbits64);
                let sh52 = imm(fx, Type::I64, 52);
                let scale_bits = fx.b.binary(BinaryOp::Ishl, exp, sh52);
                let scale = fx.b.cast(CastOp::Bitcast, Type::F64, scale_bits);
                let cast_op = if signed { CastOp::FtoSSat } else { CastOp::FtoUSat };
                let ptr = ptr_of(fx, values[0])?;
                let (out, temp) = out_ptr(fx, dest)?;
                for index in 0..source_shape.count {
                    let lane = ld(fx, ptr, source_shape.ty, index);
                    let x64 = if source_shape.ty == Type::F32 {
                        fx.b.cast(CastOp::Fpromote, Type::F64, lane)
                    } else {
                        lane
                    };
                    let scaled = fx.b.binary(BinaryOp::Fmul, x64, scale);
                    let res = fx.b.cast(cast_op, result_shape.ty, scaled);
                    st(fx, out, index, res);
                }
                finish(fx, dest, temp)?;
                Ok(true)
            } else {
                if let (Some(result_ty), Some(source_ty)) = (scalar_float_type(result_str), scalar_type(source_str)) {
                    let arg = values[0].load_scalar(fx)?;
                    if fx.tcx.sess.target.arch == rustc_target::spec::Arch::AArch64
                        && result_ty.bytes() == source_ty.bytes()
                        && let Some(c) = const_fbits
                        && c >= 1
                        && c <= u64::from(source_ty.bits())
                    {
                        let arm = match (signed, result_ty) {
                            (true, Type::F32) => ArmOp::ScvtfFixedS32,
                            (true, _) => ArmOp::ScvtfFixedD64,
                            (false, Type::F32) => ArmOp::UcvtfFixedS32,
                            (false, _) => ArmOp::UcvtfFixedD64,
                        };
                        let amt32 = fx.b.iconst(Type::I32, u128::from(c));
                        let r = fx.b.arm(arm, &[arg, amt32]);
                        crate::simd::write_scalar(fx, dest, r)?;
                        return Ok(true);
                    }
                    let fbits64 = fx.convert_int(fbits_raw, Type::I64, false)?;
                    let bias = imm(fx, Type::I64, 1023);
                    let exp = fx.b.binary(BinaryOp::Isub, bias, fbits64);
                    let sh52 = imm(fx, Type::I64, 52);
                    let scale_bits = fx.b.binary(BinaryOp::Ishl, exp, sh52);
                    let scale = fx.b.cast(CastOp::Bitcast, Type::F64, scale_bits);
                    let cast_op = if signed { CastOp::StoF } else { CastOp::UtoF };
                    let f64_val = fx.b.cast(cast_op, Type::F64, arg);
                    let scaled = fx.b.binary(BinaryOp::Fmul, f64_val, scale);
                    let res = if result_ty == Type::F32 {
                        fx.b.cast(CastOp::Fdemote, Type::F32, scaled)
                    } else {
                        scaled
                    };
                    crate::simd::write_scalar(fx, dest, res)?;
                    return Ok(true);
                }
                let (Some(result_shape), Some(source_shape)) = (shape(result_str), int_shape(source_str)) else {
                    return Ok(false);
                };
                if !result_shape.ty.is_float()
                    || result_shape.count != source_shape.count
                    || result_shape.ty.bytes() != source_shape.ty.bytes()
                {
                    return Ok(false);
                }
                let bytes = result_shape.count * u64::from(result_shape.ty.bytes());
                if fx.tcx.sess.target.arch == rustc_target::spec::Arch::AArch64
                    && let Some(c) = const_fbits
                    && c >= 1
                    && c <= u64::from(source_shape.ty.bits())
                {
                    let arm = match (signed, result_shape.ty) {
                        (true, Type::F32) => ArmOp::ScvtfFixed32,
                        (true, _) => ArmOp::ScvtfFixed64,
                        (false, Type::F32) => ArmOp::UcvtfFixed32,
                        (false, _) => ArmOp::UcvtfFixed64,
                    };
                    let amt32 = fx.b.iconst(Type::I32, u128::from(c));
                    if bytes == 16 && is_simd128(fx.tcx, values[0].layout) && is_simd128(fx.tcx, dest.layout) {
                        let v = crate::simd::v128(fx, values[0])?;
                        let r = fx.b.arm(arm, &[v, amt32]);
                        dest.write_cvalue(fx, CValue::by_val(r, dest.layout))?;
                        return Ok(true);
                    }
                    if bytes == 8 && dest.layout.size.bytes() == 8 {
                        let v = load_v64(fx, values[0])?;
                        let r = fx.b.arm(arm, &[v, amt32]);
                        write_v64(fx, dest, r)?;
                        return Ok(true);
                    }
                }
                let fbits64 = fx.convert_int(fbits_raw, Type::I64, false)?;
                let bias = imm(fx, Type::I64, 1023);
                let exp = fx.b.binary(BinaryOp::Isub, bias, fbits64);
                let sh52 = imm(fx, Type::I64, 52);
                let scale_bits = fx.b.binary(BinaryOp::Ishl, exp, sh52);
                let scale = fx.b.cast(CastOp::Bitcast, Type::F64, scale_bits);
                let cast_op = if signed { CastOp::StoF } else { CastOp::UtoF };
                let ptr = ptr_of(fx, values[0])?;
                let (out, temp) = out_ptr(fx, dest)?;
                for index in 0..source_shape.count {
                    let lane = ld(fx, ptr, source_shape.ty, index);
                    let f64_val = fx.b.cast(cast_op, Type::F64, lane);
                    let scaled = fx.b.binary(BinaryOp::Fmul, f64_val, scale);
                    let res = if result_shape.ty == Type::F32 {
                        fx.b.cast(CastOp::Fdemote, Type::F32, scaled)
                    } else {
                        scaled
                    };
                    st(fx, out, index, res);
                }
                finish(fx, dest, temp)?;
                Ok(true)
            }
        }
        (_, [vector]) => {
            if values.len() != 2 {
                return Ok(false);
            }
            if let Some(ty) = scalar_type(vector) {
                let a = values[0].load_scalar(fx)?;
                let b = values[1].load_scalar(fx)?;
                let Some(value) = lane_binary(fx, op, ty, a, b)? else {
                    return Ok(false);
                };
                crate::simd::write_scalar(fx, dest, value)?;
                return Ok(true);
            }
            if let Some(ty) = scalar_float_type(vector) {
                let a = values[0].load_scalar(fx)?;
                let b = values[1].load_scalar(fx)?;
                if fx.tcx.sess.target.arch == rustc_target::spec::Arch::AArch64 {
                    let arm = match (op, ty) {
                        ("fmulx", Type::F32) => Some(ArmOp::FmulxS32),
                        ("fmulx", Type::F64) => Some(ArmOp::FmulxD64),
                        ("frecps", Type::F32) => Some(ArmOp::FrecpsS32),
                        ("frecps", Type::F64) => Some(ArmOp::FrecpsD64),
                        ("frsqrts", Type::F32) => Some(ArmOp::FrsqrtsS32),
                        ("frsqrts", Type::F64) => Some(ArmOp::FrsqrtsD64),
                        _ => None,
                    };
                    if let Some(arm) = arm {
                        let r = fx.b.arm(arm, &[a, b]);
                        crate::simd::write_scalar(fx, dest, r)?;
                        return Ok(true);
                    }
                }
                let Some(value) = lane_float_binary(fx, op, ty, a, b) else {
                    return Ok(false);
                };
                crate::simd::write_scalar(fx, dest, value)?;
                return Ok(true);
            }
            let Some(shape) = shape(vector) else {
                return Ok(false);
            };
            if shape.ty.is_float() && fx.tcx.sess.target.arch == rustc_target::spec::Arch::AArch64 {
                let arm = match (op, shape.ty) {
                    ("fmaxnm", Type::F32) => Some(ArmOp::Fmaxnm32),
                    ("fmaxnm", Type::F64) => Some(ArmOp::Fmaxnm64),
                    ("fminnm", Type::F32) => Some(ArmOp::Fminnm32),
                    ("fminnm", Type::F64) => Some(ArmOp::Fminnm64),
                    ("fmax", Type::F32) => Some(ArmOp::Fmax32),
                    ("fmax", Type::F64) => Some(ArmOp::Fmax64),
                    ("fmin", Type::F32) => Some(ArmOp::Fmin32),
                    ("fmin", Type::F64) => Some(ArmOp::Fmin64),
                    ("fmaxp", Type::F32) => Some(ArmOp::Fmaxp32),
                    ("fmaxp", Type::F64) => Some(ArmOp::Fmaxp64),
                    ("fminp", Type::F32) => Some(ArmOp::Fminp32),
                    ("fminp", Type::F64) => Some(ArmOp::Fminp64),
                    ("fmaxnmp", Type::F32) => Some(ArmOp::Fmaxnmp32),
                    ("fmaxnmp", Type::F64) => Some(ArmOp::Fmaxnmp64),
                    ("fminnmp", Type::F32) => Some(ArmOp::Fminnmp32),
                    ("fminnmp", Type::F64) => Some(ArmOp::Fminnmp64),
                    ("faddp", Type::F32) => Some(ArmOp::Faddp32),
                    ("faddp", Type::F64) => Some(ArmOp::Faddp64),
                    ("fabd", Type::F32) => Some(ArmOp::Fabd32),
                    ("fabd", Type::F64) => Some(ArmOp::Fabd64),
                    ("fmulx", Type::F32) => Some(ArmOp::Fmulx32),
                    ("fmulx", Type::F64) => Some(ArmOp::Fmulx64),
                    ("frecps", Type::F32) => Some(ArmOp::Frecps32),
                    ("frecps", Type::F64) => Some(ArmOp::Frecps64),
                    ("frsqrts", Type::F32) => Some(ArmOp::Frsqrts32),
                    ("frsqrts", Type::F64) => Some(ArmOp::Frsqrts64),
                    _ => None,
                };
                if let Some(arm) = arm {
                    let bytes = shape.count * u64::from(shape.ty.bytes());
                    if bytes == 16 && values.iter().all(|v| is_simd128(fx.tcx, v.layout)) && is_simd128(fx.tcx, dest.layout) {
                        let a = crate::simd::v128(fx, values[0])?;
                        let b = crate::simd::v128(fx, values[1])?;
                        let r = fx.b.arm(arm, &[a, b]);
                        dest.write_cvalue(fx, CValue::by_val(r, dest.layout))?;
                        return Ok(true);
                    }
                    if bytes == 8 && dest.layout.size.bytes() == 8 {
                        let arm8 = match arm {
                            ArmOp::Fmaxp32 => Some(ArmOp::Fmaxp32x2),
                            ArmOp::Fminp32 => Some(ArmOp::Fminp32x2),
                            ArmOp::Fmaxnmp32 => Some(ArmOp::Fmaxnmp32x2),
                            ArmOp::Fminnmp32 => Some(ArmOp::Fminnmp32x2),
                            ArmOp::Faddp32 => Some(ArmOp::Faddp32x2),
                            ArmOp::Fmaxp64 | ArmOp::Fminp64 | ArmOp::Fmaxnmp64 | ArmOp::Fminnmp64 | ArmOp::Faddp64 => None,
                            other => Some(other),
                        };
                        if let Some(arm8) = arm8 {
                            let a = load_v64(fx, values[0])?;
                            let b = load_v64(fx, values[1])?;
                            let r = fx.b.arm(arm8, &[a, b]);
                            write_v64(fx, dest, r)?;
                            return Ok(true);
                        }
                    }
                }
            }
            if vector_fast(fx, op, shape, values, dest)? {
                return Ok(true);
            }
            if fx.tcx.sess.target.arch == rustc_target::spec::Arch::AArch64
                && let Some(arm) = neon_binary_arm_op(op, shape)
            {
                let bytes = shape.count * u64::from(shape.ty.bytes());
                if bytes == 16 && is_simd128(fx.tcx, dest.layout) && values.iter().all(|v| is_simd128(fx.tcx, v.layout)) {
                    let a = crate::simd::v128(fx, values[0])?;
                    let b = crate::simd::v128(fx, values[1])?;
                    let r = fx.b.arm(arm, &[a, b]);
                    dest.write_cvalue(fx, CValue::by_val(r, dest.layout))?;
                    return Ok(true);
                }
                if bytes == 8 && dest.layout.size.bytes() == 8 {
                    let a = load_v64(fx, values[0])?;
                    let b = load_v64(fx, values[1])?;
                    let r = fx.b.arm(arm, &[a, b]);
                    write_v64(fx, dest, r)?;
                    return Ok(true);
                }
            }
            let pairwise = op.ends_with('p');
            let a = ptr_of(fx, values[0])?;
            let b = ptr_of(fx, values[1])?;
            let mut results = Vec::with_capacity(shape.count as usize);
            for index in 0..shape.count {
                let (x, y) = if pairwise {
                    let half = shape.count / 2;
                    let (source, lane) = if index < half { (a, 2 * index) } else { (b, 2 * (index - half)) };
                    (ld(fx, source, shape.ty, lane), ld(fx, source, shape.ty, lane + 1))
                } else {
                    (ld(fx, a, shape.ty, index), ld(fx, b, shape.ty, index))
                };
                let Some(value) = lane_binary(fx, op, shape.ty, x, y)? else {
                    return unsupported(format!("LLVM intrinsic {name}"));
                };
                results.push(value);
            }
            let (out, temp) = out_ptr(fx, dest)?;
            for (index, value) in results.into_iter().enumerate() {
                st(fx, out, index as u64, value);
            }
            finish(fx, dest, temp)?;
            Ok(true)
        }
        _ => Ok(false),
    }
}
