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
        "fmaxnm" => VectorOp::FMax,
        "fminnm" => VectorOp::FMin,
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

fn lane_float_binary(fx: &mut FunctionCx<'_, '_>, op: &str, _ty: Type, a: Value, b: Value) -> Option<Value> {
    Some(match op {
        "fmaxnm" | "fmax" => fx.b.binary(BinaryOp::Fmax, a, b),
        "fminnm" | "fmin" => fx.b.binary(BinaryOp::Fmin, a, b),
        "fadd" => fx.b.binary(BinaryOp::Fadd, a, b),
        "fmaxp" | "fmaxnmp" => fx.b.binary(BinaryOp::Fmax, a, b),
        "fminp" | "fminnmp" => fx.b.binary(BinaryOp::Fmin, a, b),
        "faddp" => fx.b.binary(BinaryOp::Fadd, a, b),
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
        fx.convert(raw, Type::I64)?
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
        dest.write_cvalue(fx, CValue::by_val(low, dest.layout))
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
        _ if name.starts_with("llvm.aarch64.crypto.bcaxu.") || name.starts_with("llvm.aarch64.crypto.bcaxs.") => ArmOp::Bcax,
        _ if name.starts_with("llvm.aarch64.crypto.eor3u.") || name.starts_with("llvm.aarch64.crypto.eor3s.") => ArmOp::Eor3,
        _ if name.starts_with("llvm.aarch64.crypto.rax1.") => ArmOp::Rax1,
        _ if name.starts_with("llvm.aarch64.crypto.xar.") => ArmOp::Xar,
        _ => return None,
    })
}

pub fn lower_arm_intrinsic<'tcx>(fx: &mut FunctionCx<'_, 'tcx>, name: &str, values: &[CValue<'tcx>], dest: CPlace<'tcx>) -> R<bool> {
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
    if shape.count * u64::from(shape.ty.bytes()) != 16 {
        return None;
    }
    Some(match (op, shape.ty) {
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
            if let Some(arm) = neon_reduction_arm_op(op, shape) {
                if is_simd128(fx.tcx, values[0].layout) {
                    let v = crate::simd::v128(fx, values[0])?;
                    let scalar = fx.b.arm(arm, &[v]);
                    let converted = fx.convert_int(scalar, result_ty, false)?;
                    crate::simd::write_scalar(fx, dest, converted)?;
                    return Ok(true);
                }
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
            let mut acc = ld(fx, ptr, shape.ty, 0);
            for index in 1..shape.count {
                let lane = ld(fx, ptr, shape.ty, index);
                acc = if op == "faddv" {
                    fx.b.binary(BinaryOp::Fadd, acc, lane)
                } else if op.contains("max") {
                    fx.b.binary(BinaryOp::Fmax, acc, lane)
                } else {
                    fx.b.binary(BinaryOp::Fmin, acc, lane)
                };
            }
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
            let Some(shape) = shape(vector_str) else {
                return Ok(false);
            };
            if values.len() != 1 || !shape.ty.is_float() {
                return Ok(false);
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
            let Some(result_shape) = shape(result_str) else {
                return Ok(false);
            };
            let Some(source_shape) = shape(source_str) else {
                return Ok(false);
            };
            if values.len() != 1 || !source_shape.ty.is_float() || result_shape.count != source_shape.count {
                return Ok(false);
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
            if shape.count * u64::from(shape.ty.bytes()) == 16 && is_simd128(fx.tcx, values[0].layout) && is_simd128(fx.tcx, dest.layout) {
                let v = crate::simd::v128(fx, values[0])?;
                let r = fx.b.arm(arm, &[v]);
                dest.write_cvalue(fx, CValue::by_val(r, dest.layout))?;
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
        (_, [vector]) => {
            let Some(shape) = shape(vector) else {
                return Ok(false);
            };
            if values.len() != 2 {
                return Ok(false);
            }
            if vector_fast(fx, op, shape, values, dest)? {
                return Ok(true);
            }
            if let Some(arm) = neon_binary_arm_op(op, shape) {
                if is_simd128(fx.tcx, dest.layout) && values.iter().all(|v| is_simd128(fx.tcx, v.layout)) {
                    let a = crate::simd::v128(fx, values[0])?;
                    let b = crate::simd::v128(fx, values[1])?;
                    let r = fx.b.arm(arm, &[a, b]);
                    dest.write_cvalue(fx, CValue::by_val(r, dest.layout))?;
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
