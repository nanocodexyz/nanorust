use crate::lower::{FunctionCx, R, unsupported};
use crate::place::{CPlace, CValue, CValueInner, is_simd128};
use nanorust_ir::{
    AbiParam, ArmOp, BinaryOp, CallConv, CastOp, FloatCC, FuncId, IntCC, Lanes as VLanes, Linkage, MemFlags, OverflowOp, ParamKind,
    Signature, Type, UnaryOp, Value, VectorOp, VectorReduceOp, VectorShiftOp, Visibility, X86Op,
};
use nanorust_sim_core::{Canary, armed};
use rustc_abi::BackendRepr;
use rustc_index::IndexVec;
use rustc_middle::middle::resolve_bound_vars::Set1;
use rustc_middle::mir::interpret::GlobalAlloc;
use rustc_middle::mir::visit::{MutatingUseContext, PlaceContext, Visitor};
use rustc_middle::mir::{Body, CastKind, ConstValue, DefLocation, Local, Location, Operand, Place, Rvalue, TerminatorKind, traversal};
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

#[allow(clippy::large_enum_variant)]
enum SmallU32s {
    Inline { data: [u32; 64], len: usize },
    Heap(Vec<u32>),
}

impl SmallU32s {
    fn as_slice(&self) -> &[u32] {
        match self {
            SmallU32s::Inline { data, len } => &data[..*len],
            SmallU32s::Heap(v) => v.as_slice(),
        }
    }
}

fn const_u32s_small<'tcx>(fx: &mut FunctionCx<'_, 'tcx>, operand: &Operand<'tcx>) -> R<SmallU32s> {
    let Operand::Constant(constant) = operand else {
        return unsupported("SIMD shuffle indices that are not a constant");
    };
    let value = fx.monomorphize(constant.const_);
    let ty = value.ty();
    let Ok(evaluated) = value.eval(fx.tcx, ty::TypingEnv::fully_monomorphized(), constant.span) else {
        return unsupported("SIMD shuffle indices that fail to evaluate");
    };
    let count = match ty.kind() {
        ty::Array(_, len) => len.try_to_target_usize(fx.tcx).unwrap_or(0) as usize,
        _ if ty.is_simd() => ty.simd_size_and_type(fx.tcx).0 as usize,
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
    let bytes = alloc.inspect_with_uninit_and_ptr_outside_interpreter(start..start + count * 4);
    if count <= 64 {
        let mut data = [0u32; 64];
        for (slot, chunk) in data[..count].iter_mut().zip(bytes.as_chunks::<4>().0) {
            *slot = u32::from_le_bytes(*chunk);
        }
        Ok(SmallU32s::Inline { data, len: count })
    } else {
        let mut v = Vec::with_capacity(count);
        for chunk in bytes.as_chunks::<4>().0 {
            v.push(u32::from_le_bytes(*chunk));
        }
        Ok(SmallU32s::Heap(v))
    }
}

pub fn const_u32s<'tcx>(fx: &mut FunctionCx<'_, 'tcx>, operand: &Operand<'tcx>) -> R<Vec<u32>> {
    match const_u32s_small(fx, operand)? {
        SmallU32s::Inline { data, len } => Ok(data[..len].to_vec()),
        SmallU32s::Heap(v) => Ok(v),
    }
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
    if try_wide_v128(fx, name, args, &values, dest)? || try_v64(fx, name, &values, dest)? {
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

fn narrow_shuffle_mask(src_bytes: u32, dst_bytes: u32, count: u64) -> Option<[u8; 16]> {
    if dst_bytes >= src_bytes || dst_bytes == 0 || src_bytes == 0 {
        return None;
    }
    let result_bytes = count * u64::from(dst_bytes);
    if result_bytes > 16 {
        return None;
    }
    let mut mask = [0u8; 16];
    for lane in 0..count as usize {
        for b in 0..dst_bytes as usize {
            mask[lane * dst_bytes as usize + b] = (lane * src_bytes as usize + b) as u8;
        }
    }
    for i in result_bytes as usize..16 {
        mask[i] = mask[i % result_bytes as usize];
    }
    Some(mask)
}

fn widen_shuffle_mask(src_bytes: u32, dst_bytes: u32, count: u64) -> Option<[u8; 16]> {
    if src_bytes >= dst_bytes || src_bytes == 0 || dst_bytes == 0 {
        return None;
    }
    let result_bytes = count * u64::from(dst_bytes);
    if result_bytes > 16 {
        return None;
    }
    let mut mask = [0u8; 16];
    for lane in 0..count as usize {
        for b in 0..dst_bytes as usize {
            if b < src_bytes as usize {
                mask[lane * dst_bytes as usize + b] = (lane * src_bytes as usize + b) as u8;
            } else {
                mask[lane * dst_bytes as usize + b] = 16;
            }
        }
    }
    Some(mask)
}

fn cast_v128<'tcx>(
    fx: &mut FunctionCx<'_, 'tcx>,
    a: &Lanes<'tcx>,
    out: &Lanes<'tcx>,
    values: &[CValue<'tcx>],
    dest: CPlace<'tcx>,
) -> R<bool> {
    if a.ty.is_float() || out.ty.is_float() || a.count != out.count || a.count == 0 {
        return Ok(false);
    }
    let src_total = a.count * a.bytes;
    let dst_total = out.count * out.bytes;
    if a.bytes > out.bytes && src_total == 16 && dst_total <= 8 && is_simd128(fx.tcx, values[0].layout) {
        let Some(dst_ty) = Type::int_of_bytes(dst_total as u32) else {
            return Ok(false);
        };
        let Some(mask) = narrow_shuffle_mask(a.bytes as u32, out.bytes as u32, a.count) else {
            return Ok(false);
        };
        let src = v128(fx, values[0])?;
        let shuffled = fx.b.shuffle(src, src, mask);
        if dst_total == 8 {
            let lo = fx.b.extract_lane(VLanes::I64x2, shuffled, 0);
            let (ptr, _) = dest.addr()?;
            fx.b.store(MemFlags::aligned(1), lo, ptr, 0);
        } else {
            let lo = fx.b.extract_lane(VLanes::I32x4, shuffled, 0);
            let (ptr, _) = dest.addr()?;
            let narrow = fx.convert_int(lo, dst_ty, false)?;
            fx.b.store(MemFlags::aligned(1), narrow, ptr, 0);
        }
        return Ok(true);
    }
    if a.bytes < out.bytes && dst_total == 16 && src_total <= 8 && !signed(a.elem) && is_simd128(fx.tcx, dest.layout) {
        let Some(src_ty) = Type::int_of_bytes(src_total as u32) else {
            return Ok(false);
        };
        let Some(mask) = widen_shuffle_mask(a.bytes as u32, out.bytes as u32, a.count) else {
            return Ok(false);
        };
        let src_v = if is_simd128(fx.tcx, values[0].layout) {
            v128(fx, values[0])?
        } else {
            let (ptr, _) = values[0].force_stack(fx)?;
            let lo = if src_total == 8 {
                fx.b.load(Type::I64, MemFlags::aligned(1), ptr, 0)
            } else {
                let raw = fx.b.load(src_ty, MemFlags::aligned(1), ptr, 0);
                fx.convert_int(raw, Type::I64, false)?
            };
            let zero64 = fx.b.iconst(Type::I64, 0);
            let vec = fx.b.splat(VLanes::I64x2, lo);
            fx.b.insert_lane(VLanes::I64x2, vec, zero64, 1)
        };
        let zero = fx.b.iconst(Type::I8, 0);
        let zeros = fx.b.splat(VLanes::I8x16, zero);
        let result = fx.b.shuffle(src_v, zeros, mask);
        dest.write_cvalue(fx, CValue::by_val(result, dest.layout))?;
        return Ok(true);
    }
    Ok(false)
}

fn shuffle_v128<'tcx>(
    fx: &mut FunctionCx<'_, 'tcx>,
    a: &Lanes<'tcx>,
    b: &Lanes<'tcx>,
    out: &Lanes<'tcx>,
    indices: &[u32],
    values: &[CValue<'tcx>],
    dest: CPlace<'tcx>,
) -> R<bool> {
    if a.bytes != b.bytes || a.bytes != out.bytes || a.bytes == 0 {
        return Ok(false);
    }
    let a_total = a.count * a.bytes;
    let b_total = b.count * b.bytes;
    let out_total = out.count * out.bytes;
    if a_total == 8 && b_total == 8 && out_total == 16 && is_simd128(fx.tcx, dest.layout) {
        let sequential = indices.len() as u64 == a.count + b.count && indices.iter().enumerate().all(|(i, &idx)| idx == i as u32);
        if sequential {
            let (a_ptr, _) = values[0].force_stack(fx)?;
            let lo = fx.b.load(Type::I64, MemFlags::aligned(1), a_ptr, 0);
            let (b_ptr, _) = values[1].force_stack(fx)?;
            let hi = fx.b.load(Type::I64, MemFlags::aligned(1), b_ptr, 0);
            let vec = fx.b.splat(VLanes::I64x2, lo);
            let result = fx.b.insert_lane(VLanes::I64x2, vec, hi, 1);
            dest.write_cvalue(fx, CValue::by_val(result, dest.layout))?;
            return Ok(true);
        }
    }
    if a_total == 16 && out_total == 8 && is_simd128(fx.tcx, values[0].layout) {
        let is_low = indices.len() as u64 == out.count && indices.iter().enumerate().all(|(i, &idx)| idx == i as u32);
        let is_high =
            indices.len() as u64 == out.count && indices.iter().enumerate().all(|(i, &idx)| idx == (i as u64 + a.count / 2) as u32);
        if is_low {
            let src = v128(fx, values[0])?;
            let lo = fx.b.extract_lane(VLanes::I64x2, src, 0);
            let (ptr, _) = dest.addr()?;
            fx.b.store(MemFlags::aligned(1), lo, ptr, 0);
            return Ok(true);
        }
        if is_high {
            let src = v128(fx, values[0])?;
            let hi = fx.b.extract_lane(VLanes::I64x2, src, 1);
            let (ptr, _) = dest.addr()?;
            fx.b.store(MemFlags::aligned(1), hi, ptr, 0);
            return Ok(true);
        }
    }
    if a_total == 16
        && b_total == 16
        && out_total == 16
        && is_simd128(fx.tcx, values[0].layout)
        && is_simd128(fx.tcx, values[1].layout)
        && is_simd128(fx.tcx, dest.layout)
        && indices.len() == 16 / out.bytes as usize
    {
        let elem_bytes = out.bytes as usize;
        let total_a_lanes = a.count;
        let mut byte_mask = [0u8; 16];
        let mut ok = true;
        for (i, &idx) in indices.iter().enumerate() {
            let idx = idx as u64;
            if idx >= total_a_lanes * 2 {
                ok = false;
                break;
            }
            let (src_offset, base) = if idx < total_a_lanes {
                (idx * a.bytes, 0u8)
            } else {
                ((idx - total_a_lanes) * b.bytes, 16u8)
            };
            for byte in 0..elem_bytes {
                byte_mask[i * elem_bytes + byte] = base + (src_offset as usize + byte) as u8;
            }
        }
        if ok {
            let lhs = v128(fx, values[0])?;
            let rhs = v128(fx, values[1])?;
            let result = fx.b.shuffle(lhs, rhs, byte_mask);
            dest.write_cvalue(fx, CValue::by_val(result, dest.layout))?;
            return Ok(true);
        }
    }
    Ok(false)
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
            if fx.tcx.sess.target.arch == rustc_target::spec::Arch::AArch64
                || (fx.tcx.sess.target.arch == rustc_target::spec::Arch::X86_64
                    && (function_features(fx) & nanorust_ir::features::FMA) != 0)
            {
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
            let c = lanes_of(fx, values[2])?;
            let out = dest_lanes(fx, dest)?;
            if same_source_operand(fx, &args[0].node, &args[1].node) {
                let op = if name == "simd_funnel_shl" {
                    BinaryOp::Rotl
                } else {
                    BinaryOp::Rotr
                };
                for index in 0..a.count {
                    let x = load_lane(fx, &a, index);
                    let shift = load_lane(fx, &c, index);
                    let result = fx.b.binary(op, x, shift);
                    store_lane(fx, &out, index, result);
                }
                return Ok(());
            }
            let b = lanes_of(fx, values[1])?;
            let bits = u128::from(a.ty.bits());
            let modulus = fx.b.iconst(a.ty, bits - 1);
            let width = fx.b.iconst(a.ty, bits);
            let zero = fx.b.iconst(a.ty, 0);
            for index in 0..a.count {
                let x = load_lane(fx, &a, index);
                let y = load_lane(fx, &b, index);
                let shift = load_lane(fx, &c, index);
                let shift = fx.b.binary(BinaryOp::Band, shift, modulus);
                let complement = fx.b.binary(BinaryOp::Isub, width, shift);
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
            if shuffle_v128(fx, &a, &b, &out, &indices, &values, dest)? {
                return Ok(());
            }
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
            if cast_v128(fx, &a, &out, &values, dest)? {
                return Ok(());
            }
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
    let x86 = tcx.sess.target.arch == rustc_target::spec::Arch::X86_64;
    match layout.size.bytes() {
        1 if x86 => Ok(Type::I8),
        2 if x86 => Ok(Type::I16),
        4 if x86 => Ok(Type::I32),
        8 => Ok(Type::I64),
        16 if crate::place::is_simd128(tcx, layout) => Ok(Type::V128),
        16 => Ok(Type::I128),
        other => unsupported(format!("SIMD vector of {other} bytes at a call boundary")),
    }
}

pub fn lower_simd_imax_imin<'tcx>(
    fx: &mut FunctionCx<'_, 'tcx>,
    is_max: bool,
    args: &[Spanned<Operand<'tcx>>],
    destination: rustc_middle::mir::Place<'tcx>,
) -> R<bool> {
    if args.len() != 2 {
        return Ok(false);
    }
    let dest_ty = fx.monomorphize(destination.ty(fx.mir, fx.tcx).ty);
    let dest_layout = fx.layout_of(dest_ty);
    let Some(shape) = wide_shape(fx, dest_layout) else {
        return Ok(false);
    };
    if shape.lanes.is_float() {
        return Ok(false);
    }
    let a_ty = fx.monomorphize(args[0].node.ty(fx.mir, fx.tcx));
    let b_ty = fx.monomorphize(args[1].node.ty(fx.mir, fx.tcx));
    let a_layout = fx.layout_of(a_ty);
    let b_layout = fx.layout_of(b_ty);
    if wide_shape(fx, a_layout) != Some(shape) || wide_shape(fx, b_layout) != Some(shape) {
        return Ok(false);
    }
    let a_val = fx.lower_operand(&args[0].node)?;
    let b_val = fx.lower_operand(&args[1].node)?;
    let dest = fx.lower_place(destination)?;
    let op = match (is_max, shape.is_signed) {
        (true, true) => VectorOp::MaxS,
        (true, false) => VectorOp::MaxU,
        (false, true) => VectorOp::MinS,
        (false, false) => VectorOp::MinU,
    };
    let a = load_v128_chunks(fx, a_val, shape.chunks)?;
    let b = load_v128_chunks(fx, b_val, shape.chunks)?;
    let mut out = [Value::new(0); 4];
    for c in 0..shape.chunks {
        out[c] = fx.b.vector(op, shape.lanes, a[c], b[c]);
    }
    store_v128_chunks(fx, dest, shape.chunks, &out)?;
    Ok(true)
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
        | "llvm.x86.avx2.psrav.d"
        | "llvm.x86.avx2.psrav.d.256"
        | "llvm.x86.avx512.psrlv.d.512"
        | "llvm.x86.avx512.psrlv.q.512"
        | "llvm.x86.avx512.psllv.d.512"
        | "llvm.x86.avx512.psllv.q.512"
        | "llvm.x86.avx512.psrav.d.512"
        | "llvm.x86.avx512.psrav.q.128"
        | "llvm.x86.avx512.psrav.q.256"
        | "llvm.x86.avx512.psrav.q.512"
        | "llvm.x86.avx512.psrlv.w.128"
        | "llvm.x86.avx512.psrlv.w.256"
        | "llvm.x86.avx512.psrlv.w.512"
        | "llvm.x86.avx512.psllv.w.128"
        | "llvm.x86.avx512.psllv.w.256"
        | "llvm.x86.avx512.psllv.w.512"
        | "llvm.x86.avx512.psrav.w.128"
        | "llvm.x86.avx512.psrav.w.256"
        | "llvm.x86.avx512.psrav.w.512" => {
            if fx.tcx.sess.target.arch == rustc_target::spec::Arch::X86_64
                && (function_features(fx) & nanorust_ir::features::AVX2) != 0
                && values.len() == 2
            {
                let shift_intr_128 = match name {
                    "llvm.x86.avx2.psllv.d" => Some("__nanorust_x86_vpsllvd"),
                    "llvm.x86.avx2.psrlv.d" => Some("__nanorust_x86_vpsrlvd"),
                    "llvm.x86.avx2.psrav.d" => Some("__nanorust_x86_vpsravd"),
                    "llvm.x86.avx2.psllv.q" => Some("__nanorust_x86_vpsllvq"),
                    "llvm.x86.avx2.psrlv.q" => Some("__nanorust_x86_vpsrlvq"),
                    _ => None,
                };
                if let Some(intr) = shift_intr_128
                    && values[0].layout.size.bytes() == 16
                {
                    let a = load_v128_chunks(fx, values[0], 1)?;
                    let b = load_v128_chunks(fx, values[1], 1)?;
                    let res = call_x86_intrinsic(fx, intr, &[Type::V128, Type::V128], Type::V128, &[a[0], b[0]])?;
                    store_v128_chunks(fx, dest, 1, &[res])?;
                    return Ok(true);
                }
                let shift_intr_256 = match name {
                    "llvm.x86.avx2.psllv.d.256" => Some("__nanorust_x86_vpsllvd_256"),
                    "llvm.x86.avx2.psrlv.d.256" => Some("__nanorust_x86_vpsrlvd_256"),
                    "llvm.x86.avx2.psrav.d.256" => Some("__nanorust_x86_vpsravd_256"),
                    "llvm.x86.avx2.psllv.q.256" => Some("__nanorust_x86_vpsllvq_256"),
                    "llvm.x86.avx2.psrlv.q.256" => Some("__nanorust_x86_vpsrlvq_256"),
                    _ => None,
                };
                if let Some(intr) = shift_intr_256
                    && values[0].layout.size.bytes() == 32
                {
                    let a_ptr = vec_ptr(fx, values[0])?;
                    let b_ptr = vec_ptr(fx, values[1])?;
                    let (out_ptr, _) = dest.addr()?;
                    call_x86_void_intrinsic(fx, intr, &[Type::Ptr, Type::Ptr, Type::Ptr], &[out_ptr, a_ptr, b_ptr])?;
                    return Ok(true);
                }
            }
            let ty = if name.contains("v.w") {
                Type::I16
            } else if name.contains("v.d") {
                Type::I32
            } else {
                Type::I64
            };
            let left = name.contains("psllv");
            let arith = name.contains("psrav");
            let bytes = values[0].layout.size.bytes();
            let a = vec_ptr(fx, values[0])?;
            let b = vec_ptr(fx, values[1])?;
            let (out, _) = dest.addr()?;
            for index in 0..bytes / u64::from(ty.bytes()) {
                let offset = index * u64::from(ty.bytes());
                let x = ld(fx, a, ty, offset);
                let count = ld(fx, b, ty, offset);
                let limit = imm(fx, ty, u128::from(ty.bits()));
                let in_range = fx.b.icmp(IntCC::Ult, count, limit);
                let result = if arith {
                    let max_shift = imm(fx, ty, u128::from(ty.bits() - 1));
                    let clamped = fx.b.select(in_range, count, max_shift);
                    fx.b.binary(BinaryOp::Sshr, x, clamped)
                } else {
                    let shifted = fx.b.binary(if left { BinaryOp::Ishl } else { BinaryOp::Ushr }, x, count);
                    let zero = imm(fx, ty, 0);
                    fx.b.select(in_range, shifted, zero)
                };
                st(fx, out, offset, result);
            }
            Ok(true)
        }
        "llvm.x86.sse41.round.ps"
        | "llvm.x86.sse41.round.pd"
        | "llvm.x86.avx.round.ps.256"
        | "llvm.x86.avx.round.pd.256"
        | "llvm.x86.sse41.round.ss"
        | "llvm.x86.sse41.round.sd" => {
            let scalar_form = matches!(name, "llvm.x86.sse41.round.ss" | "llvm.x86.sse41.round.sd");
            let mode_idx = if scalar_form { 2 } else { 1 };
            let mode_val = values[mode_idx].load_scalar(fx)?;
            let const_mode = fx.const_u64(mode_val);
            if fx.tcx.sess.target.arch == rustc_target::spec::Arch::X86_64
                && (function_features(fx) & nanorust_ir::features::SSE41) != 0
                && let Some(m) = const_mode
            {
                let imm4 = (m as u8) & 0x0f;
                let suffix = if name.ends_with(".ss") {
                    "roundss"
                } else if name.ends_with(".sd") {
                    "roundsd"
                } else if name.contains(".ps") {
                    "roundps"
                } else {
                    "roundpd"
                };
                let intr = format!("__nanorust_x86_{suffix}_{imm4:x}");
                if scalar_form {
                    let a = load_v128_chunks(fx, values[0], 1)?[0];
                    let b = load_v128_chunks(fx, values[1], 1)?[0];
                    let r = call_x86_intrinsic(fx, &intr, &[Type::V128, Type::V128], Type::V128, &[a, b])?;
                    store_v128_chunks(fx, dest, 1, &[r])?;
                    return Ok(true);
                }
                let chunks = (values[0].layout.size.bytes() / 16) as usize;
                let a = load_v128_chunks(fx, values[0], chunks)?;
                let mut out = [a[0]; 4];
                for c in 0..chunks {
                    out[c] = call_x86_intrinsic(fx, &intr, &[Type::V128], Type::V128, &[a[c]])?;
                }
                store_v128_chunks(fx, dest, chunks, &out[..chunks])?;
                return Ok(true);
            }
            let ty = if name.contains(".pd") || name.contains(".sd") {
                Type::F64
            } else {
                Type::F32
            };
            let lane_bytes = u64::from(ty.bytes());
            let bytes = values[0].layout.size.bytes();
            let a = vec_ptr(fx, values[0])?;
            let b = if scalar_form { vec_ptr(fx, values[1])? } else { a };
            let const_op = fx.const_u64(mode_val).map(|m| {
                if (m & 4) != 0 {
                    UnaryOp::Nearest
                } else {
                    match m & 3 {
                        0 => UnaryOp::Nearest,
                        1 => UnaryOp::Floor,
                        2 => UnaryOp::Ceil,
                        _ => UnaryOp::Ftrunc,
                    }
                }
            });
            let (out, _) = dest.addr()?;
            let round_lane = |fx: &mut FunctionCx<'_, 'tcx>, x: Value| -> R<Value> {
                if let Some(op) = const_op {
                    return Ok(fx.b.unary(op, x));
                }
                let m32 = fx.convert_int(mode_val, Type::I32, false)?;
                let c0 = imm(fx, Type::I32, 0);
                let c1 = imm(fx, Type::I32, 1);
                let c2 = imm(fx, Type::I32, 2);
                let c3 = imm(fx, Type::I32, 3);
                let c4 = imm(fx, Type::I32, 4);
                let cur = fx.b.binary(BinaryOp::Band, m32, c4);
                let use_cur = fx.b.icmp(IntCC::Ne, cur, c0);
                let low = fx.b.binary(BinaryOp::Band, m32, c3);
                let r_near = fx.b.unary(UnaryOp::Nearest, x);
                let r_floor = fx.b.unary(UnaryOp::Floor, x);
                let r_ceil = fx.b.unary(UnaryOp::Ceil, x);
                let r_trunc = fx.b.unary(UnaryOp::Ftrunc, x);
                let is_floor = fx.b.icmp(IntCC::Eq, low, c1);
                let is_ceil = fx.b.icmp(IntCC::Eq, low, c2);
                let is_trunc = fx.b.icmp(IntCC::Eq, low, c3);
                let v = fx.b.select(is_floor, r_floor, r_near);
                let v = fx.b.select(is_ceil, r_ceil, v);
                let v = fx.b.select(is_trunc, r_trunc, v);
                Ok(fx.b.select(use_cur, r_near, v))
            };
            let lanes = bytes / lane_bytes;
            for lane in 0..lanes {
                let offset = lane * lane_bytes;
                let value = if scalar_form {
                    if lane == 0 {
                        let x = ld(fx, b, ty, 0);
                        round_lane(fx, x)?
                    } else {
                        ld(fx, a, ty, offset)
                    }
                } else {
                    let x = ld(fx, a, ty, offset);
                    round_lane(fx, x)?
                };
                st(fx, out, offset, value);
            }
            Ok(true)
        }
        "llvm.x86.sse41.dpps" | "llvm.x86.sse41.dppd" | "llvm.x86.avx.dp.ps.256" => {
            let is_f64 = name == "llvm.x86.sse41.dppd";
            let ty = if is_f64 { Type::F64 } else { Type::F32 };
            let lane_bytes = u64::from(ty.bytes());
            let lanes_per_128 = if is_f64 { 2u64 } else { 4u64 };
            let bytes = values[0].layout.size.bytes();
            let a = vec_ptr(fx, values[0])?;
            let b = vec_ptr(fx, values[1])?;
            let mask_val = values[2].load_scalar(fx)?;
            let const_mask = fx.const_u64(mask_val);
            let mask32 = if const_mask.is_none() {
                Some(fx.convert_int(mask_val, Type::I32, false)?)
            } else {
                None
            };
            let (out, _) = dest.addr()?;
            let fzero = if is_f64 { fx.b.f64const(0.0) } else { fx.b.f32const(0.0) };
            for chunk in 0..bytes / 16 {
                let base = chunk * 16;
                let mut prods = [fzero; 4];
                for lane in 0..lanes_per_128 {
                    let off = base + lane * lane_bytes;
                    let av = ld(fx, a, ty, off);
                    let bv = ld(fx, b, ty, off);
                    let prod = fx.b.binary(BinaryOp::Fmul, av, bv);
                    prods[lane as usize] = if let Some(m) = const_mask {
                        if ((m >> (4 + lane)) & 1) != 0 { prod } else { fzero }
                    } else {
                        let m32 = mask32.expect("dynamic mask");
                        let mask_bit = imm(fx, Type::I32, 1u128 << (4 + lane));
                        let izero = imm(fx, Type::I32, 0);
                        let bit = fx.b.binary(BinaryOp::Band, m32, mask_bit);
                        let active = fx.b.icmp(IntCC::Ne, bit, izero);
                        fx.b.select(active, prod, fzero)
                    };
                }
                let sum = if is_f64 {
                    fx.b.binary(BinaryOp::Fadd, prods[0], prods[1])
                } else {
                    let lo = fx.b.binary(BinaryOp::Fadd, prods[0], prods[1]);
                    let hi = fx.b.binary(BinaryOp::Fadd, prods[2], prods[3]);
                    fx.b.binary(BinaryOp::Fadd, lo, hi)
                };
                for lane in 0..lanes_per_128 {
                    let off = base + lane * lane_bytes;
                    let dst_val = if let Some(m) = const_mask {
                        if ((m >> lane) & 1) != 0 { sum } else { fzero }
                    } else {
                        let m32 = mask32.expect("dynamic mask");
                        let mask_bit = imm(fx, Type::I32, 1u128 << lane);
                        let izero = imm(fx, Type::I32, 0);
                        let bit = fx.b.binary(BinaryOp::Band, m32, mask_bit);
                        let active = fx.b.icmp(IntCC::Ne, bit, izero);
                        fx.b.select(active, sum, fzero)
                    };
                    st(fx, out, off, dst_val);
                }
            }
            Ok(true)
        }
        "llvm.x86.ssse3.psign.b.128"
        | "llvm.x86.ssse3.psign.w.128"
        | "llvm.x86.ssse3.psign.d.128"
        | "llvm.x86.avx2.psign.b"
        | "llvm.x86.avx2.psign.w"
        | "llvm.x86.avx2.psign.d" => {
            let ty = if name.contains(".psign.b") {
                Type::I8
            } else if name.contains(".psign.w") {
                Type::I16
            } else {
                Type::I32
            };
            let lane_bytes = u64::from(ty.bytes());
            let bytes = values[0].layout.size.bytes();
            let a = vec_ptr(fx, values[0])?;
            let b = vec_ptr(fx, values[1])?;
            let (out, _) = dest.addr()?;
            let zero = imm(fx, ty, 0);
            for lane in 0..bytes / lane_bytes {
                let off = lane * lane_bytes;
                let x = ld(fx, a, ty, off);
                let y = ld(fx, b, ty, off);
                let neg_x = fx.b.unary(UnaryOp::Ineg, x);
                let is_neg = fx.b.icmp(IntCC::Slt, y, zero);
                let is_zero = fx.b.icmp(IntCC::Eq, y, zero);
                let signed_x = fx.b.select(is_neg, neg_x, x);
                let res = fx.b.select(is_zero, zero, signed_x);
                st(fx, out, off, res);
            }
            Ok(true)
        }
        "llvm.x86.ssse3.pmul.hr.sw.128" | "llvm.x86.avx2.pmul.hr.sw" | "llvm.x86.avx512.pmul.hr.sw.512" => {
            let bytes = values[0].layout.size.bytes();
            let a = vec_ptr(fx, values[0])?;
            let b = vec_ptr(fx, values[1])?;
            let (out, _) = dest.addr()?;
            let shift14 = imm(fx, Type::I32, 14);
            let one = imm(fx, Type::I32, 1);
            for lane in 0..bytes / 2 {
                let off = lane * 2;
                let ax = ld(fx, a, Type::I16, off);
                let by = ld(fx, b, Type::I16, off);
                let x = fx.convert_int(ax, Type::I32, true)?;
                let y = fx.convert_int(by, Type::I32, true)?;
                let prod = fx.b.binary(BinaryOp::Imul, x, y);
                let shifted = fx.b.binary(BinaryOp::Sshr, prod, shift14);
                let rounded = fx.b.binary(BinaryOp::Iadd, shifted, one);
                let scaled = fx.b.binary(BinaryOp::Sshr, rounded, one);
                let res = fx.convert_int(scaled, Type::I16, false)?;
                st(fx, out, off, res);
            }
            Ok(true)
        }
        "llvm.x86.sse41.phminposuw" => {
            let a = vec_ptr(fx, values[0])?;
            let (out, _) = dest.addr()?;
            let mut best_val = ld(fx, a, Type::I16, 0);
            let mut best_idx = imm(fx, Type::I16, 0);
            for lane in 1..8u64 {
                let v = ld(fx, a, Type::I16, lane * 2);
                let less = fx.b.icmp(IntCC::Ult, v, best_val);
                best_val = fx.b.select(less, v, best_val);
                let idx_val = imm(fx, Type::I16, u128::from(lane));
                best_idx = fx.b.select(less, idx_val, best_idx);
            }
            st(fx, out, 0, best_val);
            st(fx, out, 2, best_idx);
            let zero = imm(fx, Type::I16, 0);
            for lane in 2..8u64 {
                st(fx, out, lane * 2, zero);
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
                for (bit, row) in rows.iter_mut().enumerate() {
                    *row = ld(fx, b, Type::I8, base + (7 - bit) as u64);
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
        "llvm.x86.sse.min.ps"
        | "llvm.x86.sse.max.ps"
        | "llvm.x86.sse2.min.pd"
        | "llvm.x86.sse2.max.pd"
        | "llvm.x86.avx.min.ps.256"
        | "llvm.x86.avx.max.ps.256"
        | "llvm.x86.avx.min.pd.256"
        | "llvm.x86.avx.max.pd.256" => {
            let (ty, lane) = if name.contains(".ps") {
                (Type::F32, 4u64)
            } else {
                (Type::F64, 8u64)
            };
            let cc = if name.contains(".min.") { FloatCC::Olt } else { FloatCC::Ogt };
            let bytes = values[0].layout.size.bytes();
            let a = vec_ptr(fx, values[0])?;
            let b = vec_ptr(fx, values[1])?;
            let (out, _) = dest.addr()?;
            for index in 0..bytes / lane {
                let x = ld(fx, a, ty, index * lane);
                let y = ld(fx, b, ty, index * lane);
                let pick = fx.b.fcmp(cc, x, y);
                let r = fx.b.select(pick, x, y);
                st(fx, out, index * lane, r);
            }
            Ok(true)
        }
        "llvm.x86.sse.min.ss" | "llvm.x86.sse.max.ss" | "llvm.x86.sse2.min.sd" | "llvm.x86.sse2.max.sd" => {
            let (ty, lane) = if name.ends_with(".ss") {
                (Type::F32, 4u64)
            } else {
                (Type::F64, 8u64)
            };
            let cc = if name.contains(".min.") { FloatCC::Olt } else { FloatCC::Ogt };
            let bytes = values[0].layout.size.bytes();
            let a = vec_ptr(fx, values[0])?;
            let b = vec_ptr(fx, values[1])?;
            let (out, _) = dest.addr()?;
            let x0 = ld(fx, a, ty, 0);
            let y0 = ld(fx, b, ty, 0);
            let pick = fx.b.fcmp(cc, x0, y0);
            let r0 = fx.b.select(pick, x0, y0);
            st(fx, out, 0, r0);
            for index in 1..bytes / lane {
                let rest = ld(fx, a, ty, index * lane);
                st(fx, out, index * lane, rest);
            }
            Ok(true)
        }
        "llvm.x86.sse.cmp.ss" | "llvm.x86.sse2.cmp.sd" => {
            let (ty, int, lane) = if name.ends_with(".ss") {
                (Type::F32, Type::I32, 4u64)
            } else {
                (Type::F64, Type::I64, 8u64)
            };
            let bytes = values[0].layout.size.bytes();
            let a = vec_ptr(fx, values[0])?;
            let b = vec_ptr(fx, values[1])?;
            let predicate = values[2].load_scalar(fx)?;
            let predicate = fx.convert_int(predicate, Type::I32, false)?;
            let mask15 = imm(fx, Type::I32, 15);
            let predicate = fx.b.binary(BinaryOp::Band, predicate, mask15);
            let (out, _) = dest.addr()?;
            let conditions = [
                Some(FloatCC::Oeq),
                Some(FloatCC::Olt),
                Some(FloatCC::Ole),
                Some(FloatCC::Uno),
                Some(FloatCC::Une),
                Some(FloatCC::Uge),
                Some(FloatCC::Ugt),
                Some(FloatCC::Ord),
                Some(FloatCC::Ueq),
                Some(FloatCC::Ugt),
                Some(FloatCC::Uge),
                None,
                Some(FloatCC::One),
                Some(FloatCC::Oge),
                Some(FloatCC::Ogt),
                None,
            ];
            let x0 = ld(fx, a, ty, 0);
            let y0 = ld(fx, b, ty, 0);
            let mut result = imm(fx, Type::I8, 0);
            for (code, condition) in conditions.iter().enumerate() {
                let flag = match condition {
                    Some(cc) => fx.b.fcmp(*cc, x0, y0),
                    None => imm(fx, Type::I8, if code == 15 { 1 } else { 0 }),
                };
                let code_value = imm(fx, Type::I32, code as u128);
                let selected = fx.b.icmp(IntCC::Eq, predicate, code_value);
                result = fx.b.select(selected, flag, result);
            }
            let wide = fx.convert_int(result, int, false)?;
            let mask = fx.b.unary(UnaryOp::Ineg, wide);
            st(fx, out, 0, mask);
            for index in 1..bytes / lane {
                let rest = ld(fx, a, int, index * lane);
                st(fx, out, index * lane, rest);
            }
            Ok(true)
        }
        "llvm.x86.sse.comieq.ss"
        | "llvm.x86.sse.comilt.ss"
        | "llvm.x86.sse.comile.ss"
        | "llvm.x86.sse.comigt.ss"
        | "llvm.x86.sse.comige.ss"
        | "llvm.x86.sse.comineq.ss"
        | "llvm.x86.sse.ucomieq.ss"
        | "llvm.x86.sse.ucomilt.ss"
        | "llvm.x86.sse.ucomile.ss"
        | "llvm.x86.sse.ucomigt.ss"
        | "llvm.x86.sse.ucomige.ss"
        | "llvm.x86.sse.ucomineq.ss"
        | "llvm.x86.sse2.comieq.sd"
        | "llvm.x86.sse2.comilt.sd"
        | "llvm.x86.sse2.comile.sd"
        | "llvm.x86.sse2.comigt.sd"
        | "llvm.x86.sse2.comige.sd"
        | "llvm.x86.sse2.comineq.sd"
        | "llvm.x86.sse2.ucomieq.sd"
        | "llvm.x86.sse2.ucomilt.sd"
        | "llvm.x86.sse2.ucomile.sd"
        | "llvm.x86.sse2.ucomigt.sd"
        | "llvm.x86.sse2.ucomige.sd"
        | "llvm.x86.sse2.ucomineq.sd" => {
            let ty = if name.ends_with(".ss") { Type::F32 } else { Type::F64 };
            let cc = if name.contains("neq.") {
                FloatCC::Une
            } else if name.contains("eq.") {
                FloatCC::Oeq
            } else if name.contains("lt.") {
                FloatCC::Olt
            } else if name.contains("le.") {
                FloatCC::Ole
            } else if name.contains("gt.") {
                FloatCC::Ogt
            } else {
                FloatCC::Oge
            };
            let a = vec_ptr(fx, values[0])?;
            let b = vec_ptr(fx, values[1])?;
            let x0 = ld(fx, a, ty, 0);
            let y0 = ld(fx, b, ty, 0);
            let flag = fx.b.fcmp(cc, x0, y0);
            let out = fx.convert_int(flag, Type::I32, false)?;
            write_scalar(fx, dest, out)?;
            Ok(true)
        }
        "llvm.x86.sse2.cvtsd2si"
        | "llvm.x86.sse2.cvttsd2si"
        | "llvm.x86.sse2.cvtsd2si64"
        | "llvm.x86.sse2.cvttsd2si64"
        | "llvm.x86.sse.cvtss2si"
        | "llvm.x86.sse.cvttss2si"
        | "llvm.x86.sse.cvtss2si64"
        | "llvm.x86.sse.cvttss2si64" => {
            if fx.tcx.sess.target.arch == rustc_target::spec::Arch::X86_64 {
                let (intr, ret_ty) = match name {
                    "llvm.x86.sse2.cvtsd2si" => ("__nanorust_x86_cvtsd2si", Type::I32),
                    "llvm.x86.sse2.cvtsd2si64" => ("__nanorust_x86_cvtsd2si64", Type::I64),
                    "llvm.x86.sse2.cvttsd2si" => ("__nanorust_x86_cvttsd2si", Type::I32),
                    "llvm.x86.sse2.cvttsd2si64" => ("__nanorust_x86_cvttsd2si64", Type::I64),
                    "llvm.x86.sse.cvtss2si" => ("__nanorust_x86_cvtss2si", Type::I32),
                    "llvm.x86.sse.cvtss2si64" => ("__nanorust_x86_cvtss2si64", Type::I64),
                    "llvm.x86.sse.cvttss2si" => ("__nanorust_x86_cvttss2si", Type::I32),
                    _ => ("__nanorust_x86_cvttss2si64", Type::I64),
                };
                let v = load_v128_chunks(fx, values[0], 1)?[0];
                let r = call_x86_intrinsic(fx, intr, &[Type::V128], ret_ty, &[v])?;
                write_scalar(fx, dest, r)?;
                return Ok(true);
            }
            let truncate = name.contains("cvtt");
            let src_ty = if name.contains("ss2") { Type::F32 } else { Type::F64 };
            let dst_ty = if name.ends_with("64") { Type::I64 } else { Type::I32 };
            let a = vec_ptr(fx, values[0])?;
            let x = ld(fx, a, src_ty, 0);
            let x = if truncate { x } else { fx.b.unary(UnaryOp::Nearest, x) };
            let wide = if src_ty == Type::F32 {
                fx.b.cast(CastOp::Fpromote, Type::F64, x)
            } else {
                x
            };
            let (low_bits, high_bits, indef) = if dst_ty == Type::I64 {
                (
                    (-9223372036854775808.0f64).to_bits(),
                    9223372036854775808.0f64.to_bits(),
                    0x8000_0000_0000_0000u128,
                )
            } else {
                ((-2147483648.0f64).to_bits(), 2147483648.0f64.to_bits(), 0x8000_0000u128)
            };
            let low = fx.b.fconst(Type::F64, low_bits);
            let high = fx.b.fconst(Type::F64, high_bits);
            let ge = fx.b.fcmp(FloatCC::Oge, wide, low);
            let lt = fx.b.fcmp(FloatCC::Olt, wide, high);
            let valid = fx.b.binary(BinaryOp::Band, ge, lt);
            let converted = fx.b.cast(CastOp::FtoSSat, dst_ty, wide);
            let indefinite = imm(fx, dst_ty, indef);
            let out = fx.b.select(valid, converted, indefinite);
            write_scalar(fx, dest, out)?;
            Ok(true)
        }
        "llvm.x86.sse2.cvttpd2dq" | "llvm.x86.sse2.cvtpd2dq" => {
            if fx.tcx.sess.target.arch == rustc_target::spec::Arch::X86_64 {
                let intr = if name.contains("cvtt") {
                    "__nanorust_x86_cvttpd2dq"
                } else {
                    "__nanorust_x86_cvtpd2dq"
                };
                let a = load_v128_chunks(fx, values[0], 1)?[0];
                let r = call_x86_intrinsic(fx, intr, &[Type::V128], Type::V128, &[a])?;
                store_v128_chunks(fx, dest, 1, &[r])?;
                return Ok(true);
            }
            let truncate = name.contains("cvtt");
            let a = vec_ptr(fx, values[0])?;
            let (out, _) = dest.addr()?;
            let low = fx.b.fconst(Type::F64, (-2147483648.0f64).to_bits());
            let high = fx.b.fconst(Type::F64, 2147483648.0f64.to_bits());
            let indefinite = imm(fx, Type::I32, 0x8000_0000);
            for index in 0..2u64 {
                let x = ld(fx, a, Type::F64, index * 8);
                let x = if truncate { x } else { fx.b.unary(UnaryOp::Nearest, x) };
                let ge = fx.b.fcmp(FloatCC::Oge, x, low);
                let lt = fx.b.fcmp(FloatCC::Olt, x, high);
                let valid = fx.b.binary(BinaryOp::Band, ge, lt);
                let converted = fx.b.cast(CastOp::FtoSSat, Type::I32, x);
                let value = fx.b.select(valid, converted, indefinite);
                st(fx, out, index * 4, value);
            }
            let zero = imm(fx, Type::I32, 0);
            st(fx, out, 8, zero);
            st(fx, out, 12, zero);
            Ok(true)
        }
        "llvm.x86.sse2.cvtsd2ss" => {
            let a = vec_ptr(fx, values[0])?;
            let b = vec_ptr(fx, values[1])?;
            let (out, _) = dest.addr()?;
            let y0 = ld(fx, b, Type::F64, 0);
            let narrowed = fx.b.cast(CastOp::Fdemote, Type::F32, y0);
            st(fx, out, 0, narrowed);
            for index in 1..4u64 {
                let rest = ld(fx, a, Type::F32, index * 4);
                st(fx, out, index * 4, rest);
            }
            Ok(true)
        }
        "llvm.x86.avx.cvtt.ps2dq.256" | "llvm.x86.sse2.cvttps2dq" | "llvm.x86.avx.cvt.ps2dq.256" | "llvm.x86.sse2.cvtps2dq" => {
            if fx.tcx.sess.target.arch == rustc_target::spec::Arch::X86_64 {
                let intr = if name.contains("cvtt") {
                    "__nanorust_x86_cvttps2dq"
                } else {
                    "__nanorust_x86_cvtps2dq"
                };
                let chunks = (values[0].layout.size.bytes() / 16) as usize;
                let a = load_v128_chunks(fx, values[0], chunks)?;
                let mut out = [a[0]; 4];
                for c in 0..chunks {
                    out[c] = call_x86_intrinsic(fx, intr, &[Type::V128], Type::V128, &[a[c]])?;
                }
                store_v128_chunks(fx, dest, chunks, &out[..chunks])?;
                return Ok(true);
            }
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
        _ if name.starts_with("llvm.roundeven.") => {
            let shape_str = name.strip_prefix("llvm.roundeven.").unwrap_or("");
            let Some((count, float_ty)) = crate::neon::float_shape_pub(shape_str) else {
                return Ok(false);
            };
            if values.len() != 1 {
                return Ok(false);
            }
            let ptr = vec_ptr(fx, values[0])?;
            let (out, _) = dest.addr()?;
            for index in 0..count {
                let lane = ld(fx, ptr, float_ty, index);
                let rounded = fx.b.unary(nanorust_ir::UnaryOp::Nearest, lane);
                st(fx, out, index, rounded);
            }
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

#[derive(Clone, Copy, PartialEq, Eq)]
struct WideShape {
    lanes: VLanes,
    chunks: usize,
    is_signed: bool,
}

fn wide_shape<'tcx>(fx: &FunctionCx<'_, 'tcx>, layout: TyAndLayout<'tcx>) -> Option<WideShape> {
    if !matches!(
        fx.tcx.sess.target.arch,
        rustc_target::spec::Arch::X86_64 | rustc_target::spec::Arch::AArch64
    ) {
        return None;
    }
    if !matches!(layout.backend_repr, BackendRepr::SimdVector { .. }) || !layout.ty.is_simd() {
        return None;
    }
    let bytes = layout.size.bytes();
    if !matches!(bytes, 16 | 32 | 64) {
        return None;
    }
    let (count, elem) = layout.ty.simd_size_and_type(fx.tcx);
    let BackendRepr::Scalar(scalar) = fx.layout_of(elem).backend_repr else {
        return None;
    };
    let lane = crate::module::scalar_type(fx.tcx, scalar).ok()?;
    if count.checked_mul(u64::from(lane.bytes())) != Some(bytes) {
        return None;
    }
    let lanes = match lane {
        Type::I8 => VLanes::I8x16,
        Type::I16 => VLanes::I16x8,
        Type::I32 => VLanes::I32x4,
        Type::I64 | Type::Ptr => VLanes::I64x2,
        Type::F32 => VLanes::F32x4,
        Type::F64 => VLanes::F64x2,
        _ => return None,
    };
    Some(WideShape {
        lanes,
        chunks: (bytes / 16) as usize,
        is_signed: signed(elem),
    })
}

fn load_v128_chunks<'tcx>(fx: &mut FunctionCx<'_, 'tcx>, value: CValue<'tcx>, chunks: usize) -> R<[Value; 4]> {
    let mut out = [Value::new(0); 4];
    if chunks == 1 && crate::place::is_simd128(fx.tcx, value.layout) {
        out[0] = v128(fx, value)?;
        return Ok(out);
    }
    let ptr = vec_ptr(fx, value)?;
    for (chunk, slot) in out.iter_mut().take(chunks).enumerate() {
        *slot = ld(fx, ptr, Type::V128, (chunk * 16) as u64);
    }
    Ok(out)
}

fn store_v128_chunks<'tcx>(fx: &mut FunctionCx<'_, 'tcx>, dest: CPlace<'tcx>, chunks: usize, vals: &[Value]) -> R<()> {
    if chunks == 1 && crate::place::is_simd128(fx.tcx, dest.layout) {
        return dest.write_cvalue(fx, CValue::by_val(vals[0], dest.layout));
    }
    if dest.is_vars() {
        let temp = CPlace::new_stack_slot(fx, dest.layout)?;
        let (ptr, _) = temp.addr()?;
        for (chunk, &val) in vals.iter().take(chunks).enumerate() {
            st(fx, ptr, (chunk * 16) as u64, val);
        }
        let value = temp.to_cvalue(fx)?;
        return dest.write_cvalue(fx, value);
    }
    let (ptr, _) = dest.addr()?;
    for (chunk, &val) in vals.iter().take(chunks).enumerate() {
        st(fx, ptr, (chunk * 16) as u64, val);
    }
    Ok(())
}

fn vzero(fx: &mut FunctionCx<'_, '_>) -> Value {
    vsplat_int(fx, VLanes::I64x2, 0)
}

fn vones(fx: &mut FunctionCx<'_, '_>) -> Value {
    vsplat_int(fx, VLanes::I64x2, u128::from(u64::MAX))
}

fn vselect(fx: &mut FunctionCx<'_, '_>, mask: Value, yes: Value, no: Value) -> Value {
    let chosen = fx.b.vector(VectorOp::And, VLanes::I64x2, mask, yes);
    let fallback = fx.b.vector(VectorOp::AndNot, VLanes::I64x2, mask, no);
    fx.b.vector(VectorOp::Or, VLanes::I64x2, chosen, fallback)
}

fn vconst_u128(fx: &mut FunctionCx<'_, '_>, bits: u128) -> Value {
    let lo = fx.b.iconst(Type::I64, bits & u128::from(u64::MAX));
    let hi = fx.b.iconst(Type::I64, bits >> 64);
    let base = fx.b.splat(VLanes::I64x2, lo);
    if (bits as u64) == ((bits >> 64) as u64) {
        base
    } else {
        fx.b.insert_lane(VLanes::I64x2, base, hi, 1)
    }
}

fn vconst_bytes(fx: &mut FunctionCx<'_, '_>, bytes: [u8; 16]) -> Value {
    vconst_u128(fx, u128::from_le_bytes(bytes))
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
    let int_lanes = match lanes {
        VLanes::F32x4 => VLanes::I32x4,
        VLanes::F64x2 => VLanes::I64x2,
        other => other,
    };
    vsplat_int(fx, int_lanes, 1u128 << (int_lanes.lane_bits() - 1))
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
    let local = operand.place()?.as_local()?;
    match find_unique_local_def(fx, local)? {
        LocalDef::Assign(Rvalue::Use(source, _)) => const_index(fx, source),
        LocalDef::Assign(Rvalue::Cast(CastKind::IntToInt, source, target)) => {
            let bits = const_index(fx, source)?;
            let ty = fx.monomorphize(source.ty(fx.mir, fx.tcx));
            let bits = if ty.is_signed() {
                fx.layout_of(ty).size.sign_extend(bits) as u128
            } else {
                bits
            };
            Some(fx.layout_of(fx.monomorphize(*target)).size.truncate(bits))
        }
        _ => None,
    }
}

fn x86_intrinsic(fx: &mut FunctionCx<'_, '_>, name: &str, params: &[Type], returns: &[Type]) -> R<FuncId> {
    let sig = Signature {
        call_conv: CallConv::PreserveNone,
        params: params
            .iter()
            .map(|ty| AbiParam {
                ty: *ty,
                kind: ParamKind::Plain,
            })
            .collect(),
        returns: returns.iter().map(|ty| AbiParam::new(*ty)).collect(),
        variadic: None,
    };
    let origin = crate::module::FuncOrigin::Lib {
        name: name.to_string(),
        sig: sig.clone(),
    };
    let id = fx.mcx.declare_func(name, sig, Linkage::Import, Visibility::Default)?;
    fx.mcx.set_func_origin(id, origin);
    Ok(id)
}

fn call_x86_intrinsic(fx: &mut FunctionCx<'_, '_>, name: &str, params: &[Type], ret: Type, args: &[Value]) -> R<Value> {
    let id = x86_intrinsic(fx, name, params, &[ret])?;
    let res = fx.b.call(id, args, &[ret]);
    Ok(res[0])
}

fn call_x86_void_intrinsic(fx: &mut FunctionCx<'_, '_>, name: &str, params: &[Type], args: &[Value]) -> R<()> {
    let id = x86_intrinsic(fx, name, params, &[])?;
    fx.b.call(id, args, &[]);
    Ok(())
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

#[derive(Clone, Copy, PartialEq, Eq)]
enum UniformLane {
    Const(u128),
    DynamicFirstLane,
}

fn peel_source_local<'tcx>(fx: &FunctionCx<'_, 'tcx>, operand: &Operand<'tcx>) -> Option<Local> {
    let mut local = operand.place()?.as_local()?;
    for _ in 0..8 {
        let next = match find_unique_local_def(fx, local)? {
            LocalDef::Assign(Rvalue::Use(op, _) | Rvalue::Cast(CastKind::Transmute, op, _)) => op,
            LocalDef::Call(func, call_args) if call_args.len() == 1 => {
                let ty::FnDef(def_id, _) = *fx.monomorphize(func.ty(fx.mir, fx.tcx)).kind() else {
                    return Some(local);
                };
                let path = fx.tcx.def_path(def_id).to_string_no_crate_verbose();
                if (path.contains("core_arch") || path.contains("arch::x86")) && path.contains("::as_") {
                    &call_args[0].node
                } else {
                    return Some(local);
                }
            }
            _ => return Some(local),
        };
        let Some(source) = next.place().and_then(|p| p.as_local()) else {
            return Some(local);
        };
        local = source;
    }
    None
}

fn same_source_operand<'tcx>(fx: &FunctionCx<'_, 'tcx>, a: &Operand<'tcx>, b: &Operand<'tcx>) -> bool {
    match (peel_source_local(fx, a), peel_source_local(fx, b)) {
        (Some(la), Some(lb)) => la == lb,
        _ => false,
    }
}

enum LocalDef<'tcx> {
    Argument,
    Assign(&'tcx Rvalue<'tcx>),
    Call(&'tcx Operand<'tcx>, &'tcx [Spanned<Operand<'tcx>>]),
}

pub struct LocalDefs<'tcx> {
    mir: &'tcx Body<'tcx>,
    defs: IndexVec<Local, Set1<DefLocation>>,
}

impl<'tcx> Visitor<'tcx> for LocalDefs<'tcx> {
    fn visit_place(&mut self, place: &Place<'tcx>, context: PlaceContext, location: Location) {
        let def = &mut self.defs[place.local];
        match context {
            PlaceContext::MutatingUse(MutatingUseContext::Store) if place.projection.is_empty() => {
                def.insert(DefLocation::Assignment(location));
            }
            PlaceContext::MutatingUse(MutatingUseContext::Call) if place.projection.is_empty() => {
                let call = location.block;
                let TerminatorKind::Call { target, .. } = self.mir.basic_blocks[call].terminator().kind else {
                    unreachable!()
                };
                def.insert(DefLocation::CallReturn { call, target });
            }
            _ if context.is_mutating_use() || context.may_observe_address() => *def = Set1::Many,
            _ if context.is_use() && !matches!(*def, Set1::One(d) if d.dominates(location, self.mir.basic_blocks.dominators())) => {
                *def = Set1::Many;
            }
            _ => {}
        }
    }
}

fn find_unique_local_def<'tcx>(fx: &FunctionCx<'_, 'tcx>, local: Local) -> Option<LocalDef<'tcx>> {
    let mir = fx.mir;
    let scan = fx.simd_defs.get_or_init(|| {
        let mut scan = LocalDefs {
            mir,
            defs: IndexVec::from_elem(Set1::Empty, &mir.local_decls),
        };
        for arg in mir.args_iter() {
            scan.defs[arg] = Set1::One(DefLocation::Argument);
        }
        for (bb, data) in traversal::reverse_postorder(mir) {
            scan.visit_basic_block_data(bb, data);
        }
        scan
    });
    let Set1::One(def) = scan.defs[local] else {
        return None;
    };
    match def {
        DefLocation::Argument => Some(LocalDef::Argument),
        DefLocation::Assignment(loc) => {
            let (_, rvalue) = mir.basic_blocks[loc.block].statements[loc.statement_index].kind.as_assign()?;
            Some(LocalDef::Assign(rvalue))
        }
        DefLocation::CallReturn { call, .. } => {
            let TerminatorKind::Call { func, args, .. } = &mir.basic_blocks[call].terminator().kind else {
                return None;
            };
            Some(LocalDef::Call(func, args))
        }
    }
}

fn is_lane_width<'tcx>(fx: &FunctionCx<'_, 'tcx>, op: &Operand<'tcx>, elem_bytes: usize) -> bool {
    fx.layout_of(fx.monomorphize(op.ty(fx.mir, fx.tcx))).size.bytes() == elem_bytes as u64
}

fn is_lane_splat<'tcx>(fx: &FunctionCx<'_, 'tcx>, path: &str, op: &Operand<'tcx>, elem_bytes: usize) -> bool {
    is_lane_width(fx, op, elem_bytes)
        && (path.ends_with("::simd_splat")
            || (path.contains("::simd::") && path.ends_with("::splat"))
            || path.ends_with("::_mm256_set1_epi8")
            || path.ends_with("::_mm256_set1_epi16")
            || path.ends_with("::_mm256_set1_epi32")
            || path.ends_with("::_mm256_set1_epi64x")
            || path.ends_with("::_mm512_set1_epi8")
            || path.ends_with("::_mm512_set1_epi16")
            || path.ends_with("::_mm512_set1_epi32")
            || path.ends_with("::_mm512_set1_epi64"))
}

fn read_const_bytes<'tcx>(fx: &mut FunctionCx<'_, 'tcx>, operand: &Operand<'tcx>, expected_bytes: usize) -> Option<Vec<u8>> {
    let Operand::Constant(constant) = operand else {
        return None;
    };
    let value = fx.monomorphize(constant.const_);
    let evaluated = value.eval(fx.tcx, ty::TypingEnv::fully_monomorphized(), constant.span).ok()?;
    match evaluated {
        ConstValue::Indirect { alloc_id, offset } => {
            let GlobalAlloc::Memory(alloc) = fx.tcx.global_alloc(alloc_id) else {
                return None;
            };
            let start = offset.bytes() as usize;
            let end = start.checked_add(expected_bytes)?;
            let slice = alloc.inner().inspect_with_uninit_and_ptr_outside_interpreter(start..end);
            Some(slice.to_vec())
        }
        ConstValue::Scalar(rustc_middle::mir::interpret::Scalar::Int(int)) => {
            let size = int.size().bytes() as usize;
            if size != expected_bytes || size > 16 {
                return None;
            }
            let bits = int.to_bits(int.size());
            Some(bits.to_le_bytes()[..size].to_vec())
        }
        _ => None,
    }
}

fn const_vector_lanes<'tcx>(
    fx: &mut FunctionCx<'_, 'tcx>,
    operand: &Operand<'tcx>,
    elem_bytes: usize,
    count: usize,
    depth: usize,
) -> Option<Vec<u128>> {
    if depth == 0 {
        return None;
    }
    let total = elem_bytes.checked_mul(count)?;
    if let Some(bytes) = read_const_bytes(fx, operand, total) {
        let mut out = Vec::with_capacity(count);
        for chunk in bytes.chunks_exact(elem_bytes) {
            let mut raw = [0u8; 16];
            raw[..elem_bytes].copy_from_slice(chunk);
            out.push(u128::from_le_bytes(raw));
        }
        return Some(out);
    }
    let local = operand.place()?.as_local()?;
    match find_unique_local_def(fx, local)? {
        LocalDef::Argument => None,
        LocalDef::Assign(rvalue) => match rvalue {
            Rvalue::Use(op, _) | Rvalue::Cast(CastKind::Transmute, op, _) => const_vector_lanes(fx, op, elem_bytes, count, depth - 1),
            Rvalue::Repeat(op, _) if is_lane_width(fx, op, elem_bytes) => {
                let v = const_imm(fx, op)?;
                Some(vec![v; count])
            }
            Rvalue::Aggregate(_, fields) => {
                if fields.len() == 1 {
                    return const_vector_lanes(fx, &fields[rustc_abi::FieldIdx::ZERO], elem_bytes, count, depth - 1);
                }
                if fields.len() != count {
                    return None;
                }
                let mut out = Vec::with_capacity(count);
                for field in fields.iter() {
                    out.push(const_imm(fx, field)?);
                }
                Some(out)
            }
            _ => None,
        },
        LocalDef::Call(func, call_args) => {
            let ty::FnDef(def_id, _) = *fx.monomorphize(func.ty(fx.mir, fx.tcx)).kind() else {
                return None;
            };
            let path = fx.tcx.def_path(def_id).to_string_no_crate_verbose();
            if call_args.len() == 1 && (path.contains("core_arch") || path.contains("arch::x86")) && path.contains("::as_") {
                return const_vector_lanes(fx, &call_args[0].node, elem_bytes, count, depth - 1);
            }
            if call_args.len() == count
                && (path.ends_with("::_mm256_setr_epi32")
                    || path.ends_with("::_mm256_setr_epi64x")
                    || path.ends_with("::_mm256_setr_epi16")
                    || path.ends_with("::_mm256_setr_epi8")
                    || path.ends_with("::_mm512_setr_epi32")
                    || path.ends_with("::_mm512_setr_epi64")
                    || (path.contains("::simd::") && path.ends_with("::new")))
            {
                let mut out = Vec::with_capacity(count);
                for arg in call_args {
                    out.push(const_imm(fx, &arg.node)?);
                }
                return Some(out);
            }
            if call_args.len() == count
                && (path.ends_with("::_mm256_set_epi32")
                    || path.ends_with("::_mm256_set_epi64x")
                    || path.ends_with("::_mm256_set_epi16")
                    || path.ends_with("::_mm256_set_epi8")
                    || path.ends_with("::_mm512_set_epi32")
                    || path.ends_with("::_mm512_set_epi64"))
            {
                let mut out = Vec::with_capacity(count);
                for arg in call_args.iter().rev() {
                    out.push(const_imm(fx, &arg.node)?);
                }
                return Some(out);
            }
            if call_args.len() == 1 && is_lane_splat(fx, &path, &call_args[0].node, elem_bytes) {
                let v = const_imm(fx, &call_args[0].node)?;
                return Some(vec![v; count]);
            }
            None
        }
    }
}

fn uniform_lane_value<'tcx>(
    fx: &mut FunctionCx<'_, 'tcx>,
    operand: &Operand<'tcx>,
    elem_bytes: usize,
    count: usize,
    depth: usize,
) -> Option<UniformLane> {
    if depth == 0 {
        return None;
    }
    if let Some(lanes) = const_vector_lanes(fx, operand, elem_bytes, count, depth) {
        let first = *lanes.first()?;
        if lanes.iter().all(|&x| x == first) {
            return Some(UniformLane::Const(first));
        }
        return None;
    }
    let local = operand.place()?.as_local()?;
    match find_unique_local_def(fx, local)? {
        LocalDef::Argument => None,
        LocalDef::Assign(rvalue) => match rvalue {
            Rvalue::Use(op, _) | Rvalue::Cast(CastKind::Transmute, op, _) => uniform_lane_value(fx, op, elem_bytes, count, depth - 1),
            Rvalue::Repeat(op, _) if is_lane_width(fx, op, elem_bytes) => Some(UniformLane::DynamicFirstLane),
            _ => None,
        },
        LocalDef::Call(func, call_args) => {
            let ty::FnDef(def_id, _) = *fx.monomorphize(func.ty(fx.mir, fx.tcx)).kind() else {
                return None;
            };
            let path = fx.tcx.def_path(def_id).to_string_no_crate_verbose();
            if call_args.len() == 1 && (path.contains("core_arch") || path.contains("arch::x86")) && path.contains("::as_") {
                return uniform_lane_value(fx, &call_args[0].node, elem_bytes, count, depth - 1);
            }
            if call_args.len() == 1 && is_lane_splat(fx, &path, &call_args[0].node, elem_bytes) {
                if let Some(v) = const_imm(fx, &call_args[0].node) {
                    return Some(UniformLane::Const(v));
                }
                return Some(UniformLane::DynamicFirstLane);
            }
            if call_args.len() == 2 && path.ends_with("::simd_and") {
                let lhs = uniform_lane_value(fx, &call_args[0].node, elem_bytes, count, depth - 1)?;
                let rhs = uniform_lane_value(fx, &call_args[1].node, elem_bytes, count, depth - 1)?;
                return match (lhs, rhs) {
                    (UniformLane::Const(a), UniformLane::Const(b)) => Some(UniformLane::Const(a & b)),
                    _ => Some(UniformLane::DynamicFirstLane),
                };
            }
            None
        }
    }
}

fn vfminmax_chunk(fx: &mut FunctionCx<'_, '_>, lanes: VLanes, is_max: bool, a: Value, b: Value) -> Value {
    let op = if is_max { VectorOp::FMax } else { VectorOp::FMin };
    let a_nan = fx.b.vector(VectorOp::CmpUnord, lanes, a, a);
    let b_nan = fx.b.vector(VectorOp::CmpUnord, lanes, b, b);
    let both = fx.b.vector(op, lanes, a, b);
    let a_ok = vselect(fx, b_nan, a, both);
    let qnan = fx.b.vector(VectorOp::Add, lanes, a, b);
    let a_nan_val = vselect(fx, b_nan, qnan, b);
    vselect(fx, a_nan, a_nan_val, a_ok)
}

fn vshift_const_chunk(fx: &mut FunctionCx<'_, '_>, lanes: VLanes, op: VectorShiftOp, v: Value, amt: u32) -> Value {
    let bits = lanes.lane_bits();
    let amt = amt & (bits - 1);
    if amt == 0 {
        return v;
    }
    if op.legal(lanes) {
        let count = fx.b.iconst(Type::I32, u128::from(amt));
        return fx.b.vector_shift(op, lanes, v, count);
    }
    match (lanes, op) {
        (VLanes::I8x16, VectorShiftOp::Shl) => {
            let count = fx.b.iconst(Type::I32, u128::from(amt));
            let shifted = fx.b.vector_shift(VectorShiftOp::Shl, VLanes::I16x8, v, count);
            let mask = vsplat_int(fx, VLanes::I8x16, (0xffu128 << amt) & 0xff);
            fx.b.vector(VectorOp::And, VLanes::I8x16, shifted, mask)
        }
        (VLanes::I8x16, VectorShiftOp::ShrU) => {
            let count = fx.b.iconst(Type::I32, u128::from(amt));
            let shifted = fx.b.vector_shift(VectorShiftOp::ShrU, VLanes::I16x8, v, count);
            let mask = vsplat_int(fx, VLanes::I8x16, 0xffu128 >> amt);
            fx.b.vector(VectorOp::And, VLanes::I8x16, shifted, mask)
        }
        (VLanes::I8x16, VectorShiftOp::ShrS) => {
            let c_odd = fx.b.iconst(Type::I32, u128::from(amt));
            let odd = fx.b.vector_shift(VectorShiftOp::ShrS, VLanes::I16x8, v, c_odd);
            let eight = fx.b.iconst(Type::I32, 8);
            let shl8 = fx.b.vector_shift(VectorShiftOp::Shl, VLanes::I16x8, v, eight);
            let c_even = fx.b.iconst(Type::I32, u128::from(8 + amt));
            let even = fx.b.vector_shift(VectorShiftOp::ShrS, VLanes::I16x8, shl8, c_even);
            let low_mask = vsplat_int(fx, VLanes::I16x8, 0x00ff);
            vselect(fx, low_mask, even, odd)
        }
        (VLanes::I64x2, VectorShiftOp::ShrS) => {
            let count = fx.b.iconst(Type::I32, u128::from(amt));
            let logical = fx.b.vector_shift(VectorShiftOp::ShrU, VLanes::I64x2, v, count);
            let zero = vzero(fx);
            let neg = fx.b.vector(VectorOp::CmpGtS, VLanes::I64x2, zero, v);
            let fill_bits = u64::MAX << (64 - amt);
            let fill = vsplat_int(fx, VLanes::I64x2, u128::from(fill_bits));
            let high = fx.b.vector(VectorOp::And, VLanes::I64x2, neg, fill);
            fx.b.vector(VectorOp::Or, VLanes::I64x2, logical, high)
        }
        _ => unreachable!(),
    }
}

fn vbswap_mask(lanes: VLanes) -> [u8; 16] {
    let width = lanes.lane().bytes() as usize;
    let mut mask = [0u8; 16];
    for (index, slot) in mask.iter_mut().enumerate() {
        let base = (index / width) * width;
        let off = index % width;
        *slot = (base + (width - 1 - off)) as u8;
    }
    mask
}

fn vbswap_chunk(fx: &mut FunctionCx<'_, '_>, lanes: VLanes, v: Value) -> Value {
    if lanes == VLanes::I8x16 {
        return v;
    }
    let mask = vbswap_mask(lanes);
    fx.b.shuffle(v, v, mask)
}

fn vctpop_chunk(fx: &mut FunctionCx<'_, '_>, lanes: VLanes, x: Value) -> Value {
    let m55 = vsplat_int(fx, VLanes::I8x16, 0x55);
    let m33 = vsplat_int(fx, VLanes::I8x16, 0x33);
    let m0f = vsplat_int(fx, VLanes::I8x16, 0x0f);
    let c1 = fx.b.iconst(Type::I32, 1);
    let c2 = fx.b.iconst(Type::I32, 2);
    let c4 = fx.b.iconst(Type::I32, 4);
    let s1 = fx.b.vector_shift(VectorShiftOp::ShrU, VLanes::I16x8, x, c1);
    let s1 = fx.b.vector(VectorOp::And, VLanes::I8x16, s1, m55);
    let t1 = fx.b.vector(VectorOp::Sub, VLanes::I8x16, x, s1);
    let t1_lo = fx.b.vector(VectorOp::And, VLanes::I8x16, t1, m33);
    let t1_hi = fx.b.vector_shift(VectorShiftOp::ShrU, VLanes::I16x8, t1, c2);
    let t1_hi = fx.b.vector(VectorOp::And, VLanes::I8x16, t1_hi, m33);
    let t2 = fx.b.vector(VectorOp::Add, VLanes::I8x16, t1_lo, t1_hi);
    let t2_hi = fx.b.vector_shift(VectorShiftOp::ShrU, VLanes::I16x8, t2, c4);
    let sum = fx.b.vector(VectorOp::Add, VLanes::I8x16, t2, t2_hi);
    let bpop = fx.b.vector(VectorOp::And, VLanes::I8x16, sum, m0f);
    match lanes {
        VLanes::I8x16 => bpop,
        VLanes::I16x8 => {
            let m00ff = vsplat_int(fx, VLanes::I16x8, 0x00ff);
            let c8 = fx.b.iconst(Type::I32, 8);
            let lo = fx.b.vector(VectorOp::And, VLanes::I16x8, bpop, m00ff);
            let hi = fx.b.vector_shift(VectorShiftOp::ShrU, VLanes::I16x8, bpop, c8);
            fx.b.vector(VectorOp::Add, VLanes::I16x8, lo, hi)
        }
        VLanes::I32x4 => {
            let m00ff = vsplat_int(fx, VLanes::I16x8, 0x00ff);
            let c8 = fx.b.iconst(Type::I32, 8);
            let lo = fx.b.vector(VectorOp::And, VLanes::I16x8, bpop, m00ff);
            let hi = fx.b.vector_shift(VectorShiftOp::ShrU, VLanes::I16x8, bpop, c8);
            let s16 = fx.b.vector(VectorOp::Add, VLanes::I16x8, lo, hi);
            let mffff = vsplat_int(fx, VLanes::I32x4, 0xffff);
            let c16 = fx.b.iconst(Type::I32, 16);
            let lo32 = fx.b.vector(VectorOp::And, VLanes::I32x4, s16, mffff);
            let hi32 = fx.b.vector_shift(VectorShiftOp::ShrU, VLanes::I32x4, s16, c16);
            fx.b.vector(VectorOp::Add, VLanes::I32x4, lo32, hi32)
        }
        VLanes::I64x2 => {
            if fx.tcx.sess.target.arch == rustc_target::spec::Arch::X86_64 {
                let zero = vzero(fx);
                fx.b.x86(X86Op::Psadbw, &[bpop, zero], 0)
            } else {
                let m00ff = vsplat_int(fx, VLanes::I16x8, 0x00ff);
                let c8 = fx.b.iconst(Type::I32, 8);
                let lo = fx.b.vector(VectorOp::And, VLanes::I16x8, bpop, m00ff);
                let hi = fx.b.vector_shift(VectorShiftOp::ShrU, VLanes::I16x8, bpop, c8);
                let s16 = fx.b.vector(VectorOp::Add, VLanes::I16x8, lo, hi);
                let mffff = vsplat_int(fx, VLanes::I32x4, 0xffff);
                let c16 = fx.b.iconst(Type::I32, 16);
                let lo32 = fx.b.vector(VectorOp::And, VLanes::I32x4, s16, mffff);
                let hi32 = fx.b.vector_shift(VectorShiftOp::ShrU, VLanes::I32x4, s16, c16);
                let s32 = fx.b.vector(VectorOp::Add, VLanes::I32x4, lo32, hi32);
                let m32 = vsplat_int(fx, VLanes::I64x2, 0xffff_ffff);
                let c32 = fx.b.iconst(Type::I32, 32);
                let lo64 = fx.b.vector(VectorOp::And, VLanes::I64x2, s32, m32);
                let hi64 = fx.b.vector_shift(VectorShiftOp::ShrU, VLanes::I64x2, s32, c32);
                fx.b.vector(VectorOp::Add, VLanes::I64x2, lo64, hi64)
            }
        }
        _ => unreachable!(),
    }
}

fn vbitreverse_chunk(fx: &mut FunctionCx<'_, '_>, lanes: VLanes, mut x: Value) -> Value {
    for (shift, mask_byte) in [(1u32, 0x55u128), (2, 0x33), (4, 0x0f)] {
        let mask = vsplat_int(fx, VLanes::I8x16, mask_byte);
        let c = fx.b.iconst(Type::I32, u128::from(shift));
        let hi = fx.b.vector_shift(VectorShiftOp::ShrU, VLanes::I16x8, x, c);
        let hi = fx.b.vector(VectorOp::And, VLanes::I8x16, hi, mask);
        let lo = fx.b.vector(VectorOp::And, VLanes::I8x16, x, mask);
        let lo = fx.b.vector_shift(VectorShiftOp::Shl, VLanes::I16x8, lo, c);
        x = fx.b.vector(VectorOp::Or, VLanes::I8x16, hi, lo);
    }
    vbswap_chunk(fx, lanes, x)
}

fn vctlz_chunk(fx: &mut FunctionCx<'_, '_>, lanes: VLanes, mut y: Value) -> Value {
    match lanes {
        VLanes::I8x16 => {
            for (shift, mask_byte) in [(1u32, 0x7fu128), (2, 0x3f), (4, 0x0f)] {
                let c = fx.b.iconst(Type::I32, u128::from(shift));
                let s = fx.b.vector_shift(VectorShiftOp::ShrU, VLanes::I16x8, y, c);
                let mask = vsplat_int(fx, VLanes::I8x16, mask_byte);
                let s = fx.b.vector(VectorOp::And, VLanes::I8x16, s, mask);
                y = fx.b.vector(VectorOp::Or, VLanes::I8x16, y, s);
            }
        }
        VLanes::I16x8 | VLanes::I32x4 | VLanes::I64x2 => {
            let mut shift = 1u32;
            while shift < lanes.lane_bits() {
                let c = fx.b.iconst(Type::I32, u128::from(shift));
                let s = fx.b.vector_shift(VectorShiftOp::ShrU, lanes, y, c);
                y = fx.b.vector(VectorOp::Or, lanes, y, s);
                shift *= 2;
            }
        }
        _ => unreachable!(),
    }
    let inv = vnot(fx, y);
    vctpop_chunk(fx, lanes, inv)
}

fn vbitmask_to_lanes(fx: &mut FunctionCx<'_, '_>, lanes: VLanes, chunk_bits_u64: Value) -> Value {
    match lanes {
        VLanes::I64x2 | VLanes::F64x2 => {
            let s = fx.b.splat(VLanes::I64x2, chunk_bits_u64);
            let bit_mask = vconst_u128(fx, (2u128 << 64) | 1u128);
            let masked = fx.b.vector(VectorOp::And, VLanes::I64x2, s, bit_mask);
            fx.b.vector(VectorOp::CmpEq, VLanes::I64x2, masked, bit_mask)
        }
        VLanes::I32x4 | VLanes::F32x4 => {
            let b32 = fx.b.cast(CastOp::Trunc, Type::I32, chunk_bits_u64);
            let s = fx.b.splat(VLanes::I32x4, b32);
            let bit_mask = vconst_u128(fx, 1u128 | (2u128 << 32) | (4u128 << 64) | (8u128 << 96));
            let masked = fx.b.vector(VectorOp::And, VLanes::I32x4, s, bit_mask);
            fx.b.vector(VectorOp::CmpEq, VLanes::I32x4, masked, bit_mask)
        }
        VLanes::I16x8 => {
            let b16 = fx.b.cast(CastOp::Trunc, Type::I16, chunk_bits_u64);
            let s = fx.b.splat(VLanes::I16x8, b16);
            let mut raw = [0u8; 16];
            for i in 0..8 {
                let val = (1u16 << i).to_le_bytes();
                raw[i * 2] = val[0];
                raw[i * 2 + 1] = val[1];
            }
            let bit_mask = vconst_bytes(fx, raw);
            let masked = fx.b.vector(VectorOp::And, VLanes::I16x8, s, bit_mask);
            fx.b.vector(VectorOp::CmpEq, VLanes::I16x8, masked, bit_mask)
        }
        VLanes::I8x16 => {
            let b16 = fx.b.cast(CastOp::Trunc, Type::I16, chunk_bits_u64);
            let s = fx.b.splat(VLanes::I16x8, b16);
            let spread = fx.b.shuffle(s, s, [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1]);
            let bit_mask = vconst_bytes(fx, [1, 2, 4, 8, 16, 32, 64, 128, 1, 2, 4, 8, 16, 32, 64, 128]);
            let masked = fx.b.vector(VectorOp::And, VLanes::I8x16, spread, bit_mask);
            fx.b.vector(VectorOp::CmpEq, VLanes::I8x16, masked, bit_mask)
        }
    }
}

fn vchunks_movemask(fx: &mut FunctionCx<'_, '_>, lanes: VLanes, chunks: &[Value]) -> Value {
    let total_lanes = lanes.count() as usize * chunks.len();
    let acc_ty = if total_lanes <= 32 { Type::I32 } else { Type::I64 };
    if lanes == VLanes::I16x8 {
        match chunks.len() {
            1 => {
                let packed = fx.b.vector(VectorOp::PackS, VLanes::I16x8, chunks[0], chunks[0]);
                let m = fx.b.movemask(VLanes::I8x16, packed);
                let mask = fx.b.iconst(Type::I32, 0xff);
                return fx.b.binary(BinaryOp::Band, m, mask);
            }
            2 => {
                let packed = fx.b.vector(VectorOp::PackS, VLanes::I16x8, chunks[0], chunks[1]);
                return fx.b.movemask(VLanes::I8x16, packed);
            }
            4 => {
                let p0 = fx.b.vector(VectorOp::PackS, VLanes::I16x8, chunks[0], chunks[1]);
                let p1 = fx.b.vector(VectorOp::PackS, VLanes::I16x8, chunks[2], chunks[3]);
                let m0 = fx.b.movemask(VLanes::I8x16, p0);
                let m1 = fx.b.movemask(VLanes::I8x16, p1);
                let sixteen = fx.b.iconst(Type::I32, 16);
                let hi = fx.b.binary(BinaryOp::Ishl, m1, sixteen);
                return fx.b.binary(BinaryOp::Bor, m0, hi);
            }
            _ => unreachable!(),
        }
    }
    let per = lanes.count();
    let mut acc = fx.b.movemask(lanes, chunks[0]);
    if acc_ty == Type::I64 {
        acc = fx.b.cast(CastOp::Zext, Type::I64, acc);
    }
    for (idx, &chunk) in chunks.iter().enumerate().skip(1) {
        let mut m = fx.b.movemask(lanes, chunk);
        if acc_ty == Type::I64 {
            m = fx.b.cast(CastOp::Zext, Type::I64, m);
        }
        let shift = fx.b.iconst(acc_ty, u128::from(idx as u32 * per));
        let shifted = fx.b.binary(BinaryOp::Ishl, m, shift);
        acc = fx.b.binary(BinaryOp::Bor, acc, shifted);
    }
    acc
}

fn write_bitmask_result<'tcx>(fx: &mut FunctionCx<'_, 'tcx>, dest: CPlace<'tcx>, mask_val: Value) -> R<()> {
    if matches!(dest.layout.backend_repr, BackendRepr::Scalar(_)) {
        return write_scalar(fx, dest, mask_val);
    }
    let bytes = dest.layout.size.bytes();
    if let Some(ty) = Type::int_of_bytes(bytes as u32) {
        let (ptr, _) = dest.addr()?;
        let val = fx.convert_int(mask_val, ty, false)?;
        fx.b.store(MemFlags::aligned(1), val, ptr, 0);
        return Ok(());
    }
    if bytes <= 8 {
        let (ptr, _) = dest.addr()?;
        let wide = fx.convert_int(mask_val, Type::I64, false)?;
        for byte in 0..bytes {
            let shifted = if byte == 0 {
                wide
            } else {
                let shift = fx.b.iconst(Type::I64, u128::from(byte * 8));
                fx.b.binary(BinaryOp::Ushr, wide, shift)
            };
            let part = fx.b.cast(CastOp::Trunc, Type::I8, shifted);
            st(fx, ptr, byte, part);
        }
        return Ok(());
    }
    unsupported(format!("simd_bitmask result of {bytes} bytes"))
}

fn emit_pair_shuffle(fx: &mut FunctionCx<'_, '_>, a: Value, b: Value, mask: [u8; 16]) -> Value {
    match mask {
        [0, 16, 1, 17, 2, 18, 3, 19, 4, 20, 5, 21, 6, 22, 7, 23] => fx.b.vector(VectorOp::UnpackLo, VLanes::I8x16, a, b),
        [16, 0, 17, 1, 18, 2, 19, 3, 20, 4, 21, 5, 22, 6, 23, 7] => fx.b.vector(VectorOp::UnpackLo, VLanes::I8x16, b, a),
        [8, 24, 9, 25, 10, 26, 11, 27, 12, 28, 13, 29, 14, 30, 15, 31] => fx.b.vector(VectorOp::UnpackHi, VLanes::I8x16, a, b),
        [24, 8, 25, 9, 26, 10, 27, 11, 28, 12, 29, 13, 30, 14, 31, 15] => fx.b.vector(VectorOp::UnpackHi, VLanes::I8x16, b, a),
        [0, 1, 16, 17, 2, 3, 18, 19, 4, 5, 20, 21, 6, 7, 22, 23] => fx.b.vector(VectorOp::UnpackLo, VLanes::I16x8, a, b),
        [16, 17, 0, 1, 18, 19, 2, 3, 20, 21, 4, 5, 22, 23, 6, 7] => fx.b.vector(VectorOp::UnpackLo, VLanes::I16x8, b, a),
        [8, 9, 24, 25, 10, 11, 26, 27, 12, 13, 28, 29, 14, 15, 30, 31] => fx.b.vector(VectorOp::UnpackHi, VLanes::I16x8, a, b),
        [24, 25, 8, 9, 26, 27, 10, 11, 28, 29, 12, 13, 30, 31, 14, 15] => fx.b.vector(VectorOp::UnpackHi, VLanes::I16x8, b, a),
        [0, 1, 2, 3, 16, 17, 18, 19, 4, 5, 6, 7, 20, 21, 22, 23] => fx.b.vector(VectorOp::UnpackLo, VLanes::I32x4, a, b),
        [16, 17, 18, 19, 0, 1, 2, 3, 20, 21, 22, 23, 4, 5, 6, 7] => fx.b.vector(VectorOp::UnpackLo, VLanes::I32x4, b, a),
        [8, 9, 10, 11, 24, 25, 26, 27, 12, 13, 14, 15, 28, 29, 30, 31] => fx.b.vector(VectorOp::UnpackHi, VLanes::I32x4, a, b),
        [24, 25, 26, 27, 8, 9, 10, 11, 28, 29, 30, 31, 12, 13, 14, 15] => fx.b.vector(VectorOp::UnpackHi, VLanes::I32x4, b, a),
        [0, 1, 2, 3, 4, 5, 6, 7, 16, 17, 18, 19, 20, 21, 22, 23] => fx.b.vector(VectorOp::UnpackLo, VLanes::I64x2, a, b),
        [16, 17, 18, 19, 20, 21, 22, 23, 0, 1, 2, 3, 4, 5, 6, 7] => fx.b.vector(VectorOp::UnpackLo, VLanes::I64x2, b, a),
        [8, 9, 10, 11, 12, 13, 14, 15, 24, 25, 26, 27, 28, 29, 30, 31] => fx.b.vector(VectorOp::UnpackHi, VLanes::I64x2, a, b),
        [24, 25, 26, 27, 28, 29, 30, 31, 8, 9, 10, 11, 12, 13, 14, 15] => fx.b.vector(VectorOp::UnpackHi, VLanes::I64x2, b, a),
        _ => fx.b.shuffle(a, b, mask),
    }
}

#[allow(clippy::too_many_arguments)]
fn vshuffle_chunks<'tcx>(
    fx: &mut FunctionCx<'_, 'tcx>,
    a: CValue<'tcx>,
    b: CValue<'tcx>,
    in_chunks: usize,
    dst_chunks: usize,
    elem_bytes: usize,
    indices: &[u32],
    dest: CPlace<'tcx>,
) -> R<()> {
    let total_in_chunks = in_chunks * 2;
    let in_count = (in_chunks * 16) / elem_bytes;
    let dst_per_chunk = 16 / elem_bytes;

    let mut need_chunk = [false; 8];
    let mut byte_map = [[(0usize, 0u8); 16]; 4];
    for oc in 0..dst_chunks {
        for lane in 0..dst_per_chunk {
            let src_idx = indices[oc * dst_per_chunk + lane] as usize;
            let (base_chunk, local_lane) = if src_idx < in_count {
                (0usize, src_idx)
            } else {
                (in_chunks, src_idx - in_count)
            };
            let src_byte_total = local_lane * elem_bytes;
            let src_chunk = base_chunk + src_byte_total / 16;
            let src_byte = (src_byte_total % 16) as u8;
            need_chunk[src_chunk] = true;
            for byte in 0..elem_bytes {
                byte_map[oc][lane * elem_bytes + byte] = (src_chunk, src_byte + byte as u8);
            }
        }
    }

    let mut srcs = [Value::new(0); 8];
    let need_a = need_chunk[..in_chunks].iter().any(|&x| x);
    let need_b = need_chunk[in_chunks..total_in_chunks].iter().any(|&x| x);
    if need_a {
        if in_chunks == 1 && crate::place::is_simd128(fx.tcx, a.layout) {
            srcs[0] = v128(fx, a)?;
        } else {
            let ptr = vec_ptr(fx, a)?;
            for c in 0..in_chunks {
                if need_chunk[c] {
                    srcs[c] = ld(fx, ptr, Type::V128, (c * 16) as u64);
                }
            }
        }
    }
    if need_b {
        if in_chunks == 1 && crate::place::is_simd128(fx.tcx, b.layout) {
            srcs[in_chunks] = v128(fx, b)?;
        } else {
            let ptr = vec_ptr(fx, b)?;
            for c in 0..in_chunks {
                if need_chunk[in_chunks + c] {
                    srcs[in_chunks + c] = ld(fx, ptr, Type::V128, (c * 16) as u64);
                }
            }
        }
    }

    let mut out = [Value::new(0); 4];
    for oc in 0..dst_chunks {
        let mut used = [0usize; 8];
        let mut used_len = 0usize;
        for &(sc, _) in &byte_map[oc] {
            if !used[..used_len].contains(&sc) {
                used[used_len] = sc;
                used_len += 1;
            }
        }
        used[..used_len].sort_unstable();
        if used_len == 1 {
            let s0 = used[0];
            let is_identity = byte_map[oc].iter().enumerate().all(|(i, &(_, b))| b as usize == i);
            if is_identity {
                out[oc] = srcs[s0];
            } else {
                let mut mask = [0u8; 16];
                for i in 0..16 {
                    mask[i] = byte_map[oc][i].1;
                }
                out[oc] = fx.b.shuffle(srcs[s0], srcs[s0], mask);
            }
        } else if used_len == 2 {
            let (s0, s1) = (used[0], used[1]);
            let mut mask = [0u8; 16];
            for i in 0..16 {
                let (sc, sb) = byte_map[oc][i];
                mask[i] = if sc == s0 { sb } else { 16 + sb };
            }
            out[oc] = emit_pair_shuffle(fx, srcs[s0], srcs[s1], mask);
        } else {
            let mut acc: Option<Value> = None;
            let mut idx = 0usize;
            while idx < used_len {
                let s0 = used[idx];
                let s1 = if idx + 1 < used_len { used[idx + 1] } else { s0 };
                let mut mask = [0u8; 16];
                let mut sel = [0u8; 16];
                for i in 0..16 {
                    let (sc, sb) = byte_map[oc][i];
                    if sc == s0 {
                        mask[i] = sb;
                        sel[i] = 0xff;
                    } else if sc == s1 {
                        mask[i] = 16 + sb;
                        sel[i] = 0xff;
                    }
                }
                let part = fx.b.shuffle(srcs[s0], srcs[s1], mask);
                acc = match acc {
                    None => Some(part),
                    Some(prev) => {
                        let sel_vec = vconst_bytes(fx, sel);
                        Some(vselect(fx, sel_vec, part, prev))
                    }
                };
                idx += 2;
            }
            out[oc] = acc.expect("non-empty shuffle");
        }
    }
    store_v128_chunks(fx, dest, dst_chunks, &out)
}

fn vpmaddubsw_chunk(fx: &mut FunctionCx<'_, '_>, a: Value, b: Value) -> Value {
    let m00ff = vsplat_int(fx, VLanes::I16x8, 0x00ff);
    let c8 = fx.b.iconst(Type::I32, 8);
    let a_even = fx.b.vector(VectorOp::And, VLanes::I16x8, a, m00ff);
    let a_odd = fx.b.vector_shift(VectorShiftOp::ShrU, VLanes::I16x8, a, c8);
    let b_shl = fx.b.vector_shift(VectorShiftOp::Shl, VLanes::I16x8, b, c8);
    let b_even = fx.b.vector_shift(VectorShiftOp::ShrS, VLanes::I16x8, b_shl, c8);
    let b_odd = fx.b.vector_shift(VectorShiftOp::ShrS, VLanes::I16x8, b, c8);
    let prod_even = fx.b.vector(VectorOp::Mul, VLanes::I16x8, a_even, b_even);
    let prod_odd = fx.b.vector(VectorOp::Mul, VLanes::I16x8, a_odd, b_odd);
    fx.b.vector(VectorOp::AddSatS, VLanes::I16x8, prod_even, prod_odd)
}

fn vbool2_chunk(fx: &mut FunctionCx<'_, '_>, b: Value, c: Value, tt4: u8) -> Value {
    match tt4 & 0x0f {
        0x0 => vzero(fx),
        0x1 => {
            let v = fx.b.vector(VectorOp::Or, VLanes::I64x2, b, c);
            vnot(fx, v)
        }
        0x2 => fx.b.vector(VectorOp::AndNot, VLanes::I64x2, b, c),
        0x3 => vnot(fx, b),
        0x4 => fx.b.vector(VectorOp::AndNot, VLanes::I64x2, c, b),
        0x5 => vnot(fx, c),
        0x6 => fx.b.vector(VectorOp::Xor, VLanes::I64x2, b, c),
        0x7 => {
            let v = fx.b.vector(VectorOp::And, VLanes::I64x2, b, c);
            vnot(fx, v)
        }
        0x8 => fx.b.vector(VectorOp::And, VLanes::I64x2, b, c),
        0x9 => {
            let v = fx.b.vector(VectorOp::Xor, VLanes::I64x2, b, c);
            vnot(fx, v)
        }
        0xa => c,
        0xb => {
            let nb = vnot(fx, b);
            fx.b.vector(VectorOp::Or, VLanes::I64x2, nb, c)
        }
        0xc => b,
        0xd => {
            let nc = vnot(fx, c);
            fx.b.vector(VectorOp::Or, VLanes::I64x2, b, nc)
        }
        0xe => fx.b.vector(VectorOp::Or, VLanes::I64x2, b, c),
        _ => vones(fx),
    }
}

fn vpternlog_chunk(fx: &mut FunctionCx<'_, '_>, a: Value, b: Value, c: Value, imm8: u8) -> Value {
    let lo = imm8 & 0x0f;
    let hi = (imm8 >> 4) & 0x0f;
    if hi == lo {
        return vbool2_chunk(fx, b, c, lo);
    }
    if hi == (lo ^ 0x0f) {
        let sub = vbool2_chunk(fx, b, c, lo);
        return fx.b.vector(VectorOp::Xor, VLanes::I64x2, a, sub);
    }
    if lo == 0x0 {
        let sub = vbool2_chunk(fx, b, c, hi);
        return fx.b.vector(VectorOp::And, VLanes::I64x2, a, sub);
    }
    if hi == 0x0 {
        let sub = vbool2_chunk(fx, b, c, lo);
        return fx.b.vector(VectorOp::AndNot, VLanes::I64x2, a, sub);
    }
    if lo == 0xf {
        let na = vnot(fx, a);
        let sub = vbool2_chunk(fx, b, c, hi);
        return fx.b.vector(VectorOp::Or, VLanes::I64x2, na, sub);
    }
    if hi == 0xf {
        let sub = vbool2_chunk(fx, b, c, lo);
        return fx.b.vector(VectorOp::Or, VLanes::I64x2, a, sub);
    }
    let f_hi = vbool2_chunk(fx, b, c, hi);
    let f_lo = vbool2_chunk(fx, b, c, lo);
    vselect(fx, a, f_hi, f_lo)
}

fn vreduce_pair(fx: &mut FunctionCx<'_, '_>, name: &str, lanes: VLanes, is_signed: bool, a: Value, b: Value) -> Value {
    match name {
        "simd_reduce_add_ordered" | "simd_reduce_add_unordered" => fx.b.vector(VectorOp::Add, lanes, a, b),
        "simd_reduce_mul_ordered" | "simd_reduce_mul_unordered" => fx.b.vector(VectorOp::Mul, lanes, a, b),
        "simd_reduce_and" => fx.b.vector(VectorOp::And, lanes, a, b),
        "simd_reduce_or" => fx.b.vector(VectorOp::Or, lanes, a, b),
        "simd_reduce_xor" => fx.b.vector(VectorOp::Xor, lanes, a, b),
        "simd_reduce_min" => {
            if lanes.is_float() {
                vfminmax_chunk(fx, lanes, false, a, b)
            } else {
                let op = if is_signed { VectorOp::MinS } else { VectorOp::MinU };
                fx.b.vector(op, lanes, a, b)
            }
        }
        "simd_reduce_max" => {
            if lanes.is_float() {
                vfminmax_chunk(fx, lanes, true, a, b)
            } else {
                let op = if is_signed { VectorOp::MaxS } else { VectorOp::MaxU };
                fx.b.vector(op, lanes, a, b)
            }
        }
        _ => unreachable!(),
    }
}

fn vreduce_single_chunk(fx: &mut FunctionCx<'_, '_>, name: &str, lanes: VLanes, is_signed: bool, mut v: Value) -> Value {
    let mut step = 8usize;
    let width = lanes.lane().bytes() as usize;
    while step >= width {
        let mut mask = [0u8; 16];
        for (i, slot) in mask.iter_mut().enumerate() {
            *slot = ((i + step) & 15) as u8;
        }
        let rotated = fx.b.shuffle(v, v, mask);
        v = vreduce_pair(fx, name, lanes, is_signed, v, rotated);
        step /= 2;
    }
    fx.b.extract_lane(lanes, v, 0)
}

fn try_wide_v128<'tcx>(
    fx: &mut FunctionCx<'_, 'tcx>,
    name: &str,
    args: &[Spanned<Operand<'tcx>>],
    values: &[CValue<'tcx>],
    dest: CPlace<'tcx>,
) -> R<bool> {
    let Some(first) = values.first() else {
        return Ok(false);
    };
    let src_shape = wide_shape(fx, first.layout);
    let dst_shape = wide_shape(fx, dest.layout);

    match name {
        "simd_splat" => {
            let Some(dst) = dst_shape else {
                return Ok(false);
            };
            let scalar = first.load_scalar(fx)?;
            let scalar = fx.convert_int_or_bits(scalar, dst.lanes.lane())?;
            let vec = fx.b.splat(dst.lanes, scalar);
            let out = [vec; 4];
            store_v128_chunks(fx, dest, dst.chunks, &out)?;
            Ok(true)
        }
        "simd_extract" => {
            let Some(src) = src_shape else {
                return Ok(false);
            };
            let Some(index) = const_imm(fx, &args[1].node) else {
                return Ok(false);
            };
            let per_chunk = u128::from(src.lanes.count());
            let total_lanes = per_chunk * src.chunks as u128;
            if index >= total_lanes {
                return Ok(false);
            }
            let chunk = (index / per_chunk) as usize;
            let sub = (index % per_chunk) as u8;
            let vec = if src.chunks == 1 && crate::place::is_simd128(fx.tcx, first.layout) {
                v128(fx, *first)?
            } else {
                let ptr = vec_ptr(fx, *first)?;
                ld(fx, ptr, Type::V128, (chunk * 16) as u64)
            };
            let lane = fx.b.extract_lane(src.lanes, vec, sub);
            write_scalar(fx, dest, lane)?;
            Ok(true)
        }
        "simd_insert" => {
            let (Some(src), Some(dst)) = (src_shape, dst_shape) else {
                return Ok(false);
            };
            if src != dst {
                return Ok(false);
            }
            let Some(index) = const_imm(fx, &args[1].node) else {
                return Ok(false);
            };
            let per_chunk = u128::from(src.lanes.count());
            let total_lanes = per_chunk * src.chunks as u128;
            if index >= total_lanes {
                return Ok(false);
            }
            let chunk = (index / per_chunk) as usize;
            let sub = (index % per_chunk) as u8;
            let mut chunks = load_v128_chunks(fx, *first, src.chunks)?;
            let scalar = values[2].load_scalar(fx)?;
            let scalar = fx.convert_int_or_bits(scalar, src.lanes.lane())?;
            chunks[chunk] = fx.b.insert_lane(src.lanes, chunks[chunk], scalar, sub);
            store_v128_chunks(fx, dest, dst.chunks, &chunks)?;
            Ok(true)
        }
        "simd_shuffle" => {
            let (Some(src), Some(dst)) = (src_shape, dst_shape) else {
                return Ok(false);
            };
            if values.len() < 2 || wide_shape(fx, values[1].layout) != Some(src) || src.lanes.lane().bytes() != dst.lanes.lane().bytes() {
                return Ok(false);
            }
            let indices_buf = const_u32s_small(fx, &args[2].node)?;
            let indices = indices_buf.as_slice();
            let in_count = src.lanes.count() as usize * src.chunks;
            let dst_count = dst.lanes.count() as usize * dst.chunks;
            if indices.len() != dst_count || indices.iter().any(|&i| (i as usize) >= in_count * 2) {
                return Ok(false);
            }
            vshuffle_chunks(
                fx,
                values[0],
                values[1],
                src.chunks,
                dst.chunks,
                src.lanes.lane().bytes() as usize,
                indices,
                dest,
            )?;
            Ok(true)
        }
        "simd_bitmask" => {
            let Some(src) = src_shape else {
                return Ok(false);
            };
            if src.lanes.is_float() {
                return Ok(false);
            }
            let chunks = load_v128_chunks(fx, *first, src.chunks)?;
            let mask_val = vchunks_movemask(fx, src.lanes, &chunks[..src.chunks]);
            write_bitmask_result(fx, dest, mask_val)?;
            Ok(true)
        }
        "simd_select" => {
            let (Some(mask_shape), Some(dst)) = (src_shape, dst_shape) else {
                return Ok(false);
            };
            if values.len() != 3
                || mask_shape.chunks != dst.chunks
                || mask_shape.lanes.lane_bits() != dst.lanes.lane_bits()
                || mask_shape.lanes.is_float()
                || wide_shape(fx, values[1].layout) != Some(dst)
                || wide_shape(fx, values[2].layout) != Some(dst)
            {
                return Ok(false);
            }
            let m = load_v128_chunks(fx, values[0], dst.chunks)?;
            let yes = load_v128_chunks(fx, values[1], dst.chunks)?;
            let no = load_v128_chunks(fx, values[2], dst.chunks)?;
            let mut out = [Value::new(0); 4];
            for c in 0..dst.chunks {
                out[c] = vselect(fx, m[c], yes[c], no[c]);
            }
            store_v128_chunks(fx, dest, dst.chunks, &out)?;
            Ok(true)
        }
        "simd_select_bitmask" => {
            let Some(dst) = dst_shape else {
                return Ok(false);
            };
            if values.len() != 3 || wide_shape(fx, values[1].layout) != Some(dst) || wide_shape(fx, values[2].layout) != Some(dst) {
                return Ok(false);
            }
            let mask_bytes = values[0].layout.size.bytes();
            let mask_u64 = if matches!(values[0].layout.backend_repr, BackendRepr::Scalar(_)) {
                let raw = values[0].load_scalar(fx)?;
                fx.convert_int(raw, Type::I64, false)?
            } else if let Some(ty) = Type::int_of_bytes(mask_bytes as u32) {
                let ptr = vec_ptr(fx, values[0])?;
                let raw = ld(fx, ptr, ty, 0);
                fx.convert_int(raw, Type::I64, false)?
            } else {
                return Ok(false);
            };
            let yes = load_v128_chunks(fx, values[1], dst.chunks)?;
            let no = load_v128_chunks(fx, values[2], dst.chunks)?;
            let per = dst.lanes.count();
            let mut out = [Value::new(0); 4];
            for c in 0..dst.chunks {
                let bits = if c == 0 {
                    mask_u64
                } else {
                    let shift = fx.b.iconst(Type::I64, u128::from(c as u32 * per));
                    fx.b.binary(BinaryOp::Ushr, mask_u64, shift)
                };
                let lane_mask = vbitmask_to_lanes(fx, dst.lanes, bits);
                out[c] = vselect(fx, lane_mask, yes[c], no[c]);
            }
            store_v128_chunks(fx, dest, dst.chunks, &out)?;
            Ok(true)
        }
        "simd_cast" | "simd_as" => {
            let (Some(src), Some(dst)) = (src_shape, dst_shape) else {
                return Ok(false);
            };
            if src.lanes.is_float() || dst.lanes.is_float() {
                return Ok(false);
            }
            let src_count = src.lanes.count() as usize * src.chunks;
            let dst_count = dst.lanes.count() as usize * dst.chunks;
            if src_count != dst_count {
                return Ok(false);
            }
            let src_bits = src.lanes.lane_bits();
            let dst_bits = dst.lanes.lane_bits();
            if src_bits == dst_bits {
                let chunks = load_v128_chunks(fx, *first, src.chunks)?;
                store_v128_chunks(fx, dest, dst.chunks, &chunks)?;
                return Ok(true);
            }
            if dst_bits == src_bits * 2 && dst.chunks == src.chunks * 2 {
                let chunks = load_v128_chunks(fx, *first, src.chunks)?;
                let zero = vzero(fx);
                let mut out = [Value::new(0); 4];
                for c in 0..src.chunks {
                    let hi_fill = if src.is_signed {
                        fx.b.vector(VectorOp::CmpGtS, src.lanes, zero, chunks[c])
                    } else {
                        zero
                    };
                    out[c * 2] = fx.b.vector(VectorOp::UnpackLo, src.lanes, chunks[c], hi_fill);
                    out[c * 2 + 1] = fx.b.vector(VectorOp::UnpackHi, src.lanes, chunks[c], hi_fill);
                }
                store_v128_chunks(fx, dest, dst.chunks, &out)?;
                return Ok(true);
            }
            if dst_bits == src_bits * 4 && src.chunks == 1 && dst.chunks == 4 {
                let chunks = load_v128_chunks(fx, *first, 1)?;
                let zero = vzero(fx);
                let mid_lanes = match src.lanes {
                    VLanes::I8x16 => VLanes::I16x8,
                    VLanes::I16x8 => VLanes::I32x4,
                    _ => return Ok(false),
                };
                let hi0 = if src.is_signed {
                    fx.b.vector(VectorOp::CmpGtS, src.lanes, zero, chunks[0])
                } else {
                    zero
                };
                let mid = [
                    fx.b.vector(VectorOp::UnpackLo, src.lanes, chunks[0], hi0),
                    fx.b.vector(VectorOp::UnpackHi, src.lanes, chunks[0], hi0),
                ];
                let mut out = [Value::new(0); 4];
                for c in 0..2 {
                    let hi1 = if src.is_signed {
                        fx.b.vector(VectorOp::CmpGtS, mid_lanes, zero, mid[c])
                    } else {
                        zero
                    };
                    out[c * 2] = fx.b.vector(VectorOp::UnpackLo, mid_lanes, mid[c], hi1);
                    out[c * 2 + 1] = fx.b.vector(VectorOp::UnpackHi, mid_lanes, mid[c], hi1);
                }
                store_v128_chunks(fx, dest, 4, &out)?;
                return Ok(true);
            }
            if src_bits == dst_bits * 2 && src.chunks == dst.chunks * 2 {
                let chunks = load_v128_chunks(fx, *first, src.chunks)?;
                let step = (src_bits / 8) as usize;
                let keep = (dst_bits / 8) as usize;
                let mut mask = [0u8; 16];
                for lane in 0..(16 / keep) {
                    let src_base = if lane < 16 / step {
                        lane * step
                    } else {
                        16 + (lane - 16 / step) * step
                    };
                    for b in 0..keep {
                        mask[lane * keep + b] = (src_base + b) as u8;
                    }
                }
                let mut out = [Value::new(0); 4];
                for c in 0..dst.chunks {
                    out[c] = fx.b.shuffle(chunks[c * 2], chunks[c * 2 + 1], mask);
                }
                store_v128_chunks(fx, dest, dst.chunks, &out)?;
                return Ok(true);
            }
            if src_bits == dst_bits * 4 && src.chunks == 4 && dst.chunks == 1 {
                let chunks = load_v128_chunks(fx, *first, 4)?;
                let (mask1, mask2) = match (src.lanes, dst.lanes) {
                    (VLanes::I32x4, VLanes::I8x16) => (
                        [0, 1, 4, 5, 8, 9, 12, 13, 16, 17, 20, 21, 24, 25, 28, 29],
                        [0, 2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30],
                    ),
                    (VLanes::I64x2, VLanes::I16x8) => (
                        [0, 1, 2, 3, 8, 9, 10, 11, 16, 17, 18, 19, 24, 25, 26, 27],
                        [0, 1, 4, 5, 8, 9, 12, 13, 16, 17, 20, 21, 24, 25, 28, 29],
                    ),
                    _ => return Ok(false),
                };
                let m0 = fx.b.shuffle(chunks[0], chunks[1], mask1);
                let m1 = fx.b.shuffle(chunks[2], chunks[3], mask1);
                let out = [fx.b.shuffle(m0, m1, mask2)];
                store_v128_chunks(fx, dest, 1, &out)?;
                return Ok(true);
            }
            Ok(false)
        }
        "simd_reduce_any" | "simd_reduce_all" => {
            let Some(src) = src_shape else {
                return Ok(false);
            };
            if src.lanes.is_float() {
                return Ok(false);
            }
            let chunks = load_v128_chunks(fx, *first, src.chunks)?;
            let zero = vzero(fx);
            let flag = if name == "simd_reduce_any" {
                let mut acc = chunks[0];
                for &c in &chunks[1..src.chunks] {
                    acc = fx.b.vector(VectorOp::Or, VLanes::I8x16, acc, c);
                }
                let is_zero = fx.b.vector(VectorOp::CmpEq, VLanes::I8x16, acc, zero);
                let mask = fx.b.movemask(VLanes::I8x16, is_zero);
                let all_set = fx.b.iconst(Type::I32, 0xffff);
                fx.b.icmp(IntCC::Ne, mask, all_set)
            } else {
                let mut any_zero = fx.b.vector(VectorOp::CmpEq, src.lanes, chunks[0], zero);
                for &c in &chunks[1..src.chunks] {
                    let cz = fx.b.vector(VectorOp::CmpEq, src.lanes, c, zero);
                    any_zero = fx.b.vector(VectorOp::Or, VLanes::I8x16, any_zero, cz);
                }
                let eq_zero = fx.b.vector(VectorOp::CmpEq, VLanes::I8x16, any_zero, zero);
                let mask = fx.b.movemask(VLanes::I8x16, eq_zero);
                let all_set = fx.b.iconst(Type::I32, 0xffff);
                fx.b.icmp(IntCC::Eq, mask, all_set)
            };
            write_scalar(fx, dest, flag)?;
            Ok(true)
        }
        "simd_reduce_add_ordered"
        | "simd_reduce_add_unordered"
        | "simd_reduce_mul_ordered"
        | "simd_reduce_mul_unordered"
        | "simd_reduce_and"
        | "simd_reduce_or"
        | "simd_reduce_xor"
        | "simd_reduce_min"
        | "simd_reduce_max" => {
            let Some(src) = src_shape else {
                return Ok(false);
            };
            if src.lanes.is_float()
                && matches!(
                    name,
                    "simd_reduce_add_ordered" | "simd_reduce_mul_ordered" | "simd_reduce_and" | "simd_reduce_or" | "simd_reduce_xor"
                )
            {
                return Ok(false);
            }
            let chunks = load_v128_chunks(fx, *first, src.chunks)?;
            let mut acc = chunks[0];
            for &c in &chunks[1..src.chunks] {
                acc = vreduce_pair(fx, name, src.lanes, src.is_signed, acc, c);
            }
            let reduce = match (name, src.is_signed) {
                ("simd_reduce_add_ordered" | "simd_reduce_add_unordered", _) => Some(VectorReduceOp::Add),
                ("simd_reduce_and", _) => Some(VectorReduceOp::And),
                ("simd_reduce_or", _) => Some(VectorReduceOp::Or),
                ("simd_reduce_xor", _) => Some(VectorReduceOp::Xor),
                ("simd_reduce_min", true) => Some(VectorReduceOp::MinS),
                ("simd_reduce_min", false) => Some(VectorReduceOp::MinU),
                ("simd_reduce_max", true) => Some(VectorReduceOp::MaxS),
                ("simd_reduce_max", false) => Some(VectorReduceOp::MaxU),
                _ => None,
            };
            let mut scalar = match reduce {
                Some(op) if !src.lanes.is_float() => fx.b.vector_reduce(op, src.lanes, acc),
                _ => vreduce_single_chunk(fx, name, src.lanes, src.is_signed, acc),
            };
            if matches!(name, "simd_reduce_add_ordered" | "simd_reduce_mul_ordered") && values.len() > 1 {
                let init = values[1].load_scalar(fx)?;
                let init = fx.convert_int_or_bits(init, src.lanes.lane())?;
                let op = if name == "simd_reduce_add_ordered" {
                    BinaryOp::Iadd
                } else {
                    BinaryOp::Imul
                };
                scalar = fx.b.binary(op, init, scalar);
            }
            write_scalar(fx, dest, scalar)?;
            Ok(true)
        }
        "simd_neg" | "simd_fabs" | "simd_bswap" | "simd_ctpop" | "simd_bitreverse" | "simd_ctlz" => {
            let (Some(src), Some(dst)) = (src_shape, dst_shape) else {
                return Ok(false);
            };
            if src != dst {
                return Ok(false);
            }
            if name == "simd_fabs" && !src.lanes.is_float() {
                return Ok(false);
            }
            if matches!(name, "simd_bswap" | "simd_ctpop" | "simd_bitreverse" | "simd_ctlz") && src.lanes.is_float() {
                return Ok(false);
            }
            let chunks = load_v128_chunks(fx, *first, src.chunks)?;
            let mut out = [Value::new(0); 4];
            match name {
                "simd_neg" => {
                    if src.lanes.is_float() {
                        let sign = vsign_bias(fx, src.lanes);
                        for c in 0..src.chunks {
                            out[c] = fx.b.vector(VectorOp::Xor, src.lanes, chunks[c], sign);
                        }
                    } else {
                        let zero = vzero(fx);
                        for c in 0..src.chunks {
                            out[c] = fx.b.vector(VectorOp::Sub, src.lanes, zero, chunks[c]);
                        }
                    }
                }
                "simd_fabs" => {
                    let sign = vsign_bias(fx, src.lanes);
                    for c in 0..src.chunks {
                        out[c] = fx.b.vector(VectorOp::AndNot, src.lanes, sign, chunks[c]);
                    }
                }
                "simd_bswap" => {
                    for c in 0..src.chunks {
                        out[c] = vbswap_chunk(fx, src.lanes, chunks[c]);
                    }
                }
                "simd_ctpop" => {
                    for c in 0..src.chunks {
                        out[c] = vctpop_chunk(fx, src.lanes, chunks[c]);
                    }
                }
                "simd_bitreverse" => {
                    for c in 0..src.chunks {
                        out[c] = vbitreverse_chunk(fx, src.lanes, chunks[c]);
                    }
                }
                "simd_ctlz" => {
                    let native_clz = if fx.tcx.sess.target.arch == rustc_target::spec::Arch::AArch64 {
                        match src.lanes {
                            VLanes::I8x16 => Some(ArmOp::Clz8),
                            VLanes::I16x8 => Some(ArmOp::Clz16),
                            VLanes::I32x4 => Some(ArmOp::Clz32),
                            _ => None,
                        }
                    } else {
                        None
                    };
                    if let Some(arm) = native_clz {
                        for c in 0..src.chunks {
                            out[c] = fx.b.arm(arm, &[chunks[c]]);
                        }
                    } else {
                        for c in 0..src.chunks {
                            out[c] = vctlz_chunk(fx, src.lanes, chunks[c]);
                        }
                    }
                }
                _ => unreachable!(),
            }
            store_v128_chunks(fx, dest, dst.chunks, &out)?;
            Ok(true)
        }
        "simd_fsqrt" if fx.tcx.sess.target.arch == rustc_target::spec::Arch::AArch64 => {
            let (Some(src), Some(dst)) = (src_shape, dst_shape) else {
                return Ok(false);
            };
            if src != dst || !src.lanes.is_float() || values.len() != 1 {
                return Ok(false);
            }
            let arm = match src.lanes {
                VLanes::F32x4 => ArmOp::Fsqrt32,
                VLanes::F64x2 => ArmOp::Fsqrt64,
                _ => return Ok(false),
            };
            let chunks = load_v128_chunks(fx, *first, src.chunks)?;
            let mut out = [Value::new(0); 4];
            for c in 0..src.chunks {
                out[c] = fx.b.arm(arm, &[chunks[c]]);
            }
            store_v128_chunks(fx, dest, dst.chunks, &out)?;
            Ok(true)
        }
        "simd_fma" | "simd_relaxed_fma" if fx.tcx.sess.target.arch == rustc_target::spec::Arch::AArch64 => {
            let (Some(src), Some(dst)) = (src_shape, dst_shape) else {
                return Ok(false);
            };
            if src != dst || !src.lanes.is_float() || values.len() != 3 {
                return Ok(false);
            }
            let arm = match src.lanes {
                VLanes::F32x4 => ArmOp::Fmla32,
                VLanes::F64x2 => ArmOp::Fmla64,
                _ => return Ok(false),
            };
            let a_chunks = load_v128_chunks(fx, values[0], src.chunks)?;
            let b_chunks = load_v128_chunks(fx, values[1], src.chunks)?;
            let c_chunks = load_v128_chunks(fx, values[2], src.chunks)?;
            let mut out = [Value::new(0); 4];
            for c in 0..src.chunks {
                out[c] = fx.b.arm(arm, &[a_chunks[c], b_chunks[c], c_chunks[c]]);
            }
            store_v128_chunks(fx, dest, dst.chunks, &out)?;
            Ok(true)
        }
        "simd_fma" | "simd_relaxed_fma"
            if fx.tcx.sess.target.arch == rustc_target::spec::Arch::X86_64 && (function_features(fx) & nanorust_ir::features::FMA) != 0 =>
        {
            let (Some(src), Some(dst)) = (src_shape, dst_shape) else {
                return Ok(false);
            };
            if src != dst || !src.lanes.is_float() || values.len() != 3 {
                return Ok(false);
            }
            if src.chunks == 1 {
                let intr = match src.lanes {
                    VLanes::F32x4 => "__nanorust_x86_vfmadd213ps",
                    VLanes::F64x2 => "__nanorust_x86_vfmadd213pd",
                    _ => return Ok(false),
                };
                let a = load_v128_chunks(fx, values[0], 1)?;
                let b = load_v128_chunks(fx, values[1], 1)?;
                let c = load_v128_chunks(fx, values[2], 1)?;
                let res = call_x86_intrinsic(fx, intr, &[Type::V128, Type::V128, Type::V128], Type::V128, &[a[0], b[0], c[0]])?;
                store_v128_chunks(fx, dest, 1, &[res])?;
                return Ok(true);
            }
            if src.chunks == 2 || src.chunks == 4 {
                let intr = match src.lanes {
                    VLanes::F32x4 => "__nanorust_x86_vfmadd213ps_256",
                    VLanes::F64x2 => "__nanorust_x86_vfmadd213pd_256",
                    _ => return Ok(false),
                };
                let a_ptr = vec_ptr(fx, values[0])?;
                let b_ptr = vec_ptr(fx, values[1])?;
                let c_ptr = vec_ptr(fx, values[2])?;
                let (out_ptr, _) = dest.addr()?;
                let params = [Type::Ptr, Type::Ptr, Type::Ptr, Type::Ptr];
                call_x86_void_intrinsic(fx, intr, &params, &[out_ptr, a_ptr, b_ptr, c_ptr])?;
                if src.chunks == 4 {
                    let off = fx.b.iconst(Type::Ptr, 32);
                    let a2 = fx.b.binary(BinaryOp::Iadd, a_ptr, off);
                    let b2 = fx.b.binary(BinaryOp::Iadd, b_ptr, off);
                    let c2 = fx.b.binary(BinaryOp::Iadd, c_ptr, off);
                    let o2 = fx.b.binary(BinaryOp::Iadd, out_ptr, off);
                    call_x86_void_intrinsic(fx, intr, &params, &[o2, a2, b2, c2])?;
                }
                return Ok(true);
            }
            Ok(false)
        }
        "simd_shl" | "simd_shr" => {
            let (Some(src), Some(dst)) = (src_shape, dst_shape) else {
                return Ok(false);
            };
            if src != dst || src.lanes.is_float() || values.len() != 2 {
                return Ok(false);
            }
            let op = match (name, src.is_signed) {
                ("simd_shl", _) => VectorShiftOp::Shl,
                (_, true) => VectorShiftOp::ShrS,
                (_, false) => VectorShiftOp::ShrU,
            };
            let elem_bytes = src.lanes.lane().bytes() as usize;
            let count = src.lanes.count() as usize * src.chunks;
            let Some(uniform) = uniform_lane_value(fx, &args[1].node, elem_bytes, count, 8) else {
                return Ok(false);
            };
            match uniform {
                UniformLane::Const(k) => {
                    let amt = (k as u32) & (src.lanes.lane_bits() - 1);
                    let a = load_v128_chunks(fx, values[0], src.chunks)?;
                    let mut out = [Value::new(0); 4];
                    for c in 0..src.chunks {
                        out[c] = vshift_const_chunk(fx, src.lanes, op, a[c], amt);
                    }
                    store_v128_chunks(fx, dest, dst.chunks, &out)?;
                    Ok(true)
                }
                UniformLane::DynamicFirstLane => {
                    if !op.legal(src.lanes) {
                        return Ok(false);
                    }
                    let a = load_v128_chunks(fx, values[0], src.chunks)?;
                    let b0 = if src.chunks == 1 && crate::place::is_simd128(fx.tcx, values[1].layout) {
                        v128(fx, values[1])?
                    } else {
                        let ptr = vec_ptr(fx, values[1])?;
                        ld(fx, ptr, Type::V128, 0)
                    };
                    let lane0 = fx.b.extract_lane(src.lanes, b0, 0);
                    let mask = fx.b.iconst(src.lanes.lane(), u128::from(src.lanes.lane_bits() - 1));
                    let amt = fx.b.binary(BinaryOp::Band, lane0, mask);
                    let amt = fx.convert_int(amt, Type::I32, false)?;
                    let mut out = [Value::new(0); 4];
                    for c in 0..src.chunks {
                        out[c] = fx.b.vector_shift(op, src.lanes, a[c], amt);
                    }
                    store_v128_chunks(fx, dest, dst.chunks, &out)?;
                    Ok(true)
                }
            }
        }
        "simd_funnel_shl" | "simd_funnel_shr" => {
            let (Some(src), Some(dst)) = (src_shape, dst_shape) else {
                return Ok(false);
            };
            if src != dst || src.lanes.is_float() || values.len() != 3 || wide_shape(fx, values[1].layout) != Some(src) {
                return Ok(false);
            }
            let elem_bytes = src.lanes.lane().bytes() as usize;
            let count = src.lanes.count() as usize * src.chunks;
            let Some(uniform) = uniform_lane_value(fx, &args[2].node, elem_bytes, count, 8) else {
                return Ok(false);
            };
            let bits = src.lanes.lane_bits();
            let is_left = name == "simd_funnel_shl";
            let same_ab = same_source_operand(fx, &args[0].node, &args[1].node);
            match uniform {
                UniformLane::Const(k) => {
                    let r = (k as u32) & (bits - 1);
                    let a = load_v128_chunks(fx, values[0], src.chunks)?;
                    if r == 0 {
                        let res = if is_left { a } else { load_v128_chunks(fx, values[1], src.chunks)? };
                        store_v128_chunks(fx, dest, dst.chunks, &res)?;
                        return Ok(true);
                    }
                    if same_ab && r % 8 == 0 && elem_bytes > 1 {
                        let rot_bytes = if is_left { ((bits - r) / 8) as usize } else { (r / 8) as usize };
                        let mut mask = [0u8; 16];
                        for lane in 0..(16 / elem_bytes) {
                            let base = lane * elem_bytes;
                            for b in 0..elem_bytes {
                                mask[base + b] = (base + (b + rot_bytes) % elem_bytes) as u8;
                            }
                        }
                        let mut out = [Value::new(0); 4];
                        for c in 0..src.chunks {
                            out[c] = fx.b.shuffle(a[c], a[c], mask);
                        }
                        store_v128_chunks(fx, dest, dst.chunks, &out)?;
                        return Ok(true);
                    }
                    let b = if same_ab { a } else { load_v128_chunks(fx, values[1], src.chunks)? };
                    let mut out = [Value::new(0); 4];
                    for c in 0..src.chunks {
                        let (lo, hi) = if is_left {
                            (
                                vshift_const_chunk(fx, src.lanes, VectorShiftOp::Shl, a[c], r),
                                vshift_const_chunk(fx, src.lanes, VectorShiftOp::ShrU, b[c], bits - r),
                            )
                        } else {
                            (
                                vshift_const_chunk(fx, src.lanes, VectorShiftOp::ShrU, b[c], r),
                                vshift_const_chunk(fx, src.lanes, VectorShiftOp::Shl, a[c], bits - r),
                            )
                        };
                        out[c] = fx.b.vector(VectorOp::Or, src.lanes, lo, hi);
                    }
                    store_v128_chunks(fx, dest, dst.chunks, &out)?;
                    Ok(true)
                }
                UniformLane::DynamicFirstLane => {
                    if !VectorShiftOp::Shl.legal(src.lanes) {
                        return Ok(false);
                    }
                    let a = load_v128_chunks(fx, values[0], src.chunks)?;
                    let b = if same_ab { a } else { load_v128_chunks(fx, values[1], src.chunks)? };
                    let s0 = if src.chunks == 1 && crate::place::is_simd128(fx.tcx, values[2].layout) {
                        v128(fx, values[2])?
                    } else {
                        let ptr = vec_ptr(fx, values[2])?;
                        ld(fx, ptr, Type::V128, 0)
                    };
                    let lane0 = fx.b.extract_lane(src.lanes, s0, 0);
                    let lane0 = fx.convert_int(lane0, Type::I32, false)?;
                    let mask = fx.b.iconst(Type::I32, u128::from(bits - 1));
                    let r = fx.b.binary(BinaryOp::Band, lane0, mask);
                    let inv = fx.b.binary(BinaryOp::Isub, mask, r);
                    let one = fx.b.iconst(Type::I32, 1);
                    let mut out = [Value::new(0); 4];
                    for c in 0..src.chunks {
                        let (lo, hi) = if is_left {
                            let p0 = fx.b.vector_shift(VectorShiftOp::Shl, src.lanes, a[c], r);
                            let p1 = fx.b.vector_shift(VectorShiftOp::ShrU, src.lanes, b[c], one);
                            let p1 = fx.b.vector_shift(VectorShiftOp::ShrU, src.lanes, p1, inv);
                            (p0, p1)
                        } else {
                            let p0 = fx.b.vector_shift(VectorShiftOp::ShrU, src.lanes, b[c], r);
                            let p1 = fx.b.vector_shift(VectorShiftOp::Shl, src.lanes, a[c], one);
                            let p1 = fx.b.vector_shift(VectorShiftOp::Shl, src.lanes, p1, inv);
                            (p0, p1)
                        };
                        out[c] = fx.b.vector(VectorOp::Or, src.lanes, lo, hi);
                    }
                    store_v128_chunks(fx, dest, dst.chunks, &out)?;
                    Ok(true)
                }
            }
        }
        "simd_fmin" | "simd_minimum_number_nsz" | "simd_fmax" | "simd_maximum_number_nsz" => {
            let (Some(src), Some(dst)) = (src_shape, dst_shape) else {
                return Ok(false);
            };
            if src != dst || !src.lanes.is_float() || values.len() != 2 {
                return Ok(false);
            }
            let is_max = matches!(name, "simd_fmax" | "simd_maximum_number_nsz");
            let a = load_v128_chunks(fx, values[0], src.chunks)?;
            let b = load_v128_chunks(fx, values[1], src.chunks)?;
            let mut out = [Value::new(0); 4];
            for c in 0..src.chunks {
                out[c] = vfminmax_chunk(fx, src.lanes, is_max, a[c], b[c]);
            }
            store_v128_chunks(fx, dest, dst.chunks, &out)?;
            Ok(true)
        }
        "simd_eq" | "simd_ne" | "simd_lt" | "simd_le" | "simd_gt" | "simd_ge" => {
            let (Some(src), Some(dst)) = (src_shape, dst_shape) else {
                return Ok(false);
            };
            if values.len() != 2
                || wide_shape(fx, values[1].layout) != Some(src)
                || dst.chunks != src.chunks
                || dst.lanes.lane_bits() != src.lanes.lane_bits()
                || dst.lanes.is_float()
            {
                return Ok(false);
            }
            let a = load_v128_chunks(fx, values[0], src.chunks)?;
            let b = load_v128_chunks(fx, values[1], src.chunks)?;
            let mut out = [Value::new(0); 4];
            if src.lanes.is_float() {
                for c in 0..src.chunks {
                    out[c] = match name {
                        "simd_eq" => fx.b.vector(VectorOp::CmpEq, src.lanes, a[c], b[c]),
                        "simd_ne" => {
                            let eq = fx.b.vector(VectorOp::CmpEq, src.lanes, a[c], b[c]);
                            vnot(fx, eq)
                        }
                        "simd_lt" => fx.b.vector(VectorOp::CmpLt, src.lanes, a[c], b[c]),
                        "simd_le" => fx.b.vector(VectorOp::CmpLe, src.lanes, a[c], b[c]),
                        "simd_gt" => fx.b.vector(VectorOp::CmpLt, src.lanes, b[c], a[c]),
                        "simd_ge" => fx.b.vector(VectorOp::CmpLe, src.lanes, b[c], a[c]),
                        _ => unreachable!(),
                    };
                }
            } else {
                let need_bias = !src.is_signed && !matches!(name, "simd_eq" | "simd_ne");
                let bias = if need_bias { Some(vsign_bias(fx, src.lanes)) } else { None };
                for c in 0..src.chunks {
                    let (mut lhs, mut rhs) = (a[c], b[c]);
                    if let Some(bias) = bias {
                        lhs = fx.b.vector(VectorOp::Xor, src.lanes, lhs, bias);
                        rhs = fx.b.vector(VectorOp::Xor, src.lanes, rhs, bias);
                    }
                    out[c] = match name {
                        "simd_eq" => fx.b.vector(VectorOp::CmpEq, src.lanes, lhs, rhs),
                        "simd_ne" => {
                            let eq = fx.b.vector(VectorOp::CmpEq, src.lanes, lhs, rhs);
                            vnot(fx, eq)
                        }
                        "simd_gt" => fx.b.vector(VectorOp::CmpGtS, src.lanes, lhs, rhs),
                        "simd_lt" => fx.b.vector(VectorOp::CmpGtS, src.lanes, rhs, lhs),
                        "simd_le" => {
                            let gt = fx.b.vector(VectorOp::CmpGtS, src.lanes, lhs, rhs);
                            vnot(fx, gt)
                        }
                        "simd_ge" => {
                            let lt = fx.b.vector(VectorOp::CmpGtS, src.lanes, rhs, lhs);
                            vnot(fx, lt)
                        }
                        _ => unreachable!(),
                    };
                }
            }
            store_v128_chunks(fx, dest, dst.chunks, &out)?;
            Ok(true)
        }
        "simd_add"
        | "simd_sub"
        | "simd_mul"
        | "simd_and"
        | "simd_or"
        | "simd_xor"
        | "simd_div"
        | "simd_saturating_add"
        | "simd_saturating_sub" => {
            let (Some(src), Some(dst)) = (src_shape, dst_shape) else {
                return Ok(false);
            };
            if values.len() != 2 || src != dst || wide_shape(fx, values[1].layout) != Some(src) {
                return Ok(false);
            }
            let op = match (name, src.lanes.is_float(), src.is_signed) {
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
            if !op.legal(src.lanes) {
                return Ok(false);
            }
            let a = load_v128_chunks(fx, values[0], src.chunks)?;
            let b = load_v128_chunks(fx, values[1], src.chunks)?;
            let mut out = [Value::new(0); 4];
            for c in 0..src.chunks {
                out[c] = fx.b.vector(op, src.lanes, a[c], b[c]);
            }
            store_v128_chunks(fx, dest, dst.chunks, &out)?;
            Ok(true)
        }
        _ => Ok(false),
    }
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
    if let Some((op, chunks)) = wide_x86_op(name)
        && lower_x86_chunks(fx, op, chunks, args, values, dest)?
    {
        return Ok(true);
    }
    if let Some(op) = x86_op(name) {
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
        if fx.tcx.sess.target.arch == rustc_target::spec::Arch::X86_64
            && crate::place::is_simd128(fx.tcx, dest.layout)
            && vectors.iter().all(|value| crate::place::is_simd128(fx.tcx, value.layout))
            && vectors.len() == op.arity()
            && function_features(fx) & op.feature() == op.feature()
        {
            assert!(vectors.len() <= 4);
            let mut operands = [Value::new(0); 4];
            for (slot, value) in operands[..vectors.len()].iter_mut().zip(vectors) {
                *slot = v128(fx, *value)?;
            }
            let result = fx.b.x86(op, &operands[..vectors.len()], imm);
            dest.write_cvalue(fx, CValue::by_val(result, dest.layout))?;
            return Ok(true);
        }
    }
    try_x86_v128(fx, name, args, values, dest)
}

fn try_x86_v128<'tcx>(
    fx: &mut FunctionCx<'_, 'tcx>,
    name: &str,
    args: &[Spanned<Operand<'tcx>>],
    values: &[CValue<'tcx>],
    dest: CPlace<'tcx>,
) -> R<bool> {
    if !matches!(
        fx.tcx.sess.target.arch,
        rustc_target::spec::Arch::X86_64 | rustc_target::spec::Arch::AArch64
    ) {
        return Ok(false);
    }
    match name {
        "llvm.x86.sse2.packssdw.128"
        | "llvm.x86.avx2.packssdw"
        | "llvm.x86.avx512.packssdw.512"
        | "llvm.x86.sse41.packusdw"
        | "llvm.x86.avx2.packusdw"
        | "llvm.x86.avx512.packusdw.512"
        | "llvm.x86.sse2.packsswb.128"
        | "llvm.x86.avx2.packsswb"
        | "llvm.x86.avx512.packsswb.512"
        | "llvm.x86.sse2.packuswb.128"
        | "llvm.x86.avx2.packuswb"
        | "llvm.x86.avx512.packuswb.512" => {
            let bytes = dest.layout.size.bytes();
            if !matches!(bytes, 16 | 32 | 64)
                || values.len() != 2
                || values[0].layout.size.bytes() != bytes
                || values[1].layout.size.bytes() != bytes
            {
                return Ok(false);
            }
            let (lanes, op) = match name {
                "llvm.x86.sse2.packssdw.128" | "llvm.x86.avx2.packssdw" | "llvm.x86.avx512.packssdw.512" => {
                    (VLanes::I32x4, VectorOp::PackS)
                }
                "llvm.x86.sse41.packusdw" | "llvm.x86.avx2.packusdw" | "llvm.x86.avx512.packusdw.512" => (VLanes::I32x4, VectorOp::PackU),
                "llvm.x86.sse2.packsswb.128" | "llvm.x86.avx2.packsswb" | "llvm.x86.avx512.packsswb.512" => {
                    (VLanes::I16x8, VectorOp::PackS)
                }
                _ => (VLanes::I16x8, VectorOp::PackU),
            };
            let chunks = (bytes / 16) as usize;
            let a = load_v128_chunks(fx, values[0], chunks)?;
            let b = load_v128_chunks(fx, values[1], chunks)?;
            let mut out = [Value::new(0); 4];
            for c in 0..chunks {
                out[c] = fx.b.vector(op, lanes, a[c], b[c]);
            }
            store_v128_chunks(fx, dest, chunks, &out)?;
            Ok(true)
        }
        "llvm.x86.sse2.pmulhu.w"
        | "llvm.x86.avx2.pmulhu.w"
        | "llvm.x86.avx512.pmulhu.w.512"
        | "llvm.x86.sse2.pmulh.w"
        | "llvm.x86.avx2.pmulh.w"
        | "llvm.x86.avx512.pmulh.w.512" => {
            let bytes = dest.layout.size.bytes();
            if !matches!(bytes, 16 | 32 | 64)
                || values.len() != 2
                || values[0].layout.size.bytes() != bytes
                || values[1].layout.size.bytes() != bytes
            {
                return Ok(false);
            }
            let op = if name.contains("pmulhu") {
                VectorOp::MulHiU
            } else {
                VectorOp::MulHiS
            };
            let chunks = (bytes / 16) as usize;
            let a = load_v128_chunks(fx, values[0], chunks)?;
            let b = load_v128_chunks(fx, values[1], chunks)?;
            let mut out = [Value::new(0); 4];
            for c in 0..chunks {
                out[c] = fx.b.vector(op, VLanes::I16x8, a[c], b[c]);
            }
            store_v128_chunks(fx, dest, chunks, &out)?;
            Ok(true)
        }
        "llvm.x86.sse.min.ps"
        | "llvm.x86.sse.max.ps"
        | "llvm.x86.sse2.min.pd"
        | "llvm.x86.sse2.max.pd"
        | "llvm.x86.avx.min.ps.256"
        | "llvm.x86.avx.max.ps.256"
        | "llvm.x86.avx.min.pd.256"
        | "llvm.x86.avx.max.pd.256" => {
            let bytes = dest.layout.size.bytes();
            if !matches!(bytes, 16 | 32)
                || values.len() != 2
                || values[0].layout.size.bytes() != bytes
                || values[1].layout.size.bytes() != bytes
            {
                return Ok(false);
            }
            let lanes = if name.contains(".ps") { VLanes::F32x4 } else { VLanes::F64x2 };
            let op = if name.contains(".min.") { VectorOp::FMin } else { VectorOp::FMax };
            let chunks = (bytes / 16) as usize;
            let a = load_v128_chunks(fx, values[0], chunks)?;
            let b = load_v128_chunks(fx, values[1], chunks)?;
            let mut out = [Value::new(0); 4];
            for c in 0..chunks {
                out[c] = fx.b.vector(op, lanes, a[c], b[c]);
            }
            store_v128_chunks(fx, dest, chunks, &out)?;
            Ok(true)
        }
        "llvm.x86.sse2.pavg.b"
        | "llvm.x86.avx2.pavg.b"
        | "llvm.x86.avx512.pavg.b.512"
        | "llvm.x86.sse2.pavg.w"
        | "llvm.x86.avx2.pavg.w"
        | "llvm.x86.avx512.pavg.w.512" => {
            let bytes = dest.layout.size.bytes();
            if !matches!(bytes, 16 | 32 | 64)
                || values.len() != 2
                || values[0].layout.size.bytes() != bytes
                || values[1].layout.size.bytes() != bytes
            {
                return Ok(false);
            }
            let lanes = if name.contains("pavg.b") { VLanes::I8x16 } else { VLanes::I16x8 };
            let chunks = (bytes / 16) as usize;
            let a = load_v128_chunks(fx, values[0], chunks)?;
            let b = load_v128_chunks(fx, values[1], chunks)?;
            let mut out = [Value::new(0); 4];
            for c in 0..chunks {
                out[c] = fx.b.vector(VectorOp::AvgU, lanes, a[c], b[c]);
            }
            store_v128_chunks(fx, dest, chunks, &out)?;
            Ok(true)
        }
        "llvm.x86.ssse3.pmadd.ub.sw.128" | "llvm.x86.avx2.pmadd.ub.sw" | "llvm.x86.avx512.pmaddubs.w.512" => {
            let bytes = dest.layout.size.bytes();
            if !matches!(bytes, 16 | 32 | 64)
                || values.len() != 2
                || values[0].layout.size.bytes() != bytes
                || values[1].layout.size.bytes() != bytes
            {
                return Ok(false);
            }
            let chunks = (bytes / 16) as usize;
            let a = load_v128_chunks(fx, values[0], chunks)?;
            let b = load_v128_chunks(fx, values[1], chunks)?;
            let mut out = [Value::new(0); 4];
            let use_native_pmadd = fx.tcx.sess.target.arch == rustc_target::spec::Arch::X86_64
                && (function_features(fx) & nanorust_ir::features::AVX2) == nanorust_ir::features::AVX2;
            for c in 0..chunks {
                out[c] = if use_native_pmadd {
                    call_x86_intrinsic(fx, "__nanorust_x86_pmaddubsw", &[Type::V128, Type::V128], Type::V128, &[a[c], b[c]])?
                } else {
                    vpmaddubsw_chunk(fx, a[c], b[c])
                };
            }
            store_v128_chunks(fx, dest, chunks, &out)?;
            Ok(true)
        }
        "llvm.x86.avx512.pternlog.d.128"
        | "llvm.x86.avx512.pternlog.d.256"
        | "llvm.x86.avx512.pternlog.d.512"
        | "llvm.x86.avx512.pternlog.q.128"
        | "llvm.x86.avx512.pternlog.q.256"
        | "llvm.x86.avx512.pternlog.q.512" => {
            let bytes = dest.layout.size.bytes();
            let Some(imm8) = args.get(3).and_then(|arg| const_imm(fx, &arg.node)) else {
                return Ok(false);
            };
            if !matches!(bytes, 16 | 32 | 64)
                || values.len() != 4
                || values[0].layout.size.bytes() != bytes
                || values[1].layout.size.bytes() != bytes
                || values[2].layout.size.bytes() != bytes
            {
                return Ok(false);
            }
            let chunks = (bytes / 16) as usize;
            let a = load_v128_chunks(fx, values[0], chunks)?;
            let b = load_v128_chunks(fx, values[1], chunks)?;
            let c = load_v128_chunks(fx, values[2], chunks)?;
            let mut out = [Value::new(0); 4];
            for idx in 0..chunks {
                out[idx] = vpternlog_chunk(fx, a[idx], b[idx], c[idx], imm8 as u8);
            }
            store_v128_chunks(fx, dest, chunks, &out)?;
            Ok(true)
        }
        "llvm.x86.sse3.ldu.dq" | "llvm.x86.avx.ldu.dq.256" => {
            let bytes = dest.layout.size.bytes();
            if !matches!(bytes, 16 | 32 | 64) || values.len() != 1 {
                return Ok(false);
            }
            let pointer = values[0].load_scalar(fx)?;
            let chunks = (bytes / 16) as usize;
            let mut out = [Value::new(0); 4];
            for (c, slot) in out.iter_mut().take(chunks).enumerate() {
                *slot = ld(fx, pointer, Type::V128, (c * 16) as u64);
            }
            store_v128_chunks(fx, dest, chunks, &out)?;
            Ok(true)
        }
        "llvm.x86.sse41.ptestz"
        | "llvm.x86.sse41.ptestc"
        | "llvm.x86.sse41.ptestnzc"
        | "llvm.x86.avx.ptestz.256"
        | "llvm.x86.avx.ptestc.256"
        | "llvm.x86.avx.ptestnzc.256" => {
            let bytes = values[0].layout.size.bytes();
            if !matches!(bytes, 16 | 32) || values.len() != 2 || values[1].layout.size.bytes() != bytes {
                return Ok(false);
            }
            let chunks = (bytes / 16) as usize;
            let a = load_v128_chunks(fx, values[0], chunks)?;
            let b = load_v128_chunks(fx, values[1], chunks)?;
            if chunks == 2
                && fx.tcx.sess.target.arch == rustc_target::spec::Arch::X86_64
                && (function_features(fx) & nanorust_ir::features::AVX) == nanorust_ir::features::AVX
            {
                let intr = if name.contains("ptestnzc") {
                    "__nanorust_x86_vptestnzc256"
                } else if name.contains("ptestc") {
                    "__nanorust_x86_vptestc256"
                } else {
                    "__nanorust_x86_vptestz256"
                };
                let result = call_x86_intrinsic(
                    fx,
                    intr,
                    &[Type::V128, Type::V128, Type::V128, Type::V128],
                    Type::I32,
                    &[a[0], a[1], b[0], b[1]],
                )?;
                write_scalar(fx, dest, result)?;
                return Ok(true);
            }
            let zero = vzero(fx);
            let all_set = fx.b.iconst(Type::I32, 0xffff);
            let check_zero = |fx: &mut FunctionCx<'_, '_>, v: Value| {
                let eq = fx.b.vector(VectorOp::CmpEq, VLanes::I8x16, v, zero);
                let mask = fx.b.movemask(VLanes::I8x16, eq);
                fx.b.icmp(IntCC::Eq, mask, all_set)
            };
            let need_and = !name.contains("ptestc");
            let need_andn = name.contains("ptestc") || name.contains("ptestnzc");
            let mut and_or = zero;
            let mut andn_or = zero;
            for c in 0..chunks {
                if need_and {
                    let ab = fx.b.vector(VectorOp::And, VLanes::I64x2, a[c], b[c]);
                    and_or = if c == 0 {
                        ab
                    } else {
                        fx.b.vector(VectorOp::Or, VLanes::I64x2, and_or, ab)
                    };
                }
                if need_andn {
                    let nab = fx.b.vector(VectorOp::AndNot, VLanes::I64x2, a[c], b[c]);
                    andn_or = if c == 0 {
                        nab
                    } else {
                        fx.b.vector(VectorOp::Or, VLanes::I64x2, andn_or, nab)
                    };
                }
            }
            let flag = if name.contains("ptestnzc") {
                let z = check_zero(fx, and_or);
                let c = check_zero(fx, andn_or);
                let or_zc = fx.b.binary(BinaryOp::Bor, z, c);
                let zero8 = imm(fx, Type::I8, 0);
                fx.b.icmp(IntCC::Eq, or_zc, zero8)
            } else if name.contains("ptestc") {
                check_zero(fx, andn_or)
            } else {
                check_zero(fx, and_or)
            };
            let result = fx.b.cast(CastOp::Zext, Type::I32, flag);
            write_scalar(fx, dest, result)?;
            Ok(true)
        }
        "llvm.x86.sse2.pmovmskb.128"
        | "llvm.x86.avx2.pmovmskb"
        | "llvm.x86.sse.movmsk.ps"
        | "llvm.x86.sse2.movmsk.pd"
        | "llvm.x86.avx.movmsk.ps.256"
        | "llvm.x86.avx.movmsk.pd.256" => {
            let bytes = values[0].layout.size.bytes();
            if !matches!(bytes, 16 | 32) || values.len() != 1 {
                return Ok(false);
            }
            let lanes = if name.contains("pmovmskb") {
                VLanes::I8x16
            } else if name.contains(".ps") {
                VLanes::F32x4
            } else {
                VLanes::F64x2
            };
            let chunks = (bytes / 16) as usize;
            let a = load_v128_chunks(fx, values[0], chunks)?;
            let mask = vchunks_movemask(fx, lanes, &a[..chunks]);
            write_scalar(fx, dest, mask)?;
            Ok(true)
        }
        "llvm.x86.sse41.pblendvb" | "llvm.x86.avx2.pblendvb" => {
            let bytes = dest.layout.size.bytes();
            if !matches!(bytes, 16 | 32)
                || values.len() != 3
                || values[0].layout.size.bytes() != bytes
                || values[1].layout.size.bytes() != bytes
                || values[2].layout.size.bytes() != bytes
            {
                return Ok(false);
            }
            let chunks = (bytes / 16) as usize;
            let a = load_v128_chunks(fx, values[0], chunks)?;
            let b = load_v128_chunks(fx, values[1], chunks)?;
            let m = load_v128_chunks(fx, values[2], chunks)?;
            let zero = vzero(fx);
            let mut out = [Value::new(0); 4];
            for c in 0..chunks {
                let cond = fx.b.vector(VectorOp::CmpGtS, VLanes::I8x16, zero, m[c]);
                out[c] = vselect(fx, cond, b[c], a[c]);
            }
            store_v128_chunks(fx, dest, chunks, &out)?;
            Ok(true)
        }
        "llvm.x86.sse2.psll.w"
        | "llvm.x86.sse2.psll.d"
        | "llvm.x86.sse2.psll.q"
        | "llvm.x86.avx2.psll.w"
        | "llvm.x86.avx2.psll.d"
        | "llvm.x86.avx2.psll.q"
        | "llvm.x86.avx512.psll.w.512"
        | "llvm.x86.avx512.psll.d.512"
        | "llvm.x86.avx512.psll.q.512"
        | "llvm.x86.sse2.psrl.w"
        | "llvm.x86.sse2.psrl.d"
        | "llvm.x86.sse2.psrl.q"
        | "llvm.x86.avx2.psrl.w"
        | "llvm.x86.avx2.psrl.d"
        | "llvm.x86.avx2.psrl.q"
        | "llvm.x86.avx512.psrl.w.512"
        | "llvm.x86.avx512.psrl.d.512"
        | "llvm.x86.avx512.psrl.q.512"
        | "llvm.x86.sse2.psra.w"
        | "llvm.x86.sse2.psra.d"
        | "llvm.x86.avx2.psra.w"
        | "llvm.x86.avx2.psra.d"
        | "llvm.x86.avx512.psra.w.512"
        | "llvm.x86.avx512.psra.d.512"
        | "llvm.x86.sse2.pslli.w"
        | "llvm.x86.sse2.pslli.d"
        | "llvm.x86.sse2.pslli.q"
        | "llvm.x86.avx2.pslli.w"
        | "llvm.x86.avx2.pslli.d"
        | "llvm.x86.avx2.pslli.q"
        | "llvm.x86.avx512.pslli.w.512"
        | "llvm.x86.avx512.pslli.d.512"
        | "llvm.x86.avx512.pslli.q.512"
        | "llvm.x86.sse2.psrli.w"
        | "llvm.x86.sse2.psrli.d"
        | "llvm.x86.sse2.psrli.q"
        | "llvm.x86.avx2.psrli.w"
        | "llvm.x86.avx2.psrli.d"
        | "llvm.x86.avx2.psrli.q"
        | "llvm.x86.avx512.psrli.w.512"
        | "llvm.x86.avx512.psrli.d.512"
        | "llvm.x86.avx512.psrli.q.512"
        | "llvm.x86.sse2.psrai.w"
        | "llvm.x86.sse2.psrai.d"
        | "llvm.x86.avx2.psrai.w"
        | "llvm.x86.avx2.psrai.d"
        | "llvm.x86.avx512.psrai.w.512"
        | "llvm.x86.avx512.psrai.d.512"
        | "llvm.x86.sse2.psll.wi"
        | "llvm.x86.sse2.psll.di"
        | "llvm.x86.sse2.psll.qi"
        | "llvm.x86.avx2.psll.wi"
        | "llvm.x86.avx2.psll.di"
        | "llvm.x86.avx2.psll.qi"
        | "llvm.x86.sse2.psrl.wi"
        | "llvm.x86.sse2.psrl.di"
        | "llvm.x86.sse2.psrl.qi"
        | "llvm.x86.avx2.psrl.wi"
        | "llvm.x86.avx2.psrl.di"
        | "llvm.x86.avx2.psrl.qi"
        | "llvm.x86.sse2.psra.wi"
        | "llvm.x86.sse2.psra.di"
        | "llvm.x86.avx2.psra.wi"
        | "llvm.x86.avx2.psra.di" => {
            let bytes = dest.layout.size.bytes();
            if !matches!(bytes, 16 | 32 | 64) || values.len() != 2 || values[0].layout.size.bytes() != bytes {
                return Ok(false);
            }
            let op = if name.contains("psll") {
                VectorShiftOp::Shl
            } else if name.contains("psrl") {
                VectorShiftOp::ShrU
            } else {
                VectorShiftOp::ShrS
            };
            let lanes = if name.contains(".w") {
                VLanes::I16x8
            } else if name.contains(".d") {
                VLanes::I32x4
            } else {
                VLanes::I64x2
            };
            if !op.legal(lanes) {
                return Ok(false);
            }
            let count = if name.contains("lli.")
                || name.contains("rli.")
                || name.contains("rai.")
                || name.ends_with(".wi")
                || name.ends_with(".di")
                || name.ends_with(".qi")
            {
                let raw = values[1].load_scalar(fx)?;
                fx.convert_int(raw, Type::I64, false)?
            } else {
                if values[1].layout.size.bytes() != 16 {
                    return Ok(false);
                }
                let count_vec = load_v128_chunks(fx, values[1], 1)?[0];
                fx.b.extract_lane(VLanes::I64x2, count_vec, 0)
            };
            let chunks = (bytes / 16) as usize;
            let a = load_v128_chunks(fx, values[0], chunks)?;
            let mut out = [Value::new(0); 4];
            for c in 0..chunks {
                out[c] = fx.b.vector_shift(op, lanes, a[c], count);
            }
            store_v128_chunks(fx, dest, chunks, &out)?;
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
            let bytes = dest.layout.size.bytes();
            if !matches!(bytes, 16 | 32 | 64)
                || values.len() != 2
                || values[0].layout.size.bytes() != bytes
                || values[1].layout.size.bytes() != bytes
            {
                return Ok(false);
            }
            let lanes = if name.contains("v.w") {
                VLanes::I16x8
            } else if name.contains("v.d") {
                VLanes::I32x4
            } else {
                VLanes::I64x2
            };
            let op = if name.contains("psllv") {
                VectorShiftOp::Shl
            } else {
                VectorShiftOp::ShrU
            };
            let elem_bytes = lanes.lane().bytes() as usize;
            let chunks = (bytes / 16) as usize;
            let count = lanes.count() as usize * chunks;
            let Some(UniformLane::Const(k)) = uniform_lane_value(fx, &args[1].node, elem_bytes, count, 8) else {
                return Ok(false);
            };
            let shift = fx.b.iconst(Type::I64, k);
            let a = load_v128_chunks(fx, values[0], chunks)?;
            let mut out = [Value::new(0); 4];
            for c in 0..chunks {
                out[c] = fx.b.vector_shift(op, lanes, a[c], shift);
            }
            store_v128_chunks(fx, dest, chunks, &out)?;
            Ok(true)
        }
        "llvm.x86.avx2.permd" | "llvm.x86.avx2.permps" => {
            if dest.layout.size.bytes() != 32
                || values.len() != 2
                || values[0].layout.size.bytes() != 32
                || values[1].layout.size.bytes() != 32
            {
                return Ok(false);
            }
            let Some(lanes) = const_vector_lanes(fx, &args[1].node, 4, 8, 8) else {
                return Ok(false);
            };
            let mut indices = [0u32; 8];
            for (slot, v) in indices.iter_mut().zip(lanes) {
                *slot = (v as u32) & 7;
            }
            vshuffle_chunks(fx, values[0], values[0], 2, 2, 4, &indices, dest)?;
            Ok(true)
        }
        "llvm.x86.ssse3.palign.r.128"
        | "llvm.x86.avx2.palign.r"
        | "llvm.x86.avx2.palignr"
        | "llvm.x86.avx512.palignr.512"
        | "llvm.x86.avx512.palign.r.512" => {
            let bytes = dest.layout.size.bytes();
            let Some(imm8) = args.get(2).and_then(|arg| const_imm(fx, &arg.node)) else {
                return Ok(false);
            };
            if !matches!(bytes, 16 | 32 | 64)
                || values.len() != 3
                || values[0].layout.size.bytes() != bytes
                || values[1].layout.size.bytes() != bytes
            {
                return Ok(false);
            }
            let chunks = (bytes / 16) as usize;
            let shift = imm8 as usize;
            let mut out = [Value::new(0); 4];
            if shift >= 32 {
                let z = vzero(fx);
                out[..chunks].fill(z);
            } else {
                let hi = load_v128_chunks(fx, values[0], chunks)?;
                let lo = load_v128_chunks(fx, values[1], chunks)?;
                if shift == 0 {
                    out[..chunks].copy_from_slice(&lo[..chunks]);
                } else if shift == 16 {
                    out[..chunks].copy_from_slice(&hi[..chunks]);
                } else if shift < 16 {
                    let mut mask = [0u8; 16];
                    for (i, slot) in mask.iter_mut().enumerate() {
                        *slot = (shift + i) as u8;
                    }
                    for c in 0..chunks {
                        out[c] = fx.b.shuffle(lo[c], hi[c], mask);
                    }
                } else {
                    let s = shift - 16;
                    let z = vzero(fx);
                    let mut mask = [0u8; 16];
                    for (i, slot) in mask.iter_mut().enumerate() {
                        let idx = s + i;
                        *slot = if idx < 16 { idx as u8 } else { 16 };
                    }
                    for c in 0..chunks {
                        out[c] = fx.b.shuffle(hi[c], z, mask);
                    }
                }
            }
            store_v128_chunks(fx, dest, chunks, &out)?;
            Ok(true)
        }
        "llvm.x86.avx2.vbroadcasti128" => {
            if dest.layout.size.bytes() != 32 || values.len() != 1 {
                return Ok(false);
            }
            let ptr = values[0].load_scalar(fx)?;
            let v = ld(fx, ptr, Type::V128, 0);
            store_v128_chunks(fx, dest, 2, &[v, v])?;
            Ok(true)
        }
        "llvm.x86.avx.vbroadcast.ss.256" | "llvm.x86.avx.vbroadcast.sd.256" => {
            if dest.layout.size.bytes() != 32 || values.len() != 1 {
                return Ok(false);
            }
            let ptr = values[0].load_scalar(fx)?;
            let (ty, lanes) = if name.contains(".ss.") {
                (Type::F32, VLanes::F32x4)
            } else {
                (Type::F64, VLanes::F64x2)
            };
            let scalar = ld(fx, ptr, ty, 0);
            let v = fx.b.splat(lanes, scalar);
            store_v128_chunks(fx, dest, 2, &[v, v])?;
            Ok(true)
        }
        "llvm.x86.avx2.pbroadcastb.128"
        | "llvm.x86.avx2.pbroadcastb.256"
        | "llvm.x86.avx2.pbroadcastw.128"
        | "llvm.x86.avx2.pbroadcastw.256"
        | "llvm.x86.avx2.pbroadcastd.128"
        | "llvm.x86.avx2.pbroadcastd.256"
        | "llvm.x86.avx2.pbroadcastq.128"
        | "llvm.x86.avx2.pbroadcastq.256" => {
            let bytes = dest.layout.size.bytes();
            if !matches!(bytes, 16 | 32) || values.len() != 1 || values[0].layout.size.bytes() != 16 {
                return Ok(false);
            }
            let lanes = if name.contains("pbroadcastb") {
                VLanes::I8x16
            } else if name.contains("pbroadcastw") {
                VLanes::I16x8
            } else if name.contains("pbroadcastd") {
                VLanes::I32x4
            } else {
                VLanes::I64x2
            };
            let src = load_v128_chunks(fx, values[0], 1)?[0];
            let lane0 = fx.b.extract_lane(lanes, src, 0);
            let v = fx.b.splat(lanes, lane0);
            let chunks = (bytes / 16) as usize;
            let out = [v; 4];
            store_v128_chunks(fx, dest, chunks, &out)?;
            Ok(true)
        }
        "llvm.x86.ssse3.psign.b.128"
        | "llvm.x86.ssse3.psign.w.128"
        | "llvm.x86.ssse3.psign.d.128"
        | "llvm.x86.avx2.psign.b"
        | "llvm.x86.avx2.psign.w"
        | "llvm.x86.avx2.psign.d" => {
            let bytes = dest.layout.size.bytes();
            if !matches!(bytes, 16 | 32)
                || values.len() != 2
                || values[0].layout.size.bytes() != bytes
                || values[1].layout.size.bytes() != bytes
            {
                return Ok(false);
            }
            let lanes = if name.contains(".psign.b") {
                VLanes::I8x16
            } else if name.contains(".psign.w") {
                VLanes::I16x8
            } else {
                VLanes::I32x4
            };
            let chunks = (bytes / 16) as usize;
            let a = load_v128_chunks(fx, values[0], chunks)?;
            let b = load_v128_chunks(fx, values[1], chunks)?;
            let zero = vzero(fx);
            let mut out = [Value::new(0); 4];
            for c in 0..chunks {
                let neg_a = fx.b.vector(VectorOp::Sub, lanes, zero, a[c]);
                let is_neg = fx.b.vector(VectorOp::CmpGtS, lanes, zero, b[c]);
                let is_zero = fx.b.vector(VectorOp::CmpEq, lanes, b[c], zero);
                let signed_a = vselect(fx, is_neg, neg_a, a[c]);
                out[c] = fx.b.vector(VectorOp::AndNot, lanes, is_zero, signed_a);
            }
            store_v128_chunks(fx, dest, chunks, &out)?;
            Ok(true)
        }
        "llvm.x86.ssse3.pmul.hr.sw.128" | "llvm.x86.avx2.pmul.hr.sw" | "llvm.x86.avx512.pmul.hr.sw.512" => {
            let bytes = dest.layout.size.bytes();
            if !matches!(bytes, 16 | 32 | 64)
                || values.len() != 2
                || values[0].layout.size.bytes() != bytes
                || values[1].layout.size.bytes() != bytes
            {
                return Ok(false);
            }
            let chunks = (bytes / 16) as usize;
            let a = load_v128_chunks(fx, values[0], chunks)?;
            let b = load_v128_chunks(fx, values[1], chunks)?;
            let zero = vzero(fx);
            let c16 = fx.b.iconst(Type::I32, 16);
            let c14 = fx.b.iconst(Type::I32, 14);
            let c1 = fx.b.iconst(Type::I32, 1);
            let one32 = vsplat_int(fx, VLanes::I32x4, 1);
            let trunc_mask: [u8; 16] = [0, 1, 4, 5, 8, 9, 12, 13, 16, 17, 20, 21, 24, 25, 28, 29];
            let mut out = [Value::new(0); 4];
            for c in 0..chunks {
                let au_lo = fx.b.vector(VectorOp::UnpackLo, VLanes::I16x8, zero, a[c]);
                let a_lo = fx.b.vector_shift(VectorShiftOp::ShrS, VLanes::I32x4, au_lo, c16);
                let bu_lo = fx.b.vector(VectorOp::UnpackLo, VLanes::I16x8, zero, b[c]);
                let b_lo = fx.b.vector_shift(VectorShiftOp::ShrS, VLanes::I32x4, bu_lo, c16);
                let p_lo = fx.b.vector(VectorOp::Mul, VLanes::I32x4, a_lo, b_lo);
                let s_lo = fx.b.vector_shift(VectorShiftOp::ShrS, VLanes::I32x4, p_lo, c14);
                let r_lo = fx.b.vector(VectorOp::Add, VLanes::I32x4, s_lo, one32);
                let q_lo = fx.b.vector_shift(VectorShiftOp::ShrS, VLanes::I32x4, r_lo, c1);

                let au_hi = fx.b.vector(VectorOp::UnpackHi, VLanes::I16x8, zero, a[c]);
                let a_hi = fx.b.vector_shift(VectorShiftOp::ShrS, VLanes::I32x4, au_hi, c16);
                let bu_hi = fx.b.vector(VectorOp::UnpackHi, VLanes::I16x8, zero, b[c]);
                let b_hi = fx.b.vector_shift(VectorShiftOp::ShrS, VLanes::I32x4, bu_hi, c16);
                let p_hi = fx.b.vector(VectorOp::Mul, VLanes::I32x4, a_hi, b_hi);
                let s_hi = fx.b.vector_shift(VectorShiftOp::ShrS, VLanes::I32x4, p_hi, c14);
                let r_hi = fx.b.vector(VectorOp::Add, VLanes::I32x4, s_hi, one32);
                let q_hi = fx.b.vector_shift(VectorShiftOp::ShrS, VLanes::I32x4, r_hi, c1);

                out[c] = fx.b.shuffle(q_lo, q_hi, trunc_mask);
            }
            store_v128_chunks(fx, dest, chunks, &out)?;
            Ok(true)
        }
        "llvm.x86.avx.cmp.ps.256" | "llvm.x86.avx.cmp.pd.256" | "llvm.x86.sse.cmp.ps" | "llvm.x86.sse2.cmp.pd" => {
            let bytes = dest.layout.size.bytes();
            let Some(imm8) = args.get(2).and_then(|arg| const_imm(fx, &arg.node)) else {
                return Ok(false);
            };
            if !matches!(bytes, 16 | 32)
                || values.len() != 3
                || values[0].layout.size.bytes() != bytes
                || values[1].layout.size.bytes() != bytes
            {
                return Ok(false);
            }
            let lanes = if name.contains(".ps") { VLanes::F32x4 } else { VLanes::F64x2 };
            let chunks = (bytes / 16) as usize;
            let a = load_v128_chunks(fx, values[0], chunks)?;
            let b = load_v128_chunks(fx, values[1], chunks)?;
            let code = (imm8 & 15) as u8;
            let mut out = [Value::new(0); 4];
            for c in 0..chunks {
                let x = a[c];
                let y = b[c];
                out[c] = match code {
                    0 => fx.b.vector(VectorOp::CmpEq, lanes, x, y),
                    1 => fx.b.vector(VectorOp::CmpLt, lanes, x, y),
                    2 => fx.b.vector(VectorOp::CmpLe, lanes, x, y),
                    3 => fx.b.vector(VectorOp::CmpUnord, lanes, x, y),
                    4 => {
                        let eq = fx.b.vector(VectorOp::CmpEq, lanes, x, y);
                        vnot(fx, eq)
                    }
                    5 => {
                        let lt = fx.b.vector(VectorOp::CmpLt, lanes, x, y);
                        vnot(fx, lt)
                    }
                    6 => {
                        let le = fx.b.vector(VectorOp::CmpLe, lanes, x, y);
                        vnot(fx, le)
                    }
                    7 => {
                        let u = fx.b.vector(VectorOp::CmpUnord, lanes, x, y);
                        vnot(fx, u)
                    }
                    8 => {
                        let eq = fx.b.vector(VectorOp::CmpEq, lanes, x, y);
                        let u = fx.b.vector(VectorOp::CmpUnord, lanes, x, y);
                        fx.b.vector(VectorOp::Or, lanes, eq, u)
                    }
                    9 => {
                        let lt = fx.b.vector(VectorOp::CmpLt, lanes, x, y);
                        let u = fx.b.vector(VectorOp::CmpUnord, lanes, x, y);
                        fx.b.vector(VectorOp::Or, lanes, lt, u)
                    }
                    10 => {
                        let le = fx.b.vector(VectorOp::CmpLe, lanes, x, y);
                        let u = fx.b.vector(VectorOp::CmpUnord, lanes, x, y);
                        fx.b.vector(VectorOp::Or, lanes, le, u)
                    }
                    11 => vzero(fx),
                    12 => {
                        let eq = fx.b.vector(VectorOp::CmpEq, lanes, x, y);
                        let u = fx.b.vector(VectorOp::CmpUnord, lanes, x, y);
                        let eq_or_u = fx.b.vector(VectorOp::Or, lanes, eq, u);
                        vnot(fx, eq_or_u)
                    }
                    13 => fx.b.vector(VectorOp::CmpLe, lanes, y, x),
                    14 => fx.b.vector(VectorOp::CmpLt, lanes, y, x),
                    _ => vones(fx),
                };
            }
            store_v128_chunks(fx, dest, chunks, &out)?;
            Ok(true)
        }
        _ => Ok(false),
    }
}

fn wide_x86_op(name: &str) -> Option<(X86Op, u64)> {
    match name {
        "llvm.x86.avx2.pshuf.b" => Some((X86Op::Pshufb, 2)),
        "llvm.x86.avx512.pshuf.b.512" => Some((X86Op::Pshufb, 4)),
        "llvm.x86.avx2.pmadd.wd" => Some((X86Op::Pmaddwd, 2)),
        "llvm.x86.avx512.pmaddw.d.512" => Some((X86Op::Pmaddwd, 4)),
        "llvm.x86.avx2.psad.bw" => Some((X86Op::Psadbw, 2)),
        "llvm.x86.avx512.psad.bw.512" => Some((X86Op::Psadbw, 4)),
        "llvm.x86.avx2.pblendvb" => Some((X86Op::Pblendvb, 2)),
        "llvm.x86.avx2.palignr" | "llvm.x86.avx2.palign.r" => Some((X86Op::Palignr, 2)),
        "llvm.x86.avx512.palignr.512" | "llvm.x86.avx512.palign.r.512" => Some((X86Op::Palignr, 4)),
        "llvm.x86.pclmulqdq.256" => Some((X86Op::Pclmulqdq, 2)),
        "llvm.x86.pclmulqdq.512" => Some((X86Op::Pclmulqdq, 4)),
        _ => {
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
    }
}

fn lower_x86_chunks<'tcx>(
    fx: &mut FunctionCx<'_, 'tcx>,
    op: X86Op,
    chunks: u64,
    args: &[Spanned<Operand<'tcx>>],
    values: &[CValue<'tcx>],
    dest: CPlace<'tcx>,
) -> R<bool> {
    if fx.tcx.sess.target.arch != rustc_target::spec::Arch::X86_64 || function_features(fx) & op.feature() != op.feature() {
        return Ok(false);
    }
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
    if vectors.len() != op.arity() || dest.layout.size.bytes() != chunks * 16 || dest.is_vars() {
        return Ok(false);
    }
    let chunk_count = chunks as usize;
    let mut loaded = [[Value::new(0); 4]; 3];
    for (idx, value) in vectors.iter().enumerate() {
        if value.layout.size.bytes() != chunks * 16 {
            return Ok(false);
        }
        loaded[idx] = load_v128_chunks(fx, *value, chunk_count)?;
    }
    let mut out = [Value::new(0); 4];
    let mut operands = [Value::new(0); 3];
    for chunk in 0..chunk_count {
        for idx in 0..vectors.len() {
            operands[idx] = loaded[idx][chunk];
        }
        out[chunk] = fx.b.x86(op, &operands[..vectors.len()], imm);
    }
    store_v128_chunks(fx, dest, chunk_count, &out)?;
    Ok(true)
}

fn x86_op(name: &str) -> Option<X86Op> {
    Some(match name {
        "llvm.x86.sha256rnds2" => X86Op::Sha256Rnds2,
        "llvm.x86.sha256msg1" => X86Op::Sha256Msg1,
        "llvm.x86.sha256msg2" => X86Op::Sha256Msg2,
        "llvm.x86.ssse3.pshuf.b.128" => X86Op::Pshufb,
        "llvm.x86.ssse3.palign.r.128" => X86Op::Palignr,
        "llvm.x86.sse41.pblendvb" => X86Op::Pblendvb,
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
