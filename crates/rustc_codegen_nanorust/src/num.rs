use crate::lower::{FunctionCx, R, unsupported};
use crate::place::CValue;
use nanorust_ir::{BinaryOp, CastOp, FloatCC, IntCC, OverflowOp, Type, UnaryOp, Value};
use rustc_abi::BackendRepr;
use rustc_middle::mir::{BinOp, UnOp};
use rustc_middle::ty::layout::TyAndLayout;
use rustc_middle::ty::{self, Ty};

pub fn is_signed(ty: Ty<'_>) -> bool {
    matches!(ty.kind(), ty::Int(..))
}

fn int_cc(op: BinOp, signed: bool) -> Option<IntCC> {
    Some(match (op, signed) {
        (BinOp::Eq, _) => IntCC::Eq,
        (BinOp::Ne, _) => IntCC::Ne,
        (BinOp::Lt, false) => IntCC::Ult,
        (BinOp::Lt, true) => IntCC::Slt,
        (BinOp::Le, false) => IntCC::Ule,
        (BinOp::Le, true) => IntCC::Sle,
        (BinOp::Gt, false) => IntCC::Ugt,
        (BinOp::Gt, true) => IntCC::Sgt,
        (BinOp::Ge, false) => IntCC::Uge,
        (BinOp::Ge, true) => IntCC::Sge,
        _ => return None,
    })
}

fn float_cc(op: BinOp) -> Option<FloatCC> {
    Some(match op {
        BinOp::Eq => FloatCC::Oeq,
        BinOp::Ne => FloatCC::Une,
        BinOp::Lt => FloatCC::Olt,
        BinOp::Le => FloatCC::Ole,
        BinOp::Gt => FloatCC::Ogt,
        BinOp::Ge => FloatCC::Oge,
        _ => return None,
    })
}

fn bool_value<'tcx>(fx: &mut FunctionCx<'_, 'tcx>, value: Value, layout: TyAndLayout<'tcx>) -> CValue<'tcx> {
    let _ = fx;
    CValue::by_val(value, layout)
}

pub fn binary<'tcx>(
    fx: &mut FunctionCx<'_, 'tcx>,
    op: BinOp,
    lhs: CValue<'tcx>,
    rhs: CValue<'tcx>,
    dest: TyAndLayout<'tcx>,
) -> R<CValue<'tcx>> {
    let ty = lhs.layout.ty;
    if let Some(wrapping) = op.overflowing_to_wrapping() {
        let signed = is_signed(ty);
        let a = lhs.load_scalar(fx)?;
        let b = rhs.load_scalar(fx)?;
        let overflow_op = match (wrapping, signed) {
            (BinOp::Add, false) => OverflowOp::Uadd,
            (BinOp::Add, true) => OverflowOp::Sadd,
            (BinOp::Sub, false) => OverflowOp::Usub,
            (BinOp::Sub, true) => OverflowOp::Ssub,
            (BinOp::Mul, false) => OverflowOp::Umul,
            (BinOp::Mul, true) => OverflowOp::Smul,
            _ => return unsupported(format!("overflowing {wrapping:?}")),
        };
        let (value, flag) = fx.b.overflow(overflow_op, a, b);
        return Ok(CValue::by_val_pair(value, flag, dest));
    }
    match ty.kind() {
        ty::Bool | ty::Char | ty::Int(_) | ty::Uint(_) => {
            let signed = is_signed(ty);
            let a = lhs.load_scalar(fx)?;
            let b = rhs.load_scalar(fx)?;
            int_binary(fx, op, a, b, signed, dest)
        }
        ty::Float(_) => {
            let a = lhs.load_scalar(fx)?;
            let b = rhs.load_scalar(fx)?;
            if let Some(cc) = float_cc(op) {
                let result = fx.b.fcmp(cc, a, b);
                return Ok(bool_value(fx, result, dest));
            }
            let float_op = match op {
                BinOp::Add => BinaryOp::Fadd,
                BinOp::Sub => BinaryOp::Fsub,
                BinOp::Mul => BinaryOp::Fmul,
                BinOp::Div => BinaryOp::Fdiv,
                BinOp::Rem => BinaryOp::Frem,
                other => return unsupported(format!("float binary {other:?}")),
            };
            let result = fx.b.binary(float_op, a, b);
            Ok(CValue::by_val(result, dest))
        }
        ty::RawPtr(..) | ty::Ref(..) | ty::FnPtr(..) => {
            if op == BinOp::Offset {
                let Some(pointee) = ty.builtin_deref(true) else {
                    return unsupported("offset of a non-pointer");
                };
                let size = fx.layout_of(pointee).size.bytes();
                let base = lhs.load_scalar(fx)?;
                let count = rhs.load_scalar(fx)?;
                let count = fx.convert_int(count, Type::Ptr, is_signed(rhs.layout.ty))?;
                let size = fx.b.iconst(Type::Ptr, u128::from(size));
                let bytes = fx.b.binary(BinaryOp::Imul, count, size);
                let result = fx.b.binary(BinaryOp::Iadd, base, bytes);
                return Ok(CValue::by_val(result, dest));
            }
            let Some(cc) = int_cc(op, false) else {
                return unsupported(format!("pointer binary {op:?}"));
            };
            match lhs.layout.backend_repr {
                BackendRepr::ScalarPair { .. } => {
                    let (a0, a1) = lhs.load_scalar_pair(fx)?;
                    let (b0, b1) = rhs.load_scalar_pair(fx)?;
                    let result = match op {
                        BinOp::Eq | BinOp::Ne => {
                            let first = fx.b.icmp(cc, a0, b0);
                            let second = fx.b.icmp(cc, a1, b1);
                            if op == BinOp::Eq {
                                fx.b.binary(BinaryOp::Band, first, second)
                            } else {
                                fx.b.binary(BinaryOp::Bor, first, second)
                            }
                        }
                        _ => {
                            let strict = match op {
                                BinOp::Lt | BinOp::Le => IntCC::Ult,
                                _ => IntCC::Ugt,
                            };
                            let first_strict = fx.b.icmp(strict, a0, b0);
                            let first_equal = fx.b.icmp(IntCC::Eq, a0, b0);
                            let second = fx.b.icmp(cc, a1, b1);
                            let tie = fx.b.binary(BinaryOp::Band, first_equal, second);
                            fx.b.binary(BinaryOp::Bor, first_strict, tie)
                        }
                    };
                    Ok(CValue::by_val(result, dest))
                }
                _ => {
                    let a = lhs.load_scalar(fx)?;
                    let b = rhs.load_scalar(fx)?;
                    let result = fx.b.icmp(cc, a, b);
                    Ok(CValue::by_val(result, dest))
                }
            }
        }
        _ => unsupported(format!("binary {op:?} on {ty}")),
    }
}

fn int_binary<'tcx>(
    fx: &mut FunctionCx<'_, 'tcx>,
    op: BinOp,
    a: Value,
    b: Value,
    signed: bool,
    dest: TyAndLayout<'tcx>,
) -> R<CValue<'tcx>> {
    if let Some(cc) = int_cc(op, signed) {
        let result = fx.b.icmp(cc, a, b);
        return Ok(CValue::by_val(result, dest));
    }
    if op == BinOp::Cmp {
        let (gt, lt) = if signed {
            (IntCC::Sgt, IntCC::Slt)
        } else {
            (IntCC::Ugt, IntCC::Ult)
        };
        let greater = fx.b.icmp(gt, a, b);
        let less = fx.b.icmp(lt, a, b);
        let result = fx.b.binary(BinaryOp::Isub, greater, less);
        return Ok(CValue::by_val(result, dest));
    }
    let int_op = match op {
        BinOp::Add | BinOp::AddUnchecked => BinaryOp::Iadd,
        BinOp::Sub | BinOp::SubUnchecked => BinaryOp::Isub,
        BinOp::Mul | BinOp::MulUnchecked => BinaryOp::Imul,
        BinOp::Div if signed => BinaryOp::Sdiv,
        BinOp::Div => BinaryOp::Udiv,
        BinOp::Rem if signed => BinaryOp::Srem,
        BinOp::Rem => BinaryOp::Urem,
        BinOp::BitAnd => BinaryOp::Band,
        BinOp::BitOr => BinaryOp::Bor,
        BinOp::BitXor => BinaryOp::Bxor,
        BinOp::Shl | BinOp::ShlUnchecked => BinaryOp::Ishl,
        BinOp::Shr | BinOp::ShrUnchecked if signed => BinaryOp::Sshr,
        BinOp::Shr | BinOp::ShrUnchecked => BinaryOp::Ushr,
        other => return unsupported(format!("integer binary {other:?}")),
    };
    let result = fx.b.binary(int_op, a, b);
    Ok(CValue::by_val(result, dest))
}

pub fn unary<'tcx>(fx: &mut FunctionCx<'_, 'tcx>, op: UnOp, operand: CValue<'tcx>, dest: TyAndLayout<'tcx>) -> R<CValue<'tcx>> {
    let ty = operand.layout.ty;
    match op {
        UnOp::Not => {
            let value = operand.load_scalar(fx)?;
            let result = match ty.kind() {
                ty::Bool => {
                    let one = fx.b.iconst(Type::I8, 1);
                    fx.b.binary(BinaryOp::Bxor, value, one)
                }
                ty::Int(_) | ty::Uint(_) => fx.b.unary(UnaryOp::Bnot, value),
                _ => return unsupported(format!("not of {ty}")),
            };
            Ok(CValue::by_val(result, dest))
        }
        UnOp::Neg => {
            let value = operand.load_scalar(fx)?;
            let result = match ty.kind() {
                ty::Int(_) => fx.b.unary(UnaryOp::Ineg, value),
                ty::Float(_) => fx.b.unary(UnaryOp::Fneg, value),
                _ => return unsupported(format!("negation of {ty}")),
            };
            Ok(CValue::by_val(result, dest))
        }
        UnOp::PtrMetadata => match operand.layout.backend_repr {
            BackendRepr::Scalar(_) => Ok(CValue::zst(fx, dest)),
            BackendRepr::ScalarPair { .. } => {
                let (_, meta) = operand.load_scalar_pair(fx)?;
                Ok(CValue::by_val(meta, dest))
            }
            _ => unsupported(format!("metadata of {ty}")),
        },
    }
}

pub fn cast<'tcx>(fx: &mut FunctionCx<'_, 'tcx>, operand: CValue<'tcx>, dest: TyAndLayout<'tcx>) -> R<CValue<'tcx>> {
    let from_ty = operand.layout.ty;
    let to_ty = dest.ty;
    let wide = |fx: &FunctionCx<'_, 'tcx>, layout: TyAndLayout<'tcx>| {
        matches!(layout.backend_repr, BackendRepr::ScalarPair { .. })
            && layout.ty.builtin_deref(true).is_some_and(|pointee| fx.has_metadata(pointee))
    };
    if wide(fx, operand.layout) {
        if wide(fx, dest) {
            return Ok(operand.transmute_layout(dest));
        }
        let (pointer, _) = operand.load_scalar_pair(fx)?;
        return Ok(CValue::by_val(pointer, dest));
    }
    let BackendRepr::Scalar(to_scalar) = dest.backend_repr else {
        return unsupported(format!("cast to non-scalar {to_ty}"));
    };
    let to = crate::module::scalar_type(fx.tcx, to_scalar)?;
    let value = operand.load_scalar(fx)?;
    let from = fx.b.body.value_type(value);
    let from_signed = is_signed(from_ty);
    let to_signed = is_signed(to_ty);
    let result = match (from.is_float(), to.is_float()) {
        (false, false) => fx.convert_int(value, to, from_signed)?,
        (false, true) => {
            let value = if from == Type::Ptr { fx.convert(value, Type::I64)? } else { value };
            fx.b.cast(if from_signed { CastOp::StoF } else { CastOp::UtoF }, to, value)
        }
        (true, false) => {
            let target = if to == Type::Ptr { Type::I64 } else { to };
            let converted = fx.b.cast(if to_signed { CastOp::FtoSSat } else { CastOp::FtoUSat }, target, value);
            fx.convert(converted, to)?
        }
        (true, true) => {
            if from == to {
                value
            } else if from == Type::F32 {
                fx.b.cast(CastOp::Fpromote, to, value)
            } else {
                fx.b.cast(CastOp::Fdemote, to, value)
            }
        }
    };
    Ok(CValue::by_val(result, dest))
}
