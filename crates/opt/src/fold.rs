use crate::util::{PooledRepl, borrow_repl, def_data, iconst, iconst_of, invert_cc, new_value};
use nanorust_ir::{
    BinaryOp, Block, BlockCall, Body, CastOp, DataInit, FloatCC, Inst, InstData, IntCC, Lanes, MemFlags, Module, OverflowOp, Type, UnaryOp,
    Value, VectorOp,
};
use nanorust_sim_core::{Canary, armed};

pub const ADDRESS_CHAIN_MAX: u32 = 16;

fn extract_unsigned_bound(body: &Body, v: Value) -> Option<(Value, Type, bool, u128)> {
    let InstData::Icmp { cond, args } = def_data(body, v)? else {
        return None;
    };
    let (cc, x, raw_c) = if let Some(c) = iconst_of(body, args[1]) {
        (cond, body.resolve(args[0]), c)
    } else {
        let c = iconst_of(body, args[0])?;
        (swap_cond(cond), body.resolve(args[1]), c)
    };
    let ty = body.value_type(x);
    if !ty.is_int() || ty == Type::Ptr {
        return None;
    }
    let mask = ty.mask();
    let c = raw_c & mask;
    match cc {
        IntCC::Ne if c == 0 => Some((x, ty, true, 1)),
        IntCC::Uge if c > 0 => Some((x, ty, true, c)),
        IntCC::Ugt if c < mask => Some((x, ty, true, c + 1)),
        IntCC::Ule if c < mask => Some((x, ty, false, c)),
        IntCC::Ult if c > 0 => Some((x, ty, false, c - 1)),
        _ => None,
    }
}

fn fold_unsigned_range_band(body: &mut Body, out: &mut Vec<Inst>, a: Value, b: Value) -> Option<Result<InstData, u128>> {
    let (xa, tya, is_lo_a, va) = extract_unsigned_bound(body, a)?;
    let (xb, tyb, is_lo_b, vb) = extract_unsigned_bound(body, b)?;
    if xa != xb || tya != tyb || is_lo_a == is_lo_b {
        return None;
    }
    let (lo, hi) = if is_lo_a { (va, vb) } else { (vb, va) };
    let mask = tya.mask();
    if lo == 0 {
        return None;
    }
    if hi < lo {
        return Some(Err(0));
    }
    let span = hi - lo;
    if span >= mask {
        return None;
    }
    let lo_v = crate::util::new_value(body, out, InstData::Iconst { ty: tya, imm: lo }, tya);
    let sub_v = crate::util::new_value(
        body,
        out,
        InstData::Binary {
            op: BinaryOp::Isub,
            args: [xa, lo_v],
        },
        tya,
    );
    let lim_v = crate::util::new_value(body, out, InstData::Iconst { ty: tya, imm: span + 1 }, tya);
    Some(Ok(InstData::Icmp {
        cond: IntCC::Ult,
        args: [sub_v, lim_v],
    }))
}

fn fold_overflow_bound(body: &mut Body, out: &mut Vec<Inst>, op: BinaryOp, a: Value, b: Value) -> Option<Result<InstData, u128>> {
    for (flag_side, cmp_side) in [(a, b), (b, a)] {
        let ovf_val = match op {
            BinaryOp::Band => match def_data(body, flag_side) {
                Some(InstData::Icmp { cond: IntCC::Eq, args }) => {
                    if iconst_of(body, args[1]) == Some(0) {
                        args[0]
                    } else if iconst_of(body, args[0]) == Some(0) {
                        args[1]
                    } else {
                        continue;
                    }
                }
                Some(InstData::Binary { op: BinaryOp::Bxor, args }) => {
                    if iconst_of(body, args[1]) == Some(1) {
                        args[0]
                    } else if iconst_of(body, args[0]) == Some(1) {
                        args[1]
                    } else {
                        continue;
                    }
                }
                _ => continue,
            },
            BinaryOp::Bor => match def_data(body, flag_side) {
                Some(InstData::Icmp { cond: IntCC::Ne, args }) => {
                    if iconst_of(body, args[1]) == Some(0) {
                        args[0]
                    } else if iconst_of(body, args[0]) == Some(0) {
                        args[1]
                    } else {
                        flag_side
                    }
                }
                _ => flag_side,
            },
            _ => return None,
        };
        let ovf_val = body.resolve(ovf_val);
        let nanorust_ir::ValueDef::Result(ovf_inst, 1) = body.values[ovf_val].def else {
            continue;
        };
        let InstData::Overflow {
            op: ovf_op,
            args: ovf_args,
        } = body.insts[ovf_inst]
        else {
            continue;
        };
        let Some(InstData::Icmp { cond, args: cmp_args }) = def_data(body, cmp_side) else {
            continue;
        };
        let (cond, res_val, raw_c) = if let Some(c) = iconst_of(body, cmp_args[1]) {
            (cond, body.resolve(cmp_args[0]), c)
        } else if let Some(c) = iconst_of(body, cmp_args[0]) {
            (swap_cond(cond), body.resolve(cmp_args[1]), c)
        } else {
            continue;
        };
        if body.values[res_val].def != nanorust_ir::ValueDef::Result(ovf_inst, 0) {
            continue;
        }
        let val_ty = body.value_type(res_val);
        let mask = val_ty.mask();
        let c = raw_c & mask;
        let max_res = match (op, cond) {
            (BinaryOp::Band, IntCC::Ule) => c,
            (BinaryOp::Band, IntCC::Ult) => {
                if c == 0 {
                    return Some(Err(0));
                }
                c - 1
            }
            (BinaryOp::Bor, IntCC::Ugt) => c,
            (BinaryOp::Bor, IntCC::Uge) => {
                if c == 0 {
                    return Some(Err(1));
                }
                c - 1
            }
            _ => continue,
        };
        let (x, limit) = match ovf_op {
            OverflowOp::Uadd => {
                let lhs = body.resolve(ovf_args[0]);
                let rhs = body.resolve(ovf_args[1]);
                if lhs == rhs {
                    (lhs, max_res / 2)
                } else if let Some(k) = iconst_of(body, rhs) {
                    let k = k & mask;
                    if max_res < k {
                        return Some(Err(if op == BinaryOp::Band { 0 } else { 1 }));
                    }
                    (lhs, max_res - k)
                } else if let Some(k) = iconst_of(body, lhs) {
                    let k = k & mask;
                    if max_res < k {
                        return Some(Err(if op == BinaryOp::Band { 0 } else { 1 }));
                    }
                    (rhs, max_res - k)
                } else {
                    continue;
                }
            }
            OverflowOp::Umul => {
                let lhs = body.resolve(ovf_args[0]);
                let rhs = body.resolve(ovf_args[1]);
                if let Some(k) = iconst_of(body, rhs) {
                    let k = k & mask;
                    if k < 2 {
                        continue;
                    }
                    (lhs, max_res / k)
                } else if let Some(k) = iconst_of(body, lhs) {
                    let k = k & mask;
                    if k < 2 {
                        continue;
                    }
                    (rhs, max_res / k)
                } else {
                    continue;
                }
            }
            _ => continue,
        };
        if limit == mask {
            return Some(Err(if op == BinaryOp::Band { 1 } else { 0 }));
        }
        let lim_val = iconst(body, out, val_ty, limit);
        let new_cond = if op == BinaryOp::Band { IntCC::Ule } else { IntCC::Ugt };
        return Some(Ok(InstData::Icmp {
            cond: new_cond,
            args: [x, lim_val],
        }));
    }
    None
}

fn extract_bitfield_cmp(body: &Body, v: Value, want_eq: bool) -> Option<(Value, Type, u128, u128)> {
    let InstData::Icmp { cond, args } = def_data(body, v)? else {
        return None;
    };
    let expected = if want_eq { IntCC::Eq } else { IntCC::Ne };
    if cond != expected {
        return None;
    }
    let (expr, raw_c) = if let Some(c) = iconst_of(body, args[1]) {
        (body.resolve(args[0]), c)
    } else {
        let c = iconst_of(body, args[0])?;
        (body.resolve(args[1]), c)
    };
    let mut cur = expr;
    let mut cur_ty = body.value_type(cur);
    if !cur_ty.is_int() || cur_ty == Type::Ptr {
        return None;
    }
    let mut mask = cur_ty.mask();
    let mut val = raw_c & mask;
    let mut shift = 0u32;
    for _ in 0..4 {
        match def_data(body, cur) {
            Some(InstData::Binary {
                op: BinaryOp::Band,
                args: bargs,
            }) => {
                let (other, m) = if let Some(m) = iconst_of(body, bargs[1]) {
                    (body.resolve(bargs[0]), m & cur_ty.mask())
                } else if let Some(m) = iconst_of(body, bargs[0]) {
                    (body.resolve(bargs[1]), m & cur_ty.mask())
                } else {
                    break;
                };
                if (val & !m) != 0 {
                    return None;
                }
                mask &= m;
                cur = other;
            }
            Some(InstData::Cast {
                op: CastOp::Trunc, arg, ..
            }) => {
                let src = body.resolve(arg);
                let src_ty = body.value_type(src);
                if !src_ty.is_int() || src_ty == Type::Ptr || src_ty.bits() <= cur_ty.bits() {
                    break;
                }
                cur = src;
                cur_ty = src_ty;
            }
            Some(InstData::Binary {
                op: BinaryOp::Ushr,
                args: sargs,
            }) => {
                let Some(s_raw) = iconst_of(body, sargs[1]) else {
                    break;
                };
                let s = (s_raw & cur_ty.mask()) as u32;
                if s == 0 || s >= cur_ty.bits() {
                    break;
                }
                let shifted_mask = mask.checked_shl(s)?;
                if (shifted_mask & !cur_ty.mask()) != 0 {
                    return None;
                }
                let shifted_val = val.checked_shl(s)?;
                if (shifted_val & !cur_ty.mask()) != 0 {
                    return None;
                }
                mask = shifted_mask & cur_ty.mask();
                val = shifted_val & cur_ty.mask();
                shift = shift.saturating_add(s);
                cur = body.resolve(sargs[0]);
            }
            _ => break,
        }
    }
    if mask == 0 {
        return None;
    }
    Some((cur, cur_ty, mask, val))
}

fn fold_bitfield_checks(body: &mut Body, out: &mut Vec<Inst>, op: BinaryOp, a: Value, b: Value) -> Option<Result<InstData, u128>> {
    let want_eq = match op {
        BinaryOp::Band => true,
        BinaryOp::Bor => false,
        _ => return None,
    };
    let (xa, ta, ma, va) = extract_bitfield_cmp(body, a, want_eq)?;
    let (xb, tb, mb, vb) = extract_bitfield_cmp(body, b, want_eq)?;
    if xa != xb || ta != tb || !matches!(ta, Type::I16 | Type::I32 | Type::I64) {
        return None;
    }
    let overlap = ma & mb;
    if (va & overlap) != (vb & overlap) {
        return Some(Err(if want_eq { 0 } else { 1 }));
    }
    let comb_mask = (ma | mb) & ta.mask();
    let comb_val = (va | vb) & ta.mask();
    let lhs = if comb_mask == ta.mask() {
        xa
    } else {
        let m_val = iconst(body, out, ta, comb_mask);
        crate::util::new_value(
            body,
            out,
            InstData::Binary {
                op: BinaryOp::Band,
                args: [xa, m_val],
            },
            ta,
        )
    };
    let c_val = iconst(body, out, ta, comb_val);
    Some(Ok(InstData::Icmp {
        cond: if want_eq { IntCC::Eq } else { IntCC::Ne },
        args: [lhs, c_val],
    }))
}

fn abi_param_compat(a: nanorust_ir::AbiParam, b: nanorust_ir::AbiParam) -> bool {
    a.ty == b.ty
        && match (a.kind, b.kind) {
            (
                nanorust_ir::ParamKind::Plain | nanorust_ir::ParamKind::NoAlias { .. },
                nanorust_ir::ParamKind::Plain | nanorust_ir::ParamKind::NoAlias { .. },
            ) => true,
            (x, y) => x == y,
        }
}

pub(crate) fn sigs_abi_compat(a: &nanorust_ir::Signature, b: &nanorust_ir::Signature) -> bool {
    a.call_conv == b.call_conv
        && a.variadic == b.variadic
        && a.params.len() == b.params.len()
        && a.returns.len() == b.returns.len()
        && a.params.iter().zip(&b.params).all(|(&x, &y)| abi_param_compat(x, y))
        && a.returns.iter().zip(&b.returns).all(|(&x, &y)| abi_param_compat(x, y))
}

fn sx(ty: Type, value: u128) -> i128 {
    ty.sign_extend(value)
}

fn mul_wide(a: u128, b: u128) -> (u128, u128) {
    let mask = u128::from(u64::MAX);
    let (a_lo, a_hi) = (a & mask, a >> 64);
    let (b_lo, b_hi) = (b & mask, b >> 64);
    let lo_lo = a_lo * b_lo;
    let hi_lo = a_hi * b_lo;
    let lo_hi = a_lo * b_hi;
    let hi_hi = a_hi * b_hi;
    let cross = (lo_lo >> 64) + (hi_lo & mask) + (lo_hi & mask);
    let lo = (lo_lo & mask) | (cross << 64);
    let hi = hi_hi + (hi_lo >> 64) + (lo_hi >> 64) + (cross >> 64);
    (lo, hi)
}

fn mulhi(ty: Type, a: u128, b: u128, signed: bool) -> u128 {
    let bits = ty.bits();
    if bits < 128 {
        if signed {
            let product = sx(ty, a) * sx(ty, b);
            return ((product >> bits) as u128) & ty.mask();
        }
        return (a * b) >> bits;
    }
    let (_, hi) = mul_wide(a, b);
    if !signed {
        return hi;
    }
    let mut hi = hi;
    if (a as i128) < 0 {
        hi = hi.wrapping_sub(b);
    }
    if (b as i128) < 0 {
        hi = hi.wrapping_sub(a);
    }
    hi
}

pub fn eval_binary(ty: Type, amount_ty: Type, op: BinaryOp, a: u128, b: u128) -> Option<u128> {
    let bits = ty.bits();
    let mask = ty.mask();
    let r = match op {
        BinaryOp::Iadd => a.wrapping_add(b),
        BinaryOp::Isub => a.wrapping_sub(b),
        BinaryOp::Imul => a.wrapping_mul(b),
        BinaryOp::Umulhi => mulhi(ty, a, b, false),
        BinaryOp::Smulhi => mulhi(ty, a, b, true),
        BinaryOp::Udiv | BinaryOp::Urem => {
            if b == 0 {
                return None;
            }
            if op == BinaryOp::Udiv { a / b } else { a % b }
        }
        BinaryOp::Sdiv | BinaryOp::Srem => {
            if b == 0 {
                return None;
            }
            let (x, y) = (sx(ty, a), sx(ty, b));
            let min = if bits == 128 { i128::MIN } else { -(1i128 << (bits - 1)) };
            if x == min && y == -1 {
                return None;
            }
            (if op == BinaryOp::Sdiv { x / y } else { x % y }) as u128
        }
        BinaryOp::Band => a & b,
        BinaryOp::Bor => a | b,
        BinaryOp::Bxor => a ^ b,
        BinaryOp::Ishl | BinaryOp::Ushr | BinaryOp::Sshr | BinaryOp::Rotl | BinaryOp::Rotr => {
            let amount = ((b & amount_ty.mask()) % u128::from(bits)) as u32;
            match op {
                BinaryOp::Ishl => a << amount,
                BinaryOp::Ushr => a >> amount,
                BinaryOp::Sshr => (sx(ty, a) >> amount) as u128,
                BinaryOp::Rotl | BinaryOp::Rotr if amount == 0 => a,
                BinaryOp::Rotl => (a << amount) | (a >> (bits - amount)),
                _ => (a >> amount) | (a << (bits - amount)),
            }
        }
        _ => return None,
    };
    Some(r & mask)
}

fn eval_float_binary(ty: Type, op: BinaryOp, a: u64, b: u64) -> Option<u64> {
    if ty == Type::F32 {
        let (x, y) = (f32::from_bits(a as u32), f32::from_bits(b as u32));
        let r = match op {
            BinaryOp::Fadd => x + y,
            BinaryOp::Fsub => x - y,
            BinaryOp::Fmul => x * y,
            BinaryOp::Fdiv => x / y,
            BinaryOp::Fcopysign => x.copysign(y),
            _ => return None,
        };
        if r.is_nan() || x.is_nan() || y.is_nan() {
            return None;
        }
        return Some(u64::from(r.to_bits()));
    }
    let (x, y) = (f64::from_bits(a), f64::from_bits(b));
    let r = match op {
        BinaryOp::Fadd => x + y,
        BinaryOp::Fsub => x - y,
        BinaryOp::Fmul => x * y,
        BinaryOp::Fdiv => x / y,
        BinaryOp::Fcopysign => x.copysign(y),
        _ => return None,
    };
    if r.is_nan() || x.is_nan() || y.is_nan() {
        return None;
    }
    Some(r.to_bits())
}

pub fn eval_unary(ty: Type, op: UnaryOp, value: u128) -> Option<u128> {
    let bits = ty.bits();
    let r = match op {
        UnaryOp::Ineg => 0u128.wrapping_sub(value),
        UnaryOp::Bnot => !value,
        UnaryOp::Clz => {
            if value == 0 {
                u128::from(bits)
            } else {
                u128::from(value.leading_zeros() - (128 - bits))
            }
        }
        UnaryOp::Ctz => {
            if value == 0 {
                u128::from(bits)
            } else {
                u128::from(value.trailing_zeros())
            }
        }
        UnaryOp::Popcnt => u128::from(value.count_ones()),
        UnaryOp::Bswap => value.swap_bytes() >> (128 - bits),
        UnaryOp::Bitrev => value.reverse_bits() >> (128 - bits),
        _ => return None,
    };
    Some(r & ty.mask())
}

pub fn eval_icmp(ty: Type, cond: IntCC, a: u128, b: u128) -> bool {
    let (x, y) = (sx(ty, a), sx(ty, b));
    match cond {
        IntCC::Eq => a == b,
        IntCC::Ne => a != b,
        IntCC::Slt => x < y,
        IntCC::Sle => x <= y,
        IntCC::Sgt => x > y,
        IntCC::Sge => x >= y,
        IntCC::Ult => a < b,
        IntCC::Ule => a <= b,
        IntCC::Ugt => a > b,
        IntCC::Uge => a >= b,
    }
}

pub fn icmp_extreme(ty: Type, cond: IntCC, a: Option<u128>, b: Option<u128>) -> Option<bool> {
    let (cond, k) = match (a, b) {
        (Some(x), Some(y)) => return Some(eval_icmp(ty, cond, x, y)),
        (None, Some(k)) => (cond, k & ty.mask()),
        (Some(k), None) => (swap_cond(cond), k & ty.mask()),
        (None, None) => return None,
    };
    let umax = ty.mask();
    let smax = umax >> 1;
    let smin = smax + 1;
    match cond {
        IntCC::Uge if k == 0 => Some(true),
        IntCC::Ult if k == 0 => Some(false),
        IntCC::Ule if k == umax => Some(true),
        IntCC::Ugt if k == umax => Some(false),
        IntCC::Sge if k == smin => Some(true),
        IntCC::Slt if k == smin => Some(false),
        IntCC::Sle if k == smax => Some(true),
        IntCC::Sgt if k == smax => Some(false),
        _ => None,
    }
}

fn eval_fcmp(ty: Type, cond: FloatCC, a: u64, b: u64) -> bool {
    let (x, y) = if ty == Type::F32 {
        (f64::from(f32::from_bits(a as u32)), f64::from(f32::from_bits(b as u32)))
    } else {
        (f64::from_bits(a), f64::from_bits(b))
    };
    let unordered = x.is_nan() || y.is_nan();
    match cond {
        FloatCC::Oeq => x == y,
        FloatCC::One => !unordered && x != y,
        FloatCC::Olt => x < y,
        FloatCC::Ole => x <= y,
        FloatCC::Ogt => x > y,
        FloatCC::Oge => x >= y,
        FloatCC::Ueq => unordered || x == y,
        FloatCC::Une => x != y,
        FloatCC::Ult => unordered || x < y,
        FloatCC::Ule => unordered || x <= y,
        FloatCC::Ugt => unordered || x > y,
        FloatCC::Uge => unordered || x >= y,
        FloatCC::Ord => !unordered,
        FloatCC::Uno => unordered,
    }
}

pub fn eval_overflow(ty: Type, op: OverflowOp, a: u128, b: u128) -> (u128, bool) {
    let bits = ty.bits();
    let mask = ty.mask();
    let (x, y) = (sx(ty, a), sx(ty, b));
    let min = if bits == 128 { i128::MIN } else { -(1i128 << (bits - 1)) };
    let max = if bits == 128 { i128::MAX } else { (1i128 << (bits - 1)) - 1 };
    match op {
        OverflowOp::Uadd => {
            let (r, carry) = a.overflowing_add(b);
            (r & mask, carry || r > mask)
        }
        OverflowOp::Usub => (a.wrapping_sub(b) & mask, b > a),
        OverflowOp::Umul => {
            let (lo, hi) = mul_wide(a, b);
            (lo & mask, hi != 0 || lo > mask)
        }
        OverflowOp::Sadd => {
            let (r, wrapped) = x.overflowing_add(y);
            (r as u128 & mask, wrapped || r < min || r > max)
        }
        OverflowOp::Ssub => {
            let (r, wrapped) = x.overflowing_sub(y);
            (r as u128 & mask, wrapped || r < min || r > max)
        }
        OverflowOp::Smul => {
            let (r, wrapped) = x.overflowing_mul(y);
            (r as u128 & mask, wrapped || r < min || r > max)
        }
    }
}

enum Folded {
    Int(u128),
    Float(u64),
}

enum ConstLoad {
    Int(u128),
    Float(u64),
    Func(nanorust_ir::FuncId),
    Data(nanorust_ir::DataId, i32),
}

fn eval_cast(op: CastOp, from: Type, to: Type, value: u128) -> Option<Folded> {
    let f32_of = |bits: u128| f32::from_bits(bits as u32);
    let f64_of = |bits: u128| f64::from_bits(bits as u64);
    let float_out = |bits: u64| -> Option<Folded> {
        let nan = if to == Type::F32 {
            f32::from_bits(bits as u32).is_nan()
        } else {
            f64::from_bits(bits).is_nan()
        };
        if nan { None } else { Some(Folded::Float(bits)) }
    };
    match op {
        CastOp::Zext => Some(Folded::Int(value)),
        CastOp::Sext => Some(Folded::Int(sx(from, value) as u128 & to.mask())),
        CastOp::Trunc => Some(Folded::Int(value & to.mask())),
        CastOp::Bitcast => {
            if to.is_float() {
                float_out(value as u64)
            } else {
                Some(Folded::Int(value & to.mask()))
            }
        }
        CastOp::Fpromote => {
            let x = f32_of(value);
            if x.is_nan() {
                return None;
            }
            float_out(f64::from(x).to_bits())
        }
        CastOp::Fdemote => {
            let x = f64_of(value);
            if x.is_nan() {
                return None;
            }
            float_out(u64::from((x as f32).to_bits()))
        }
        CastOp::FtoUSat | CastOp::FtoSSat => {
            let x = if from == Type::F32 {
                f64::from(f32_of(value))
            } else {
                f64_of(value)
            };
            let signed = op == CastOp::FtoSSat;
            let r: u128 = match (to.bits(), signed) {
                (8, false) => u128::from(x as u8),
                (16, false) => u128::from(x as u16),
                (32, false) => u128::from(x as u32),
                (64, false) => u128::from(x as u64),
                (128, false) => x as u128,
                (8, true) => (x as i8) as u128,
                (16, true) => (x as i16) as u128,
                (32, true) => (x as i32) as u128,
                (64, true) => (x as i64) as u128,
                _ => (x as i128) as u128,
            };
            Some(Folded::Int(r & to.mask()))
        }
        CastOp::UtoF | CastOp::StoF => {
            let signed = op == CastOp::StoF;
            if to == Type::F32 {
                let r = if signed { sx(from, value) as f32 } else { value as f32 };
                float_out(u64::from(r.to_bits()))
            } else {
                let r = if signed { sx(from, value) as f64 } else { value as f64 };
                float_out(r.to_bits())
            }
        }
    }
}

pub fn swap_cond(cond: IntCC) -> IntCC {
    match cond {
        IntCC::Eq => IntCC::Eq,
        IntCC::Ne => IntCC::Ne,
        IntCC::Slt => IntCC::Sgt,
        IntCC::Sle => IntCC::Sge,
        IntCC::Sgt => IntCC::Slt,
        IntCC::Sge => IntCC::Sle,
        IntCC::Ult => IntCC::Ugt,
        IntCC::Ule => IntCC::Uge,
        IntCC::Ugt => IntCC::Ult,
        IntCC::Uge => IntCC::Ule,
    }
}

pub fn invert_cond(cond: IntCC) -> IntCC {
    match cond {
        IntCC::Eq => IntCC::Ne,
        IntCC::Ne => IntCC::Eq,
        IntCC::Slt => IntCC::Sge,
        IntCC::Sle => IntCC::Sgt,
        IntCC::Sgt => IntCC::Sle,
        IntCC::Sge => IntCC::Slt,
        IntCC::Ult => IntCC::Uge,
        IntCC::Ule => IntCC::Ugt,
        IntCC::Ugt => IntCC::Ule,
        IntCC::Uge => IntCC::Ult,
    }
}

fn fconst_of(body: &Body, value: Value) -> Option<u64> {
    match def_data(body, value) {
        Some(InstData::Fconst { bits, .. }) => Some(bits),
        _ => None,
    }
}

fn is_commutative(op: BinaryOp) -> bool {
    matches!(
        op,
        BinaryOp::Iadd | BinaryOp::Imul | BinaryOp::Band | BinaryOp::Bor | BinaryOp::Bxor | BinaryOp::Umulhi | BinaryOp::Smulhi
    )
}

enum Action {
    Keep,
    Remove,
}

fn magic_unsigned(bits: u32, d: u64) -> (u64, u32, bool) {
    assert!(bits == 32 || bits == 64);
    assert!(d >= 3 && !d.is_power_of_two());
    let d128 = u128::from(d);
    let mask = (1u128 << bits) - 1;
    let two_wm1 = 1u128 << (bits - 1);
    let nc = mask - ((mask - d128 + 1) % d128);
    let mut p = bits - 1;
    let mut q1 = two_wm1 / nc;
    let mut r1 = two_wm1 - q1 * nc;
    let mut q2 = (two_wm1 - 1) / d128;
    let mut r2 = (two_wm1 - 1) - q2 * d128;
    let mut add = false;
    loop {
        p += 1;
        if r1 >= nc - r1 {
            q1 = (q1 << 1) + 1;
            r1 = (r1 << 1) - nc;
        } else {
            q1 <<= 1;
            r1 <<= 1;
        }
        if r2 + 1 >= d128 - r2 {
            if q2 >= two_wm1 - 1 {
                add = true;
            }
            q2 = (q2 << 1) + 1;
            r2 = (r2 << 1) + 1 - d128;
        } else {
            if q2 >= two_wm1 {
                add = true;
            }
            q2 <<= 1;
            r2 = (r2 << 1) + 1;
        }
        let delta = d128 - 1 - r2;
        if p >= bits && !(p < 2 * bits && (q1 < delta || (q1 == delta && r1 == 0))) {
            break;
        }
    }
    let m = ((q2 + 1) & mask) as u64;
    let m = if armed(Canary::OptMagicDivide) { m.wrapping_add(1) } else { m };
    let s = p - bits;
    assert!(!add || s >= 1);
    (m, s, add)
}

fn magic_signed(bits: u32, d: u64) -> (u64, u32, bool) {
    assert!(bits == 32 || bits == 64);
    let two_wm1 = 1u128 << (bits - 1);
    let d128 = u128::from(d);
    assert!(d128 >= 3 && d128 < two_wm1 && !d.is_power_of_two());
    let mask = (1u128 << bits) - 1;
    let anc = two_wm1 - 1 - (two_wm1 % d128);
    let mut p = bits - 1;
    let mut q1 = two_wm1 / anc;
    let mut r1 = two_wm1 - q1 * anc;
    let mut q2 = two_wm1 / d128;
    let mut r2 = two_wm1 - q2 * d128;
    loop {
        p += 1;
        q1 <<= 1;
        r1 <<= 1;
        if r1 >= anc {
            q1 += 1;
            r1 -= anc;
        }
        q2 <<= 1;
        r2 <<= 1;
        if r2 >= d128 {
            q2 += 1;
            r2 -= d128;
        }
        let delta = d128 - r2;
        if !(q1 < delta || (q1 == delta && r1 == 0)) {
            break;
        }
    }
    let m = ((q2 + 1) & mask) as u64;
    let s = p - bits;
    let add_x = u128::from(m) >= two_wm1;
    (m, s, add_x)
}

fn emit_udiv_magic(body: &mut Body, out: &mut Vec<Inst>, ty: Type, bits: u32, a: Value, d: u64) -> Value {
    let (m, s, add) = magic_unsigned(bits, d);
    let m_val = iconst(body, out, ty, u128::from(m));
    let t = crate::util::new_value(
        body,
        out,
        InstData::Binary {
            op: BinaryOp::Umulhi,
            args: [a, m_val],
        },
        ty,
    );
    if add {
        let diff = crate::util::new_value(
            body,
            out,
            InstData::Binary {
                op: BinaryOp::Isub,
                args: [a, t],
            },
            ty,
        );
        let one = iconst(body, out, ty, 1);
        let half = crate::util::new_value(
            body,
            out,
            InstData::Binary {
                op: BinaryOp::Ushr,
                args: [diff, one],
            },
            ty,
        );
        let sum = crate::util::new_value(
            body,
            out,
            InstData::Binary {
                op: BinaryOp::Iadd,
                args: [half, t],
            },
            ty,
        );
        if s > 1 {
            let sh = iconst(body, out, ty, u128::from(s - 1));
            crate::util::new_value(
                body,
                out,
                InstData::Binary {
                    op: BinaryOp::Ushr,
                    args: [sum, sh],
                },
                ty,
            )
        } else {
            sum
        }
    } else if s > 0 {
        let sh = iconst(body, out, ty, u128::from(s));
        crate::util::new_value(
            body,
            out,
            InstData::Binary {
                op: BinaryOp::Ushr,
                args: [t, sh],
            },
            ty,
        )
    } else {
        t
    }
}

fn emit_sdiv_const(body: &mut Body, out: &mut Vec<Inst>, ty: Type, bits: u32, a: Value, d: u64) -> Value {
    if d.is_power_of_two() {
        let k = d.trailing_zeros();
        let top = iconst(body, out, ty, u128::from(bits - 1));
        let sign = crate::util::new_value(
            body,
            out,
            InstData::Binary {
                op: BinaryOp::Sshr,
                args: [a, top],
            },
            ty,
        );
        let rsh = iconst(body, out, ty, u128::from(bits - k));
        let bias = crate::util::new_value(
            body,
            out,
            InstData::Binary {
                op: BinaryOp::Ushr,
                args: [sign, rsh],
            },
            ty,
        );
        let adj = crate::util::new_value(
            body,
            out,
            InstData::Binary {
                op: BinaryOp::Iadd,
                args: [a, bias],
            },
            ty,
        );
        let sk = iconst(body, out, ty, u128::from(k));
        return crate::util::new_value(
            body,
            out,
            InstData::Binary {
                op: BinaryOp::Sshr,
                args: [adj, sk],
            },
            ty,
        );
    }
    let (m, s, add_x) = magic_signed(bits, d);
    let m_val = iconst(body, out, ty, u128::from(m));
    let mut t = crate::util::new_value(
        body,
        out,
        InstData::Binary {
            op: BinaryOp::Smulhi,
            args: [a, m_val],
        },
        ty,
    );
    if add_x {
        t = crate::util::new_value(
            body,
            out,
            InstData::Binary {
                op: BinaryOp::Iadd,
                args: [t, a],
            },
            ty,
        );
    }
    if s > 0 {
        let sh = iconst(body, out, ty, u128::from(s));
        t = crate::util::new_value(
            body,
            out,
            InstData::Binary {
                op: BinaryOp::Sshr,
                args: [t, sh],
            },
            ty,
        );
    }
    let top = iconst(body, out, ty, u128::from(bits - 1));
    let sign = crate::util::new_value(
        body,
        out,
        InstData::Binary {
            op: BinaryOp::Ushr,
            args: [t, top],
        },
        ty,
    );
    crate::util::new_value(
        body,
        out,
        InstData::Binary {
            op: BinaryOp::Iadd,
            args: [t, sign],
        },
        ty,
    )
}

struct Folder<'a> {
    module: &'a Module,
    repl: PooledRepl,
    uses: Vec<u32>,
    changed: bool,
    cur_term: Option<Inst>,
    cur_block: nanorust_ir::Block,
}

thread_local! {
    static FOLD_SCRATCH: std::cell::RefCell<(Vec<Inst>, Vec<nanorust_ir::Block>, Vec<u32>)> =
        const { std::cell::RefCell::new((Vec::new(), Vec::new(), Vec::new())) };
}

pub fn run(module: &Module, body: &mut Body) -> bool {
    FOLD_SCRATCH.with(|cell| {
        let mut guard = cell.borrow_mut();
        let (scratch, rpo, uses_buf) = &mut *guard;
        uses_buf.clear();
        uses_buf.resize(body.values.len(), 0);
        for &b in &body.layout {
            for &inst in &body.blocks[b].insts {
                body.for_each_arg(inst, |v| {
                    let vi = body.resolve(v).index();
                    if vi < uses_buf.len() {
                        uses_buf[vi] = uses_buf[vi].saturating_add(1);
                    }
                });
            }
        }
        let mut folder = Folder {
            module,
            repl: borrow_repl(body),
            uses: std::mem::take(uses_buf),
            changed: false,
            cur_term: None,
            cur_block: body.entry(),
        };
        if body.layout.len() == 1 {
            let block = body.layout[0];
            folder.cur_block = block;
            let mut out = std::mem::take(&mut body.blocks[block].insts);
            scratch.clear();
            scratch.extend_from_slice(&out);
            folder.cur_term = scratch.last().copied();
            out.clear();
            for inst in scratch.iter().copied() {
                folder.repl.rewrite_inst(body, inst);
                match folder.simplify(body, inst, &mut out) {
                    Action::Keep => out.push(inst),
                    Action::Remove => folder.changed = true,
                }
            }
            body.blocks[block].insts = out;
            *uses_buf = folder.uses;
            return folder.changed;
        }
        crate::cfg::fill_rpo(body, rpo);
        for &block in rpo.iter() {
            folder.cur_block = block;
            let mut out = std::mem::take(&mut body.blocks[block].insts);
            scratch.clear();
            scratch.extend_from_slice(&out);
            folder.cur_term = scratch.last().copied();
            out.clear();
            for inst in scratch.iter().copied() {
                folder.repl.rewrite_inst(body, inst);
                match folder.simplify(body, inst, &mut out) {
                    Action::Keep => out.push(inst),
                    Action::Remove => folder.changed = true,
                }
            }
            body.blocks[block].insts = out;
        }
        folder.repl.apply(body);
        *uses_buf = folder.uses;
        folder.changed
    })
}

fn address_base(body: &Body, mut addr: Value, mut offset: i64) -> (Value, i64) {
    for _ in 0..ADDRESS_CHAIN_MAX {
        match def_data(body, addr) {
            Some(InstData::Binary { op: BinaryOp::Iadd, args }) => match iconst_of(body, args[1]) {
                Some(imm) => {
                    offset = offset.wrapping_add(Type::Ptr.sign_extend(imm) as i64);
                    addr = args[0];
                }
                None => break,
            },
            _ => break,
        }
    }
    (addr, offset)
}

fn fold_mem_addr_offset(body: &mut Body, out: &mut Vec<Inst>, base: Value, total: i64) -> Option<(Value, i32)> {
    let InstData::Binary {
        op: BinaryOp::Iadd,
        args: [a, b],
    } = def_data(body, base)?
    else {
        return None;
    };
    let base_ty = body.value_type(base);
    if !matches!(base_ty, Type::I64 | Type::Ptr) {
        return None;
    }
    for (side, other) in [(a, b), (b, a)] {
        let (inner_side, wrap_ptr) = match def_data(body, side) {
            Some(InstData::Cast {
                op: CastOp::Bitcast,
                to: Type::Ptr,
                arg,
            }) if body.value_type(arg) == Type::I64 => (arg, true),
            _ => (side, false),
        };
        if let Some(InstData::Binary {
            op: BinaryOp::Iadd,
            args: [inner, cval],
        }) = def_data(body, inner_side)
            && let Some(c) = iconst_of(body, cval)
            && c != 0
            && let Ok(new_off) = i32::try_from(total.wrapping_add(Type::Ptr.sign_extend(c) as i64))
        {
            let addend = if wrap_ptr {
                crate::util::new_value(
                    body,
                    out,
                    InstData::Cast {
                        op: CastOp::Bitcast,
                        to: Type::Ptr,
                        arg: inner,
                    },
                    Type::Ptr,
                )
            } else {
                inner
            };
            let new_addr = crate::util::new_value(
                body,
                out,
                InstData::Binary {
                    op: BinaryOp::Iadd,
                    args: [addend, other],
                },
                base_ty,
            );
            return Some((new_addr, new_off));
        }
        if let Some(InstData::Binary {
            op: BinaryOp::Ishl,
            args: [lhs, shval],
        }) = def_data(body, inner_side)
            && let Some(sh) = iconst_of(body, shval)
            && sh < 64
            && matches!(body.value_type(lhs), Type::I64 | Type::Ptr)
            && let Some(InstData::Binary {
                op: BinaryOp::Iadd,
                args: [idx, kval],
            }) = def_data(body, lhs)
            && let Some(k) = iconst_of(body, kval)
            && k != 0
        {
            let delta = (Type::Ptr.sign_extend(k) as i64).wrapping_shl(sh as u32);
            if let Ok(new_off) = i32::try_from(total.wrapping_add(delta)) {
                let scaled = crate::util::new_value(
                    body,
                    out,
                    InstData::Binary {
                        op: BinaryOp::Ishl,
                        args: [idx, shval],
                    },
                    body.value_type(inner_side),
                );
                let addend = if wrap_ptr {
                    crate::util::new_value(
                        body,
                        out,
                        InstData::Cast {
                            op: CastOp::Bitcast,
                            to: Type::Ptr,
                            arg: scaled,
                        },
                        Type::Ptr,
                    )
                } else {
                    scaled
                };
                let new_addr = crate::util::new_value(
                    body,
                    out,
                    InstData::Binary {
                        op: BinaryOp::Iadd,
                        args: [other, addend],
                    },
                    base_ty,
                );
                return Some((new_addr, new_off));
            }
        }
        if let Some(InstData::Binary {
            op: BinaryOp::Imul,
            args: [lhs, sval],
        }) = def_data(body, inner_side)
            && let Some(stride) = iconst_of(body, sval)
            && matches!(body.value_type(lhs), Type::I64 | Type::Ptr)
            && let Some(InstData::Binary {
                op: BinaryOp::Iadd,
                args: [idx, kval],
            }) = def_data(body, lhs)
            && let Some(k) = iconst_of(body, kval)
            && k != 0
        {
            let delta = (Type::Ptr.sign_extend(k) as i64).wrapping_mul(Type::Ptr.sign_extend(stride) as i64);
            if let Ok(new_off) = i32::try_from(total.wrapping_add(delta)) {
                let scaled = crate::util::new_value(
                    body,
                    out,
                    InstData::Binary {
                        op: BinaryOp::Imul,
                        args: [idx, sval],
                    },
                    body.value_type(inner_side),
                );
                let addend = if wrap_ptr {
                    crate::util::new_value(
                        body,
                        out,
                        InstData::Cast {
                            op: CastOp::Bitcast,
                            to: Type::Ptr,
                            arg: scaled,
                        },
                        Type::Ptr,
                    )
                } else {
                    scaled
                };
                let new_addr = crate::util::new_value(
                    body,
                    out,
                    InstData::Binary {
                        op: BinaryOp::Iadd,
                        args: [other, addend],
                    },
                    base_ty,
                );
                return Some((new_addr, new_off));
            }
        }
    }
    None
}

fn same_addr_depth(body: &Body, a: Value, b: Value, depth: u8) -> bool {
    if a == b {
        return true;
    }
    if depth == 0 {
        return false;
    }
    match (def_data(body, a), def_data(body, b)) {
        (Some(InstData::DataAddr { data: d1, offset: o1 }), Some(InstData::DataAddr { data: d2, offset: o2 })) => d1 == d2 && o1 == o2,
        (Some(InstData::StackAddr { slot: s1, offset: o1 }), Some(InstData::StackAddr { slot: s2, offset: o2 })) => s1 == s2 && o1 == o2,
        (
            Some(InstData::Binary {
                op: BinaryOp::Iadd,
                args: x,
            }),
            Some(InstData::Binary {
                op: BinaryOp::Iadd,
                args: y,
            }),
        ) => {
            (same_addr_depth(body, x[0], y[0], depth - 1) && same_addr_depth(body, x[1], y[1], depth - 1))
                || (same_addr_depth(body, x[0], y[1], depth - 1) && same_addr_depth(body, x[1], y[0], depth - 1))
        }
        _ => false,
    }
}

fn is_pure_no_mem(data: &InstData) -> bool {
    matches!(
        data,
        InstData::Iconst { .. }
            | InstData::Fconst { .. }
            | InstData::StackAddr { .. }
            | InstData::FuncAddr { .. }
            | InstData::DataAddr { .. }
            | InstData::Unary { .. }
            | InstData::Binary { .. }
            | InstData::Icmp { .. }
            | InstData::Fcmp { .. }
            | InstData::Select { .. }
            | InstData::Cast { .. }
            | InstData::Overflow { .. }
            | InstData::Splat { .. }
            | InstData::ExtractLane { .. }
            | InstData::InsertLane { .. }
            | InstData::Shuffle { .. }
            | InstData::Movemask { .. }
            | InstData::VectorReduce { .. }
            | InstData::Vector { .. }
            | InstData::VectorShift { .. }
            | InstData::X86 { .. }
            | InstData::Arm { .. }
    )
}

fn is_zero_vector(body: &Body, value: Value) -> bool {
    match def_data(body, value) {
        Some(InstData::Iconst { imm: 0, .. }) => true,
        Some(InstData::Splat { arg, .. }) => iconst_of(body, arg) == Some(0),
        Some(InstData::Vector {
            op: VectorOp::Xor,
            args: [a, b],
            ..
        }) => body.resolve(a) == body.resolve(b),
        _ => false,
    }
}

fn is_no_mem_write(data: &InstData) -> bool {
    is_pure_no_mem(data) || matches!(data, InstData::Load { flags, .. } if !flags.volatile)
}

impl Folder<'_> {
    fn replace(&mut self, body: &Body, inst: Inst, value: Value) -> Action {
        let result = body.inst_results(inst)[0];
        let r_uses = self.uses.get(result.index()).copied().unwrap_or(0);
        let v = body.resolve(value);
        if v.index() < self.uses.len() && r_uses > 1 {
            self.uses[v.index()] = self.uses[v.index()].saturating_add(r_uses - 1);
        }
        self.repl.set(result, value);
        Action::Remove
    }

    fn mutate(&mut self, body: &mut Body, inst: Inst, data: InstData) -> Action {
        body.insts[inst] = data;
        self.changed = true;
        Action::Keep
    }

    fn const_result(&mut self, body: &mut Body, inst: Inst, ty: Type, imm: u128) -> Action {
        let imm = imm & ty.mask();
        self.mutate(body, inst, InstData::Iconst { ty, imm })
    }

    fn simplify(&mut self, body: &mut Body, inst: Inst, out: &mut Vec<Inst>) -> Action {
        let data = body.insts[inst];
        match data {
            InstData::Unary { op, arg } => self.unary(body, inst, out, op, arg),
            InstData::Binary { op, args } => self.binary(body, inst, out, op, args),
            InstData::Icmp { cond, args } => self.icmp(body, inst, out, cond, args),
            InstData::Fcmp { cond, args } => {
                let ty = body.value_type(args[0]);
                match (fconst_of(body, args[0]), fconst_of(body, args[1])) {
                    (Some(a), Some(b)) => {
                        let r = eval_fcmp(ty, cond, a, b);
                        self.const_result(body, inst, Type::I8, u128::from(r))
                    }
                    _ => Action::Keep,
                }
            }
            InstData::Select { args } => {
                if args[1] == args[2] {
                    return self.replace(body, inst, args[1]);
                }
                let sel_ty = body.value_type(body.inst_results(inst)[0]);
                if sel_ty == Type::I8 && unsigned_bounds(body, args[0], 0).1 <= 1 {
                    if (args[1] == args[0] || iconst_of(body, args[1]) == Some(1)) && unsigned_bounds(body, args[2], 0).1 <= 1 {
                        return self.mutate(
                            body,
                            inst,
                            InstData::Binary {
                                op: BinaryOp::Bor,
                                args: [args[0], args[2]],
                            },
                        );
                    }
                    if (args[2] == args[0] || iconst_of(body, args[2]) == Some(0)) && unsigned_bounds(body, args[1], 0).1 <= 1 {
                        return self.mutate(
                            body,
                            inst,
                            InstData::Binary {
                                op: BinaryOp::Band,
                                args: [args[0], args[1]],
                            },
                        );
                    }
                }
                if let Some(InstData::Select { args: inner }) = def_data(body, args[1])
                    && inner[0] == args[0]
                {
                    return self.mutate(
                        body,
                        inst,
                        InstData::Select {
                            args: [args[0], inner[1], args[2]],
                        },
                    );
                }
                if let Some(InstData::Select { args: inner }) = def_data(body, args[2])
                    && inner[0] == args[0]
                {
                    return self.mutate(
                        body,
                        inst,
                        InstData::Select {
                            args: [args[0], args[1], inner[2]],
                        },
                    );
                }
                if let Some(InstData::Binary {
                    op: BinaryOp::Bxor,
                    args: bargs,
                }) = def_data(body, args[0])
                {
                    let inner_c = if iconst_of(body, bargs[1]) == Some(1) {
                        Some(bargs[0])
                    } else if iconst_of(body, bargs[0]) == Some(1) {
                        Some(bargs[1])
                    } else {
                        None
                    };
                    if let Some(ic) = inner_c
                        && body.value_type(ic) == Type::I8
                        && unsigned_bounds(body, ic, 0).1 <= 1
                    {
                        return self.mutate(
                            body,
                            inst,
                            InstData::Select {
                                args: [ic, args[2], args[1]],
                            },
                        );
                    }
                }
                if let Some(InstData::Icmp { cond: c0, args: a0 }) = def_data(body, args[0]) {
                    if let Some(InstData::Select { args: inner }) = def_data(body, args[1])
                        && let Some(InstData::Icmp { cond: c1, args: a1 }) = def_data(body, inner[0])
                        && ((a0 == a1 && c0 == invert_cond(c1)) || (a0[0] == a1[1] && a0[1] == a1[0] && c0 == invert_cond(swap_cond(c1))))
                    {
                        return self.mutate(
                            body,
                            inst,
                            InstData::Select {
                                args: [args[0], inner[2], args[2]],
                            },
                        );
                    }
                    if let Some(InstData::Select { args: inner }) = def_data(body, args[2])
                        && let Some(InstData::Icmp { cond: c1, args: a1 }) = def_data(body, inner[0])
                        && ((a0 == a1 && c0 == invert_cond(c1)) || (a0[0] == a1[1] && a0[1] == a1[0] && c0 == invert_cond(swap_cond(c1))))
                    {
                        return self.mutate(
                            body,
                            inst,
                            InstData::Select {
                                args: [args[0], args[1], inner[1]],
                            },
                        );
                    }
                }
                if let Some(InstData::Cast {
                    op: CastOp::Zext | CastOp::Sext,
                    arg: inner,
                    ..
                }) = def_data(body, args[0])
                {
                    return self.mutate(
                        body,
                        inst,
                        InstData::Select {
                            args: [inner, args[1], args[2]],
                        },
                    );
                }
                if args[0] == args[1] && iconst_of(body, args[2]) == Some(0) {
                    return self.replace(body, inst, args[1]);
                }
                if let Some(InstData::Icmp { cond, args: cmp }) = def_data(body, args[0])
                    && let Some(k) = iconst_of(body, cmp[1])
                {
                    if (cond == IntCC::Ne && args[1] == cmp[0] && iconst_of(body, args[2]) == Some(k))
                        || (cond == IntCC::Eq && iconst_of(body, args[1]) == Some(k) && args[2] == cmp[0])
                    {
                        return self.replace(body, inst, cmp[0]);
                    }
                    if cond == IntCC::Eq
                        && let Some(v) = iconst_of(body, args[1])
                        && eval_under_eq(body, args[2], cmp[0], k, 0) == Some(v)
                    {
                        return self.replace(body, inst, args[2]);
                    }
                    if cond == IntCC::Ne
                        && let Some(v) = iconst_of(body, args[2])
                        && eval_under_eq(body, args[1], cmp[0], k, 0) == Some(v)
                    {
                        return self.replace(body, inst, args[1]);
                    }
                    if cond == IntCC::Eq
                        && iconst_of(body, args[1]).is_none()
                        && let Some(val) = eval_under_eq(body, args[1], cmp[0], k, 0)
                    {
                        let ty = body.value_type(args[1]);
                        if ty.is_int() {
                            let folded = iconst(body, out, ty, val);
                            return self.mutate(
                                body,
                                inst,
                                InstData::Select {
                                    args: [args[0], folded, args[2]],
                                },
                            );
                        }
                    }
                    if cond == IntCC::Ne
                        && iconst_of(body, args[2]).is_none()
                        && let Some(val) = eval_under_eq(body, args[2], cmp[0], k, 0)
                    {
                        let ty = body.value_type(args[2]);
                        if ty.is_int() {
                            let folded = iconst(body, out, ty, val);
                            return self.mutate(
                                body,
                                inst,
                                InstData::Select {
                                    args: [args[0], args[1], folded],
                                },
                            );
                        }
                    }
                }
                let ty = body.value_type(args[1]);
                let is_flag = body.value_type(args[0]) == Type::I8 && unsigned_bounds(body, args[0], 0).1 <= 1;
                if is_flag && ty.is_int() && iconst_of(body, args[1]) == Some(1) && iconst_of(body, args[2]) == Some(0) {
                    if ty == Type::I8 {
                        return self.replace(body, inst, args[0]);
                    }
                    if ty != Type::Ptr {
                        return self.mutate(
                            body,
                            inst,
                            InstData::Cast {
                                op: CastOp::Zext,
                                to: ty,
                                arg: args[0],
                            },
                        );
                    }
                }
                if let Some(InstData::Icmp { cond, args: cmp }) = def_data(body, args[0])
                    && ty.is_int()
                    && iconst_of(body, args[1]) == Some(0)
                    && iconst_of(body, args[2]) == Some(1)
                {
                    let inv = invert_cond(cond);
                    if ty == Type::I8 {
                        return self.mutate(body, inst, InstData::Icmp { cond: inv, args: cmp });
                    }
                    if ty != Type::Ptr {
                        let flag = crate::util::new_value(body, out, InstData::Icmp { cond: inv, args: cmp }, Type::I8);
                        return self.mutate(
                            body,
                            inst,
                            InstData::Cast {
                                op: CastOp::Zext,
                                to: ty,
                                arg: flag,
                            },
                        );
                    }
                }
                if matches!(
                    def_data(body, args[0]),
                    Some(InstData::StackAddr { .. } | InstData::DataAddr { .. } | InstData::FuncAddr { .. })
                ) && !armed(Canary::FoldSelectKeepsAddressCondition)
                {
                    return self.replace(body, inst, args[1]);
                }
                if !armed(Canary::FoldKeepsEdgeDecidedSelect) {
                    let mut picked = args;
                    for (index, taken) in [(1, true), (2, false)] {
                        if let Some(InstData::Select { args: [pick, yes, no] }) = def_data(body, args[index])
                            && let Some(decided) = edge_decides(body, args[0], taken, pick)
                        {
                            picked[index] = if decided { yes } else { no };
                        }
                    }
                    if picked != args {
                        return self.mutate(body, inst, InstData::Select { args: picked });
                    }
                }
                match iconst_of(body, args[0]) {
                    Some(imm) => {
                        let picked = if imm != 0 { args[1] } else { args[2] };
                        self.replace(body, inst, picked)
                    }
                    None => Action::Keep,
                }
            }
            InstData::Cast { op, to, arg } => self.cast(body, inst, out, op, to, arg),
            InstData::Overflow { op, args } => self.overflow(body, inst, out, op, args),
            InstData::Load { ty, flags, offset, addr } => {
                let (base, total) = address_base(body, addr, i64::from(offset));
                if !flags.volatile
                    && let Some(folded) = self.const_load(body, ty, flags, base, total)
                {
                    return match folded {
                        ConstLoad::Int(imm) => self.const_result(body, inst, ty, imm),
                        ConstLoad::Float(bits) => self.mutate(body, inst, InstData::Fconst { ty, bits }),
                        ConstLoad::Func(func) => self.mutate(body, inst, InstData::FuncAddr { func }),
                        ConstLoad::Data(data, offset) => self.mutate(body, inst, InstData::DataAddr { data, offset }),
                    };
                }
                if base != addr
                    && let Ok(offset) = i32::try_from(total)
                {
                    return self.mutate(
                        body,
                        inst,
                        InstData::Load {
                            ty,
                            flags,
                            offset,
                            addr: base,
                        },
                    );
                }
                if let Some((new_addr, new_off)) = fold_mem_addr_offset(body, out, base, total) {
                    return self.mutate(
                        body,
                        inst,
                        InstData::Load {
                            ty,
                            flags,
                            offset: new_off,
                            addr: new_addr,
                        },
                    );
                }
                Action::Keep
            }
            InstData::Splat { lanes, arg } => {
                let lane_const = if lanes.is_float() {
                    fconst_of(body, arg).map(u128::from)
                } else {
                    iconst_of(body, arg)
                };
                if let Some(imm) = lane_const {
                    let lane_bits = lanes.lane_bits();
                    let lane_val = imm & lanes.lane().mask();
                    let mut out_val = 0u128;
                    for i in 0..lanes.count() {
                        out_val |= lane_val << (i * lane_bits);
                    }
                    return self.mutate(
                        body,
                        inst,
                        InstData::Iconst {
                            ty: Type::V128,
                            imm: out_val,
                        },
                    );
                }
                Action::Keep
            }
            InstData::Vector { op, lanes: _, args } => match op {
                VectorOp::And => {
                    let a = body.resolve(args[0]);
                    let b = body.resolve(args[1]);
                    if a == b {
                        return self.replace(body, inst, a);
                    }
                    if let Some(ia) = iconst_of(body, a) {
                        if ia == 0 {
                            return self.mutate(body, inst, InstData::Iconst { ty: Type::V128, imm: 0 });
                        }
                        if ia == u128::MAX {
                            return self.replace(body, inst, b);
                        }
                    }
                    if let Some(ib) = iconst_of(body, b) {
                        if ib == 0 {
                            return self.mutate(body, inst, InstData::Iconst { ty: Type::V128, imm: 0 });
                        }
                        if ib == u128::MAX {
                            return self.replace(body, inst, a);
                        }
                    }
                    if let Some(InstData::Vector {
                        op: VectorOp::And,
                        args: [x, y],
                        ..
                    }) = def_data(body, a)
                        && (body.resolve(x) == b || body.resolve(y) == b)
                    {
                        return self.replace(body, inst, a);
                    }
                    if let Some(InstData::Vector {
                        op: VectorOp::And,
                        args: [x, y],
                        ..
                    }) = def_data(body, b)
                        && (body.resolve(x) == a || body.resolve(y) == a)
                    {
                        return self.replace(body, inst, b);
                    }
                    Action::Keep
                }
                VectorOp::Or => {
                    let a = body.resolve(args[0]);
                    let b = body.resolve(args[1]);
                    if a == b {
                        return self.replace(body, inst, a);
                    }
                    if let Some(ia) = iconst_of(body, a) {
                        if ia == 0 {
                            return self.replace(body, inst, b);
                        }
                        if ia == u128::MAX {
                            return self.replace(body, inst, a);
                        }
                    }
                    if let Some(ib) = iconst_of(body, b) {
                        if ib == 0 {
                            return self.replace(body, inst, a);
                        }
                        if ib == u128::MAX {
                            return self.replace(body, inst, b);
                        }
                    }
                    if let Some(InstData::Vector {
                        op: VectorOp::Or,
                        args: [x, y],
                        ..
                    }) = def_data(body, a)
                        && (body.resolve(x) == b || body.resolve(y) == b)
                    {
                        return self.replace(body, inst, a);
                    }
                    if let Some(InstData::Vector {
                        op: VectorOp::Or,
                        args: [x, y],
                        ..
                    }) = def_data(body, b)
                        && (body.resolve(x) == a || body.resolve(y) == a)
                    {
                        return self.replace(body, inst, b);
                    }
                    match select_min_max(body, args) {
                        Some(data) => self.mutate(body, inst, data),
                        None => Action::Keep,
                    }
                }
                VectorOp::Xor => {
                    let a = body.resolve(args[0]);
                    let b = body.resolve(args[1]);
                    if a == b {
                        return self.mutate(body, inst, InstData::Iconst { ty: Type::V128, imm: 0 });
                    }
                    if iconst_of(body, a) == Some(0) {
                        return self.replace(body, inst, b);
                    }
                    if iconst_of(body, b) == Some(0) {
                        return self.replace(body, inst, a);
                    }
                    if let Some(InstData::Vector {
                        op: VectorOp::Xor,
                        args: [x, y],
                        ..
                    }) = def_data(body, a)
                    {
                        if body.resolve(x) == b {
                            return self.replace(body, inst, y);
                        }
                        if body.resolve(y) == b {
                            return self.replace(body, inst, x);
                        }
                    }
                    if let Some(InstData::Vector {
                        op: VectorOp::Xor,
                        args: [x, y],
                        ..
                    }) = def_data(body, b)
                    {
                        if body.resolve(x) == a {
                            return self.replace(body, inst, y);
                        }
                        if body.resolve(y) == a {
                            return self.replace(body, inst, x);
                        }
                    }
                    Action::Keep
                }
                _ => Action::Keep,
            },
            InstData::Movemask { lanes, arg } => {
                if let Some(InstData::Vector {
                    op: VectorOp::CmpGtS,
                    lanes: cmp_lanes,
                    args: [lhs, rhs],
                }) = def_data(body, arg)
                    && cmp_lanes == lanes
                    && is_zero_vector(body, lhs)
                {
                    return self.mutate(body, inst, InstData::Movemask { lanes, arg: rhs });
                }
                Action::Keep
            }
            InstData::VectorReduce { op, lanes, arg } => {
                let Some(mut bits) = const_vector(body, arg) else {
                    return Action::Keep;
                };
                if armed(Canary::FoldReduceSkipsLane) {
                    bits = lanes.set(bits, lanes.count() - 1, lanes.get(bits, 0));
                }
                self.const_result(body, inst, lanes.lane(), op.eval(lanes, bits))
            }
            InstData::ExtractLane { lanes, lane, arg } => {
                let Some(bits) = const_vector(body, arg) else {
                    return Action::Keep;
                };
                if lanes.is_float() {
                    return Action::Keep;
                }
                let lane = if armed(Canary::FoldConstLaneIgnoresIndex) {
                    0
                } else {
                    u32::from(lane)
                };
                self.const_result(body, inst, lanes.lane(), lanes.get(bits, lane))
            }
            InstData::InsertLane { lanes, lane, args }
                if !lanes.is_float() && const_vector(body, args[0]).is_some() && iconst_of(body, args[1]).is_some() =>
            {
                let bits = const_vector(body, args[0]).expect("checked");
                let value = iconst_of(body, args[1]).expect("checked");
                let lane = if armed(Canary::FoldConstLaneIgnoresIndex) {
                    0
                } else {
                    u32::from(lane)
                };
                self.const_result(body, inst, Type::V128, lanes.set(bits, lane, value))
            }
            InstData::InsertLane { lanes, lane, args }
                if def_data(body, args[1]) == Some(InstData::ExtractLane { lanes, lane, arg: args[0] }) =>
            {
                self.replace(body, inst, args[0])
            }
            InstData::InsertLane { lanes, lane, args }
                if iconst_of(body, args[0]).is_some()
                    && (if lanes.is_float() {
                        fconst_of(body, args[1]).is_some()
                    } else {
                        iconst_of(body, args[1]).is_some()
                    }) =>
            {
                let base = iconst_of(body, args[0]).expect("checked");
                let lane_raw = if lanes.is_float() {
                    u128::from(fconst_of(body, args[1]).expect("checked"))
                } else {
                    iconst_of(body, args[1]).expect("checked")
                };
                let lane_bits = lanes.lane_bits();
                let lane_mask = lanes.lane().mask();
                let shift = u32::from(lane) * lane_bits;
                let updated = (base & !(lane_mask << shift)) | ((lane_raw & lane_mask) << shift);
                self.mutate(
                    body,
                    inst,
                    InstData::Iconst {
                        ty: Type::V128,
                        imm: updated,
                    },
                )
            }
            InstData::InsertLane {
                lanes: Lanes::I64x2,
                lane: 1,
                args,
            } => {
                if let Some(InstData::Splat {
                    lanes: Lanes::I64x2,
                    arg: lo,
                }) = def_data(body, args[0])
                    && let Some(InstData::ExtractLane {
                        lanes: Lanes::I64x2,
                        lane: 0,
                        arg: whole,
                    }) = def_data(body, lo)
                    && def_data(body, args[1])
                        == Some(InstData::ExtractLane {
                            lanes: Lanes::I64x2,
                            lane: 1,
                            arg: whole,
                        })
                {
                    return self.replace(body, inst, whole);
                }
                if let Some(InstData::Splat {
                    lanes: Lanes::I64x2,
                    arg: lo,
                }) = def_data(body, args[0])
                    && let nanorust_ir::ValueDef::Result(lo_inst, 0) = body.values[lo].def
                    && let nanorust_ir::ValueDef::Result(hi_inst, 0) = body.values[args[1]].def
                    && let InstData::Load {
                        ty: Type::I64,
                        flags: f1,
                        offset: off1,
                        addr: addr1,
                    } = body.insts[lo_inst]
                    && let InstData::Load {
                        ty: Type::I64,
                        flags: f2,
                        offset: off2,
                        addr: addr2,
                    } = body.insts[hi_inst]
                    && !f1.volatile
                    && !f2.volatile
                {
                    let (b1, o1) = address_base(body, addr1, i64::from(off1));
                    let (b2, o2) = address_base(body, addr2, i64::from(off2));
                    if o2 == o1.wrapping_add(8) && same_addr_depth(body, b1, b2, 4) {
                        let mut seen_lo = false;
                        let mut seen_hi = false;
                        let mut safe = true;
                        for &prev in out.iter().rev() {
                            if prev == lo_inst {
                                seen_lo = true;
                            }
                            if prev == hi_inst {
                                seen_hi = true;
                            }
                            if seen_lo && seen_hi {
                                break;
                            }
                            if !is_no_mem_write(&body.insts[prev]) {
                                safe = false;
                                break;
                            }
                        }
                        if safe && seen_lo && seen_hi {
                            return self.mutate(
                                body,
                                inst,
                                InstData::Load {
                                    ty: Type::V128,
                                    flags: MemFlags::aligned(1),
                                    offset: off1,
                                    addr: addr1,
                                },
                            );
                        }
                    }
                }
                Action::Keep
            }
            InstData::Store { flags, offset, args } => {
                if !flags.volatile
                    && let Some(InstData::ExtractLane {
                        lanes: Lanes::I64x2,
                        lane: lane2,
                        arg: vec2,
                    }) = def_data(body, args[0])
                    && (lane2 == 0 || lane2 == 1)
                {
                    let (b2, o2) = address_base(body, args[1], i64::from(offset));
                    for idx in (0..out.len()).rev() {
                        let prev = out[idx];
                        let pdata = body.insts[prev];
                        if is_pure_no_mem(&pdata) {
                            continue;
                        }
                        if let InstData::Store {
                            flags: f1,
                            offset: off1,
                            args: a1,
                        } = pdata
                            && !f1.volatile
                            && let Some(InstData::ExtractLane {
                                lanes: Lanes::I64x2,
                                lane: lane1,
                                arg: vec1,
                            }) = def_data(body, a1[0])
                            && vec1 == vec2
                            && lane1 != lane2
                            && (lane1 == 0 || lane1 == 1)
                        {
                            let (b1, o1) = address_base(body, a1[1], i64::from(off1));
                            let contiguous = if lane1 == 0 {
                                o2 == o1.wrapping_add(8)
                            } else {
                                o1 == o2.wrapping_add(8)
                            };
                            if contiguous && same_addr_depth(body, b1, b2, 4) {
                                let (store_addr, store_off) = if lane1 == 0 { (a1[1], off1) } else { (args[1], offset) };
                                out.remove(idx);
                                return self.mutate(
                                    body,
                                    inst,
                                    InstData::Store {
                                        flags: MemFlags::aligned(1),
                                        offset: store_off,
                                        args: [vec2, store_addr],
                                    },
                                );
                            }
                        }
                        break;
                    }
                }
                let (base, total) = address_base(body, args[1], i64::from(offset));
                if base != args[1]
                    && let Ok(offset) = i32::try_from(total)
                {
                    return self.mutate(
                        body,
                        inst,
                        InstData::Store {
                            flags,
                            offset,
                            args: [args[0], base],
                        },
                    );
                }
                if let Some((new_addr, new_off)) = fold_mem_addr_offset(body, out, base, total) {
                    return self.mutate(
                        body,
                        inst,
                        InstData::Store {
                            flags,
                            offset: new_off,
                            args: [args[0], new_addr],
                        },
                    );
                }
                Action::Keep
            }
            InstData::Memcpy { args } | InstData::Memmove { args } | InstData::Memset { args } => {
                if iconst_of(body, args[2]) == Some(0) {
                    return Action::Remove;
                }
                Action::Keep
            }
            InstData::Call { callee, args } => {
                if let Some((func, rest)) = self.devirtualize(body, callee, args) {
                    return self.mutate(body, inst, InstData::Call { callee: func, args: rest });
                }
                Action::Keep
            }
            InstData::TailCall { callee, args } => {
                if let Some((func, rest)) = self.devirtualize(body, callee, args) {
                    return self.mutate(body, inst, InstData::TailCall { callee: func, args: rest });
                }
                Action::Keep
            }
            InstData::Invoke {
                callee,
                args,
                normal,
                cleanup,
            } => {
                if let Some((func, rest)) = self.devirtualize(body, callee, args) {
                    return self.mutate(
                        body,
                        inst,
                        InstData::Invoke {
                            callee: func,
                            args: rest,
                            normal,
                            cleanup,
                        },
                    );
                }
                Action::Keep
            }
            InstData::Brif {
                cond,
                then_dest,
                else_dest,
            } => self.brif(body, inst, out, cond, then_dest, else_dest),
            InstData::Switch { arg, table } => {
                if let Some(InstData::Select { args: picks }) = def_data(body, arg)
                    && let (Some(a), Some(b)) = (iconst_of(body, picks[1]), iconst_of(body, picks[2]))
                {
                    let data = &body.jump_tables[table];
                    let target = |key: u128| match data.cases.binary_search_by_key(&key, |case| case.0) {
                        Ok(index) => data.cases[index].1,
                        Err(_) => data.default,
                    };
                    let (ta, tb) = (body.block_call(target(a)), body.block_call(target(b)));
                    let (ta_args, tb_args) = (body.list(ta.args).to_vec(), body.list(tb.args).to_vec());
                    let then_dest = body.make_block_call(ta.block, &ta_args);
                    let else_dest = body.make_block_call(tb.block, &tb_args);
                    return self.mutate(
                        body,
                        inst,
                        InstData::Brif {
                            cond: picks[0],
                            then_dest,
                            else_dest,
                        },
                    );
                }
                let default_block = body.block_call(body.jump_tables[table].default).block;
                let default_dead = unreachable_only(body, default_block);
                if default_dead && !body.jump_tables[table].cases.is_empty() {
                    let data = &mut body.jump_tables[table];
                    let (last_key, last_call) = data.cases.pop().expect("non-empty");
                    data.default = last_call;
                    let _ = last_key;
                    self.changed = true;
                    if data.cases.len() == 1 && data.cases[0].0 == 0 {
                        let (case_call, default_call) = (data.cases[0].1, data.default);
                        return self.mutate(
                            body,
                            inst,
                            InstData::Brif {
                                cond: arg,
                                then_dest: default_call,
                                else_dest: case_call,
                            },
                        );
                    }
                }
                let data = &body.jump_tables[table];
                let dest = match iconst_of(body, arg) {
                    Some(key) => match data.cases.binary_search_by_key(&key, |case| case.0) {
                        Ok(index) => Some(data.cases[index].1),
                        Err(_) => Some(data.default),
                    },
                    None if data.cases.is_empty() => Some(data.default),
                    None => None,
                };
                match dest {
                    Some(dest) => self.mutate(body, inst, InstData::Jump { dest }),
                    None => Action::Keep,
                }
            }
            _ => Action::Keep,
        }
    }

    fn devirtualize(
        &self,
        body: &mut Body,
        callee: nanorust_ir::Callee,
        args: nanorust_ir::ValueList,
    ) -> Option<(nanorust_ir::Callee, nanorust_ir::ValueList)> {
        let nanorust_ir::Callee::Indirect(sig) = callee else { return None };
        let list = body.list(args);
        let target = *list.first()?;
        let Some(InstData::FuncAddr { func }) = def_data(body, target) else {
            return None;
        };
        if !sigs_abi_compat(&self.module.func(func).sig, self.module.sig(sig)) {
            return None;
        }
        let rest: Vec<Value> = list[1..].to_vec();
        let rest = body.make_list(&rest);
        Some((nanorust_ir::Callee::Direct(func), rest))
    }

    fn const_load(&self, body: &Body, ty: Type, flags: MemFlags, base: Value, offset: i64) -> Option<ConstLoad> {
        let Some(InstData::DataAddr { data, offset: data_offset }) = def_data(body, base) else {
            return None;
        };
        let data = self.module.resolve_data_alias(data);
        let object = self.module.data(data);
        if object.mutable || object.tls {
            return None;
        }
        let start = offset.checked_add(i64::from(data_offset))?;
        let size = i64::from(ty.bytes());
        if start < 0 || start % i64::from(flags.align()) != 0 || object.align < flags.align() {
            return None;
        }
        let start = start as u64;
        let end = start + size as u64;
        let bytes: Vec<u8> = match object.init.as_ref()? {
            DataInit::Zeros(len) => {
                if end > *len {
                    return None;
                }
                vec![0; size as usize]
            }
            DataInit::Bytes { bytes, relocs } => {
                if end > bytes.len() as u64 {
                    return None;
                }
                let mut hit: Option<&nanorust_ir::Reloc> = None;
                for reloc in relocs {
                    let reloc_start = u64::from(reloc.offset);
                    if reloc_start < end && start < reloc_start + 8 {
                        if hit.is_some() {
                            return None;
                        }
                        hit = Some(reloc);
                    }
                }
                if let Some(reloc) = hit {
                    if ty != Type::Ptr || size != 8 || u64::from(reloc.offset) != start || bytes[start as usize..end as usize] != [0u8; 8] {
                        return None;
                    }
                    return match reloc.target {
                        nanorust_ir::SymbolRef::Func(func) if reloc.addend == 0 => Some(ConstLoad::Func(func)),
                        nanorust_ir::SymbolRef::Data(target) if !self.module.data(target).tls => {
                            let addend = i32::try_from(reloc.addend).ok()?;
                            Some(ConstLoad::Data(target, addend))
                        }
                        _ => None,
                    };
                }
                bytes[start as usize..end as usize].to_vec()
            }
            DataInit::Alias(_) => return None,
        };
        let mut buffer = [0u8; 16];
        buffer[..bytes.len()].copy_from_slice(&bytes);
        let value = u128::from_le_bytes(buffer);
        if ty.is_float() {
            let nan = if ty == Type::F32 {
                f32::from_bits(value as u32).is_nan()
            } else {
                f64::from_bits(value as u64).is_nan()
            };
            if nan {
                return None;
            }
            return Some(ConstLoad::Float(value as u64));
        }
        Some(ConstLoad::Int(value))
    }

    fn unary(&mut self, body: &mut Body, inst: Inst, _out: &mut [Inst], op: UnaryOp, arg: Value) -> Action {
        let ty = body.value_type(arg);
        if op.is_float() {
            if let Some(bits) = fconst_of(body, arg) {
                let folded = match (op, ty) {
                    (UnaryOp::Fneg, Type::F32) => Some(u64::from((-f32::from_bits(bits as u32)).to_bits())),
                    (UnaryOp::Fneg, _) => Some((-f64::from_bits(bits)).to_bits()),
                    (UnaryOp::Fabs, Type::F32) => Some(u64::from(f32::from_bits(bits as u32).abs().to_bits())),
                    (UnaryOp::Fabs, _) => Some(f64::from_bits(bits).abs().to_bits()),
                    _ => None,
                };
                let nan = if ty == Type::F32 {
                    f32::from_bits(bits as u32).is_nan()
                } else {
                    f64::from_bits(bits).is_nan()
                };
                if let Some(bits) = folded
                    && !nan
                {
                    return self.mutate(body, inst, InstData::Fconst { ty, bits });
                }
            }
            return Action::Keep;
        }
        if let Some(imm) = iconst_of(body, arg)
            && let Some(r) = eval_unary(ty, op, imm)
        {
            return self.const_result(body, inst, ty, r);
        }
        if let Some(InstData::Unary { op: inner, arg: inner_arg }) = def_data(body, arg)
            && inner == op
            && matches!(op, UnaryOp::Bnot | UnaryOp::Ineg | UnaryOp::Bswap | UnaryOp::Bitrev)
        {
            return self.replace(body, inst, inner_arg);
        }
        if op == UnaryOp::Bswap
            && let Some(InstData::Binary {
                op: BinaryOp::Ishl,
                args: [shifted, amount],
            }) = def_data(body, arg)
            && iconst_of(body, amount).map(|imm| imm & body.value_type(amount).mask()) == Some(u128::from(ty.bits() - 8))
            && let Some(InstData::Cast {
                op: CastOp::Zext,
                arg: byte,
                ..
            }) = def_data(body, shifted)
            && body.value_type(byte) == Type::I8
        {
            return self.replace(body, inst, shifted);
        }
        Action::Keep
    }

    fn binary(&mut self, body: &mut Body, inst: Inst, out: &mut Vec<Inst>, op: BinaryOp, args: [Value; 2]) -> Action {
        let ty = body.value_type(args[0]);
        if op.is_float() {
            if let (Some(a), Some(b)) = (fconst_of(body, args[0]), fconst_of(body, args[1]))
                && let Some(bits) = eval_float_binary(ty, op, a, b)
            {
                return self.mutate(body, inst, InstData::Fconst { ty, bits });
            }
            return Action::Keep;
        }
        let amount_ty = body.value_type(args[1]);
        let (mut a, mut b) = (args[0], args[1]);
        let (mut ca, mut cb) = (iconst_of(body, a), iconst_of(body, b));
        if let (Some(x), Some(y)) = (ca, cb) {
            if let Some(r) = eval_binary(ty, amount_ty, op, x, y) {
                let r = if armed(Canary::OptFold) { r ^ 1 } else { r };
                return self.const_result(body, inst, ty, r);
            }
            return Action::Keep;
        }
        if is_commutative(op) && ca.is_some() {
            std::mem::swap(&mut a, &mut b);
            std::mem::swap(&mut ca, &mut cb);
            body.insts[inst] = InstData::Binary { op, args: [a, b] };
            self.changed = true;
        }
        if matches!(ty, Type::I32 | Type::I64)
            && let Some(select) = mask_select(body, out, op, ty, a, b)
        {
            return self.mutate(body, inst, select);
        }
        let mask = ty.mask();
        let bits = ty.bits();
        if a == b {
            match op {
                BinaryOp::Isub | BinaryOp::Bxor => return self.const_result(body, inst, ty, 0),
                BinaryOp::Band | BinaryOp::Bor => return self.replace(body, inst, a),
                _ => {}
            }
        }
        if ca == Some(0)
            && matches!(
                op,
                BinaryOp::Ishl | BinaryOp::Ushr | BinaryOp::Sshr | BinaryOp::Rotl | BinaryOp::Rotr
            )
        {
            return self.const_result(body, inst, ty, 0);
        }
        if ca == Some(mask) && matches!(op, BinaryOp::Sshr | BinaryOp::Rotl | BinaryOp::Rotr) {
            return self.const_result(body, inst, ty, mask);
        }
        if op == BinaryOp::Isub && cb.is_none() {
            let (base_a, ka) = add_parts(body, a);
            let (base_b, kb) = add_parts(body, b);
            if base_a == base_b {
                return self.const_result(body, inst, ty, ka.wrapping_sub(kb) & mask);
            }
            if let Some(InstData::Binary {
                op: BinaryOp::Iadd,
                args: inner,
            }) = def_data(body, a)
            {
                if inner[1] == b {
                    return self.replace(body, inst, inner[0]);
                }
                if inner[0] == b {
                    return self.replace(body, inst, inner[1]);
                }
            }
            if let Some(InstData::Binary {
                op: BinaryOp::Band,
                args: inner,
            }) = def_data(body, b)
            {
                let other = if inner[0] == a {
                    Some(inner[1])
                } else if inner[1] == a {
                    Some(inner[0])
                } else {
                    None
                };
                if let Some(mask_val) = other
                    && let Some(c) = iconst_of(body, mask_val)
                {
                    let inv = (!c) & mask;
                    let cval = crate::util::new_value(body, out, InstData::Iconst { ty, imm: inv }, ty);
                    return self.mutate(
                        body,
                        inst,
                        InstData::Binary {
                            op: BinaryOp::Band,
                            args: [a, cval],
                        },
                    );
                }
            }
        }
        if op == BinaryOp::Iadd && cb.is_none() {
            for (x, y) in [(a, b), (b, a)] {
                if let Some(InstData::Binary {
                    op: BinaryOp::Isub,
                    args: inner,
                }) = def_data(body, y)
                    && inner[1] == x
                {
                    return self.replace(body, inst, inner[0]);
                }
            }
        }
        if cb.is_none() {
            match op {
                BinaryOp::Iadd => {
                    if let (
                        Some(InstData::Binary {
                            op: BinaryOp::Iadd,
                            args: aa,
                        }),
                        Some(InstData::Binary {
                            op: BinaryOp::Iadd,
                            args: bb,
                        }),
                    ) = (def_data(body, a), def_data(body, b))
                        && let (Some(c1), Some(c2)) = (iconst_of(body, aa[1]), iconst_of(body, bb[1]))
                    {
                        let sum = c1.wrapping_add(c2) & ty.mask();
                        if sum == 0 {
                            return self.mutate(
                                body,
                                inst,
                                InstData::Binary {
                                    op: BinaryOp::Iadd,
                                    args: [aa[0], bb[0]],
                                },
                            );
                        }
                        let xy = crate::util::new_value(
                            body,
                            out,
                            InstData::Binary {
                                op: BinaryOp::Iadd,
                                args: [aa[0], bb[0]],
                            },
                            ty,
                        );
                        let cval = crate::util::new_value(body, out, InstData::Iconst { ty, imm: sum }, ty);
                        return self.mutate(
                            body,
                            inst,
                            InstData::Binary {
                                op: BinaryOp::Iadd,
                                args: [xy, cval],
                            },
                        );
                    }
                }
                BinaryOp::Bor | BinaryOp::Bxor => {
                    if op == BinaryOp::Bor
                        && ty == Type::I8
                        && let Some(folded) = fold_overflow_bound(body, out, op, a, b).or_else(|| fold_bitfield_checks(body, out, op, a, b))
                    {
                        return match folded {
                            Ok(data) => self.mutate(body, inst, data),
                            Err(c) => self.const_result(body, inst, Type::I8, c),
                        };
                    }
                    if op == BinaryOp::Bor {
                        if let Some(InstData::Binary {
                            op: BinaryOp::Bor,
                            args: aa,
                        }) = def_data(body, a)
                            && (aa[0] == b || aa[1] == b)
                        {
                            return self.replace(body, inst, a);
                        }
                        if let Some(InstData::Binary {
                            op: BinaryOp::Bor,
                            args: bb,
                        }) = def_data(body, b)
                            && (bb[0] == a || bb[1] == a)
                        {
                            return self.replace(body, inst, b);
                        }
                        if let Some(InstData::Binary {
                            op: BinaryOp::Band,
                            args: aa,
                        }) = def_data(body, a)
                            && (aa[0] == b || aa[1] == b)
                        {
                            return self.replace(body, inst, b);
                        }
                        if let Some(InstData::Binary {
                            op: BinaryOp::Band,
                            args: bb,
                        }) = def_data(body, b)
                            && (bb[0] == a || bb[1] == a)
                        {
                            return self.replace(body, inst, a);
                        }
                    } else {
                        if let Some(InstData::Binary {
                            op: BinaryOp::Bxor,
                            args: aa,
                        }) = def_data(body, a)
                        {
                            if aa[1] == b {
                                return self.replace(body, inst, aa[0]);
                            }
                            if aa[0] == b {
                                return self.replace(body, inst, aa[1]);
                            }
                        }
                        if let Some(InstData::Binary {
                            op: BinaryOp::Bxor,
                            args: bb,
                        }) = def_data(body, b)
                        {
                            if bb[1] == a {
                                return self.replace(body, inst, bb[0]);
                            }
                            if bb[0] == a {
                                return self.replace(body, inst, bb[1]);
                            }
                        }
                    }
                    if let (
                        Some(InstData::Binary {
                            op: BinaryOp::Band,
                            args: aa,
                        }),
                        Some(InstData::Binary {
                            op: BinaryOp::Band,
                            args: bb,
                        }),
                    ) = (def_data(body, a), def_data(body, b))
                    {
                        let shared = if aa[1] == bb[1] {
                            Some((aa[0], bb[0], aa[1]))
                        } else if aa[1] == bb[0] {
                            Some((aa[0], bb[1], aa[1]))
                        } else if aa[0] == bb[1] {
                            Some((aa[1], bb[0], aa[0]))
                        } else if aa[0] == bb[0] {
                            Some((aa[1], bb[1], aa[0]))
                        } else {
                            None
                        };
                        if let Some((x, y, m)) = shared {
                            let combined = crate::util::new_value(body, out, InstData::Binary { op, args: [x, y] }, ty);
                            return self.mutate(
                                body,
                                inst,
                                InstData::Binary {
                                    op: BinaryOp::Band,
                                    args: [combined, m],
                                },
                            );
                        }
                    }
                }
                BinaryOp::Band => {
                    if ty == Type::I8
                        && let Some(folded) = fold_overflow_bound(body, out, op, a, b)
                            .or_else(|| fold_bitfield_checks(body, out, op, a, b))
                            .or_else(|| fold_unsigned_range_band(body, out, a, b))
                    {
                        return match folded {
                            Ok(data) => self.mutate(body, inst, data),
                            Err(c) => self.const_result(body, inst, Type::I8, c),
                        };
                    }
                    if let Some(InstData::Binary {
                        op: BinaryOp::Band,
                        args: aa,
                    }) = def_data(body, a)
                        && (aa[0] == b || aa[1] == b)
                    {
                        return self.replace(body, inst, a);
                    }
                    if let Some(InstData::Binary {
                        op: BinaryOp::Band,
                        args: bb,
                    }) = def_data(body, b)
                        && (bb[0] == a || bb[1] == a)
                    {
                        return self.replace(body, inst, b);
                    }
                    if let Some(InstData::Binary {
                        op: BinaryOp::Bor,
                        args: aa,
                    }) = def_data(body, a)
                        && (aa[0] == b || aa[1] == b)
                    {
                        return self.replace(body, inst, b);
                    }
                    if let Some(InstData::Binary {
                        op: BinaryOp::Bor,
                        args: bb,
                    }) = def_data(body, b)
                        && (bb[0] == a || bb[1] == a)
                    {
                        return self.replace(body, inst, a);
                    }
                    if let (
                        Some(InstData::Binary {
                            op: BinaryOp::Bor,
                            args: aa,
                        }),
                        Some(InstData::Binary {
                            op: BinaryOp::Bor,
                            args: bb,
                        }),
                    ) = (def_data(body, a), def_data(body, b))
                    {
                        let shared = if aa[1] == bb[1] {
                            Some((aa[0], bb[0], aa[1]))
                        } else if aa[1] == bb[0] {
                            Some((aa[0], bb[1], aa[1]))
                        } else if aa[0] == bb[1] {
                            Some((aa[1], bb[0], aa[0]))
                        } else if aa[0] == bb[0] {
                            Some((aa[1], bb[1], aa[0]))
                        } else {
                            None
                        };
                        if let Some((x, y, m)) = shared {
                            let combined = crate::util::new_value(
                                body,
                                out,
                                InstData::Binary {
                                    op: BinaryOp::Band,
                                    args: [x, y],
                                },
                                ty,
                            );
                            return self.mutate(
                                body,
                                inst,
                                InstData::Binary {
                                    op: BinaryOp::Bor,
                                    args: [combined, m],
                                },
                            );
                        }
                    }
                }
                _ => {}
            }
        }
        if matches!(op, BinaryOp::Bor | BinaryOp::Iadd)
            && cb.is_none()
            && matches!(ty, Type::I32 | Type::I64)
            && let (Some(InstData::Binary { op: op_a, args: args_a }), Some(InstData::Binary { op: op_b, args: args_b })) =
                (def_data(body, a), def_data(body, b))
            && args_a[0] == args_b[0]
        {
            let pair = match (op_a, op_b) {
                (BinaryOp::Ushr, BinaryOp::Ishl) => Some((args_a[1], args_b[1])),
                (BinaryOp::Ishl, BinaryOp::Ushr) => Some((args_b[1], args_a[1])),
                _ => None,
            };
            if let Some((r_val, l_val)) = pair
                && let (Some(rk), Some(lk)) = (iconst_of(body, r_val), iconst_of(body, l_val))
            {
                let r_amt = (rk & body.value_type(r_val).mask()) % u128::from(bits);
                let l_amt = (lk & body.value_type(l_val).mask()) % u128::from(bits);
                if r_amt > 0 && l_amt > 0 && r_amt + l_amt == u128::from(bits) {
                    let k = iconst(body, out, ty, r_amt);
                    return self.mutate(
                        body,
                        inst,
                        InstData::Binary {
                            op: BinaryOp::Rotr,
                            args: [args_a[0], k],
                        },
                    );
                }
            }
        }
        let Some(c) = cb else { return Action::Keep };
        if op.is_shift() {
            let amount = (c & amount_ty.mask()) % u128::from(bits);
            if amount == 0 {
                return self.replace(body, inst, a);
            }
            if matches!(op, BinaryOp::Ishl | BinaryOp::Ushr | BinaryOp::Sshr)
                && let Some(InstData::Binary {
                    op: inner_op,
                    args: inner_args,
                }) = def_data(body, a)
                && inner_op == op
                && let Some(c2) = iconst_of(body, inner_args[1])
            {
                let inner_amt_ty = body.value_type(inner_args[1]);
                let amount2 = (c2 & inner_amt_ty.mask()) % u128::from(bits);
                let total = amount + amount2;
                if total < u128::from(bits) {
                    let k = iconst(body, out, amount_ty, total);
                    return self.mutate(
                        body,
                        inst,
                        InstData::Binary {
                            op,
                            args: [inner_args[0], k],
                        },
                    );
                } else if matches!(op, BinaryOp::Ishl | BinaryOp::Ushr) {
                    return self.const_result(body, inst, ty, 0);
                }
            }
            if op == BinaryOp::Ishl {
                let inner_a = match def_data(body, a) {
                    Some(InstData::Cast {
                        op: CastOp::Bitcast, arg, ..
                    }) if body.value_type(arg).bytes() == ty.bytes() => Some(arg),
                    _ => None,
                };
                if let Some(bc_arg) = inner_a
                    && let Some(InstData::Binary {
                        op: BinaryOp::Ishl,
                        args: inner_args,
                    }) = def_data(body, bc_arg)
                    && let Some(c2) = iconst_of(body, inner_args[1])
                {
                    let inner_amt_ty = body.value_type(inner_args[1]);
                    let amount2 = (c2 & inner_amt_ty.mask()) % u128::from(bits);
                    let total = amount + amount2;
                    if total < u128::from(bits) {
                        let base_v = if body.value_type(inner_args[0]) == ty {
                            inner_args[0]
                        } else {
                            let cast_i = body.make_inst(
                                InstData::Cast {
                                    op: CastOp::Bitcast,
                                    to: ty,
                                    arg: inner_args[0],
                                },
                                &[ty],
                            );
                            out.push(cast_i);
                            body.inst_results(cast_i)[0]
                        };
                        let k = iconst(body, out, amount_ty, total);
                        return self.mutate(
                            body,
                            inst,
                            InstData::Binary {
                                op: BinaryOp::Ishl,
                                args: [base_v, k],
                            },
                        );
                    } else {
                        return self.const_result(body, inst, ty, 0);
                    }
                }
                let mul_src = inner_a.unwrap_or(a);
                if let Some(InstData::Binary {
                    op: BinaryOp::Imul,
                    args: inner_args,
                }) = def_data(body, mul_src)
                    && let Some(c2) = iconst_of(body, inner_args[1])
                {
                    let prod = (c2.wrapping_shl(amount as u32)) & mask;
                    let base_v = if body.value_type(inner_args[0]) == ty {
                        inner_args[0]
                    } else {
                        let cast_i = body.make_inst(
                            InstData::Cast {
                                op: CastOp::Bitcast,
                                to: ty,
                                arg: inner_args[0],
                            },
                            &[ty],
                        );
                        out.push(cast_i);
                        body.inst_results(cast_i)[0]
                    };
                    let k = iconst(body, out, ty, prod);
                    return self.mutate(
                        body,
                        inst,
                        InstData::Binary {
                            op: BinaryOp::Imul,
                            args: [base_v, k],
                        },
                    );
                }
            }
            if op == BinaryOp::Ushr {
                if let Some(InstData::Binary {
                    op: BinaryOp::Bor,
                    args: inner,
                }) = def_data(body, a)
                {
                    if (unsigned_bounds(body, inner[0], 0).0 >> amount) == 0 {
                        return self.mutate(
                            body,
                            inst,
                            InstData::Binary {
                                op: BinaryOp::Ushr,
                                args: [inner[1], b],
                            },
                        );
                    }
                    if (unsigned_bounds(body, inner[1], 0).0 >> amount) == 0 {
                        return self.mutate(
                            body,
                            inst,
                            InstData::Binary {
                                op: BinaryOp::Ushr,
                                args: [inner[0], b],
                            },
                        );
                    }
                }
                if let Some(InstData::Binary {
                    op: BinaryOp::Band,
                    args: inner,
                }) = def_data(body, a)
                    && let Some(k2) = iconst_of(body, inner[1])
                {
                    if (k2 >> amount) == 0 {
                        return self.const_result(body, inst, ty, 0);
                    }
                    if (k2 >> amount) == (mask >> amount) {
                        return self.mutate(
                            body,
                            inst,
                            InstData::Binary {
                                op: BinaryOp::Ushr,
                                args: [inner[0], b],
                            },
                        );
                    }
                }
                if let Some(InstData::Binary {
                    op: BinaryOp::Ishl,
                    args: inner,
                }) = def_data(body, a)
                    && let Some(c2) = iconst_of(body, inner[1])
                {
                    let inner_amt_ty = body.value_type(inner[1]);
                    let amount2 = (c2 & inner_amt_ty.mask()) % u128::from(bits);
                    if amount2 == amount {
                        let keep = mask >> amount;
                        if unsigned_bounds(body, inner[0], 0).0 & !keep == 0 {
                            return self.replace(body, inst, inner[0]);
                        }
                        let k = iconst(body, out, ty, keep);
                        return self.mutate(
                            body,
                            inst,
                            InstData::Binary {
                                op: BinaryOp::Band,
                                args: [inner[0], k],
                            },
                        );
                    }
                }
            }
            return Action::Keep;
        }
        match op {
            BinaryOp::Iadd | BinaryOp::Isub => {
                if c == 0 {
                    return self.replace(body, inst, a);
                }
                let c = if op == BinaryOp::Isub { 0u128.wrapping_sub(c) & mask } else { c };
                if let Some(InstData::Binary {
                    op: BinaryOp::Iadd,
                    args: inner,
                }) = def_data(body, a)
                    && let Some(c2) = iconst_of(body, inner[1])
                {
                    let sum = c.wrapping_add(c2) & mask;
                    if sum == 0 {
                        return self.replace(body, inst, inner[0]);
                    }
                    let keep_iv_step = ty != Type::Ptr
                        && self.uses.get(body.resolve(a).index()).copied().unwrap_or(0) > 1
                        && matches!(
                            body.values[body.resolve(inner[0])].def,
                            nanorust_ir::ValueDef::Param(pb, _) if pb != self.cur_block
                        )
                        && match body.values[body.resolve(a)].def {
                            nanorust_ir::ValueDef::Result(ai, 0) => !out.contains(&ai),
                            _ => false,
                        };
                    if !keep_iv_step {
                        let k = iconst(body, out, ty, sum);
                        return self.mutate(
                            body,
                            inst,
                            InstData::Binary {
                                op: BinaryOp::Iadd,
                                args: [inner[0], k],
                            },
                        );
                    }
                }
                if op == BinaryOp::Isub {
                    let k = iconst(body, out, ty, c);
                    return self.mutate(
                        body,
                        inst,
                        InstData::Binary {
                            op: BinaryOp::Iadd,
                            args: [a, k],
                        },
                    );
                }
                Action::Keep
            }
            BinaryOp::Imul => {
                if c == 0 {
                    return self.const_result(body, inst, ty, 0);
                }
                if c == 1 {
                    return self.replace(body, inst, a);
                }
                if c.is_power_of_two() {
                    let k = iconst(body, out, ty, u128::from(c.trailing_zeros()));
                    return self.mutate(
                        body,
                        inst,
                        InstData::Binary {
                            op: BinaryOp::Ishl,
                            args: [a, k],
                        },
                    );
                }
                Action::Keep
            }
            BinaryOp::Udiv | BinaryOp::Sdiv => {
                if c == 1 {
                    return self.replace(body, inst, a);
                }
                if op == BinaryOp::Udiv && c.is_power_of_two() {
                    let k = iconst(body, out, ty, u128::from(c.trailing_zeros()));
                    return self.mutate(
                        body,
                        inst,
                        InstData::Binary {
                            op: BinaryOp::Ushr,
                            args: [a, k],
                        },
                    );
                }
                if matches!(ty, Type::I32 | Type::I64) {
                    let bits = ty.bits();
                    if op == BinaryOp::Udiv && c >= 3 {
                        let q = emit_udiv_magic(body, out, ty, bits, a, c as u64);
                        return self.replace(body, inst, q);
                    }
                    let half = 1u128 << (bits - 1);
                    if op == BinaryOp::Sdiv && c >= 2 && c < half {
                        let q = emit_sdiv_const(body, out, ty, bits, a, c as u64);
                        return self.replace(body, inst, q);
                    }
                }
                Action::Keep
            }
            BinaryOp::Urem | BinaryOp::Srem => {
                if c == 1 {
                    return self.const_result(body, inst, ty, 0);
                }
                if op == BinaryOp::Urem && c.is_power_of_two() {
                    let k = iconst(body, out, ty, c - 1);
                    return self.mutate(
                        body,
                        inst,
                        InstData::Binary {
                            op: BinaryOp::Band,
                            args: [a, k],
                        },
                    );
                }
                if matches!(ty, Type::I32 | Type::I64) {
                    let bits = ty.bits();
                    if op == BinaryOp::Urem && c >= 3 {
                        let q = emit_udiv_magic(body, out, ty, bits, a, c as u64);
                        let d = iconst(body, out, ty, c);
                        let prod = crate::util::new_value(
                            body,
                            out,
                            InstData::Binary {
                                op: BinaryOp::Imul,
                                args: [q, d],
                            },
                            ty,
                        );
                        return self.mutate(
                            body,
                            inst,
                            InstData::Binary {
                                op: BinaryOp::Isub,
                                args: [a, prod],
                            },
                        );
                    }
                    let half = 1u128 << (bits - 1);
                    if op == BinaryOp::Srem && c >= 2 && c < half {
                        let q = emit_sdiv_const(body, out, ty, bits, a, c as u64);
                        let d = iconst(body, out, ty, c);
                        let prod = crate::util::new_value(
                            body,
                            out,
                            InstData::Binary {
                                op: BinaryOp::Imul,
                                args: [q, d],
                            },
                            ty,
                        );
                        return self.mutate(
                            body,
                            inst,
                            InstData::Binary {
                                op: BinaryOp::Isub,
                                args: [a, prod],
                            },
                        );
                    }
                }
                Action::Keep
            }
            BinaryOp::Band => {
                if c == 0 {
                    return self.const_result(body, inst, ty, 0);
                }
                if c == mask {
                    return self.replace(body, inst, a);
                }
                let (ones, _) = unsigned_bounds(body, a, 0);
                if ones & c == 0 {
                    return self.const_result(body, inst, ty, 0);
                }
                if ones & !c == 0 {
                    return self.replace(body, inst, a);
                }
                if let Some(InstData::Binary {
                    op: BinaryOp::Band,
                    args: inner,
                }) = def_data(body, a)
                    && let Some(c2) = iconst_of(body, inner[1])
                {
                    let combined = c & c2;
                    if combined == 0 {
                        return self.const_result(body, inst, ty, 0);
                    }
                    let k = iconst(body, out, ty, combined);
                    return self.mutate(
                        body,
                        inst,
                        InstData::Binary {
                            op: BinaryOp::Band,
                            args: [inner[0], k],
                        },
                    );
                }
                if let Some(InstData::Binary {
                    op: BinaryOp::Bor,
                    args: inner,
                }) = def_data(body, a)
                {
                    if unsigned_bounds(body, inner[0], 0).0 & c == 0 {
                        return self.mutate(
                            body,
                            inst,
                            InstData::Binary {
                                op: BinaryOp::Band,
                                args: [inner[1], b],
                            },
                        );
                    }
                    if unsigned_bounds(body, inner[1], 0).0 & c == 0 {
                        return self.mutate(
                            body,
                            inst,
                            InstData::Binary {
                                op: BinaryOp::Band,
                                args: [inner[0], b],
                            },
                        );
                    }
                }
                if let Some(simplified) = simplify_demanded_bits(body, out, a, ty, c, 0) {
                    return self.mutate(
                        body,
                        inst,
                        InstData::Binary {
                            op: BinaryOp::Band,
                            args: [simplified, b],
                        },
                    );
                }
                Action::Keep
            }
            BinaryOp::Bor => {
                if c == 0 {
                    return self.replace(body, inst, a);
                }
                if c == mask {
                    return self.const_result(body, inst, ty, mask);
                }
                if let Some(InstData::Binary {
                    op: BinaryOp::Bor,
                    args: inner,
                }) = def_data(body, a)
                    && let Some(c2) = iconst_of(body, inner[1])
                {
                    let combined = (c | c2) & mask;
                    if combined == mask {
                        return self.const_result(body, inst, ty, mask);
                    }
                    let k = iconst(body, out, ty, combined);
                    return self.mutate(
                        body,
                        inst,
                        InstData::Binary {
                            op: BinaryOp::Bor,
                            args: [inner[0], k],
                        },
                    );
                }
                Action::Keep
            }
            BinaryOp::Bxor => {
                if c == 0 {
                    return self.replace(body, inst, a);
                }
                if let Some(InstData::Binary {
                    op: BinaryOp::Bxor,
                    args: inner,
                }) = def_data(body, a)
                    && let Some(c2) = iconst_of(body, inner[1])
                {
                    let combined = (c ^ c2) & mask;
                    if combined == 0 {
                        return self.replace(body, inst, inner[0]);
                    }
                    let k = iconst(body, out, ty, combined);
                    return self.mutate(
                        body,
                        inst,
                        InstData::Binary {
                            op: BinaryOp::Bxor,
                            args: [inner[0], k],
                        },
                    );
                }
                Action::Keep
            }
            BinaryOp::Umulhi | BinaryOp::Smulhi => {
                if c == 0 {
                    return self.const_result(body, inst, ty, 0);
                }
                Action::Keep
            }
            _ => Action::Keep,
        }
    }

    fn icmp(&mut self, body: &mut Body, inst: Inst, out: &mut Vec<Inst>, cond: IntCC, args: [Value; 2]) -> Action {
        let ty = body.value_type(args[0]);
        let (ca, cb) = (iconst_of(body, args[0]), iconst_of(body, args[1]));
        if let (Some(a), Some(b)) = (ca, cb) {
            let r = eval_icmp(ty, cond, a, b);
            return self.const_result(body, inst, Type::I8, u128::from(r));
        }
        if args[0] == args[1] {
            let r = matches!(cond, IntCC::Eq | IntCC::Sle | IntCC::Sge | IntCC::Ule | IntCC::Uge);
            return self.const_result(body, inst, Type::I8, u128::from(r));
        }
        if matches!(cond, IntCC::Eq | IntCC::Ne) {
            let (base_a, ka) = add_parts(body, args[0]);
            let (base_b, kb) = add_parts(body, args[1]);
            if base_a == base_b {
                let same = armed(Canary::FoldBaseEqIgnoresOffset) || ka.wrapping_sub(kb) & ty.mask() == 0;
                return self.const_result(body, inst, Type::I8, u128::from(same == (cond == IntCC::Eq)));
            }
        }
        if ca.is_some() {
            return self.mutate(
                body,
                inst,
                InstData::Icmp {
                    cond: swap_cond(cond),
                    args: [args[1], args[0]],
                },
            );
        }
        if let Some(r) = icmp_extreme(ty, cond, None, cb) {
            return self.const_result(body, inst, Type::I8, u128::from(r));
        }
        if cb == Some(0) {
            match cond {
                IntCC::Ule => return self.mutate(body, inst, InstData::Icmp { cond: IntCC::Eq, args }),
                IntCC::Ugt => return self.mutate(body, inst, InstData::Icmp { cond: IntCC::Ne, args }),
                _ => {}
            }
        }
        if cb == Some(1) && matches!(cond, IntCC::Ult | IntCC::Uge) {
            let zero = iconst(body, out, ty, 0);
            let cond = if cond == IntCC::Ult { IntCC::Eq } else { IntCC::Ne };
            return self.mutate(
                body,
                inst,
                InstData::Icmp {
                    cond,
                    args: [args[0], zero],
                },
            );
        }
        if let Some(k) = cb {
            if ty == Type::I8
                && ((k == 0 && cond == IntCC::Ne) || (k == 1 && cond == IntCC::Eq))
                && unsigned_bounds(body, args[0], 0).1 <= 1
            {
                return self.replace(body, inst, args[0]);
            }
            if k == 0 && matches!(cond, IntCC::Eq | IntCC::Ne) {
                let non_null = match def_data(body, args[0]) {
                    Some(InstData::StackAddr { .. } | InstData::DataAddr { .. } | InstData::FuncAddr { .. }) => true,
                    _ => {
                        let (base, off) = address_base(body, args[0], 0);
                        if base != args[0]
                            && let Some(InstData::StackAddr { slot, offset: base_off }) = def_data(body, base)
                        {
                            let sz = body.slots[slot].size;
                            let total = off.wrapping_add(i64::from(base_off));
                            sz > 0 && total >= 0 && (total as u64) <= u64::from(sz)
                        } else {
                            false
                        }
                    }
                };
                if non_null {
                    return self.const_result(body, inst, Type::I8, u128::from(cond == IntCC::Ne));
                }
            }
            if let Some((ord_a, ord_b, ord_signed, ord_swapped)) = match_three_way_cmp(body, args[0]) {
                let (lt_val, gt_val) = if ord_swapped { (1u128, ty.mask()) } else { (ty.mask(), 1u128) };
                let lt_t = eval_icmp(ty, cond, lt_val, k);
                let eq_t = eval_icmp(ty, cond, 0, k);
                let gt_t = eval_icmp(ty, cond, gt_val, k);
                match (lt_t, eq_t, gt_t) {
                    (false, false, false) => return self.const_result(body, inst, Type::I8, 0),
                    (true, true, true) => return self.const_result(body, inst, Type::I8, 1),
                    (true, false, false) => {
                        return self.mutate(
                            body,
                            inst,
                            InstData::Icmp {
                                cond: if ord_signed { IntCC::Slt } else { IntCC::Ult },
                                args: [ord_a, ord_b],
                            },
                        );
                    }
                    (false, true, false) => {
                        return self.mutate(
                            body,
                            inst,
                            InstData::Icmp {
                                cond: IntCC::Eq,
                                args: [ord_a, ord_b],
                            },
                        );
                    }
                    (false, false, true) => {
                        return self.mutate(
                            body,
                            inst,
                            InstData::Icmp {
                                cond: if ord_signed { IntCC::Sgt } else { IntCC::Ugt },
                                args: [ord_a, ord_b],
                            },
                        );
                    }
                    (true, true, false) => {
                        return self.mutate(
                            body,
                            inst,
                            InstData::Icmp {
                                cond: if ord_signed { IntCC::Sle } else { IntCC::Ule },
                                args: [ord_a, ord_b],
                            },
                        );
                    }
                    (false, true, true) => {
                        return self.mutate(
                            body,
                            inst,
                            InstData::Icmp {
                                cond: if ord_signed { IntCC::Sge } else { IntCC::Uge },
                                args: [ord_a, ord_b],
                            },
                        );
                    }
                    (true, false, true) => {
                        return self.mutate(
                            body,
                            inst,
                            InstData::Icmp {
                                cond: IntCC::Ne,
                                args: [ord_a, ord_b],
                            },
                        );
                    }
                }
            }
            if matches!(cond, IntCC::Eq | IntCC::Ne)
                && let Some(InstData::Select {
                    args: [sel_c, sel_t, sel_f],
                }) = def_data(body, args[0])
            {
                let t_eq = iconst_of(body, sel_t).is_some_and(|tv| (tv & ty.mask()) == k);
                let f_eq = iconst_of(body, sel_f).is_some_and(|fv| (fv & ty.mask()) == k);
                let sel_ty = body.value_type(sel_c);
                if t_eq && !f_eq && unsigned_bounds(body, sel_f, 0).1 < k {
                    if cond == IntCC::Eq {
                        if sel_ty == Type::I8 && unsigned_bounds(body, sel_c, 0).1 <= 1 {
                            return self.replace(body, inst, sel_c);
                        }
                        let zero = iconst(body, out, sel_ty, 0);
                        return self.mutate(
                            body,
                            inst,
                            InstData::Icmp {
                                cond: IntCC::Ne,
                                args: [sel_c, zero],
                            },
                        );
                    }
                    let zero = iconst(body, out, sel_ty, 0);
                    return self.mutate(
                        body,
                        inst,
                        InstData::Icmp {
                            cond: IntCC::Eq,
                            args: [sel_c, zero],
                        },
                    );
                }
                if f_eq && !t_eq && unsigned_bounds(body, sel_t, 0).1 < k {
                    if cond == IntCC::Ne {
                        if sel_ty == Type::I8 && unsigned_bounds(body, sel_c, 0).1 <= 1 {
                            return self.replace(body, inst, sel_c);
                        }
                        let zero = iconst(body, out, sel_ty, 0);
                        return self.mutate(
                            body,
                            inst,
                            InstData::Icmp {
                                cond: IntCC::Ne,
                                args: [sel_c, zero],
                            },
                        );
                    }
                    let zero = iconst(body, out, sel_ty, 0);
                    return self.mutate(
                        body,
                        inst,
                        InstData::Icmp {
                            cond: IntCC::Eq,
                            args: [sel_c, zero],
                        },
                    );
                }
            }
            if matches!(cond, IntCC::Eq | IntCC::Ne)
                && let Some(InstData::Select {
                    args: [sel_c, sel_t, sel_f],
                }) = def_data(body, args[0])
            {
                let t_never = iconst_of(body, sel_t).is_some_and(|tv| (tv & ty.mask()) != k) || unsigned_bounds(body, sel_t, 0).1 < k;
                let f_never = iconst_of(body, sel_f).is_some_and(|fv| (fv & ty.mask()) != k) || unsigned_bounds(body, sel_f, 0).1 < k;
                let sel_ty = body.value_type(sel_c);
                let sel_bool = sel_ty == Type::I8 && unsigned_bounds(body, sel_c, 0).1 <= 1;
                if t_never && !f_never && matches!(def_data(body, sel_f), Some(InstData::Select { .. })) {
                    let sel_flag = if cond == IntCC::Eq {
                        let zero = iconst(body, out, sel_ty, 0);
                        crate::util::new_value(
                            body,
                            out,
                            InstData::Icmp {
                                cond: IntCC::Eq,
                                args: [sel_c, zero],
                            },
                            Type::I8,
                        )
                    } else if sel_bool {
                        sel_c
                    } else {
                        let zero = iconst(body, out, sel_ty, 0);
                        crate::util::new_value(
                            body,
                            out,
                            InstData::Icmp {
                                cond: IntCC::Ne,
                                args: [sel_c, zero],
                            },
                            Type::I8,
                        )
                    };
                    let arm_cmp = crate::util::new_value(
                        body,
                        out,
                        InstData::Icmp {
                            cond,
                            args: [sel_f, args[1]],
                        },
                        Type::I8,
                    );
                    let op = if cond == IntCC::Eq { BinaryOp::Band } else { BinaryOp::Bor };
                    return self.mutate(
                        body,
                        inst,
                        InstData::Binary {
                            op,
                            args: [sel_flag, arm_cmp],
                        },
                    );
                }
                if f_never && !t_never && matches!(def_data(body, sel_t), Some(InstData::Select { .. })) {
                    let sel_flag = if cond == IntCC::Ne {
                        let zero = iconst(body, out, sel_ty, 0);
                        crate::util::new_value(
                            body,
                            out,
                            InstData::Icmp {
                                cond: IntCC::Eq,
                                args: [sel_c, zero],
                            },
                            Type::I8,
                        )
                    } else if sel_bool {
                        sel_c
                    } else {
                        let zero = iconst(body, out, sel_ty, 0);
                        crate::util::new_value(
                            body,
                            out,
                            InstData::Icmp {
                                cond: IntCC::Ne,
                                args: [sel_c, zero],
                            },
                            Type::I8,
                        )
                    };
                    let arm_cmp = crate::util::new_value(
                        body,
                        out,
                        InstData::Icmp {
                            cond,
                            args: [sel_t, args[1]],
                        },
                        Type::I8,
                    );
                    let op = if cond == IntCC::Eq { BinaryOp::Band } else { BinaryOp::Bor };
                    return self.mutate(
                        body,
                        inst,
                        InstData::Binary {
                            op,
                            args: [sel_flag, arm_cmp],
                        },
                    );
                }
            }
            let (_, u_max) = unsigned_bounds(body, args[0], 0);
            if let Some(folded) = fold_icmp_umax(ty, cond, u_max, k) {
                return self.const_result(body, inst, Type::I8, u128::from(folded));
            }
            if let Some(InstData::Select { args: picks }) = def_data(body, args[0])
                && let (Some(k1), Some(k2)) = (iconst_of(body, picks[1]), iconst_of(body, picks[2]))
            {
                let t = eval_icmp(ty, cond, k1, k);
                let f = eval_icmp(ty, cond, k2, k);
                match (t, f) {
                    (true, true) => return self.const_result(body, inst, Type::I8, 1),
                    (false, false) => return self.const_result(body, inst, Type::I8, 0),
                    (true, false) => {
                        if body.value_type(picks[0]) == Type::I8 && unsigned_bounds(body, picks[0], 0).1 <= 1 {
                            return self.replace(body, inst, picks[0]);
                        }
                        let cty = body.value_type(picks[0]);
                        let zero = iconst(body, out, cty, 0);
                        return self.mutate(
                            body,
                            inst,
                            InstData::Icmp {
                                cond: IntCC::Ne,
                                args: [picks[0], zero],
                            },
                        );
                    }
                    (false, true) => {
                        if let Some(InstData::Icmp { cond: cc, args: inner }) = def_data(body, picks[0]) {
                            return self.mutate(
                                body,
                                inst,
                                InstData::Icmp {
                                    cond: invert_cond(cc),
                                    args: inner,
                                },
                            );
                        }
                        let cty = body.value_type(picks[0]);
                        let zero = iconst(body, out, cty, 0);
                        return self.mutate(
                            body,
                            inst,
                            InstData::Icmp {
                                cond: IntCC::Eq,
                                args: [picks[0], zero],
                            },
                        );
                    }
                }
            }
            if matches!(cond, IntCC::Eq | IntCC::Ne)
                && let Some(InstData::Binary { op, args: inner }) = def_data(body, args[0])
            {
                let mask = ty.mask();
                let keep_countdown = |val: Value| -> bool {
                    k == 0
                        && self.cur_term.is_some_and(|term| {
                            if let InstData::Brif { then_dest, else_dest, .. } = body.insts[term] {
                                body.block_call_args(then_dest).contains(&val) || body.block_call_args(else_dest).contains(&val)
                            } else {
                                false
                            }
                        })
                };
                match (op, iconst_of(body, inner[0]), iconst_of(body, inner[1])) {
                    (BinaryOp::Iadd, _, Some(k1)) if !((k1 & mask) == mask && keep_countdown(args[0])) => {
                        let rhs = iconst(body, out, ty, k.wrapping_sub(k1) & mask);
                        return self.mutate(
                            body,
                            inst,
                            InstData::Icmp {
                                cond,
                                args: [inner[0], rhs],
                            },
                        );
                    }
                    (BinaryOp::Isub, _, Some(k1)) if !((k1 & mask) == 1 && keep_countdown(args[0])) => {
                        let rhs = iconst(body, out, ty, k.wrapping_add(k1) & mask);
                        return self.mutate(
                            body,
                            inst,
                            InstData::Icmp {
                                cond,
                                args: [inner[0], rhs],
                            },
                        );
                    }
                    (BinaryOp::Isub, Some(k1), None) => {
                        let rhs = iconst(body, out, ty, k1.wrapping_sub(k) & mask);
                        return self.mutate(
                            body,
                            inst,
                            InstData::Icmp {
                                cond,
                                args: [inner[1], rhs],
                            },
                        );
                    }
                    (BinaryOp::Bxor, _, Some(k1)) => {
                        let rhs = iconst(body, out, ty, (k ^ k1) & mask);
                        return self.mutate(
                            body,
                            inst,
                            InstData::Icmp {
                                cond,
                                args: [inner[0], rhs],
                            },
                        );
                    }
                    (BinaryOp::Isub | BinaryOp::Bxor, None, None) if k == 0 => {
                        return self.mutate(body, inst, InstData::Icmp { cond, args: inner });
                    }
                    _ => {}
                }
            }
            if matches!(cond, IntCC::Ult | IntCC::Ule | IntCC::Ugt | IntCC::Uge)
                && let Some(InstData::Binary {
                    op: BinaryOp::Iadd,
                    args: inner,
                }) = def_data(body, args[0])
                && let Some(k1) = iconst_of(body, inner[1])
                && k1 != 0
            {
                let mask = ty.mask();
                let k_masked = k & mask;
                let k1_masked = k1 & mask;
                let (_, u_max_a) = unsigned_bounds(body, inner[0], 0);
                if k1_masked != 0 && (armed(Canary::OptFoldCompareWrap) || u_max_a.checked_add(k1_masked).is_some_and(|sum| sum <= mask)) {
                    if k_masked < k1_masked {
                        let res = matches!(cond, IntCC::Ugt | IntCC::Uge);
                        return self.const_result(body, inst, Type::I8, u128::from(res));
                    }
                    let rhs = iconst(body, out, ty, k_masked - k1_masked);
                    return self.mutate(
                        body,
                        inst,
                        InstData::Icmp {
                            cond,
                            args: [inner[0], rhs],
                        },
                    );
                }
            }
            if matches!(cond, IntCC::Eq | IntCC::Ne | IntCC::Ult | IntCC::Ule | IntCC::Ugt | IntCC::Uge)
                && let Some(InstData::Cast {
                    op: CastOp::Zext,
                    arg: inner,
                    ..
                }) = def_data(body, args[0])
            {
                let from_ty = body.value_type(inner);
                if from_ty.is_int() && from_ty != Type::Ptr {
                    let from_mask = from_ty.mask();
                    if k > from_mask {
                        let res = matches!(cond, IntCC::Ne | IntCC::Ult | IntCC::Ule);
                        return self.const_result(body, inst, Type::I8, u128::from(res));
                    }
                    let rhs = iconst(body, out, from_ty, k);
                    return self.mutate(body, inst, InstData::Icmp { cond, args: [inner, rhs] });
                }
            }
        } else if matches!(cond, IntCC::Eq | IntCC::Ne | IntCC::Ult | IntCC::Ule | IntCC::Ugt | IntCC::Uge)
            && let (
                Some(InstData::Cast {
                    op: CastOp::Zext, arg: a1, ..
                }),
                Some(InstData::Cast {
                    op: CastOp::Zext, arg: b1, ..
                }),
            ) = (def_data(body, args[0]), def_data(body, args[1]))
        {
            let ta = body.value_type(a1);
            let tb = body.value_type(b1);
            if ta == tb && ta.is_int() && ta != Type::Ptr {
                return self.mutate(body, inst, InstData::Icmp { cond, args: [a1, b1] });
            }
        }
        Action::Keep
    }

    fn cast(&mut self, body: &mut Body, inst: Inst, out: &mut Vec<Inst>, op: CastOp, to: Type, arg: Value) -> Action {
        let from = body.value_type(arg);
        if op == CastOp::Trunc
            && (from, to) == (Type::I128, Type::I64)
            && let Some((hi, lo, amount)) = funnel_parts(body, arg)
        {
            let value = emit_funnel(body, out, hi, lo, amount);
            return self.replace(body, inst, value);
        }
        if op == CastOp::Bitcast
            && to == Type::Ptr
            && from.is_int()
            && from.bytes() == Type::Ptr.bytes()
            && let Some(InstData::Load { flags, offset, addr, .. }) = def_data(body, arg)
            && !flags.volatile
            && !armed(Canary::FoldPtrWordLoadKeepsIndirect)
        {
            let (base, total) = address_base(body, addr, i64::from(offset));
            match self.const_load(body, Type::Ptr, flags, base, total) {
                Some(ConstLoad::Func(func)) => return self.mutate(body, inst, InstData::FuncAddr { func }),
                Some(ConstLoad::Data(data, offset)) => return self.mutate(body, inst, InstData::DataAddr { data, offset }),
                _ => {}
            }
        }
        let constant = if from.is_float() {
            fconst_of(body, arg).map(u128::from)
        } else {
            iconst_of(body, arg)
        };
        if let Some(value) = constant
            && let Some(folded) = eval_cast(op, from, to, value)
        {
            return match folded {
                Folded::Int(imm) => self.const_result(body, inst, to, imm),
                Folded::Float(bits) => self.mutate(body, inst, InstData::Fconst { ty: to, bits }),
            };
        }
        if op == CastOp::Trunc && from.is_int() && to.is_int() {
            match def_data(body, arg) {
                Some(InstData::Binary {
                    op: BinaryOp::Bor,
                    args: inner,
                }) => {
                    let tmask = to.mask();
                    if iconst_of(body, inner[1]).is_some_and(|k| (k & tmask) == tmask)
                        || iconst_of(body, inner[0]).is_some_and(|k| (k & tmask) == tmask)
                    {
                        return self.const_result(body, inst, to, tmask);
                    }
                    if unsigned_bounds(body, inner[1], 0).0 & tmask == 0 {
                        return self.mutate(
                            body,
                            inst,
                            InstData::Cast {
                                op: CastOp::Trunc,
                                to,
                                arg: inner[0],
                            },
                        );
                    }
                    if unsigned_bounds(body, inner[0], 0).0 & tmask == 0 {
                        return self.mutate(
                            body,
                            inst,
                            InstData::Cast {
                                op: CastOp::Trunc,
                                to,
                                arg: inner[1],
                            },
                        );
                    }
                }
                Some(InstData::Binary {
                    op: BinaryOp::Band,
                    args: inner,
                }) => {
                    let tmask = to.mask();
                    if iconst_of(body, inner[1]).is_some_and(|k| (k & tmask) == 0)
                        || iconst_of(body, inner[0]).is_some_and(|k| (k & tmask) == 0)
                    {
                        return self.const_result(body, inst, to, 0);
                    }
                    if iconst_of(body, inner[1]).is_some_and(|k| (k & tmask) == tmask) {
                        return self.mutate(
                            body,
                            inst,
                            InstData::Cast {
                                op: CastOp::Trunc,
                                to,
                                arg: inner[0],
                            },
                        );
                    }
                }
                Some(InstData::Binary {
                    op: BinaryOp::Ishl,
                    args: inner,
                }) => {
                    if let Some(k) = iconst_of(body, inner[1]) {
                        let shift = (k & body.value_type(inner[1]).mask()) % u128::from(from.bits());
                        if shift >= u128::from(to.bits()) {
                            return self.const_result(body, inst, to, 0);
                        }
                    }
                }
                _ => {}
            }
            if from.bits() > to.bits()
                && to != Type::Ptr
                && arg.index() < self.uses.len()
                && self.uses[arg.index()] == 1
                && let Some(InstData::Binary {
                    op: bop @ (BinaryOp::Iadd | BinaryOp::Isub | BinaryOp::Imul | BinaryOp::Band | BinaryOp::Bor | BinaryOp::Bxor),
                    args: [a, b],
                }) = def_data(body, arg)
            {
                let can_free = |v: Value| -> bool {
                    if iconst_of(body, v).is_some() {
                        return true;
                    }
                    if let Some(InstData::Cast {
                        op: CastOp::Zext | CastOp::Sext,
                        arg: x,
                        ..
                    }) = def_data(body, v)
                    {
                        let xt = body.value_type(x);
                        return xt == to || (xt.is_int() && xt != Type::Ptr && xt.bits() < to.bits());
                    }
                    false
                };
                let allow_wide = from == Type::I128 && to.bits() <= 64;
                if (can_free(a) && can_free(b)) || allow_wide {
                    let mut narrow_arg = |body: &mut Body, v: Value| -> Value {
                        if let Some(imm) = iconst_of(body, v) {
                            return iconst(body, out, to, imm & to.mask());
                        }
                        if let Some(InstData::Cast {
                            op: cop @ (CastOp::Zext | CastOp::Sext),
                            arg: x,
                            ..
                        }) = def_data(body, v)
                        {
                            let xt = body.value_type(x);
                            if xt == to {
                                return x;
                            }
                            if xt.is_int() && xt != Type::Ptr && xt.bits() < to.bits() {
                                return crate::util::new_value(body, out, InstData::Cast { op: cop, to, arg: x }, to);
                            }
                        }
                        crate::util::new_value(
                            body,
                            out,
                            InstData::Cast {
                                op: CastOp::Trunc,
                                to,
                                arg: v,
                            },
                            to,
                        )
                    };
                    let na = narrow_arg(body, a);
                    let nb = narrow_arg(body, b);
                    return self.mutate(body, inst, InstData::Binary { op: bop, args: [na, nb] });
                }
            }
        }
        let Some(InstData::Cast {
            op: inner, arg: inner_arg, ..
        }) = def_data(body, arg)
        else {
            return Action::Keep;
        };
        let original = body.value_type(inner_arg);
        match (inner, op) {
            (CastOp::Bitcast, CastOp::Bitcast) if original == to => self.replace(body, inst, inner_arg),
            (CastOp::Zext | CastOp::Sext, CastOp::Trunc) if original == to => self.replace(body, inst, inner_arg),
            (CastOp::Trunc, CastOp::Zext)
                if original == to && original.is_int() && original != Type::Ptr && unsigned_bounds(body, inner_arg, 0).1 <= from.mask() =>
            {
                self.replace(body, inst, inner_arg)
            }
            (CastOp::Zext | CastOp::Sext, CastOp::Trunc) if original.bits() < to.bits() => self.mutate(
                body,
                inst,
                InstData::Cast {
                    op: inner,
                    to,
                    arg: inner_arg,
                },
            ),
            (CastOp::Zext | CastOp::Sext, CastOp::Trunc) if original.bits() > to.bits() => self.mutate(
                body,
                inst,
                InstData::Cast {
                    op: CastOp::Trunc,
                    to,
                    arg: inner_arg,
                },
            ),
            (CastOp::Trunc, CastOp::Trunc) | (CastOp::Zext, CastOp::Zext) | (CastOp::Sext, CastOp::Sext) => {
                self.mutate(body, inst, InstData::Cast { op, to, arg: inner_arg })
            }
            (CastOp::Zext, CastOp::Sext) => self.mutate(
                body,
                inst,
                InstData::Cast {
                    op: CastOp::Zext,
                    to,
                    arg: inner_arg,
                },
            ),
            _ => Action::Keep,
        }
    }

    fn overflow(&mut self, body: &mut Body, inst: Inst, out: &mut Vec<Inst>, op: OverflowOp, args: [Value; 2]) -> Action {
        let ty = body.value_type(args[0]);
        let (ca, cb) = (iconst_of(body, args[0]), iconst_of(body, args[1]));
        let results = body.inst_results(inst).to_vec();
        if let (Some(a), Some(b)) = (ca, cb) {
            let (r, flag) = eval_overflow(ty, op, a, b);
            let value = iconst(body, out, ty, r);
            let flag = iconst(body, out, Type::I8, u128::from(flag));
            self.repl.set(results[0], value);
            self.repl.set(results[1], flag);
            return Action::Remove;
        }
        let identity = match op {
            OverflowOp::Uadd | OverflowOp::Sadd => cb == Some(0) || ca == Some(0),
            OverflowOp::Usub | OverflowOp::Ssub => cb == Some(0),
            OverflowOp::Umul | OverflowOp::Smul => cb == Some(1) || ca == Some(1),
        };
        if identity {
            let kept = match op {
                OverflowOp::Uadd | OverflowOp::Sadd if ca == Some(0) => args[1],
                OverflowOp::Umul | OverflowOp::Smul if ca == Some(1) => args[1],
                _ => args[0],
            };
            let flag = iconst(body, out, Type::I8, 0);
            let r_uses = self.uses.get(results[0].index()).copied().unwrap_or(0);
            let kv = body.resolve(kept);
            if kv.index() < self.uses.len() && r_uses > 1 {
                self.uses[kv.index()] = self.uses[kv.index()].saturating_add(r_uses - 1);
            }
            self.repl.set(results[0], kept);
            self.repl.set(results[1], flag);
            return Action::Remove;
        }
        if matches!(op, OverflowOp::Uadd | OverflowOp::Umul) {
            let (_, ma) = unsigned_bounds(body, args[0], 0);
            let (_, mb) = unsigned_bounds(body, args[1], 0);
            let no_wrap = match op {
                OverflowOp::Uadd => ma.checked_add(mb).is_some_and(|sum| sum <= ty.mask()),
                OverflowOp::Umul => ma.checked_mul(mb).is_some_and(|prod| prod <= ty.mask()),
                _ => false,
            };
            if no_wrap {
                let bin = if op == OverflowOp::Uadd { BinaryOp::Iadd } else { BinaryOp::Imul };
                let val = crate::util::new_value(body, out, InstData::Binary { op: bin, args }, ty);
                let flag = iconst(body, out, Type::I8, 0);
                self.repl.set(results[0], val);
                self.repl.set(results[1], flag);
                return Action::Remove;
            }
        }
        Action::Keep
    }

    fn brif(
        &mut self,
        body: &mut Body,
        inst: Inst,
        out: &mut Vec<Inst>,
        cond: Value,
        then_dest: nanorust_ir::BlockCall,
        else_dest: nanorust_ir::BlockCall,
    ) -> Action {
        if let Some((ord_a, ord_b, _, _)) = match_three_way_cmp(body, cond) {
            let cmp = body.make_inst(
                InstData::Icmp {
                    cond: IntCC::Ne,
                    args: [ord_a, ord_b],
                },
                &[Type::I8],
            );
            out.push(cmp);
            let cmp_v = body.inst_results(cmp)[0];
            return self.mutate(
                body,
                inst,
                InstData::Brif {
                    cond: cmp_v,
                    then_dest,
                    else_dest,
                },
            );
        }
        if let Some(imm) = iconst_of(body, cond) {
            let dest = if imm != 0 { then_dest } else { else_dest };
            return self.mutate(body, inst, InstData::Jump { dest });
        }
        let then_dead = unreachable_only(body, body.block_call(then_dest).block);
        let else_dead = unreachable_only(body, body.block_call(else_dest).block);
        if then_dead != else_dead {
            let dest = if then_dead { else_dest } else { then_dest };
            return self.mutate(body, inst, InstData::Jump { dest });
        }
        if let Some(InstData::Select { args: picks }) = def_data(body, cond)
            && let (Some(a), Some(b)) = (iconst_of(body, picks[1]), iconst_of(body, picks[2]))
        {
            return match (a != 0, b != 0) {
                (true, true) => self.mutate(body, inst, InstData::Jump { dest: then_dest }),
                (false, false) => self.mutate(body, inst, InstData::Jump { dest: else_dest }),
                (true, false) => self.mutate(
                    body,
                    inst,
                    InstData::Brif {
                        cond: picks[0],
                        then_dest,
                        else_dest,
                    },
                ),
                (false, true) => self.mutate(
                    body,
                    inst,
                    InstData::Brif {
                        cond: picks[0],
                        then_dest: else_dest,
                        else_dest: then_dest,
                    },
                ),
            };
        }
        if let Some(InstData::Cast {
            op: CastOp::Bitcast, arg, ..
        }) = def_data(body, cond)
            && body.value_type(arg).is_int()
        {
            return self.mutate(
                body,
                inst,
                InstData::Brif {
                    cond: arg,
                    then_dest,
                    else_dest,
                },
            );
        }
        if let Some(InstData::Binary {
            op: BinaryOp::Bxor,
            args: xs,
        }) = def_data(body, cond)
            && iconst_of(body, xs[1]) == Some(1)
            && matches!(def_data(body, xs[0]), Some(InstData::Icmp { .. } | InstData::Fcmp { .. }))
        {
            return self.mutate(
                body,
                inst,
                InstData::Brif {
                    cond: xs[0],
                    then_dest: else_dest,
                    else_dest: then_dest,
                },
            );
        }
        if !armed(Canary::FoldKeepsEdgeDecidedSelect) {
            let then_args = edge_decided_args(body, cond, true, then_dest);
            let else_args = edge_decided_args(body, cond, false, else_dest);
            if then_args.is_some() || else_args.is_some() {
                let then_dest = match then_args {
                    Some(args) => body.make_block_call(body.block_call(then_dest).block, &args),
                    None => then_dest,
                };
                let else_dest = match else_args {
                    Some(args) => body.make_block_call(body.block_call(else_dest).block, &args),
                    None => else_dest,
                };
                return self.mutate(
                    body,
                    inst,
                    InstData::Brif {
                        cond,
                        then_dest,
                        else_dest,
                    },
                );
            }
        }
        let (then_data, else_data) = (body.block_call(then_dest), body.block_call(else_dest));
        if then_data.block == else_data.block && body.list(then_data.args) == body.list(else_data.args) {
            return self.mutate(body, inst, InstData::Jump { dest: then_dest });
        }
        match def_data(body, cond) {
            Some(InstData::Icmp { cond: IntCC::Ne, args }) if iconst_of(body, args[1]) == Some(0) => self.mutate(
                body,
                inst,
                InstData::Brif {
                    cond: args[0],
                    then_dest,
                    else_dest,
                },
            ),
            Some(InstData::Icmp { cond: IntCC::Eq, args }) if iconst_of(body, args[1]) == Some(0) => self.mutate(
                body,
                inst,
                InstData::Brif {
                    cond: args[0],
                    then_dest: else_dest,
                    else_dest: then_dest,
                },
            ),
            Some(InstData::Cast {
                op: CastOp::Zext | CastOp::Sext,
                arg,
                ..
            }) => self.mutate(
                body,
                inst,
                InstData::Brif {
                    cond: arg,
                    then_dest,
                    else_dest,
                },
            ),
            _ => Action::Keep,
        }
    }
}

fn eval_under_eq(body: &Body, value: Value, var: Value, var_const: u128, depth: u32) -> Option<u128> {
    if depth > 4 {
        return None;
    }
    let value = body.resolve(value);
    if value == var {
        return Some(var_const);
    }
    if let Some(k) = iconst_of(body, value) {
        return Some(k);
    }
    match def_data(body, value)? {
        InstData::Cast { op, to, arg } if matches!(op, CastOp::Zext | CastOp::Sext | CastOp::Trunc) => {
            let inner = eval_under_eq(body, arg, var, var_const, depth + 1)?;
            match eval_cast(op, body.value_type(arg), to, inner)? {
                Folded::Int(v) => Some(v),
                Folded::Float(_) => None,
            }
        }
        InstData::Unary { op, arg } => {
            let inner = eval_under_eq(body, arg, var, var_const, depth + 1)?;
            eval_unary(body.value_type(value), op, inner)
        }
        InstData::Binary { op, args } => {
            let a = eval_under_eq(body, args[0], var, var_const, depth + 1)?;
            let b = eval_under_eq(body, args[1], var, var_const, depth + 1)?;
            eval_binary(body.value_type(args[0]), body.value_type(args[1]), op, a, b)
        }
        _ => None,
    }
}

fn add_parts(body: &Body, value: Value) -> (Value, u128) {
    let mut value = through_ptr_casts(body, value);
    let mut offset: u128 = 0;
    for _ in 0..ADDRESS_CHAIN_MAX {
        let Some(InstData::Binary { op: BinaryOp::Iadd, args }) = def_data(body, value) else {
            break;
        };
        let Some(k) = iconst_of(body, args[1]) else { break };
        offset = offset.wrapping_add(k);
        value = through_ptr_casts(body, args[0]);
    }
    (value, offset)
}

fn through_ptr_casts(body: &Body, value: Value) -> Value {
    if armed(Canary::FoldKeepsPtrDelta) {
        return value;
    }
    let mut value = value;
    while let Some(InstData::Cast {
        op: CastOp::Bitcast, arg, ..
    }) = def_data(body, value)
        && (body.value_type(arg) == Type::Ptr) != (body.value_type(value) == Type::Ptr)
        && body.value_type(arg).bits() == body.value_type(value).bits()
    {
        value = arg;
    }
    value
}

fn mask_covering(value: u128) -> u128 {
    if value == 0 { 0 } else { u128::MAX >> value.leading_zeros() }
}

pub fn unsigned_bounds(body: &Body, value: Value, depth: u32) -> (u128, u128) {
    let value = body.resolve(value);
    let ty = body.value_type(value);
    if !ty.is_int() {
        return (u128::MAX, u128::MAX);
    }
    let mask = ty.mask();
    if let Some(imm) = iconst_of(body, value) {
        let v = imm & mask;
        return (v, v);
    }
    if depth >= 4 {
        return (mask, mask);
    }
    let Some(data) = def_data(body, value) else {
        return (mask, mask);
    };
    match data {
        InstData::Icmp { .. } | InstData::Fcmp { .. } => (1, 1),
        InstData::Unary {
            op: UnaryOp::Clz | UnaryOp::Ctz | UnaryOp::Popcnt,
            arg,
        } => {
            let m = u128::from(body.value_type(arg).bits());
            (mask_covering(m) & mask, m.min(mask))
        }
        InstData::Cast { op, to, arg } => {
            let from = body.value_type(arg);
            if !from.is_int() {
                return (mask, mask);
            }
            match op {
                CastOp::Zext => {
                    let (o, m) = unsigned_bounds(body, arg, depth + 1);
                    let fm = from.mask();
                    (o & fm, m.min(fm))
                }
                CastOp::Trunc => {
                    let (o, m) = unsigned_bounds(body, arg, depth + 1);
                    let tm = to.mask();
                    (o & tm, m.min(tm))
                }
                CastOp::Sext => {
                    let (o, m) = unsigned_bounds(body, arg, depth + 1);
                    let sign_bit = 1u128 << (from.bits() - 1);
                    if m < sign_bit { (o & from.mask(), m) } else { (mask, mask) }
                }
                CastOp::Bitcast => unsigned_bounds(body, arg, depth + 1),
                _ => (mask, mask),
            }
        }
        InstData::Binary { op, args } => match op {
            BinaryOp::Band => {
                let (oa, ma) = unsigned_bounds(body, args[0], depth + 1);
                let (ob, mb) = unsigned_bounds(body, args[1], depth + 1);
                let o = (oa & ob) & mask;
                (o, ma.min(mb).min(o))
            }
            BinaryOp::Bor | BinaryOp::Bxor => {
                let (oa, _) = unsigned_bounds(body, args[0], depth + 1);
                let (ob, _) = unsigned_bounds(body, args[1], depth + 1);
                let o = (oa | ob) & mask;
                (o, o)
            }
            BinaryOp::Ushr => {
                if let Some(k) = iconst_of(body, args[1]) {
                    let shift = ((k & body.value_type(args[1]).mask()) % u128::from(ty.bits())) as u32;
                    let (oa, ma) = unsigned_bounds(body, args[0], depth + 1);
                    (oa >> shift, ma >> shift)
                } else {
                    (mask, mask)
                }
            }
            BinaryOp::Ishl => {
                if let Some(k) = iconst_of(body, args[1]) {
                    let shift = ((k & body.value_type(args[1]).mask()) % u128::from(ty.bits())) as u32;
                    let (oa, _) = unsigned_bounds(body, args[0], depth + 1);
                    let o = (oa.wrapping_shl(shift)) & mask;
                    (o, o)
                } else {
                    (mask, mask)
                }
            }
            BinaryOp::Urem => {
                if let Some(k) = iconst_of(body, args[1])
                    && k > 0
                {
                    let (_, ma) = unsigned_bounds(body, args[0], depth + 1);
                    let m = ma.min(k - 1);
                    (mask_covering(m) & mask, m)
                } else {
                    (mask, mask)
                }
            }
            BinaryOp::Udiv => {
                if let Some(k) = iconst_of(body, args[1])
                    && k > 0
                {
                    let (_, ma) = unsigned_bounds(body, args[0], depth + 1);
                    let m = ma / k;
                    (mask_covering(m) & mask, m)
                } else {
                    (mask, mask)
                }
            }
            BinaryOp::Iadd => {
                let (_, ma) = unsigned_bounds(body, args[0], depth + 1);
                let (_, mb) = unsigned_bounds(body, args[1], depth + 1);
                match ma.checked_add(mb) {
                    Some(sum) if sum <= mask => (mask_covering(sum) & mask, sum),
                    _ => (mask, mask),
                }
            }
            BinaryOp::Imul => {
                let (_, ma) = unsigned_bounds(body, args[0], depth + 1);
                let (_, mb) = unsigned_bounds(body, args[1], depth + 1);
                match ma.checked_mul(mb) {
                    Some(prod) if prod <= mask => (mask_covering(prod) & mask, prod),
                    _ => (mask, mask),
                }
            }
            _ => (mask, mask),
        },
        InstData::Select { args } => {
            let (ot, mt) = unsigned_bounds(body, args[1], depth + 1);
            let (of, mf) = unsigned_bounds(body, args[2], depth + 1);
            let o = (ot | of) & mask;
            (o, mt.max(mf).min(o))
        }
        _ => (mask, mask),
    }
}

fn simplify_demanded_bits(body: &mut Body, out: &mut Vec<Inst>, value: Value, ty: Type, mask_bits: u128, depth: u32) -> Option<Value> {
    if depth >= 8 || mask_bits == 0 || mask_bits == ty.mask() {
        return None;
    }
    match def_data(body, value)? {
        InstData::Binary { op: BinaryOp::Bxor, args } => {
            if let Some(k) = iconst_of(body, args[1])
                && (k & mask_bits) == 0
            {
                return Some(simplify_demanded_bits(body, out, args[0], ty, mask_bits, depth + 1).unwrap_or(args[0]));
            }
            if let Some(k) = iconst_of(body, args[0])
                && (k & mask_bits) == 0
            {
                return Some(simplify_demanded_bits(body, out, args[1], ty, mask_bits, depth + 1).unwrap_or(args[1]));
            }
            None
        }
        InstData::Binary { op: BinaryOp::Bor, args } => {
            if let Some(k) = iconst_of(body, args[1])
                && (k & mask_bits) == 0
            {
                return Some(simplify_demanded_bits(body, out, args[0], ty, mask_bits, depth + 1).unwrap_or(args[0]));
            }
            if let Some(k) = iconst_of(body, args[0])
                && (k & mask_bits) == 0
            {
                return Some(simplify_demanded_bits(body, out, args[1], ty, mask_bits, depth + 1).unwrap_or(args[1]));
            }
            let s0 = simplify_demanded_bits(body, out, args[0], ty, mask_bits, depth + 1);
            let s1 = simplify_demanded_bits(body, out, args[1], ty, mask_bits, depth + 1);
            if s0.is_some() || s1.is_some() {
                return Some(crate::util::new_value(
                    body,
                    out,
                    InstData::Binary {
                        op: BinaryOp::Bor,
                        args: [s0.unwrap_or(args[0]), s1.unwrap_or(args[1])],
                    },
                    ty,
                ));
            }
            None
        }
        InstData::Binary { op: BinaryOp::Band, args } => {
            if let Some(k) = iconst_of(body, args[1])
                && (!k & ty.mask() & mask_bits) == 0
            {
                return Some(simplify_demanded_bits(body, out, args[0], ty, mask_bits, depth + 1).unwrap_or(args[0]));
            }
            if let Some(k) = iconst_of(body, args[0])
                && (!k & ty.mask() & mask_bits) == 0
            {
                return Some(simplify_demanded_bits(body, out, args[1], ty, mask_bits, depth + 1).unwrap_or(args[1]));
            }
            let sub_mask = iconst_of(body, args[1]).map_or(mask_bits, |k| mask_bits & k);
            let s0 = simplify_demanded_bits(body, out, args[0], ty, sub_mask, depth + 1);
            let s1 = simplify_demanded_bits(body, out, args[1], ty, mask_bits, depth + 1);
            if s0.is_some() || s1.is_some() {
                return Some(crate::util::new_value(
                    body,
                    out,
                    InstData::Binary {
                        op: BinaryOp::Band,
                        args: [s0.unwrap_or(args[0]), s1.unwrap_or(args[1])],
                    },
                    ty,
                ));
            }
            None
        }
        InstData::Unary { op: UnaryOp::Bnot, arg } => {
            let inner = simplify_demanded_bits(body, out, arg, ty, mask_bits, depth + 1)?;
            Some(crate::util::new_value(
                body,
                out,
                InstData::Unary {
                    op: UnaryOp::Bnot,
                    arg: inner,
                },
                ty,
            ))
        }
        _ => None,
    }
}

fn fold_icmp_umax(ty: Type, cond: IntCC, u_max: u128, k: u128) -> Option<bool> {
    if u_max < k {
        match cond {
            IntCC::Ult | IntCC::Ule | IntCC::Ne => return Some(true),
            IntCC::Uge | IntCC::Ugt | IntCC::Eq => return Some(false),
            _ => {}
        }
    } else if u_max == k {
        match cond {
            IntCC::Ule => return Some(true),
            IntCC::Ugt => return Some(false),
            _ => {}
        }
    }
    let smax = ty.mask() >> 1;
    if u_max <= smax {
        if k > smax {
            return match cond {
                IntCC::Slt | IntCC::Sle | IntCC::Eq => Some(false),
                IntCC::Sgt | IntCC::Sge | IntCC::Ne => Some(true),
                _ => None,
            };
        }
        if u_max < k {
            return match cond {
                IntCC::Slt | IntCC::Sle => Some(true),
                IntCC::Sge | IntCC::Sgt => Some(false),
                _ => None,
            };
        }
        if u_max == k {
            return match cond {
                IntCC::Sle => Some(true),
                IntCC::Sgt => Some(false),
                _ => None,
            };
        }
    }
    None
}

fn same_val_or_const(body: &Body, a: Value, b: Value) -> bool {
    if a == b {
        return true;
    }
    match (iconst_of(body, a), iconst_of(body, b)) {
        (Some(ca), Some(cb)) => body.value_type(a) == body.value_type(b) && ca == cb,
        _ => false,
    }
}

pub(crate) fn match_three_way_cmp(body: &Body, mut value: Value) -> Option<(Value, Value, bool, bool)> {
    while let Some(InstData::Cast {
        op: CastOp::Sext | CastOp::Trunc,
        arg,
        ..
    }) = def_data(body, value)
    {
        value = arg;
    }
    let Some(InstData::Binary {
        op: BinaryOp::Isub,
        args: [lhs, rhs],
    }) = def_data(body, value)
    else {
        return None;
    };
    let strip_zext = |v: Value| match def_data(body, v) {
        Some(InstData::Cast { op: CastOp::Zext, arg, .. }) => arg,
        _ => v,
    };
    let l = strip_zext(lhs);
    let r = strip_zext(rhs);
    let (Some(InstData::Icmp { cond: c1, args: a1 }), Some(InstData::Icmp { cond: c2, args: a2 })) = (def_data(body, l), def_data(body, r))
    else {
        return None;
    };
    let c2_norm = if same_val_or_const(body, a1[0], a2[0]) && same_val_or_const(body, a1[1], a2[1]) {
        c2
    } else if same_val_or_const(body, a1[0], a2[1]) && same_val_or_const(body, a1[1], a2[0]) {
        swap_cond(c2)
    } else {
        return None;
    };
    match (c1, c2_norm) {
        (IntCC::Sgt, IntCC::Slt) => Some((a1[0], a1[1], true, false)),
        (IntCC::Slt, IntCC::Sgt) => Some((a1[0], a1[1], true, true)),
        (IntCC::Ugt, IntCC::Ult) => Some((a1[0], a1[1], false, false)),
        (IntCC::Ult, IntCC::Ugt) => Some((a1[0], a1[1], false, true)),
        _ => None,
    }
}

fn edge_decided_args(body: &Body, cond: Value, taken: bool, call: BlockCall) -> Option<Vec<Value>> {
    let mut changed = false;
    let args = body
        .block_call_args(call)
        .iter()
        .map(|&arg| match def_data(body, arg) {
            Some(InstData::Select { args: [pick, yes, no] }) => match edge_decides(body, cond, taken, pick) {
                Some(true) => {
                    changed = true;
                    yes
                }
                Some(false) => {
                    changed = true;
                    no
                }
                None => arg,
            },
            _ => arg,
        })
        .collect();
    changed.then_some(args)
}

fn edge_decides(body: &Body, cond: Value, taken: bool, pick: Value) -> Option<bool> {
    if pick == cond {
        return Some(taken);
    }
    let Some(InstData::Icmp {
        cond: branch_cc,
        args: branch_args,
    }) = def_data(body, cond)
    else {
        return None;
    };
    let Some(InstData::Icmp {
        cond: pick_cc,
        args: pick_args,
    }) = def_data(body, pick)
    else {
        return None;
    };
    if pick_args != branch_args {
        return None;
    }
    if pick_cc == branch_cc {
        Some(taken)
    } else if pick_cc == invert_cc(branch_cc) {
        Some(!taken)
    } else {
        None
    }
}

fn const_vector(body: &Body, value: Value) -> Option<u128> {
    match def_data(body, value)? {
        InstData::Iconst { ty: Type::V128, imm } => Some(imm),
        InstData::Splat { lanes, arg } if !lanes.is_float() => {
            let lane = iconst_of(body, arg)?;
            Some((0..lanes.count()).fold(0, |bits, index| lanes.set(bits, index, lane)))
        }
        _ => None,
    }
}

fn bit_select(body: &Body, args: [Value; 2]) -> Option<(Value, Value, Value)> {
    for (take, keep) in [(args[0], args[1]), (args[1], args[0])] {
        let Some(InstData::Vector {
            op: VectorOp::And,
            args: [a, b],
            ..
        }) = def_data(body, take)
        else {
            continue;
        };
        let Some(InstData::Vector {
            op: VectorOp::AndNot,
            args: [mask, other],
            ..
        }) = def_data(body, keep)
        else {
            continue;
        };
        let (a, b, mask, other) = (body.resolve(a), body.resolve(b), body.resolve(mask), body.resolve(other));
        if a == mask {
            return Some((mask, b, other));
        }
        if b == mask {
            return Some((mask, a, other));
        }
    }
    None
}

fn unbiased(body: &Body, value: Value, lanes: Lanes) -> Option<Value> {
    let Some(InstData::Vector {
        op: VectorOp::Xor,
        args: [a, b],
        ..
    }) = def_data(body, value)
    else {
        return None;
    };
    let sign = (0..lanes.count()).fold(0, |bits, index| lanes.set(bits, index, 1 << (lanes.lane_bits() - 1)));
    if const_vector(body, b) == Some(sign) {
        return Some(body.resolve(a));
    }
    if const_vector(body, a) == Some(sign) {
        return Some(body.resolve(b));
    }
    None
}

fn select_min_max(body: &Body, args: [Value; 2]) -> Option<InstData> {
    let (mask, x, y) = bit_select(body, args)?;
    let (cond, x, y) = match def_data(body, mask)? {
        InstData::Vector {
            op: VectorOp::Xor,
            args: [a, b],
            ..
        } if const_vector(body, b) == Some(u128::MAX) => (body.resolve(a), y, x),
        InstData::Vector {
            op: VectorOp::Xor,
            args: [a, b],
            ..
        } if const_vector(body, a) == Some(u128::MAX) => (body.resolve(b), y, x),
        _ => (mask, x, y),
    };
    let InstData::Vector {
        op: VectorOp::CmpGtS,
        lanes,
        args: [u, v],
    } = def_data(body, cond)?
    else {
        return None;
    };
    let (u, v) = (body.resolve(u), body.resolve(v));
    let unsigned = unbiased(body, u, lanes).zip(unbiased(body, v, lanes)).map(|(u, v)| (u, v, true));
    for (u, v, unsigned) in unsigned.into_iter().chain([(u, v, false)]) {
        let max = if (u, v) == (x, y) {
            true
        } else if (u, v) == (y, x) {
            false
        } else {
            continue;
        };
        let unsigned = unsigned && !armed(Canary::OptMinMaxIgnoresBias);
        let op = match (max, unsigned) {
            (true, true) => VectorOp::MaxU,
            (false, true) => VectorOp::MinU,
            (true, false) => VectorOp::MaxS,
            (false, false) => VectorOp::MinS,
        };
        if op.legal(lanes) {
            return Some(InstData::Vector { op, lanes, args: [x, y] });
        }
    }
    None
}

fn unreachable_only(body: &Body, block: Block) -> bool {
    let insts = &body.blocks[block].insts;
    if armed(Canary::FoldDropsTrappingEdge) {
        return insts
            .last()
            .is_some_and(|inst| matches!(body.insts[*inst], InstData::Unreachable | InstData::Trap));
    }
    insts.len() == 1 && matches!(body.insts[insts[0]], InstData::Unreachable)
}

fn i64_of_zext(body: &Body, value: Value) -> Option<Value> {
    let Some(InstData::Cast { op: CastOp::Zext, arg, .. }) = def_data(body, value) else {
        return None;
    };
    (body.value_type(arg) == Type::I64).then_some(arg)
}

fn shift_amount_is(body: &Body, value: Value, amount: u128) -> bool {
    iconst_of(body, value).is_some_and(|k| (k & body.value_type(value).mask()) % 128 == amount)
}

fn wide_halves(body: &Body, wide: Value) -> Option<(Option<Value>, Option<Value>)> {
    let high = |value: Value| match def_data(body, value) {
        Some(InstData::Binary {
            op: BinaryOp::Ishl,
            args: [ext, k],
        }) if shift_amount_is(body, k, 64) => i64_of_zext(body, ext),
        _ => None,
    };
    if let Some(InstData::Binary {
        op: BinaryOp::Bor,
        args: [x, y],
    }) = def_data(body, wide)
    {
        return [(x, y), (y, x)]
            .into_iter()
            .find_map(|(h, l)| Some((Some(high(h)?), Some(i64_of_zext(body, l)?))));
    }
    if let Some(h) = high(wide) {
        return Some((Some(h), None));
    }
    i64_of_zext(body, wide).map(|l| (None, Some(l)))
}

fn funnel_parts(body: &Body, value: Value) -> Option<(Option<Value>, Option<Value>, Value)> {
    let Some(InstData::Binary {
        op: BinaryOp::Ushr,
        args: [shifted, k],
    }) = def_data(body, value)
    else {
        return None;
    };
    if !shift_amount_is(body, k, 64) {
        return None;
    }
    let Some(InstData::Binary {
        op: BinaryOp::Ishl,
        args: [wide, amount],
    }) = def_data(body, shifted)
    else {
        return None;
    };
    if !matches!(body.value_type(amount), Type::I8 | Type::I16 | Type::I32 | Type::I64)
        || (unsigned_bounds(body, amount, 0).1 >= 64 && !armed(Canary::FoldFunnelIgnoresBound))
    {
        return None;
    }
    let (hi, lo) = wide_halves(body, wide)?;
    Some((hi, lo, amount))
}

fn emit_funnel(body: &mut Body, out: &mut Vec<Inst>, hi: Option<Value>, lo: Option<Value>, amount: Value) -> Value {
    let amount_ty = body.value_type(amount);
    let high = hi.map(|h| {
        new_value(
            body,
            out,
            InstData::Binary {
                op: BinaryOp::Ishl,
                args: [h, amount],
            },
            Type::I64,
        )
    });
    let low = lo.map(|l| {
        let one = iconst(body, out, Type::I64, 1);
        let half = new_value(
            body,
            out,
            InstData::Binary {
                op: BinaryOp::Ushr,
                args: [l, one],
            },
            Type::I64,
        );
        let top = iconst(body, out, amount_ty, 63);
        let rest = new_value(
            body,
            out,
            InstData::Binary {
                op: BinaryOp::Bxor,
                args: [amount, top],
            },
            amount_ty,
        );
        new_value(
            body,
            out,
            InstData::Binary {
                op: BinaryOp::Ushr,
                args: [half, rest],
            },
            Type::I64,
        )
    });
    match (high, low) {
        (Some(h), Some(l)) => new_value(
            body,
            out,
            InstData::Binary {
                op: BinaryOp::Bor,
                args: [h, l],
            },
            Type::I64,
        ),
        (Some(value), None) | (None, Some(value)) => value,
        (None, None) => unreachable!("wide_halves returns a half"),
    }
}

fn mask_flag(body: &Body, value: Value) -> Option<Value> {
    let Some(InstData::Binary {
        op: BinaryOp::Isub,
        args: [zero, ext],
    }) = def_data(body, value)
    else {
        return None;
    };
    if iconst_of(body, zero) != Some(0) {
        return None;
    }
    let Some(InstData::Cast {
        op: CastOp::Zext,
        arg: flag,
        ..
    }) = def_data(body, ext)
    else {
        return None;
    };
    (armed(Canary::FoldMaskSelectIgnoresFlag) || unsigned_bounds(body, flag, 0).1 <= 1).then_some(flag)
}

fn masked(body: &Body, a: Value, b: Value) -> Option<(Value, bool, Value)> {
    [(a, b), (b, a)].into_iter().find_map(|(mask, other)| {
        if let Some(flag) = mask_flag(body, mask) {
            return Some((flag, false, other));
        }
        let Some(InstData::Unary { op: UnaryOp::Bnot, arg }) = def_data(body, mask) else {
            return None;
        };
        mask_flag(body, arg).map(|flag| (flag, true, other))
    })
}

fn mask_select(body: &mut Body, out: &mut Vec<Inst>, op: BinaryOp, ty: Type, a: Value, b: Value) -> Option<InstData> {
    match op {
        BinaryOp::Band => {
            let (flag, inverted, other) = masked(body, a, b)?;
            let zero = iconst(body, out, ty, 0);
            Some(InstData::Select {
                args: if inverted { [flag, zero, other] } else { [flag, other, zero] },
            })
        }
        BinaryOp::Bor => {
            let Some(InstData::Select { args: [c1, t1, f1] }) = def_data(body, a) else {
                return None;
            };
            let Some(InstData::Select { args: [c2, t2, f2] }) = def_data(body, b) else {
                return None;
            };
            if body.resolve(c1) != body.resolve(c2) {
                return None;
            }
            let pick = |x: Value, y: Value| {
                if iconst_of(body, x) == Some(0) {
                    Some(y)
                } else if iconst_of(body, y) == Some(0) {
                    Some(x)
                } else {
                    None
                }
            };
            Some(InstData::Select {
                args: [c1, pick(t1, t2)?, pick(f1, f2)?],
            })
        }
        _ => None,
    }
}
