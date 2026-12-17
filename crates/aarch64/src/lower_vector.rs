use crate::inst::{CselOp, FpToIntOp, FpUnOp, Inst};
use crate::lower::{Lower, Lowered, Vals, unsupported};
use crate::minst::{def, mod_, use_, v, x};
use crate::neon::{AesOp, Arr, Elem, Neon, Op2, Op3, ShaOp, ShaTwoOp, ShiftOp};
use crate::regs::{Cond, Fp, Reg as Hw, Size};
use nanorust_codegen::{RegClass, VReg};
use nanorust_ir::{ArmOp, Inst as IrInst, Lanes, Value, VectorOp, VectorReduceOp, VectorShiftOp, X86Op};
use nanorust_sim_core::{Canary, armed};

pub fn arr_of(lanes: Lanes) -> Arr {
    Arr::full(elem_of(lanes))
}

pub fn elem_of(lanes: Lanes) -> Elem {
    match lanes {
        Lanes::I8x16 => Elem::B,
        Lanes::I16x8 => Elem::H,
        Lanes::I32x4 | Lanes::F32x4 => Elem::S,
        Lanes::I64x2 | Lanes::F64x2 => Elem::D,
    }
}

fn lane_pattern(elem: Elem, lane: u64) -> u128 {
    let bits = elem.bits();
    let mut out = 0u128;
    for index in 0..elem.lanes() {
        out |= u128::from(lane) << (index * bits);
    }
    out
}

fn byte_mask_imm8(bits: u128) -> Option<u8> {
    let lo = bits as u64;
    if (bits >> 64) as u64 != lo {
        return None;
    }
    let mut imm8 = 0u8;
    for byte in 0..8 {
        match (lo >> (8 * byte)) & 0xff {
            0 => {}
            0xff => imm8 |= 1 << byte,
            _ => return None,
        }
    }
    Some(imm8)
}

fn match_permute(bytes: &[u8; 16]) -> Option<(Op3, Arr, bool, bool)> {
    const OPS: [Op3; 6] = [Op3::Zip1, Op3::Zip2, Op3::Uzp1, Op3::Uzp2, Op3::Trn1, Op3::Trn2];
    const ARRS: [Arr; 4] = [Arr::B16, Arr::H8, Arr::S4, Arr::D2];
    const ORDERS: [(bool, bool); 4] = [(false, true), (true, false), (false, false), (true, true)];
    for &(lhs_b, rhs_b) in &ORDERS {
        let lbase = if lhs_b { 16u8 } else { 0u8 };
        let rbase = if rhs_b { 16u8 } else { 0u8 };
        for &arr in &ARRS {
            let width = (arr.elem.bits() / 8) as usize;
            let lanes = 16 / width;
            for &op in &OPS {
                let mut expected = [0u8; 16];
                for lane in 0..lanes {
                    let (src_base, src_lane) = match op {
                        Op3::Zip1 => (if lane % 2 == 0 { lbase } else { rbase }, lane / 2),
                        Op3::Zip2 => (if lane % 2 == 0 { lbase } else { rbase }, lanes / 2 + lane / 2),
                        Op3::Uzp1 => {
                            if lane < lanes / 2 {
                                (lbase, lane * 2)
                            } else {
                                (rbase, (lane - lanes / 2) * 2)
                            }
                        }
                        Op3::Uzp2 => {
                            if lane < lanes / 2 {
                                (lbase, lane * 2 + 1)
                            } else {
                                (rbase, (lane - lanes / 2) * 2 + 1)
                            }
                        }
                        Op3::Trn1 => (if lane % 2 == 0 { lbase } else { rbase }, lane & !1),
                        Op3::Trn2 => (if lane % 2 == 0 { lbase } else { rbase }, lane | 1),
                        _ => unreachable!(),
                    };
                    for b in 0..width {
                        expected[lane * width + b] = src_base + (src_lane * width + b) as u8;
                    }
                }
                if expected == *bytes {
                    return Some((op, arr, lhs_b, rhs_b));
                }
            }
        }
    }
    None
}

impl Lower<'_> {
    pub(crate) fn neon(&mut self, inst: Neon, operands: &[nanorust_codegen::Operand]) {
        self.op(Inst::Neon(inst), operands);
    }

    pub(crate) fn v3(&mut self, op: Op3, arr: Arr, a: VReg, b: VReg) -> VReg {
        let dst = self.float();
        self.neon(
            Neon::Op3 {
                op,
                arr,
                rd: v(0),
                rn: v(1),
                rm: v(2),
            },
            &[def(dst), use_(a), use_(b)],
        );
        dst
    }

    pub(crate) fn v2(&mut self, op: Op2, arr: Arr, a: VReg) -> VReg {
        let dst = self.float();
        self.neon(
            Neon::Op2 {
                op,
                arr,
                rd: v(0),
                rn: v(1),
            },
            &[def(dst), use_(a)],
        );
        dst
    }

    fn v2_high(&mut self, op: Op2, arr: Arr, dst: VReg, a: VReg) {
        self.neon(
            Neon::Op2 {
                op,
                arr,
                rd: v(0),
                rn: v(1),
            },
            &[mod_(dst), use_(a)],
        );
    }

    fn bsl(&mut self, mask: VReg, when_set: VReg, when_clear: VReg) -> VReg {
        let dst = self.float();
        self.copy(RegClass::Float, dst, mask);
        self.neon(
            Neon::Op3 {
                op: Op3::Bsl,
                arr: Arr::B16,
                rd: v(0),
                rn: v(1),
                rm: v(2),
            },
            &[mod_(dst), use_(when_set), use_(when_clear)],
        );
        dst
    }

    fn shift_imm(&mut self, op: ShiftOp, arr: Arr, a: VReg, amount: u8) -> VReg {
        let dst = self.float();
        self.neon(
            Neon::Shift {
                op,
                arr,
                rd: v(0),
                rn: v(1),
                amount,
            },
            &[def(dst), use_(a)],
        );
        dst
    }

    fn dup_gpr(&mut self, arr: Arr, src: VReg) -> VReg {
        let dst = self.float();
        self.dup_gpr_into(arr, dst, src);
        dst
    }

    pub fn dup_gpr_into(&mut self, arr: Arr, dst: VReg, src: VReg) {
        self.neon(Neon::Dup { arr, rd: v(0), rn: x(1) }, &[def(dst), use_(src)]);
    }

    pub fn umov(&mut self, elem: Elem, dst: VReg, src: VReg, index: u8) {
        self.neon(
            Neon::Umov {
                elem,
                rd: x(0),
                rn: v(1),
                index,
            },
            &[def(dst), use_(src)],
        );
    }

    fn ins_gpr(&mut self, elem: Elem, dst: VReg, index: u8, src: VReg) {
        self.neon(
            Neon::InsGpr {
                elem,
                rd: v(0),
                index,
                rn: x(1),
            },
            &[mod_(dst), use_(src)],
        );
    }

    fn low_to_gpr(&mut self, dst: VReg, src: VReg) {
        self.op(
            Inst::FmovToGpr {
                ty: Fp::D,
                size: Size::X,
                rd: x(0),
                rn: v(1),
            },
            &[def(dst), use_(src)],
        );
    }

    fn gpr_to_low(&mut self, dst: VReg, src: VReg) {
        self.op(
            Inst::FmovFromGpr {
                ty: Fp::D,
                size: Size::X,
                rd: v(0),
                rn: x(1),
            },
            &[def(dst), use_(src)],
        );
    }

    pub fn vector_from_pair(&mut self, dst: VReg, lo: VReg, hi: VReg) {
        self.gpr_to_low(dst, lo);
        self.ins_gpr(Elem::D, dst, 1, hi);
    }

    pub fn vector_to_pair(&mut self, src: VReg, lo: VReg, hi: VReg) {
        self.low_to_gpr(lo, src);
        self.umov(Elem::D, hi, src, 1);
    }

    pub fn vector_const_into(&mut self, dst: VReg, bits: u128) {
        if let Some(imm8) = byte_mask_imm8(bits) {
            self.neon(Neon::Movi { rd: v(0), imm8 }, &[def(dst)]);
            return;
        }
        let byte = bits as u8;
        if lane_pattern(Elem::B, u64::from(byte)) == bits {
            self.neon(Neon::MoviB { rd: v(0), imm8: byte }, &[def(dst)]);
            return;
        }
        let lo = bits as u64;
        let hi = (bits >> 64) as u64;
        if hi == 0 {
            let src = self.imm_reg(lo, Size::X);
            self.gpr_to_low(dst, src);
            return;
        }
        if lo == hi {
            let word = lo as u32;
            if lane_pattern(Elem::S, u64::from(word)) == bits {
                let src = self.imm_reg(u64::from(word), Size::W);
                self.neon(
                    Neon::Dup {
                        arr: Arr::S4,
                        rd: v(0),
                        rn: x(1),
                    },
                    &[def(dst), use_(src)],
                );
            } else {
                let src = self.imm_reg(lo, Size::X);
                self.neon(
                    Neon::Dup {
                        arr: Arr::D2,
                        rd: v(0),
                        rn: x(1),
                    },
                    &[def(dst), use_(src)],
                );
            }
            return;
        }
        let lo_reg = self.imm_reg(lo, Size::X);
        let hi_reg = self.imm_reg(hi, Size::X);
        self.vector_from_pair(dst, lo_reg, hi_reg);
    }

    fn vector_const(&mut self, bits: u128) -> VReg {
        let dst = self.float();
        self.vector_const_into(dst, bits);
        dst
    }

    fn i64x2_mul(&mut self, a: VReg, b: VReg) -> VReg {
        let a_lo = self.v3(Op3::Uzp1, Arr::S4, a, a);
        let a_hi = self.v3(Op3::Uzp2, Arr::S4, a, a);
        let b_lo = self.v3(Op3::Uzp1, Arr::S4, b, b);
        let b_hi = self.v3(Op3::Uzp2, Arr::S4, b, b);
        let cross = self.v3(Op3::Umull, Arr::S2, a_hi, b_lo);
        self.neon(
            Neon::Mlal {
                unsigned: true,
                arr: Arr::S2,
                rd: v(0),
                rn: v(1),
                rm: v(2),
            },
            &[mod_(cross), use_(a_lo), use_(b_hi)],
        );
        let out = self.shift_imm(ShiftOp::Shl, Arr::D2, cross, 32);
        self.neon(
            Neon::Mlal {
                unsigned: true,
                arr: Arr::S2,
                rd: v(0),
                rn: v(1),
                rm: v(2),
            },
            &[mod_(out), use_(a_lo), use_(b_lo)],
        );
        out
    }

    fn v3_into(&mut self, op: Op3, arr: Arr, dst: VReg, a: VReg, b: VReg) {
        self.neon(
            Neon::Op3 {
                op,
                arr,
                rd: v(0),
                rn: v(1),
                rm: v(2),
            },
            &[def(dst), use_(a), use_(b)],
        );
    }

    fn vec_reg_low64(&mut self, value: Value) -> Lowered<VReg> {
        let resolved = self.resolve(value);
        if let Some(fp) = self.vector_param_fp.get(&resolved).copied() {
            return Ok(fp);
        }
        self.get_one(value)
    }

    pub fn lower_vector(&mut self, inst: IrInst, op: VectorOp, lanes: Lanes, args: [Value; 2]) -> Lowered<()> {
        let dst = self.result(inst, 0).one();
        if let Some(crate::lower::Fused::Rbit8 { src }) = self.fused_of(inst) {
            let src_v = self.get_one(src)?;
            self.neon(
                Neon::Op2 {
                    op: Op2::Rbit,
                    arr: Arr::B16,
                    rd: v(0),
                    rn: v(1),
                },
                &[def(dst), use_(src_v)],
            );
            return Ok(());
        }
        if let Some(crate::lower::Fused::Umull { a: lhs, b: rhs, arr }) = self.fused_of(inst) {
            let av = self.vec_reg_low64(lhs)?;
            let bv = self.vec_reg_low64(rhs)?;
            self.v3_into(Op3::Umull, arr, dst, av, bv);
            return Ok(());
        }
        if let Some(crate::lower::Fused::Umlal { acc, a: lhs, b: rhs, arr }) = self.fused_of(inst) {
            let acc_v = self.get_one(acc)?;
            let av = self.vec_reg_low64(lhs)?;
            let bv = self.vec_reg_low64(rhs)?;
            self.copy(RegClass::Float, dst, acc_v);
            self.neon(
                Neon::Mlal {
                    unsigned: true,
                    arr,
                    rd: v(0),
                    rn: v(1),
                    rm: v(2),
                },
                &[mod_(dst), use_(av), use_(bv)],
            );
            return Ok(());
        }
        let a = self.get_one(args[0])?;
        let b = self.get_one(args[1])?;
        let arr = arr_of(lanes);
        let float = lanes.is_float();
        let wide = arr.elem == Elem::D;
        let direct = match op {
            VectorOp::And => Some((Op3::And, Arr::B16, a, b)),
            VectorOp::Or => Some((Op3::Orr, Arr::B16, a, b)),
            VectorOp::Xor => Some((Op3::Eor, Arr::B16, a, b)),
            VectorOp::AndNot => Some((Op3::Bic, Arr::B16, b, a)),
            VectorOp::Add => Some((if float { Op3::Fadd } else { Op3::Add }, arr, a, b)),
            VectorOp::Sub => Some((if float { Op3::Fsub } else { Op3::Sub }, arr, a, b)),
            VectorOp::Mul if float => Some((Op3::Fmul, arr, a, b)),
            VectorOp::Mul if !wide => Some((Op3::Mul, arr, a, b)),
            VectorOp::Div => Some((Op3::Fdiv, arr, a, b)),
            VectorOp::MinS if !wide => Some((Op3::Smin, arr, a, b)),
            VectorOp::MaxS if !wide => Some((Op3::Smax, arr, a, b)),
            VectorOp::MinU if !wide => Some((Op3::Umin, arr, a, b)),
            VectorOp::MaxU if !wide => Some((Op3::Umax, arr, a, b)),
            VectorOp::CmpEq => Some((if float { Op3::Fcmeq } else { Op3::Cmeq }, arr, a, b)),
            VectorOp::CmpGtS => Some((Op3::Cmgt, arr, a, b)),
            VectorOp::CmpLt => Some((Op3::Fcmgt, arr, b, a)),
            VectorOp::CmpLe => Some((Op3::Fcmge, arr, b, a)),
            VectorOp::AvgU => Some((Op3::Urhadd, arr, a, b)),
            VectorOp::AddSatS => Some((Op3::Sqadd, arr, a, b)),
            VectorOp::AddSatU => Some((Op3::Uqadd, arr, a, b)),
            VectorOp::SubSatS => Some((Op3::Sqsub, arr, a, b)),
            VectorOp::SubSatU => Some((Op3::Uqsub, arr, a, b)),
            VectorOp::UnpackLo => Some((Op3::Zip1, arr, a, b)),
            VectorOp::UnpackHi => Some((Op3::Zip2, arr, a, b)),
            _ => None,
        };
        if let Some((op3, op_arr, lhs, rhs)) = direct {
            self.v3_into(op3, op_arr, dst, lhs, rhs);
            return Ok(());
        }
        let result = self.vector_op(op, lanes, a, b)?;
        self.copy(RegClass::Float, dst, result);
        Ok(())
    }

    fn vector_op(&mut self, op: VectorOp, lanes: Lanes, a: VReg, b: VReg) -> Lowered<VReg> {
        let arr = arr_of(lanes);
        let float = lanes.is_float();
        let wide = arr.elem == Elem::D;
        Ok(match op {
            VectorOp::And => self.v3(Op3::And, Arr::B16, a, b),
            VectorOp::Or => self.v3(Op3::Orr, Arr::B16, a, b),
            VectorOp::Xor => self.v3(Op3::Eor, Arr::B16, a, b),
            VectorOp::AndNot => self.v3(Op3::Bic, Arr::B16, b, a),
            VectorOp::Add => self.v3(if float { Op3::Fadd } else { Op3::Add }, arr, a, b),
            VectorOp::Sub => self.v3(if float { Op3::Fsub } else { Op3::Sub }, arr, a, b),
            VectorOp::Mul if float => self.v3(Op3::Fmul, arr, a, b),
            VectorOp::Mul if wide => self.i64x2_mul(a, b),
            VectorOp::Mul => self.v3(Op3::Mul, arr, a, b),
            VectorOp::Div => self.v3(Op3::Fdiv, arr, a, b),
            VectorOp::MinS | VectorOp::MaxS | VectorOp::MinU | VectorOp::MaxU if wide => {
                let signed = matches!(op, VectorOp::MinS | VectorOp::MaxS);
                let greater = self.v3(if signed { Op3::Cmgt } else { Op3::Cmhi }, arr, a, b);
                if matches!(op, VectorOp::MinS | VectorOp::MinU) {
                    self.bsl(greater, b, a)
                } else {
                    self.bsl(greater, a, b)
                }
            }
            VectorOp::MinS => self.v3(Op3::Smin, arr, a, b),
            VectorOp::MaxS => self.v3(Op3::Smax, arr, a, b),
            VectorOp::MinU => self.v3(Op3::Umin, arr, a, b),
            VectorOp::MaxU => self.v3(Op3::Umax, arr, a, b),
            VectorOp::CmpEq => self.v3(if float { Op3::Fcmeq } else { Op3::Cmeq }, arr, a, b),
            VectorOp::CmpGtS => self.v3(Op3::Cmgt, arr, a, b),
            VectorOp::CmpLt => self.v3(Op3::Fcmgt, arr, b, a),
            VectorOp::CmpLe => self.v3(Op3::Fcmge, arr, b, a),
            VectorOp::CmpUnord => {
                let left = self.v3(Op3::Fcmeq, arr, a, a);
                let right = self.v3(Op3::Fcmeq, arr, b, b);
                let both = self.v3(Op3::And, Arr::B16, left, right);
                self.v2(Op2::Not, Arr::B16, both)
            }
            VectorOp::AvgU => self.v3(Op3::Urhadd, arr, a, b),
            VectorOp::AddSatS => self.v3(Op3::Sqadd, arr, a, b),
            VectorOp::AddSatU => self.v3(Op3::Uqadd, arr, a, b),
            VectorOp::SubSatS => self.v3(Op3::Sqsub, arr, a, b),
            VectorOp::SubSatU => self.v3(Op3::Uqsub, arr, a, b),
            VectorOp::FMin => {
                let less = self.v3(Op3::Fcmgt, arr, b, a);
                self.bsl(less, a, b)
            }
            VectorOp::FMax => {
                let greater = self.v3(Op3::Fcmgt, arr, a, b);
                self.bsl(greater, a, b)
            }
            VectorOp::UnpackLo => self.v3(Op3::Zip1, arr, a, b),
            VectorOp::UnpackHi => self.v3(Op3::Zip2, arr, a, b),
            VectorOp::PackS | VectorOp::PackU => {
                let narrow = if lanes == Lanes::I16x8 { Elem::B } else { Elem::H };
                let convert = if op == VectorOp::PackS { Op2::Sqxtn } else { Op2::Sqxtun };
                let dst = self.v2(convert, Arr { elem: narrow, q: false }, a);
                self.v2_high(convert, Arr::full(narrow), dst, b);
                dst
            }
            VectorOp::MulHiS | VectorOp::MulHiU => {
                let multiply = if op == VectorOp::MulHiS { Op3::Smull } else { Op3::Umull };
                let low = self.v3(multiply, Arr::H4, a, b);
                let high = self.v3(multiply, Arr::H8, a, b);
                self.v3(Op3::Uzp2, Arr::H8, low, high)
            }
        })
    }

    pub fn lower_vector_shift(&mut self, inst: IrInst, op: VectorShiftOp, lanes: Lanes, args: [Value; 2]) -> Lowered<()> {
        let arr = arr_of(lanes);
        let bits = arr.elem.bits();
        let a = self.get_one(args[0])?;
        let dst = self.result(inst, 0).one();
        let amount_ty = self.value_type(args[1]);
        if let Some(amount) = self.const_of(args[1]) {
            let amount = amount & amount_ty.mask();
            let clamped = amount.min(u128::from(bits)) as u8;
            let result = match op {
                _ if clamped == 0 => a,
                VectorShiftOp::Shl | VectorShiftOp::ShrU if u32::from(clamped) == bits => self.vector_const(0),
                VectorShiftOp::Shl => self.shift_imm(ShiftOp::Shl, arr, a, clamped),
                VectorShiftOp::ShrU => self.shift_imm(ShiftOp::Ushr, arr, a, clamped),
                VectorShiftOp::ShrS => self.shift_imm(ShiftOp::Sshr, arr, a, clamped),
            };
            self.copy(RegClass::Float, dst, result);
            return Ok(());
        }
        let limit = self.imm_reg(u64::from(bits), Size::X);
        let clamped = self.int();
        match self.get(args[1])? {
            Vals::One(raw) => {
                let wide = self.extended(raw, amount_ty, false, Size::X);
                self.cmp_imm(Size::X, wide, u64::from(bits));
                self.csel(Size::X, clamped, limit, wide, Cond::Hi);
            }
            Vals::Two(lo, hi) => {
                let low = self.int();
                self.cmp_imm(Size::X, lo, u64::from(bits));
                self.csel(Size::X, low, limit, lo, Cond::Hi);
                self.cmp_imm(Size::X, hi, 0);
                self.csel(Size::X, clamped, limit, low, Cond::Ne);
            }
        }
        let count = if op == VectorShiftOp::Shl {
            clamped
        } else {
            let negated = self.int();
            self.op(
                Inst::AddShifted {
                    op: crate::inst::AddOp::Sub,
                    flags: false,
                    size: Size::X,
                    rd: x(0),
                    rn: Hw::ZR,
                    rm: x(1),
                    shift: crate::inst::Shift::Lsl,
                    amount: 0,
                },
                &[def(negated), use_(clamped)],
            );
            negated
        };
        let counts = self.dup_gpr(arr, count);
        let shift = if op == VectorShiftOp::ShrS { Op3::Sshl } else { Op3::Ushl };
        let result = self.v3(shift, arr, a, counts);
        self.copy(RegClass::Float, dst, result);
        Ok(())
    }

    pub fn lower_splat(&mut self, inst: IrInst, lanes: Lanes, arg: Value) -> Lowered<()> {
        let dst = self.result(inst, 0).one();
        if let Some(crate::lower::Fused::Ld1r { arr, addr }) = self.fused_of(inst) {
            let base = self.get_one(addr)?;
            self.neon(Neon::Ld1r { arr, rd: v(0), rn: x(1) }, &[def(dst), use_(base)]);
            return Ok(());
        }
        if let Some(crate::lower::Fused::DupLane { arr, src, index }) = self.fused_of(inst) {
            let vector = self.get_one(src)?;
            self.neon(
                Neon::DupElem {
                    arr,
                    rd: v(0),
                    rn: v(1),
                    index,
                },
                &[def(dst), use_(vector)],
            );
            return Ok(());
        }
        let arr = arr_of(lanes);
        if let Some(imm) = self.const_of(arg) {
            let mask = self.value_type(arg).mask();
            let lane = (imm & mask) as u64;
            self.vector_const_into(dst, lane_pattern(arr.elem, lane));
            return Ok(());
        }
        let src = self.get_one(arg)?;
        if lanes.is_float() {
            self.neon(
                Neon::DupElem {
                    arr,
                    rd: v(0),
                    rn: v(1),
                    index: 0,
                },
                &[def(dst), use_(src)],
            );
        } else {
            self.neon(Neon::Dup { arr, rd: v(0), rn: x(1) }, &[def(dst), use_(src)]);
        }
        Ok(())
    }

    pub fn lower_extract_lane(&mut self, inst: IrInst, lanes: Lanes, lane: u8, arg: Value) -> Lowered<()> {
        let src = self.get_one(arg)?;
        let dst = self.result(inst, 0).one();
        let elem = elem_of(lanes);
        if !lanes.is_float() {
            self.umov(elem, dst, src, lane);
        } else if lane == 0 {
            self.copy(RegClass::Float, dst, src);
        } else {
            self.neon(
                Neon::DupScalar {
                    elem,
                    rd: v(0),
                    rn: v(1),
                    index: lane,
                },
                &[def(dst), use_(src)],
            );
        }
        Ok(())
    }

    pub fn lower_insert_lane(&mut self, inst: IrInst, lanes: Lanes, lane: u8, args: [Value; 2]) -> Lowered<()> {
        if let Some(crate::lower::Fused::CopyVec { src }) = self.fused_of(inst) {
            let res = self.body.inst_results(inst)[0];
            let vector = self.get_one(src)?;
            if let Some(existing) = self.existing_val(res) {
                self.copy(RegClass::Float, existing.one(), vector);
            } else {
                self.set_val(res, Vals::One(vector));
            }
            return Ok(());
        }
        let dst = self.result(inst, 0).one();
        if let Some(crate::lower::Fused::GprToLowZeroHi { src }) = self.fused_of(inst) {
            let resolved = self.resolve(src);
            if let Some(fp_src) = self.vector_param_fp.get(&resolved).copied() {
                self.fp_unary(crate::inst::FpUnOp::Fmov, nanorust_ir::Type::F64, dst, fp_src);
                return Ok(());
            }
            let gpr = self.get_one(src)?;
            self.gpr_to_low(dst, gpr);
            return Ok(());
        }
        if let Some(crate::lower::Fused::CombineParams64 { lo, hi }) = self.fused_of(inst) {
            let lo_v = self.vec_reg_low64(lo)?;
            let hi_v = self.vec_reg_low64(hi)?;
            self.v3_into(Op3::Zip1, Arr::D2, dst, lo_v, hi_v);
            return Ok(());
        }
        if let Some(crate::lower::Fused::CombineLanes64 {
            lo_vec,
            lo_lane,
            hi_vec,
            hi_lane,
        }) = self.fused_of(inst)
        {
            let lo = self.get_one(lo_vec)?;
            let hi = self.get_one(hi_vec)?;
            if lo == hi && lo_lane == hi_lane {
                self.neon(
                    Neon::DupElem {
                        arr: Arr::D2,
                        rd: v(0),
                        rn: v(1),
                        index: lo_lane,
                    },
                    &[def(dst), use_(lo)],
                );
            } else if lo_lane == 0 && hi_lane == 0 {
                self.v3_into(Op3::Zip1, Arr::D2, dst, lo, hi);
            } else if lo_lane == 1 && hi_lane == 1 {
                self.v3_into(Op3::Zip2, Arr::D2, dst, lo, hi);
            } else if lo_lane == 1 && hi_lane == 0 {
                self.neon(
                    Neon::Ext {
                        rd: v(0),
                        rn: v(1),
                        rm: v(2),
                        index: 8,
                    },
                    &[def(dst), use_(lo), use_(hi)],
                );
            } else {
                self.copy(RegClass::Float, dst, lo);
                self.neon(
                    Neon::InsElem {
                        elem: Elem::D,
                        rd: v(0),
                        index: 1,
                        rn: v(1),
                        from: 1,
                    },
                    &[mod_(dst), use_(hi)],
                );
            }
            return Ok(());
        }
        if let Some(crate::lower::Fused::InsertLaneFromVec { base, src, src_lane }) = self.fused_of(inst) {
            let base_vec = self.get_one(base)?;
            let src_vec = self.get_one(src)?;
            let elem = elem_of(lanes);
            self.copy(RegClass::Float, dst, base_vec);
            self.neon(
                Neon::InsElem {
                    elem,
                    rd: v(0),
                    index: lane,
                    rn: v(1),
                    from: src_lane,
                },
                &[mod_(dst), use_(src_vec)],
            );
            return Ok(());
        }
        let vector = self.get_one(args[0])?;
        let value = self.get_one(args[1])?;
        let elem = elem_of(lanes);
        self.copy(RegClass::Float, dst, vector);
        if lanes.is_float() {
            self.neon(
                Neon::InsElem {
                    elem,
                    rd: v(0),
                    index: lane,
                    rn: v(1),
                    from: 0,
                },
                &[mod_(dst), use_(value)],
            );
        } else {
            self.ins_gpr(elem, dst, lane, value);
        }
        Ok(())
    }

    pub fn lower_movemask(&mut self, inst: IrInst, lanes: Lanes, arg: Value) -> Lowered<()> {
        let src = self.get_one(arg)?;
        let dst = self.result(inst, 0).one();
        let elem = elem_of(lanes);
        let arr = Arr::full(elem);
        let negative = self.v2(Op2::CmltZero, arr, src);
        let mut weights = 0u128;
        for index in 0..elem.lanes() {
            let weight = 1u128 << (index % 8);
            weights |= weight << (index * elem.bits());
        }
        let weight_reg = self.vector_const(weights);
        let weighted = self.v3(Op3::And, Arr::B16, negative, weight_reg);
        let summed = match elem {
            Elem::B => {
                let high = self.float();
                self.neon(
                    Neon::Ext {
                        rd: v(0),
                        rn: v(1),
                        rm: v(2),
                        index: 8,
                    },
                    &[def(high), use_(weighted), use_(weighted)],
                );
                let zipped = self.v3(Op3::Zip1, Arr::B16, weighted, high);
                let sum = self.v2(Op2::Addv, Arr::H8, zipped);
                self.umov(Elem::H, dst, sum, 0);
                return Ok(());
            }
            Elem::H => unreachable!("the verifier refuses movemask.i16x8"),
            Elem::S => self.v2(Op2::Addv, Arr::S4, weighted),
            Elem::D => self.v2(Op2::AddpScalar, Arr::D2, weighted),
        };
        self.umov(Elem::S, dst, summed, 0);
        Ok(())
    }

    pub fn lower_vector_reduce(&mut self, inst: IrInst, op: VectorReduceOp, lanes: Lanes, arg: Value) -> Lowered<()> {
        let src = self.get_one(arg)?;
        let dst = self.result(inst, 0).one();
        let elem = elem_of(lanes);
        let unsigned_as_signed = armed(Canary::Aarch64ReduceUnsignedAsSigned);
        let across = match op {
            VectorReduceOp::Add => Some(Op2::Addv),
            VectorReduceOp::MinS => Some(Op2::Sminv),
            VectorReduceOp::MaxS => Some(Op2::Smaxv),
            VectorReduceOp::MinU => Some(if unsigned_as_signed { Op2::Sminv } else { Op2::Uminv }),
            VectorReduceOp::MaxU => Some(if unsigned_as_signed { Op2::Smaxv } else { Op2::Umaxv }),
            VectorReduceOp::And | VectorReduceOp::Or | VectorReduceOp::Xor => None,
        };
        let reduced = match (across, elem) {
            (Some(op2), Elem::B | Elem::H | Elem::S) => self.v2(op2, Arr::full(elem), src),
            (Some(Op2::Addv), Elem::D) => self.v2(Op2::AddpScalar, Arr::D2, src),
            _ => {
                let mut acc = src;
                let mut bytes = 8;
                while bytes >= elem.bits() / 8 {
                    let rotated = self.float();
                    self.neon(
                        Neon::Ext {
                            rd: v(0),
                            rn: v(1),
                            rm: v(2),
                            index: bytes as u8,
                        },
                        &[def(rotated), use_(acc), use_(acc)],
                    );
                    acc = self.vector_op(op.lane_op(), lanes, acc, rotated)?;
                    bytes /= 2;
                }
                acc
            }
        };
        self.umov(elem, dst, reduced, 0);
        Ok(())
    }

    pub fn lower_shuffle(&mut self, inst: IrInst, args: [Value; 2], mask: u32) -> Lowered<()> {
        if let Some(crate::lower::Fused::WidenZero { src, arr }) = self.fused_of(inst) {
            let dst = self.result(inst, 0).one();
            let src_v = self.vec_reg_low64(src)?;
            self.neon(
                Neon::Op2 {
                    op: Op2::Ushll0,
                    arr,
                    rd: v(0),
                    rn: v(1),
                },
                &[def(dst), use_(src_v)],
            );
            return Ok(());
        }
        if let Some(crate::lower::Fused::Shrn { src, arr, amount }) = self.fused_of(inst) {
            let dst = self.result(inst, 0).one();
            let src_v = self.get_one(src)?;
            self.neon(
                Neon::Shrn {
                    arr,
                    rd: v(0),
                    rn: v(1),
                    amount,
                },
                &[def(dst), use_(src_v)],
            );
            return Ok(());
        }
        let mut bytes = self.body.shuffles[mask as usize];
        let same = self.body.resolve(args[0]) == self.body.resolve(args[1]);
        if same {
            for byte in &mut bytes {
                *byte %= 16;
            }
        }
        let a = self.get_one(args[0])?;
        let b = self.get_one(args[1])?;
        let dst = self.result(inst, 0).one();
        let result = self.shuffle_bytes(a, b, &bytes);
        self.copy(RegClass::Float, dst, result);
        Ok(())
    }

    fn table(&mut self, source: VReg, indices: [u8; 16]) -> VReg {
        let identity = indices.iter().enumerate().all(|(index, byte)| usize::from(*byte) == index);
        if identity {
            return source;
        }
        let index_reg = self.vector_const(u128::from_le_bytes(indices));
        self.v3(Op3::Tbl, Arr::B16, source, index_reg)
    }

    fn shuffle_bytes(&mut self, a: VReg, b: VReg, bytes: &[u8; 16]) -> VReg {
        assert!(bytes.iter().all(|byte| *byte < 32));
        if bytes.iter().enumerate().all(|(index, &byte)| usize::from(byte) == index) {
            return a;
        }
        if bytes.iter().enumerate().all(|(index, &byte)| usize::from(byte) == index + 16) {
            return b;
        }
        let start = bytes[0];
        let contiguous = bytes
            .iter()
            .enumerate()
            .all(|(index, byte)| usize::from(*byte) == usize::from(start) + index);
        if contiguous && start > 0 && start < 16 {
            let dst = self.float();
            self.neon(
                Neon::Ext {
                    rd: v(0),
                    rn: v(1),
                    rm: v(2),
                    index: start,
                },
                &[def(dst), use_(a), use_(b)],
            );
            return dst;
        }
        let wrapped = bytes
            .iter()
            .enumerate()
            .all(|(index, &byte)| usize::from(byte) == (usize::from(start) + index) % 32);
        if wrapped && start > 16 {
            let dst = self.float();
            self.neon(
                Neon::Ext {
                    rd: v(0),
                    rn: v(1),
                    rm: v(2),
                    index: start - 16,
                },
                &[def(dst), use_(b), use_(a)],
            );
            return dst;
        }
        for elem in [Elem::D, Elem::S, Elem::H, Elem::B] {
            let width = (elem.bits() / 8) as usize;
            let base = bytes[0];
            if usize::from(base) % width == 0 {
                let from_b = base >= 16;
                let lane = (base % 16) / width as u8;
                let splat = bytes.iter().enumerate().all(|(index, &byte)| byte == base + (index % width) as u8);
                if splat {
                    let src = if from_b { b } else { a };
                    let dst = self.float();
                    self.neon(
                        Neon::DupElem {
                            arr: Arr::full(elem),
                            rd: v(0),
                            rn: v(1),
                            index: lane,
                        },
                        &[def(dst), use_(src)],
                    );
                    return dst;
                }
            }
        }
        if let Some((op, arr, lhs_b, rhs_b)) = match_permute(bytes) {
            let lhs = if lhs_b { b } else { a };
            let rhs = if rhs_b { b } else { a };
            return self.v3(op, arr, lhs, rhs);
        }
        let from_a = bytes.iter().all(|byte| *byte < 16);
        let from_b = bytes.iter().all(|byte| *byte >= 16);
        if from_a {
            return self.table(a, *bytes);
        }
        if from_b {
            return self.table(b, bytes.map(|byte| byte - 16));
        }
        let left = self.table(a, bytes.map(|byte| if byte < 16 { byte } else { 0xff }));
        let right = self.table(b, bytes.map(|byte| if byte >= 16 { byte - 16 } else { 0xff }));
        self.v3(Op3::Orr, Arr::B16, left, right)
    }

    pub fn lower_arm(&mut self, inst: IrInst, op: ArmOp, args: &[Value]) -> Lowered<()> {
        assert!(args.len() == op.arity());
        let dst = self.result(inst, 0).one();
        if let Some((bytes, castagnoli)) = op.crc_bytes() {
            let acc = self.get_one(args[0])?;
            let data = self.get_one(args[1])?;
            self.neon(
                Neon::Crc32 {
                    bytes: bytes as u8,
                    castagnoli,
                    rd: x(0),
                    rn: x(1),
                    rm: x(2),
                },
                &[def(dst), use_(acc), use_(data)],
            );
            return Ok(());
        }
        if matches!(op, ArmOp::Bcax | ArmOp::Eor3) {
            let (a, b, c) = (self.get_one(args[0])?, self.get_one(args[1])?, self.get_one(args[2])?);
            let inst = if op == ArmOp::Bcax {
                Neon::Bcax {
                    rd: v(0),
                    rn: v(1),
                    rm: v(2),
                    ra: v(3),
                }
            } else {
                Neon::Eor3 {
                    rd: v(0),
                    rn: v(1),
                    rm: v(2),
                    ra: v(3),
                }
            };
            self.neon(inst, &[def(dst), use_(a), use_(b), use_(c)]);
            return Ok(());
        }
        if op == ArmOp::Rax1 {
            let (a, b) = (self.get_one(args[0])?, self.get_one(args[1])?);
            self.neon(
                Neon::Rax1 {
                    rd: v(0),
                    rn: v(1),
                    rm: v(2),
                },
                &[def(dst), use_(a), use_(b)],
            );
            return Ok(());
        }
        if op == ArmOp::Xar {
            let (a, b) = (self.get_one(args[0])?, self.get_one(args[1])?);
            let const_imm = self.const_of(args[2]).or_else(|| {
                if let Some(nanorust_ir::InstData::Cast { op, arg, .. }) = self.defining(args[2])
                    && matches!(
                        op,
                        nanorust_ir::CastOp::Zext | nanorust_ir::CastOp::Sext | nanorust_ir::CastOp::Trunc
                    )
                {
                    self.const_of(*arg)
                } else {
                    None
                }
            });
            if let Some(imm) = const_imm {
                self.neon(
                    Neon::Xar {
                        rd: v(0),
                        rn: v(1),
                        rm: v(2),
                        imm6: (imm & 63) as u8,
                    },
                    &[def(dst), use_(a), use_(b)],
                );
                return Ok(());
            }
            let out = self.float();
            {
                let shift = self.get_one(args[2])?;
                let xored = self.float();
                self.neon(
                    Neon::Op3 {
                        op: Op3::Eor,
                        arr: Arr::B16,
                        rd: v(0),
                        rn: v(1),
                        rm: v(2),
                    },
                    &[def(xored), use_(a), use_(b)],
                );
                let (lo_raw, hi_raw, lo_rot, hi_rot) = (self.int(), self.int(), self.int(), self.int());
                self.neon(
                    Neon::Umov {
                        elem: Elem::D,
                        rd: x(0),
                        rn: v(1),
                        index: 0,
                    },
                    &[def(lo_raw), use_(xored)],
                );
                self.neon(
                    Neon::Umov {
                        elem: Elem::D,
                        rd: x(0),
                        rn: v(1),
                        index: 1,
                    },
                    &[def(hi_raw), use_(xored)],
                );
                self.op(
                    Inst::DataProc2 {
                        op: crate::inst::Op2::Rorv,
                        size: Size::X,
                        rd: x(0),
                        rn: x(1),
                        rm: x(2),
                    },
                    &[def(lo_rot), use_(lo_raw), use_(shift)],
                );
                self.op(
                    Inst::DataProc2 {
                        op: crate::inst::Op2::Rorv,
                        size: Size::X,
                        rd: x(0),
                        rn: x(1),
                        rm: x(2),
                    },
                    &[def(hi_rot), use_(hi_raw), use_(shift)],
                );
                self.gpr_to_low(out, lo_rot);
                self.ins_gpr(Elem::D, out, 1, hi_rot);
            }
            self.copy(RegClass::Float, dst, out);
            return Ok(());
        }
        if matches!(op, ArmOp::Pmull64 | ArmOp::Pmull8) {
            let (a, b) = (self.get_one(args[0])?, self.get_one(args[1])?);
            let (left, right) = (self.float(), self.float());
            self.gpr_to_low(left, a);
            self.gpr_to_low(right, b);
            let product = self.float();
            self.neon(
                Neon::Pmull {
                    high: false,
                    wide: op == ArmOp::Pmull64,
                    rd: v(0),
                    rn: v(1),
                    rm: v(2),
                },
                &[def(product), use_(left), use_(right)],
            );
            self.copy(RegClass::Float, dst, product);
            return Ok(());
        }
        if op == ArmOp::Sha1h {
            let source = self.get_one(args[0])?;
            let (low, rotated) = (self.float(), self.float());
            self.gpr_to_low(low, source);
            self.neon(
                Neon::ShaTwo {
                    op: ShaTwoOp::Sha1h,
                    rd: v(0),
                    rn: v(1),
                },
                &[def(rotated), use_(low)],
            );
            self.neon(
                Neon::Umov {
                    elem: Elem::S,
                    rd: x(0),
                    rn: v(1),
                    index: 0,
                },
                &[def(dst), use_(rotated)],
            );
            return Ok(());
        }
        let first = self.get_one(args[0])?;
        let result = self.float();
        match op {
            ArmOp::Aesmc | ArmOp::Aesimc => {
                let aes = if op == ArmOp::Aesmc { AesOp::Aesmc } else { AesOp::Aesimc };
                self.neon(
                    Neon::Aes {
                        op: aes,
                        rd: v(0),
                        rn: v(1),
                    },
                    &[def(result), use_(first)],
                );
            }
            ArmOp::Aese | ArmOp::Aesd => {
                let key = self.get_one(args[1])?;
                let aes = if op == ArmOp::Aese { AesOp::Aese } else { AesOp::Aesd };
                self.copy(RegClass::Float, result, first);
                self.neon(
                    Neon::Aes {
                        op: aes,
                        rd: v(0),
                        rn: v(1),
                    },
                    &[mod_(result), use_(key)],
                );
            }
            ArmOp::Sha1su1 | ArmOp::Sha256su0 | ArmOp::Sha512su0 => {
                let second = self.get_one(args[1])?;
                self.copy(RegClass::Float, result, first);
                self.neon(
                    Neon::ShaTwo {
                        op: match op {
                            ArmOp::Sha1su1 => ShaTwoOp::Sha1su1,
                            ArmOp::Sha256su0 => ShaTwoOp::Sha256su0,
                            _ => ShaTwoOp::Sha512su0,
                        },
                        rd: v(0),
                        rn: v(1),
                    },
                    &[mod_(result), use_(second)],
                );
            }
            ArmOp::Sha1c
            | ArmOp::Sha1p
            | ArmOp::Sha1m
            | ArmOp::Sha1su0
            | ArmOp::Sha256h
            | ArmOp::Sha256h2
            | ArmOp::Sha256su1
            | ArmOp::Sha512h
            | ArmOp::Sha512h2
            | ArmOp::Sha512su1 => {
                let mut second = self.get_one(args[1])?;
                if matches!(op, ArmOp::Sha1c | ArmOp::Sha1p | ArmOp::Sha1m) {
                    let low = self.float();
                    self.gpr_to_low(low, second);
                    second = low;
                }
                let third = self.get_one(args[2])?;
                let sha = match op {
                    ArmOp::Sha1c => ShaOp::Sha1c,
                    ArmOp::Sha1p => ShaOp::Sha1p,
                    ArmOp::Sha1m => ShaOp::Sha1m,
                    ArmOp::Sha1su0 => ShaOp::Sha1su0,
                    ArmOp::Sha256h => ShaOp::Sha256h,
                    ArmOp::Sha256h2 => ShaOp::Sha256h2,
                    ArmOp::Sha256su1 => ShaOp::Sha256su1,
                    ArmOp::Sha512h => ShaOp::Sha512h,
                    ArmOp::Sha512h2 => ShaOp::Sha512h2,
                    _ => ShaOp::Sha512su1,
                };
                self.copy(RegClass::Float, result, first);
                self.neon(
                    Neon::Sha {
                        op: sha,
                        rd: v(0),
                        rn: v(1),
                        rm: v(2),
                    },
                    &[mod_(result), use_(second), use_(third)],
                );
            }
            ArmOp::Tbl1 => {
                let indices = self.get_one(args[1])?;
                self.v3_into(Op3::Tbl, Arr::B16, result, first, indices);
            }
            ArmOp::Sqdmulh16 | ArmOp::Sqdmulh32 => {
                let second = self.get_one(args[1])?;
                let arr = if op == ArmOp::Sqdmulh16 { Arr::H8 } else { Arr::S4 };
                self.v3_into(Op3::Sqdmulh, arr, result, first, second);
            }
            ArmOp::Umaxp8
            | ArmOp::Umaxp16
            | ArmOp::Umaxp32
            | ArmOp::Smaxp8
            | ArmOp::Smaxp16
            | ArmOp::Smaxp32
            | ArmOp::Uminp8
            | ArmOp::Uminp16
            | ArmOp::Uminp32
            | ArmOp::Sminp8
            | ArmOp::Sminp16
            | ArmOp::Sminp32 => {
                let second = self.get_one(args[1])?;
                let arr = match op {
                    ArmOp::Umaxp8 | ArmOp::Smaxp8 | ArmOp::Uminp8 | ArmOp::Sminp8 => Arr::B16,
                    ArmOp::Umaxp16 | ArmOp::Smaxp16 | ArmOp::Uminp16 | ArmOp::Sminp16 => Arr::H8,
                    _ => Arr::S4,
                };
                let neon_op = match op {
                    ArmOp::Umaxp8 | ArmOp::Umaxp16 | ArmOp::Umaxp32 => Op3::Umaxp,
                    ArmOp::Smaxp8 | ArmOp::Smaxp16 | ArmOp::Smaxp32 => Op3::Smaxp,
                    ArmOp::Uminp8 | ArmOp::Uminp16 | ArmOp::Uminp32 => Op3::Uminp,
                    _ => Op3::Sminp,
                };
                self.v3_into(neon_op, arr, result, first, second);
            }
            ArmOp::Uabd8 | ArmOp::Uabd16 | ArmOp::Uabd32 | ArmOp::Sabd8 | ArmOp::Sabd16 | ArmOp::Sabd32 => {
                let second = self.get_one(args[1])?;
                let arr = match op {
                    ArmOp::Uabd8 | ArmOp::Sabd8 => Arr::B16,
                    ArmOp::Uabd16 | ArmOp::Sabd16 => Arr::H8,
                    _ => Arr::S4,
                };
                let neon_op = match op {
                    ArmOp::Uabd8 | ArmOp::Uabd16 | ArmOp::Uabd32 => Op3::Uabd,
                    _ => Op3::Sabd,
                };
                self.v3_into(neon_op, arr, result, first, second);
            }
            ArmOp::Uhadd8 | ArmOp::Uhadd16 | ArmOp::Uhadd32 | ArmOp::Shadd8 | ArmOp::Shadd16 | ArmOp::Shadd32 => {
                let second = self.get_one(args[1])?;
                let arr = match op {
                    ArmOp::Uhadd8 | ArmOp::Shadd8 => Arr::B16,
                    ArmOp::Uhadd16 | ArmOp::Shadd16 => Arr::H8,
                    _ => Arr::S4,
                };
                let neon_op = match op {
                    ArmOp::Uhadd8 | ArmOp::Uhadd16 | ArmOp::Uhadd32 => Op3::Uhadd,
                    _ => Op3::Shadd,
                };
                self.v3_into(neon_op, arr, result, first, second);
            }
            ArmOp::Umaxv8
            | ArmOp::Umaxv16
            | ArmOp::Umaxv32
            | ArmOp::Smaxv8
            | ArmOp::Smaxv16
            | ArmOp::Smaxv32
            | ArmOp::Uminv8
            | ArmOp::Uminv16
            | ArmOp::Uminv32
            | ArmOp::Sminv8
            | ArmOp::Sminv16
            | ArmOp::Sminv32 => {
                let arr = match op {
                    ArmOp::Umaxv8 | ArmOp::Smaxv8 | ArmOp::Uminv8 | ArmOp::Sminv8 => Arr::B16,
                    ArmOp::Umaxv16 | ArmOp::Smaxv16 | ArmOp::Uminv16 | ArmOp::Sminv16 => Arr::H8,
                    _ => Arr::S4,
                };
                let elem = arr.elem;
                let neon_op = match op {
                    ArmOp::Umaxv8 | ArmOp::Umaxv16 | ArmOp::Umaxv32 => Op2::Umaxv,
                    ArmOp::Smaxv8 | ArmOp::Smaxv16 | ArmOp::Smaxv32 => Op2::Smaxv,
                    ArmOp::Uminv8 | ArmOp::Uminv16 | ArmOp::Uminv32 => Op2::Uminv,
                    _ => Op2::Sminv,
                };
                let reduced = self.v2(neon_op, arr, first);
                self.umov(elem, dst, reduced, 0);
                return Ok(());
            }
            ArmOp::Uaddlv8 | ArmOp::Uaddlv16 | ArmOp::Uaddlv32 | ArmOp::Saddlv8 | ArmOp::Saddlv16 | ArmOp::Saddlv32 => {
                let arr = match op {
                    ArmOp::Uaddlv8 | ArmOp::Saddlv8 => Arr::B16,
                    ArmOp::Uaddlv16 | ArmOp::Saddlv16 => Arr::H8,
                    _ => Arr::S4,
                };
                let neon_op = match op {
                    ArmOp::Uaddlv8 | ArmOp::Uaddlv16 | ArmOp::Uaddlv32 => Op2::Uaddlv,
                    _ => Op2::Saddlv,
                };
                let reduced = self.v2(neon_op, arr, first);
                let dest_elem = if matches!(op, ArmOp::Uaddlv32 | ArmOp::Saddlv32) {
                    Elem::D
                } else {
                    Elem::S
                };
                self.umov(dest_elem, dst, reduced, 0);
                return Ok(());
            }
            ArmOp::Rbit8 => {
                self.neon(
                    Neon::Op2 {
                        op: Op2::Rbit,
                        arr: Arr::B16,
                        rd: v(0),
                        rn: v(1),
                    },
                    &[def(result), use_(first)],
                );
            }
            ArmOp::Clz8 | ArmOp::Clz16 | ArmOp::Clz32 => {
                let arr = match op {
                    ArmOp::Clz8 => Arr::B16,
                    ArmOp::Clz16 => Arr::H8,
                    _ => Arr::S4,
                };
                self.neon(
                    Neon::Op2 {
                        op: Op2::Clz,
                        arr,
                        rd: v(0),
                        rn: v(1),
                    },
                    &[def(result), use_(first)],
                );
            }
            ArmOp::Fsqrt32
            | ArmOp::Fsqrt64
            | ArmOp::Frintn32
            | ArmOp::Frintn64
            | ArmOp::Fcvtns32
            | ArmOp::Fcvtns64
            | ArmOp::Fcvtnu32
            | ArmOp::Fcvtnu64
            | ArmOp::Fcvtps32
            | ArmOp::Fcvtps64
            | ArmOp::Fcvtpu32
            | ArmOp::Fcvtpu64
            | ArmOp::Fcvtms32
            | ArmOp::Fcvtms64
            | ArmOp::Fcvtmu32
            | ArmOp::Fcvtmu64
            | ArmOp::Fcvtzs32
            | ArmOp::Fcvtzs64
            | ArmOp::Fcvtzu32
            | ArmOp::Fcvtzu64
            | ArmOp::Fcvtas32
            | ArmOp::Fcvtas64
            | ArmOp::Fcvtau32
            | ArmOp::Fcvtau64
            | ArmOp::Frecpe32
            | ArmOp::Frecpe64
            | ArmOp::Frsqrte32
            | ArmOp::Frsqrte64
            | ArmOp::FrecpeS32
            | ArmOp::FrecpeD64
            | ArmOp::FrsqrteS32
            | ArmOp::FrsqrteD64 => {
                let (neon_op, arr) = match op {
                    ArmOp::Fsqrt32 => (Op2::Fsqrt, Arr::S4),
                    ArmOp::Fsqrt64 => (Op2::Fsqrt, Arr::D2),
                    ArmOp::Frintn32 => (Op2::Frintn, Arr::S4),
                    ArmOp::Frintn64 => (Op2::Frintn, Arr::D2),
                    ArmOp::Fcvtns32 => (Op2::Fcvtns, Arr::S4),
                    ArmOp::Fcvtns64 => (Op2::Fcvtns, Arr::D2),
                    ArmOp::Fcvtnu32 => (Op2::Fcvtnu, Arr::S4),
                    ArmOp::Fcvtnu64 => (Op2::Fcvtnu, Arr::D2),
                    ArmOp::Fcvtps32 => (Op2::Fcvtps, Arr::S4),
                    ArmOp::Fcvtps64 => (Op2::Fcvtps, Arr::D2),
                    ArmOp::Fcvtpu32 => (Op2::Fcvtpu, Arr::S4),
                    ArmOp::Fcvtpu64 => (Op2::Fcvtpu, Arr::D2),
                    ArmOp::Fcvtms32 => (Op2::Fcvtms, Arr::S4),
                    ArmOp::Fcvtms64 => (Op2::Fcvtms, Arr::D2),
                    ArmOp::Fcvtmu32 => (Op2::Fcvtmu, Arr::S4),
                    ArmOp::Fcvtmu64 => (Op2::Fcvtmu, Arr::D2),
                    ArmOp::Fcvtzs32 => (Op2::Fcvtzs, Arr::S4),
                    ArmOp::Fcvtzs64 => (Op2::Fcvtzs, Arr::D2),
                    ArmOp::Fcvtzu32 => (Op2::Fcvtzu, Arr::S4),
                    ArmOp::Fcvtzu64 => (Op2::Fcvtzu, Arr::D2),
                    ArmOp::Fcvtas32 => (Op2::Fcvtas, Arr::S4),
                    ArmOp::Fcvtas64 => (Op2::Fcvtas, Arr::D2),
                    ArmOp::Fcvtau32 => (Op2::Fcvtau, Arr::S4),
                    ArmOp::Fcvtau64 => (Op2::Fcvtau, Arr::D2),
                    ArmOp::Frecpe32 => (Op2::Frecpe, Arr::S4),
                    ArmOp::Frecpe64 => (Op2::Frecpe, Arr::D2),
                    ArmOp::Frsqrte32 => (Op2::Frsqrte, Arr::S4),
                    ArmOp::Frsqrte64 => (Op2::Frsqrte, Arr::D2),
                    ArmOp::FrecpeS32 => (Op2::FrecpeScalar, Arr::S2),
                    ArmOp::FrecpeD64 => (Op2::FrecpeScalar, Arr::D2),
                    ArmOp::FrsqrteS32 => (Op2::FrsqrteScalar, Arr::S2),
                    _ => (Op2::FrsqrteScalar, Arr::D2),
                };
                self.neon(
                    Neon::Op2 {
                        op: neon_op,
                        arr,
                        rd: v(0),
                        rn: v(1),
                    },
                    &[def(result), use_(first)],
                );
            }
            ArmOp::FcvtnsS32
            | ArmOp::FcvtnuS32
            | ArmOp::FcvtnsD64
            | ArmOp::FcvtnuD64
            | ArmOp::FcvtpsS32
            | ArmOp::FcvtpuS32
            | ArmOp::FcvtpsD64
            | ArmOp::FcvtpuD64
            | ArmOp::FcvtmsS32
            | ArmOp::FcvtmuS32
            | ArmOp::FcvtmsD64
            | ArmOp::FcvtmuD64
            | ArmOp::FcvtzsS32
            | ArmOp::FcvtzuS32
            | ArmOp::FcvtzsD64
            | ArmOp::FcvtzuD64
            | ArmOp::FcvtasS32
            | ArmOp::FcvtauS32
            | ArmOp::FcvtasD64
            | ArmOp::FcvtauD64 => {
                let (fp_op, ty, size) = match op {
                    ArmOp::FcvtnsS32 => (FpToIntOp::Fcvtns, Fp::S, Size::W),
                    ArmOp::FcvtnuS32 => (FpToIntOp::Fcvtnu, Fp::S, Size::W),
                    ArmOp::FcvtnsD64 => (FpToIntOp::Fcvtns, Fp::D, Size::X),
                    ArmOp::FcvtnuD64 => (FpToIntOp::Fcvtnu, Fp::D, Size::X),
                    ArmOp::FcvtpsS32 => (FpToIntOp::Fcvtps, Fp::S, Size::W),
                    ArmOp::FcvtpuS32 => (FpToIntOp::Fcvtpu, Fp::S, Size::W),
                    ArmOp::FcvtpsD64 => (FpToIntOp::Fcvtps, Fp::D, Size::X),
                    ArmOp::FcvtpuD64 => (FpToIntOp::Fcvtpu, Fp::D, Size::X),
                    ArmOp::FcvtmsS32 => (FpToIntOp::Fcvtms, Fp::S, Size::W),
                    ArmOp::FcvtmuS32 => (FpToIntOp::Fcvtmu, Fp::S, Size::W),
                    ArmOp::FcvtmsD64 => (FpToIntOp::Fcvtms, Fp::D, Size::X),
                    ArmOp::FcvtmuD64 => (FpToIntOp::Fcvtmu, Fp::D, Size::X),
                    ArmOp::FcvtzsS32 => (FpToIntOp::Fcvtzs, Fp::S, Size::W),
                    ArmOp::FcvtzuS32 => (FpToIntOp::Fcvtzu, Fp::S, Size::W),
                    ArmOp::FcvtzsD64 => (FpToIntOp::Fcvtzs, Fp::D, Size::X),
                    ArmOp::FcvtzuD64 => (FpToIntOp::Fcvtzu, Fp::D, Size::X),
                    ArmOp::FcvtasS32 => (FpToIntOp::Fcvtas, Fp::S, Size::W),
                    ArmOp::FcvtauS32 => (FpToIntOp::Fcvtau, Fp::S, Size::W),
                    ArmOp::FcvtasD64 => (FpToIntOp::Fcvtas, Fp::D, Size::X),
                    _ => (FpToIntOp::Fcvtau, Fp::D, Size::X),
                };
                self.op(
                    Inst::FpToInt {
                        op: fp_op,
                        ty,
                        size,
                        rd: x(0),
                        rn: v(1),
                    },
                    &[def(dst), use_(first)],
                );
                return Ok(());
            }
            ArmOp::Fmla32 | ArmOp::Fmla64 => {
                let second = self.get_one(args[1])?;
                let acc = self.get_one(args[2])?;
                let arr = if op == ArmOp::Fmla32 { Arr::S4 } else { Arr::D2 };
                self.copy(RegClass::Float, result, acc);
                self.neon(
                    Neon::Fmla {
                        arr,
                        rd: v(0),
                        rn: v(1),
                        rm: v(2),
                    },
                    &[mod_(result), use_(first), use_(second)],
                );
            }
            ArmOp::Shrn16 | ArmOp::Shrn32 | ArmOp::Shrn64 => {
                let arr = match op {
                    ArmOp::Shrn16 => Arr::B8,
                    ArmOp::Shrn32 => Arr::H4,
                    _ => Arr::S2,
                };
                let Some(shift_val) = self.const_of(args[1]) else {
                    return unsupported("non-constant arm.shrn shift");
                };
                if shift_val == 0 || shift_val > u128::from(arr.elem.bits()) {
                    return unsupported("arm.shrn shift out of range");
                }
                self.neon(
                    Neon::Shrn {
                        arr,
                        rd: v(0),
                        rn: v(1),
                        amount: shift_val as u8,
                    },
                    &[def(result), use_(first)],
                );
            }
            ArmOp::Sli8 | ArmOp::Sli16 | ArmOp::Sli32 | ArmOp::Sli64 => {
                let second = self.get_one(args[1])?;
                let arr = match op {
                    ArmOp::Sli8 => Arr::B16,
                    ArmOp::Sli16 => Arr::H8,
                    ArmOp::Sli32 => Arr::S4,
                    _ => Arr::D2,
                };
                let Some(shift_val) = self.const_of(args[2]) else {
                    return unsupported("non-constant arm.sli shift");
                };
                if shift_val >= u128::from(arr.elem.bits()) {
                    return unsupported("arm.sli shift out of range");
                }
                self.copy(RegClass::Float, result, first);
                self.neon(
                    Neon::Sli {
                        arr,
                        rd: v(0),
                        rn: v(1),
                        amount: shift_val as u8,
                    },
                    &[mod_(result), use_(second)],
                );
            }
            ArmOp::Tbl2 | ArmOp::Tbl3 | ArmOp::Tbl4 => {
                let table_len = match op {
                    ArmOp::Tbl2 => 2usize,
                    ArmOp::Tbl3 => 3usize,
                    _ => 4usize,
                };
                let indices = self.get_one(args[table_len])?;
                let mut tables = [first; 4];
                for k in 1..table_len {
                    tables[k] = self.get_one(args[k])?;
                }
                for (k, &table) in tables.iter().take(table_len).enumerate() {
                    self.push(crate::minst::MInst::Copy {
                        class: RegClass::Float,
                        dst: crate::minst::float_reg(16 + k as u8),
                        src: nanorust_codegen::Reg::Virtual(table),
                    });
                }
                self.push(crate::minst::MInst::Table {
                    len: table_len as u8,
                    tbx: false,
                    arr: Arr::B16,
                    dst: nanorust_codegen::Reg::Virtual(result),
                    index: nanorust_codegen::Reg::Virtual(indices),
                    table_base: 16,
                });
            }
            ArmOp::Tbx1 => {
                let table = self.get_one(args[1])?;
                let indices = self.get_one(args[2])?;
                self.copy(RegClass::Float, result, first);
                self.neon(
                    Neon::Table {
                        len: 1,
                        tbx: true,
                        arr: Arr::B16,
                        rd: v(0),
                        rn: v(1),
                        rm: v(2),
                    },
                    &[mod_(result), use_(table), use_(indices)],
                );
            }
            ArmOp::Tbx2 | ArmOp::Tbx3 | ArmOp::Tbx4 => {
                let table_len = match op {
                    ArmOp::Tbx2 => 2usize,
                    ArmOp::Tbx3 => 3usize,
                    _ => 4usize,
                };
                let indices = self.get_one(args[1 + table_len])?;
                let mut tables = [first; 4];
                for k in 0..table_len {
                    tables[k] = self.get_one(args[1 + k])?;
                }
                self.copy(RegClass::Float, result, first);
                for (k, &table) in tables.iter().take(table_len).enumerate() {
                    self.push(crate::minst::MInst::Copy {
                        class: RegClass::Float,
                        dst: crate::minst::float_reg(16 + k as u8),
                        src: nanorust_codegen::Reg::Virtual(table),
                    });
                }
                self.push(crate::minst::MInst::Table {
                    len: table_len as u8,
                    tbx: true,
                    arr: Arr::B16,
                    dst: nanorust_codegen::Reg::Virtual(result),
                    index: nanorust_codegen::Reg::Virtual(indices),
                    table_base: 16,
                });
            }
            ArmOp::Uzp1_8
            | ArmOp::Uzp1_16
            | ArmOp::Uzp1_32
            | ArmOp::Uzp1_64
            | ArmOp::Uzp2_8
            | ArmOp::Uzp2_16
            | ArmOp::Uzp2_32
            | ArmOp::Uzp2_64
            | ArmOp::Zip1_8
            | ArmOp::Zip1_16
            | ArmOp::Zip1_32
            | ArmOp::Zip1_64
            | ArmOp::Zip2_8
            | ArmOp::Zip2_16
            | ArmOp::Zip2_32
            | ArmOp::Zip2_64 => {
                let second = self.get_one(args[1])?;
                let arr = match op {
                    ArmOp::Uzp1_8 | ArmOp::Uzp2_8 | ArmOp::Zip1_8 | ArmOp::Zip2_8 => Arr::B16,
                    ArmOp::Uzp1_16 | ArmOp::Uzp2_16 | ArmOp::Zip1_16 | ArmOp::Zip2_16 => Arr::H8,
                    ArmOp::Uzp1_32 | ArmOp::Uzp2_32 | ArmOp::Zip1_32 | ArmOp::Zip2_32 => Arr::S4,
                    _ => Arr::D2,
                };
                let neon_op = match op {
                    ArmOp::Uzp1_8 | ArmOp::Uzp1_16 | ArmOp::Uzp1_32 | ArmOp::Uzp1_64 => Op3::Uzp1,
                    ArmOp::Uzp2_8 | ArmOp::Uzp2_16 | ArmOp::Uzp2_32 | ArmOp::Uzp2_64 => Op3::Uzp2,
                    ArmOp::Zip1_8 | ArmOp::Zip1_16 | ArmOp::Zip1_32 | ArmOp::Zip1_64 => Op3::Zip1,
                    _ => Op3::Zip2,
                };
                self.v3_into(neon_op, arr, result, first, second);
            }
            ArmOp::Sqxtn16
            | ArmOp::Sqxtn32
            | ArmOp::Sqxtn64
            | ArmOp::Uqxtn16
            | ArmOp::Uqxtn32
            | ArmOp::Uqxtn64
            | ArmOp::Sqxtun16
            | ArmOp::Sqxtun32
            | ArmOp::Sqxtun64 => {
                let arr = match op {
                    ArmOp::Sqxtn16 | ArmOp::Uqxtn16 | ArmOp::Sqxtun16 => Arr::B8,
                    ArmOp::Sqxtn32 | ArmOp::Uqxtn32 | ArmOp::Sqxtun32 => Arr::H4,
                    _ => Arr::S2,
                };
                let neon_op = match op {
                    ArmOp::Sqxtn16 | ArmOp::Sqxtn32 | ArmOp::Sqxtn64 => Op2::Sqxtn,
                    ArmOp::Uqxtn16 | ArmOp::Uqxtn32 | ArmOp::Uqxtn64 => Op2::Uqxtn,
                    _ => Op2::Sqxtun,
                };
                self.neon(
                    Neon::Op2 {
                        op: neon_op,
                        arr,
                        rd: v(0),
                        rn: v(1),
                    },
                    &[def(result), use_(first)],
                );
            }
            ArmOp::Umull8 | ArmOp::Umull16 | ArmOp::Umull32 | ArmOp::Smull8 | ArmOp::Smull16 | ArmOp::Smull32 => {
                let second = self.get_one(args[1])?;
                let arr = match op {
                    ArmOp::Umull8 | ArmOp::Smull8 => Arr::B8,
                    ArmOp::Umull16 | ArmOp::Smull16 => Arr::H4,
                    _ => Arr::S2,
                };
                let neon_op = match op {
                    ArmOp::Umull8 | ArmOp::Umull16 | ArmOp::Umull32 => Op3::Umull,
                    _ => Op3::Smull,
                };
                self.v3_into(neon_op, arr, result, first, second);
            }
            ArmOp::Uaddlp8 | ArmOp::Uaddlp16 | ArmOp::Uaddlp32 | ArmOp::Saddlp8 | ArmOp::Saddlp16 | ArmOp::Saddlp32 => {
                let arr = match op {
                    ArmOp::Uaddlp8 | ArmOp::Saddlp8 => Arr::B16,
                    ArmOp::Uaddlp16 | ArmOp::Saddlp16 => Arr::H8,
                    _ => Arr::S4,
                };
                let neon_op = match op {
                    ArmOp::Uaddlp8 | ArmOp::Uaddlp16 | ArmOp::Uaddlp32 => Op2::Uaddlp,
                    _ => Op2::Saddlp,
                };
                self.neon(
                    Neon::Op2 {
                        op: neon_op,
                        arr,
                        rd: v(0),
                        rn: v(1),
                    },
                    &[def(result), use_(first)],
                );
            }
            ArmOp::Addv8 | ArmOp::Addv16 | ArmOp::Addv32 => {
                let arr = match op {
                    ArmOp::Addv8 => Arr::B16,
                    ArmOp::Addv16 => Arr::H8,
                    _ => Arr::S4,
                };
                let reduced = self.v2(Op2::Addv, arr, first);
                self.umov(arr.elem, dst, reduced, 0);
                return Ok(());
            }
            ArmOp::Fmaxnm32
            | ArmOp::Fmaxnm64
            | ArmOp::Fminnm32
            | ArmOp::Fminnm64
            | ArmOp::Fmax32
            | ArmOp::Fmax64
            | ArmOp::Fmin32
            | ArmOp::Fmin64
            | ArmOp::Fmaxp32
            | ArmOp::Fmaxp32x2
            | ArmOp::Fmaxp64
            | ArmOp::Fminp32
            | ArmOp::Fminp32x2
            | ArmOp::Fminp64
            | ArmOp::Fmaxnmp32
            | ArmOp::Fmaxnmp32x2
            | ArmOp::Fmaxnmp64
            | ArmOp::Fminnmp32
            | ArmOp::Fminnmp32x2
            | ArmOp::Fminnmp64 => {
                let (neon_op, arr) = match op {
                    ArmOp::Fmaxnm32 => (Op3::Fmaxnm, Arr::S4),
                    ArmOp::Fmaxnm64 => (Op3::Fmaxnm, Arr::D2),
                    ArmOp::Fminnm32 => (Op3::Fminnm, Arr::S4),
                    ArmOp::Fminnm64 => (Op3::Fminnm, Arr::D2),
                    ArmOp::Fmax32 => (Op3::Fmax, Arr::S4),
                    ArmOp::Fmax64 => (Op3::Fmax, Arr::D2),
                    ArmOp::Fmin32 => (Op3::Fmin, Arr::S4),
                    ArmOp::Fmin64 => (Op3::Fmin, Arr::D2),
                    ArmOp::Fmaxp32 => (Op3::Fmaxp, Arr::S4),
                    ArmOp::Fmaxp32x2 => (Op3::Fmaxp, Arr::S2),
                    ArmOp::Fmaxp64 => (Op3::Fmaxp, Arr::D2),
                    ArmOp::Fminp32 => (Op3::Fminp, Arr::S4),
                    ArmOp::Fminp32x2 => (Op3::Fminp, Arr::S2),
                    ArmOp::Fminp64 => (Op3::Fminp, Arr::D2),
                    ArmOp::Fmaxnmp32 => (Op3::Fmaxnmp, Arr::S4),
                    ArmOp::Fmaxnmp32x2 => (Op3::Fmaxnmp, Arr::S2),
                    ArmOp::Fmaxnmp64 => (Op3::Fmaxnmp, Arr::D2),
                    ArmOp::Fminnmp32 => (Op3::Fminnmp, Arr::S4),
                    ArmOp::Fminnmp32x2 => (Op3::Fminnmp, Arr::S2),
                    _ => (Op3::Fminnmp, Arr::D2),
                };
                let second = self.get_one(args[1])?;
                self.neon(
                    Neon::Op3 {
                        op: neon_op,
                        arr,
                        rd: v(0),
                        rn: v(1),
                        rm: v(2),
                    },
                    &[def(result), use_(first), use_(second)],
                );
            }
            ArmOp::Fmaxnmv32 | ArmOp::Fminnmv32 | ArmOp::Fmaxv32 | ArmOp::Fminv32 => {
                let neon_op = match op {
                    ArmOp::Fmaxnmv32 => Op2::Fmaxnmv,
                    ArmOp::Fminnmv32 => Op2::Fminnmv,
                    ArmOp::Fmaxv32 => Op2::Fmaxv,
                    _ => Op2::Fminv,
                };
                self.neon(
                    Neon::Op2 {
                        op: neon_op,
                        arr: Arr::S4,
                        rd: v(0),
                        rn: v(1),
                    },
                    &[def(result), use_(first)],
                );
            }
            ArmOp::Faddv32 => {
                let paired = self.v3(Op3::Faddp, Arr::S4, first, first);
                self.neon(
                    Neon::Op2 {
                        op: Op2::FaddpScalar,
                        arr: Arr::S2,
                        rd: v(0),
                        rn: v(1),
                    },
                    &[def(result), use_(paired)],
                );
            }
            ArmOp::Faddv32x2 | ArmOp::Faddv64 => {
                let arr = if op == ArmOp::Faddv32x2 { Arr::S2 } else { Arr::D2 };
                self.neon(
                    Neon::Op2 {
                        op: Op2::FaddpScalar,
                        arr,
                        rd: v(0),
                        rn: v(1),
                    },
                    &[def(result), use_(first)],
                );
            }
            ArmOp::Faddp32
            | ArmOp::Faddp32x2
            | ArmOp::Faddp64
            | ArmOp::Fabd32
            | ArmOp::Fabd64
            | ArmOp::Fmulx32
            | ArmOp::Fmulx64
            | ArmOp::FmulxS32
            | ArmOp::FmulxD64
            | ArmOp::Frecps32
            | ArmOp::Frecps64
            | ArmOp::FrecpsS32
            | ArmOp::FrecpsD64
            | ArmOp::Frsqrts32
            | ArmOp::Frsqrts64
            | ArmOp::FrsqrtsS32
            | ArmOp::FrsqrtsD64
            | ArmOp::Facge32
            | ArmOp::Facge64
            | ArmOp::Facgt32
            | ArmOp::Facgt64
            | ArmOp::Sqshl8
            | ArmOp::Sqshl16
            | ArmOp::Sqshl32
            | ArmOp::Sqshl64
            | ArmOp::Uqshl8
            | ArmOp::Uqshl16
            | ArmOp::Uqshl32
            | ArmOp::Uqshl64
            | ArmOp::Srshl8
            | ArmOp::Srshl16
            | ArmOp::Srshl32
            | ArmOp::Srshl64
            | ArmOp::Urshl8
            | ArmOp::Urshl16
            | ArmOp::Urshl32
            | ArmOp::Urshl64
            | ArmOp::Sqrshl8
            | ArmOp::Sqrshl16
            | ArmOp::Sqrshl32
            | ArmOp::Sqrshl64
            | ArmOp::Uqrshl8
            | ArmOp::Uqrshl16
            | ArmOp::Uqrshl32
            | ArmOp::Uqrshl64
            | ArmOp::Shsub8
            | ArmOp::Shsub16
            | ArmOp::Shsub32
            | ArmOp::Uhsub8
            | ArmOp::Uhsub16
            | ArmOp::Uhsub32
            | ArmOp::Sqdmull16
            | ArmOp::Sqdmull32
            | ArmOp::Raddhn16
            | ArmOp::Raddhn32
            | ArmOp::Raddhn64
            | ArmOp::Rsubhn16
            | ArmOp::Rsubhn32
            | ArmOp::Rsubhn64 => {
                let (neon_op, arr) = match op {
                    ArmOp::Faddp32 => (Op3::Faddp, Arr::S4),
                    ArmOp::Faddp32x2 => (Op3::Faddp, Arr::S2),
                    ArmOp::Faddp64 => (Op3::Faddp, Arr::D2),
                    ArmOp::Fabd32 => (Op3::Fabd, Arr::S4),
                    ArmOp::Fabd64 => (Op3::Fabd, Arr::D2),
                    ArmOp::Fmulx32 => (Op3::Fmulx, Arr::S4),
                    ArmOp::Fmulx64 => (Op3::Fmulx, Arr::D2),
                    ArmOp::FmulxS32 => (Op3::FmulxScalar, Arr::S2),
                    ArmOp::FmulxD64 => (Op3::FmulxScalar, Arr::D2),
                    ArmOp::Frecps32 => (Op3::Frecps, Arr::S4),
                    ArmOp::Frecps64 => (Op3::Frecps, Arr::D2),
                    ArmOp::FrecpsS32 => (Op3::FrecpsScalar, Arr::S2),
                    ArmOp::FrecpsD64 => (Op3::FrecpsScalar, Arr::D2),
                    ArmOp::Frsqrts32 => (Op3::Frsqrts, Arr::S4),
                    ArmOp::Frsqrts64 => (Op3::Frsqrts, Arr::D2),
                    ArmOp::FrsqrtsS32 => (Op3::FrsqrtsScalar, Arr::S2),
                    ArmOp::FrsqrtsD64 => (Op3::FrsqrtsScalar, Arr::D2),
                    ArmOp::Facge32 => (Op3::Facge, Arr::S4),
                    ArmOp::Facge64 => (Op3::Facge, Arr::D2),
                    ArmOp::Facgt32 => (Op3::Facgt, Arr::S4),
                    ArmOp::Facgt64 => (Op3::Facgt, Arr::D2),
                    ArmOp::Sqshl8 => (Op3::Sqshl, Arr::B16),
                    ArmOp::Sqshl16 => (Op3::Sqshl, Arr::H8),
                    ArmOp::Sqshl32 => (Op3::Sqshl, Arr::S4),
                    ArmOp::Sqshl64 => (Op3::Sqshl, Arr::D2),
                    ArmOp::Uqshl8 => (Op3::Uqshl, Arr::B16),
                    ArmOp::Uqshl16 => (Op3::Uqshl, Arr::H8),
                    ArmOp::Uqshl32 => (Op3::Uqshl, Arr::S4),
                    ArmOp::Uqshl64 => (Op3::Uqshl, Arr::D2),
                    ArmOp::Srshl8 => (Op3::Srshl, Arr::B16),
                    ArmOp::Srshl16 => (Op3::Srshl, Arr::H8),
                    ArmOp::Srshl32 => (Op3::Srshl, Arr::S4),
                    ArmOp::Srshl64 => (Op3::Srshl, Arr::D2),
                    ArmOp::Urshl8 => (Op3::Urshl, Arr::B16),
                    ArmOp::Urshl16 => (Op3::Urshl, Arr::H8),
                    ArmOp::Urshl32 => (Op3::Urshl, Arr::S4),
                    ArmOp::Urshl64 => (Op3::Urshl, Arr::D2),
                    ArmOp::Sqrshl8 => (Op3::Sqrshl, Arr::B16),
                    ArmOp::Sqrshl16 => (Op3::Sqrshl, Arr::H8),
                    ArmOp::Sqrshl32 => (Op3::Sqrshl, Arr::S4),
                    ArmOp::Sqrshl64 => (Op3::Sqrshl, Arr::D2),
                    ArmOp::Uqrshl8 => (Op3::Uqrshl, Arr::B16),
                    ArmOp::Uqrshl16 => (Op3::Uqrshl, Arr::H8),
                    ArmOp::Uqrshl32 => (Op3::Uqrshl, Arr::S4),
                    ArmOp::Uqrshl64 => (Op3::Uqrshl, Arr::D2),
                    ArmOp::Shsub8 => (Op3::Shsub, Arr::B16),
                    ArmOp::Shsub16 => (Op3::Shsub, Arr::H8),
                    ArmOp::Shsub32 => (Op3::Shsub, Arr::S4),
                    ArmOp::Uhsub8 => (Op3::Uhsub, Arr::B16),
                    ArmOp::Uhsub16 => (Op3::Uhsub, Arr::H8),
                    ArmOp::Uhsub32 => (Op3::Uhsub, Arr::S4),
                    ArmOp::Sqdmull16 => (Op3::Sqdmull, Arr::H4),
                    ArmOp::Sqdmull32 => (Op3::Sqdmull, Arr::S2),
                    ArmOp::Raddhn16 => (Op3::Raddhn, Arr::B8),
                    ArmOp::Raddhn32 => (Op3::Raddhn, Arr::H4),
                    ArmOp::Raddhn64 => (Op3::Raddhn, Arr::S2),
                    ArmOp::Rsubhn16 => (Op3::Rsubhn, Arr::B8),
                    ArmOp::Rsubhn32 => (Op3::Rsubhn, Arr::H4),
                    _ => (Op3::Rsubhn, Arr::S2),
                };
                let second = self.get_one(args[1])?;
                self.neon(
                    Neon::Op3 {
                        op: neon_op,
                        arr,
                        rd: v(0),
                        rn: v(1),
                        rm: v(2),
                    },
                    &[def(result), use_(first), use_(second)],
                );
            }
            ArmOp::Frinti32
            | ArmOp::Frinti64
            | ArmOp::Sqabs8
            | ArmOp::Sqabs16
            | ArmOp::Sqabs32
            | ArmOp::Sqabs64
            | ArmOp::Sqneg8
            | ArmOp::Sqneg16
            | ArmOp::Sqneg32
            | ArmOp::Sqneg64
            | ArmOp::Cls8
            | ArmOp::Cls16
            | ArmOp::Cls32
            | ArmOp::Fcvtxn64 => {
                let (neon_op, arr) = match op {
                    ArmOp::Frinti32 => (Op2::Frinti, Arr::S4),
                    ArmOp::Frinti64 => (Op2::Frinti, Arr::D2),
                    ArmOp::Sqabs8 => (Op2::Sqabs, Arr::B16),
                    ArmOp::Sqabs16 => (Op2::Sqabs, Arr::H8),
                    ArmOp::Sqabs32 => (Op2::Sqabs, Arr::S4),
                    ArmOp::Sqabs64 => (Op2::Sqabs, Arr::D2),
                    ArmOp::Sqneg8 => (Op2::Sqneg, Arr::B16),
                    ArmOp::Sqneg16 => (Op2::Sqneg, Arr::H8),
                    ArmOp::Sqneg32 => (Op2::Sqneg, Arr::S4),
                    ArmOp::Sqneg64 => (Op2::Sqneg, Arr::D2),
                    ArmOp::Cls8 => (Op2::Cls, Arr::B16),
                    ArmOp::Cls16 => (Op2::Cls, Arr::H8),
                    ArmOp::Cls32 => (Op2::Cls, Arr::S4),
                    _ => (Op2::Fcvtxn, Arr::S2),
                };
                self.neon(
                    Neon::Op2 {
                        op: neon_op,
                        arr,
                        rd: v(0),
                        rn: v(1),
                    },
                    &[def(result), use_(first)],
                );
            }
            ArmOp::FrintiS32 | ArmOp::FrintiD64 => {
                let ty = if op == ArmOp::FrintiS32 { Fp::S } else { Fp::D };
                self.op(
                    Inst::FpUnary {
                        op: FpUnOp::Frinti,
                        ty,
                        rd: v(0),
                        rn: v(1),
                    },
                    &[def(result), use_(first)],
                );
            }
            ArmOp::Rshrn16
            | ArmOp::Rshrn32
            | ArmOp::Rshrn64
            | ArmOp::FcvtzsFixed32
            | ArmOp::FcvtzsFixed64
            | ArmOp::FcvtzuFixed32
            | ArmOp::FcvtzuFixed64
            | ArmOp::ScvtfFixed32
            | ArmOp::ScvtfFixed64
            | ArmOp::UcvtfFixed32
            | ArmOp::UcvtfFixed64 => {
                let (shift_op, arr) = match op {
                    ArmOp::Rshrn16 => (ShiftOp::Rshrn, Arr::B8),
                    ArmOp::Rshrn32 => (ShiftOp::Rshrn, Arr::H4),
                    ArmOp::Rshrn64 => (ShiftOp::Rshrn, Arr::S2),
                    ArmOp::FcvtzsFixed32 => (ShiftOp::FcvtzsFixed, Arr::S4),
                    ArmOp::FcvtzsFixed64 => (ShiftOp::FcvtzsFixed, Arr::D2),
                    ArmOp::FcvtzuFixed32 => (ShiftOp::FcvtzuFixed, Arr::S4),
                    ArmOp::FcvtzuFixed64 => (ShiftOp::FcvtzuFixed, Arr::D2),
                    ArmOp::ScvtfFixed32 => (ShiftOp::ScvtfFixed, Arr::S4),
                    ArmOp::ScvtfFixed64 => (ShiftOp::ScvtfFixed, Arr::D2),
                    ArmOp::UcvtfFixed32 => (ShiftOp::UcvtfFixed, Arr::S4),
                    _ => (ShiftOp::UcvtfFixed, Arr::D2),
                };
                let Some(shift_val) = self.const_of(args[1]) else {
                    return unsupported("non-constant arm fixed/rshrn shift");
                };
                if shift_val == 0 || shift_val > u128::from(arr.elem.bits()) {
                    return unsupported("arm fixed/rshrn shift out of range");
                }
                self.neon(
                    Neon::Shift {
                        op: shift_op,
                        arr,
                        rd: v(0),
                        rn: v(1),
                        amount: shift_val as u8,
                    },
                    &[def(result), use_(first)],
                );
            }
            ArmOp::FcvtzsFixedS32 | ArmOp::FcvtzsFixedD64 | ArmOp::FcvtzuFixedS32 | ArmOp::FcvtzuFixedD64 => {
                let (shift_op, arr, fp, size) = match op {
                    ArmOp::FcvtzsFixedS32 => (ShiftOp::FcvtzsFixedScalar, Arr::S2, Fp::S, Size::W),
                    ArmOp::FcvtzsFixedD64 => (ShiftOp::FcvtzsFixedScalar, Arr::D2, Fp::D, Size::X),
                    ArmOp::FcvtzuFixedS32 => (ShiftOp::FcvtzuFixedScalar, Arr::S2, Fp::S, Size::W),
                    _ => (ShiftOp::FcvtzuFixedScalar, Arr::D2, Fp::D, Size::X),
                };
                let Some(shift_val) = self.const_of(args[1]) else {
                    return unsupported("non-constant arm fixed shift");
                };
                if shift_val == 0 || shift_val > u128::from(arr.elem.bits()) {
                    return unsupported("arm fixed shift out of range");
                }
                self.neon(
                    Neon::Shift {
                        op: shift_op,
                        arr,
                        rd: v(0),
                        rn: v(1),
                        amount: shift_val as u8,
                    },
                    &[def(result), use_(first)],
                );
                self.op(
                    Inst::FmovToGpr {
                        ty: fp,
                        size,
                        rd: x(0),
                        rn: v(1),
                    },
                    &[def(dst), use_(result)],
                );
                return Ok(());
            }
            ArmOp::ScvtfFixedS32 | ArmOp::ScvtfFixedD64 | ArmOp::UcvtfFixedS32 | ArmOp::UcvtfFixedD64 => {
                let (shift_op, arr, fp, size) = match op {
                    ArmOp::ScvtfFixedS32 => (ShiftOp::ScvtfFixedScalar, Arr::S2, Fp::S, Size::W),
                    ArmOp::ScvtfFixedD64 => (ShiftOp::ScvtfFixedScalar, Arr::D2, Fp::D, Size::X),
                    ArmOp::UcvtfFixedS32 => (ShiftOp::UcvtfFixedScalar, Arr::S2, Fp::S, Size::W),
                    _ => (ShiftOp::UcvtfFixedScalar, Arr::D2, Fp::D, Size::X),
                };
                let Some(shift_val) = self.const_of(args[1]) else {
                    return unsupported("non-constant arm fixed shift");
                };
                if shift_val == 0 || shift_val > u128::from(arr.elem.bits()) {
                    return unsupported("arm fixed shift out of range");
                }
                let src_fp = self.float();
                self.op(
                    Inst::FmovFromGpr {
                        ty: fp,
                        size,
                        rd: v(0),
                        rn: x(1),
                    },
                    &[def(src_fp), use_(first)],
                );
                self.neon(
                    Neon::Shift {
                        op: shift_op,
                        arr,
                        rd: v(0),
                        rn: v(1),
                        amount: shift_val as u8,
                    },
                    &[def(result), use_(src_fp)],
                );
            }
            _ => unreachable!("crc and pmull return above"),
        }
        self.copy(RegClass::Float, dst, result);
        Ok(())
    }

    pub fn lower_x86(&mut self, inst: IrInst, op: X86Op, args: &[Value]) -> Lowered<()> {
        if matches!(op, X86Op::Fmadd64 | X86Op::Fmadd32) && args.len() == 3 {
            let ty = if op == X86Op::Fmadd64 {
                crate::regs::Fp::D
            } else {
                crate::regs::Fp::S
            };
            let a = self.get_one(args[0])?;
            let b = self.get_one(args[1])?;
            let c = self.get_one(args[2])?;
            let dst = self.result(inst, 0).one();
            self.op(
                Inst::FpMulAdd {
                    op: crate::inst::FpMulAddOp::Fmadd,
                    ty,
                    rd: v(0),
                    rn: v(1),
                    rm: v(2),
                    ra: v(3),
                },
                &[def(dst), use_(a), use_(b), use_(c)],
            );
            return Ok(());
        }
        if op == X86Op::Pshufb && args.len() == 2 {
            let table = self.get_one(args[0])?;
            let indices = self.get_one(args[1])?;
            let idx_lt16 = match self.defining(args[1]) {
                Some(nanorust_ir::InstData::Vector {
                    op: VectorOp::And,
                    args: a,
                    ..
                }) => {
                    let check_mask = |v: Value| -> bool {
                        matches!(
                            self.defining(v),
                            Some(nanorust_ir::InstData::Iconst { ty: nanorust_ir::Type::V128, imm })
                                if (imm & 0xf0f0_f0f0_f0f0_f0f0_f0f0_f0f0_f0f0_f0f0u128) == 0
                        )
                    };
                    check_mask(a[0]) || check_mask(a[1])
                }
                _ => false,
            };
            let tbl_idx = if idx_lt16 {
                indices
            } else {
                let mask = self.vector_const(0x8f8f_8f8f_8f8f_8f8f_8f8f_8f8f_8f8f_8f8fu128);
                self.v3(Op3::And, Arr::B16, indices, mask)
            };
            let result = self.v3(Op3::Tbl, Arr::B16, table, tbl_idx);
            let dst = self.result(inst, 0).one();
            self.copy(RegClass::Float, dst, result);
            return Ok(());
        }
        if !matches!(op, X86Op::Pmaddwd | X86Op::Psadbw) || args.len() != 2 {
            return unsupported(format!("x86 operation {op} on AArch64"));
        }
        let a = self.get_one(args[0])?;
        let b = self.get_one(args[1])?;
        let dst = self.result(inst, 0).one();
        let result = if op == X86Op::Pmaddwd {
            let low = self.v3(Op3::Smull, Arr::H4, a, b);
            let high = self.v3(Op3::Smull, Arr::H8, a, b);
            self.v3(Op3::Addp, Arr::S4, low, high)
        } else {
            let larger = self.v3(Op3::Umax, Arr::B16, a, b);
            let smaller = self.v3(Op3::Umin, Arr::B16, a, b);
            let distance = self.v3(Op3::Sub, Arr::B16, larger, smaller);
            let upper = self.float();
            self.neon(
                Neon::Ext {
                    rd: v(0),
                    rn: v(1),
                    rm: v(2),
                    index: 8,
                },
                &[def(upper), use_(distance), use_(distance)],
            );
            let low_sum = self.float();
            self.op(Inst::Uaddlv8 { rd: v(0), rn: v(1) }, &[def(low_sum), use_(distance)]);
            let high_sum = self.float();
            self.op(Inst::Uaddlv8 { rd: v(0), rn: v(1) }, &[def(high_sum), use_(upper)]);
            self.neon(
                Neon::InsElem {
                    elem: Elem::D,
                    rd: v(0),
                    index: 1,
                    rn: v(1),
                    from: 0,
                },
                &[mod_(low_sum), use_(high_sum)],
            );
            low_sum
        };
        self.copy(RegClass::Float, dst, result);
        Ok(())
    }

    pub fn select_vector(&mut self, dst: VReg, cond: Cond, when_true: VReg, when_false: VReg) {
        let mask_bits = self.int();
        self.op(
            Inst::CondSel {
                op: CselOp::Csinv,
                size: Size::X,
                rd: x(0),
                rn: Hw::ZR,
                rm: Hw::ZR,
                cond: cond.invert(),
            },
            &[def(mask_bits)],
        );
        let mask = self.dup_gpr(Arr::D2, mask_bits);
        let result = self.bsl(mask, when_true, when_false);
        self.copy(RegClass::Float, dst, result);
    }
}
