use crate::encode::logical_immediate;
use crate::inst::{
    AddOp, Barrier, BarrierOption, BitfieldOp, CselOp, Extend, FpBinOp, FpToIntOp, FpUnOp, Inst, LogicImmOp, LogicOp, MemOp, MemSize,
    MulOp, Op1, Op2, RmwOp as LseOp, Shift,
};
use crate::lower::{Fused, Lower, Lowered, MemAddr, RelocTarget, Vals, fp_of, load_op, mov_imm_single, size_of, store_op, unsupported};
use crate::minst::{CallTarget, MInst, PairLoopOp, RmwKind, def, mod_, use_, v, x};
use crate::neon::{Arr, Elem};
use crate::regs::{Cond, Reg as Hw, Size};
use nanorust_codegen::{Reg, RegClass, VReg};
use nanorust_ir::{
    AbiParam, AtomicOrdering, BinaryOp, Callee, CastOp, FloatCC, Inst as IrInst, InstData, IntCC, Kernel, KernelInfo, Lowering, OverflowOp,
    RmwOp, SymbolRef, Type, UnaryOp, Value,
};

fn int_cond(cond: IntCC) -> Cond {
    match cond {
        IntCC::Eq => Cond::Eq,
        IntCC::Ne => Cond::Ne,
        IntCC::Slt => Cond::Lt,
        IntCC::Sle => Cond::Le,
        IntCC::Sgt => Cond::Gt,
        IntCC::Sge => Cond::Ge,
        IntCC::Ult => Cond::Lo,
        IntCC::Ule => Cond::Ls,
        IntCC::Ugt => Cond::Hi,
        IntCC::Uge => Cond::Hs,
    }
}

fn signed_cc(cond: IntCC) -> bool {
    matches!(cond, IntCC::Slt | IntCC::Sle | IntCC::Sgt | IntCC::Sge)
}

fn swap_cc(cond: IntCC) -> IntCC {
    match cond {
        IntCC::Slt => IntCC::Sgt,
        IntCC::Sle => IntCC::Sge,
        IntCC::Sgt => IntCC::Slt,
        IntCC::Sge => IntCC::Sle,
        IntCC::Ult => IntCC::Ugt,
        IntCC::Ule => IntCC::Uge,
        IntCC::Ugt => IntCC::Ult,
        IntCC::Uge => IntCC::Ule,
        other => other,
    }
}

enum FloatTest {
    One(Cond),
    Either(Cond, Cond),
}

fn float_cond(cond: FloatCC) -> FloatTest {
    match cond {
        FloatCC::Oeq => FloatTest::One(Cond::Eq),
        FloatCC::Une => FloatTest::One(Cond::Ne),
        FloatCC::Olt => FloatTest::One(Cond::Mi),
        FloatCC::Ole => FloatTest::One(Cond::Ls),
        FloatCC::Ogt => FloatTest::One(Cond::Gt),
        FloatCC::Oge => FloatTest::One(Cond::Ge),
        FloatCC::Ult => FloatTest::One(Cond::Lt),
        FloatCC::Ule => FloatTest::One(Cond::Le),
        FloatCC::Ugt => FloatTest::One(Cond::Hi),
        FloatCC::Uge => FloatTest::One(Cond::Pl),
        FloatCC::Ord => FloatTest::One(Cond::Vc),
        FloatCC::Uno => FloatTest::One(Cond::Vs),
        FloatCC::One => FloatTest::Either(Cond::Mi, Cond::Gt),
        FloatCC::Ueq => FloatTest::Either(Cond::Eq, Cond::Vs),
    }
}

fn bits_mask(ty: Type) -> u64 {
    match ty {
        Type::I8 => 0xff,
        Type::I16 => 0xffff,
        Type::I32 | Type::F32 => 0xffff_ffff,
        _ => u64::MAX,
    }
}

fn mem_size(ty: Type) -> MemSize {
    match ty.bytes() {
        1 => MemSize::B,
        2 => MemSize::H,
        4 => MemSize::W,
        _ => MemSize::X,
    }
}

fn rmw_kind(op: RmwOp) -> RmwKind {
    match op {
        RmwOp::Xchg => RmwKind::Xchg,
        RmwOp::Add => RmwKind::Add,
        RmwOp::Sub => RmwKind::Sub,
        RmwOp::And => RmwKind::And,
        RmwOp::Nand => RmwKind::Nand,
        RmwOp::Or => RmwKind::Or,
        RmwOp::Xor => RmwKind::Xor,
        RmwOp::Smax => RmwKind::Smax,
        RmwOp::Smin => RmwKind::Smin,
        RmwOp::Umax => RmwKind::Umax,
        RmwOp::Umin => RmwKind::Umin,
    }
}

fn ordering_acquires(order: AtomicOrdering) -> bool {
    matches!(order, AtomicOrdering::Acquire | AtomicOrdering::AcqRel | AtomicOrdering::SeqCst)
}

fn ordering_releases(order: AtomicOrdering) -> bool {
    matches!(order, AtomicOrdering::Release | AtomicOrdering::AcqRel | AtomicOrdering::SeqCst)
}

fn nzcv_for_cond(cond: Cond) -> u8 {
    match cond {
        Cond::Eq | Cond::Le => 0b0100,
        Cond::Hs | Cond::Hi => 0b0010,
        Cond::Mi | Cond::Lt => 0b1000,
        Cond::Vs => 0b0001,
        Cond::Ne | Cond::Lo | Cond::Pl | Cond::Vc | Cond::Ls | Cond::Ge | Cond::Gt | Cond::Al => 0b0000,
    }
}

impl Lower<'_> {
    fn cset(&mut self, dst: VReg, cond: Cond) {
        if self.capture_flag == Some(dst) {
            self.capture_flag = None;
            self.captured = Some(cond);
            return;
        }
        let inst = Inst::CondSel {
            op: CselOp::Csinc,
            size: Size::W,
            rd: x(0),
            rn: Hw::ZR,
            rm: Hw::ZR,
            cond: cond.invert(),
        };
        self.op(inst, &[def(dst)]);
    }

    fn rr(&mut self, inst: Inst, dst: VReg, a: VReg) {
        self.op(inst, &[def(dst), use_(a)]);
    }

    fn rrr(&mut self, inst: Inst, dst: VReg, a: VReg, b: VReg) {
        self.op(inst, &[def(dst), use_(a), use_(b)]);
    }

    fn logic(&mut self, op: LogicOp, size: Size, dst: VReg, a: VReg, b: VReg) {
        self.rrr(
            Inst::Logical {
                op,
                size,
                rd: x(0),
                rn: x(1),
                rm: x(2),
                shift: Shift::Lsl,
                amount: 0,
            },
            dst,
            a,
            b,
        );
    }

    fn wide_logic_const_half(&mut self, op: BinaryOp, logic: LogicOp, logic_imm: LogicImmOp, dst: VReg, a: VReg, imm: u64) {
        match (op, imm == 0, imm == u64::MAX) {
            (BinaryOp::Band, true, _) => {
                self.mov_imm(dst, 0, Size::X);
                return;
            }
            (BinaryOp::Band, _, true) | (BinaryOp::Bor, true, _) | (BinaryOp::Bxor, true, _) => {
                self.copy(RegClass::Int, dst, a);
                return;
            }
            (BinaryOp::Bor, _, true) => {
                self.mov_imm(dst, u64::MAX, Size::X);
                return;
            }
            (BinaryOp::Bxor, _, true) => {
                self.rr(
                    Inst::Logical {
                        op: LogicOp::Orn,
                        size: Size::X,
                        rd: x(0),
                        rn: Hw::ZR,
                        rm: x(1),
                        shift: Shift::Lsl,
                        amount: 0,
                    },
                    dst,
                    a,
                );
                return;
            }
            _ => {}
        }
        if logical_immediate(imm, Size::X).is_some() {
            self.logic_imm(logic_imm, Size::X, dst, a, imm);
            return;
        }
        let b = self.imm_reg(imm, Size::X);
        self.logic(logic, Size::X, dst, a, b);
    }

    fn carry_opt(&mut self, op: AddOp, flags: bool, dst: Option<VReg>, a: Option<VReg>, b: Option<VReg>) {
        let mut ops_buf = [def(VReg(0)); 3];
        let mut len = 0usize;
        let rd = match dst {
            Some(reg) => {
                let slot = x(len);
                ops_buf[len] = def(reg);
                len += 1;
                slot
            }
            None => Hw::ZR,
        };
        let rn = match a {
            Some(reg) => {
                let slot = x(len);
                ops_buf[len] = use_(reg);
                len += 1;
                slot
            }
            None => Hw::ZR,
        };
        let rm = match b {
            Some(reg) => {
                let slot = x(len);
                ops_buf[len] = use_(reg);
                len += 1;
                slot
            }
            None => Hw::ZR,
        };
        self.op(
            Inst::AddCarry {
                op,
                flags,
                size: Size::X,
                rd,
                rn,
                rm,
            },
            &ops_buf[..len],
        );
    }

    fn add3(&mut self, op: AddOp, flags: bool, size: Size, dst: VReg, a: VReg, b: VReg) {
        self.rrr(
            Inst::AddShifted {
                op,
                flags,
                size,
                rd: x(0),
                rn: x(1),
                rm: x(2),
                shift: Shift::Lsl,
                amount: 0,
            },
            dst,
            a,
            b,
        );
    }

    fn carry3(&mut self, op: AddOp, flags: bool, dst: VReg, a: VReg, b: VReg) {
        self.rrr(
            Inst::AddCarry {
                op,
                flags,
                size: Size::X,
                rd: x(0),
                rn: x(1),
                rm: x(2),
            },
            dst,
            a,
            b,
        );
    }

    fn dp2(&mut self, op: Op2, size: Size, dst: VReg, a: VReg, b: VReg) {
        self.rrr(
            Inst::DataProc2 {
                op,
                size,
                rd: x(0),
                rn: x(1),
                rm: x(2),
            },
            dst,
            a,
            b,
        );
    }

    fn bitfield(&mut self, op: BitfieldOp, size: Size, dst: VReg, a: VReg, immr: u8, imms: u8) {
        self.rr(
            Inst::Bitfield {
                op,
                size,
                rd: x(0),
                rn: x(1),
                immr,
                imms,
            },
            dst,
            a,
        );
    }

    fn logic_imm(&mut self, op: LogicImmOp, size: Size, dst: VReg, a: VReg, imm: u64) {
        self.rr(
            Inst::LogicalImm {
                op,
                size,
                rd: x(0),
                rn: x(1),
                imm,
            },
            dst,
            a,
        );
    }

    fn lsr_imm(&mut self, size: Size, dst: VReg, a: VReg, amount: u8) {
        self.bitfield(BitfieldOp::Ubfm, size, dst, a, amount, size.bits() as u8 - 1);
    }

    fn asr_imm(&mut self, size: Size, dst: VReg, a: VReg, amount: u8) {
        self.bitfield(BitfieldOp::Sbfm, size, dst, a, amount, size.bits() as u8 - 1);
    }

    fn lsl_imm(&mut self, size: Size, dst: VReg, a: VReg, amount: u8) {
        let bits = size.bits() as u8;
        if amount == 0 {
            self.copy(RegClass::Int, dst, a);
            return;
        }
        self.bitfield(BitfieldOp::Ubfm, size, dst, a, (bits - amount) % bits, bits - 1 - amount);
    }

    pub(crate) fn csel(&mut self, size: Size, dst: VReg, a: VReg, b: VReg, cond: Cond) {
        self.rrr(
            Inst::CondSel {
                op: CselOp::Csel,
                size,
                rd: x(0),
                rn: x(1),
                rm: x(2),
                cond,
            },
            dst,
            a,
            b,
        );
    }

    fn tst_imm(&mut self, size: Size, a: VReg, imm: u64) {
        let width_mask = if size == Size::W { 0xffff_ffff } else { u64::MAX };
        if imm & width_mask == width_mask {
            self.cmp_imm(size, a, 0);
            return;
        }
        assert!(logical_immediate(imm, size).is_some(), "test mask is a bitmask immediate");
        self.op(
            Inst::LogicalImm {
                op: LogicImmOp::Ands,
                size,
                rd: Hw::ZR,
                rn: x(0),
                imm,
            },
            &[use_(a)],
        );
    }

    fn cmp_rr(&mut self, size: Size, a: VReg, b: VReg) {
        self.sub_flags_rr(size, None, a, b);
    }

    pub(crate) fn cmp_imm(&mut self, size: Size, a: VReg, imm: u64) {
        self.sub_flags_imm(size, None, a, imm);
    }

    fn sub_flags_rr(&mut self, size: Size, rd: Option<VReg>, a: VReg, b: VReg) {
        let inst = |rd, rn, rm| Inst::AddShifted {
            op: AddOp::Sub,
            flags: true,
            size,
            rd,
            rn,
            rm,
            shift: Shift::Lsl,
            amount: 0,
        };
        match rd {
            Some(rd) => self.op(inst(x(0), x(1), x(2)), &[def(rd), use_(a), use_(b)]),
            None => self.op(inst(Hw::ZR, x(0), x(1)), &[use_(a), use_(b)]),
        }
    }

    fn sub_flags_imm(&mut self, size: Size, rd: Option<VReg>, a: VReg, imm: u64) {
        if imm < 4096 {
            self.add_imm_flags(AddOp::Sub, size, rd, a, imm as u16, false);
        } else if imm & 0xfff == 0 && (imm >> 12) < 4096 {
            self.add_imm_flags(AddOp::Sub, size, rd, a, (imm >> 12) as u16, true);
        } else {
            let b = self.imm_reg(imm, size);
            self.sub_flags_rr(size, rd, a, b);
        }
    }

    fn add_imm_flags(&mut self, op: AddOp, size: Size, rd: Option<VReg>, a: VReg, imm12: u16, shift12: bool) {
        let inst = |rd, rn| Inst::AddImm {
            op,
            flags: true,
            size,
            rd,
            rn,
            imm12,
            shift12,
        };
        match rd {
            Some(rd) => self.op(inst(x(0), x(1)), &[def(rd), use_(a)]),
            None => self.op(inst(Hw::ZR, x(0)), &[use_(a)]),
        }
    }

    fn compare_planned(&mut self, cmp: IrInst, cond: IntCC, left: Value, right: Value) -> Lowered<Cond> {
        if let Some(Fused::FlagAdd { add }) = self.fused_of(cmp) {
            self.flag_add = Some(add);
        }
        let test = self.compare(cond, left, right)?;
        if let Some(add) = self.flag_add.take()
            && let InstData::Binary { op, args } = self.body.insts[add]
        {
            self.lower_binary(add, op, args)?;
        }
        Ok(test)
    }

    fn flag_rd(&mut self) -> Option<VReg> {
        let add = self.flag_add.take()?;
        Some(self.result(add, 0).one())
    }

    fn test_nonzero(&mut self, value: Value) -> Lowered<Cond> {
        let ty = self.value_type(value);
        match self.get(value)? {
            Vals::One(reg) => {
                if ty.is_float() {
                    return unsupported("branch on a float value");
                }
                self.tst_imm(size_of(ty), reg, bits_mask(ty));
            }
            Vals::Two(lo, hi) => {
                let both = self.int();
                self.logic(LogicOp::Orr, Size::X, both, lo, hi);
                self.cmp_imm(Size::X, both, 0);
            }
        }
        Ok(Cond::Ne)
    }

    pub fn compare(&mut self, cond: IntCC, left: Value, right: Value) -> Lowered<Cond> {
        let ty = self.value_type(left);
        if ty == Type::I128 {
            let left_zero_hi = self.wide_high_is_zero(left, 0);
            let right_zero_hi = self.wide_high_is_zero(right, 0);
            let (alo, ahi) = self.get_two(left)?;
            let (blo, bhi) = self.get_two(right)?;
            if matches!(cond, IntCC::Eq | IntCC::Ne) {
                self.cmp_rr(Size::X, alo, blo);
                match (left_zero_hi, right_zero_hi) {
                    (true, true) => {}
                    (false, true) => {
                        let inst = Inst::CondCmp {
                            negate: false,
                            size: Size::X,
                            rn: x(0),
                            operand: crate::inst::CcmpOperand::Imm(0),
                            nzcv: 0,
                            cond: Cond::Eq,
                        };
                        self.op(inst, &[use_(ahi)]);
                    }
                    (true, false) => {
                        let inst = Inst::CondCmp {
                            negate: false,
                            size: Size::X,
                            rn: x(0),
                            operand: crate::inst::CcmpOperand::Imm(0),
                            nzcv: 0,
                            cond: Cond::Eq,
                        };
                        self.op(inst, &[use_(bhi)]);
                    }
                    (false, false) => {
                        let inst = Inst::CondCmp {
                            negate: false,
                            size: Size::X,
                            rn: x(0),
                            operand: crate::inst::CcmpOperand::Reg(x(1)),
                            nzcv: 0,
                            cond: Cond::Eq,
                        };
                        self.op(inst, &[use_(ahi), use_(bhi)]);
                    }
                }
                return Ok(int_cond(cond));
            }
            let (cond, alo, ahi, a_zero, blo, bhi, b_zero) = match cond {
                IntCC::Sle | IntCC::Sgt | IntCC::Ule | IntCC::Ugt => (swap_cc(cond), blo, bhi, right_zero_hi, alo, ahi, left_zero_hi),
                other => (other, alo, ahi, left_zero_hi, blo, bhi, right_zero_hi),
            };
            self.cmp_rr(Size::X, alo, blo);
            self.carry_opt(AddOp::Sub, true, None, (!a_zero).then_some(ahi), (!b_zero).then_some(bhi));
            return Ok(int_cond(cond));
        }
        let size = size_of(ty);
        let narrow = matches!(ty, Type::I8 | Type::I16);
        if !narrow && matches!(cond, IntCC::Eq | IntCC::Ne) {
            let zero_mask = ty.mask();
            let other = if self.const_of(right).is_some_and(|imm| imm & zero_mask == 0) {
                Some(left)
            } else if self.const_of(left).is_some_and(|imm| imm & zero_mask == 0) {
                Some(right)
            } else {
                None
            };
            if let Some(other) = other
                && self.is_absorbed_value(other)
                && let Some(InstData::Binary {
                    op: BinaryOp::Band,
                    args: bargs,
                }) = self.defining(other).copied()
            {
                if let Some((val, imm)) = [(bargs[0], bargs[1]), (bargs[1], bargs[0])].into_iter().find_map(|(v, c)| {
                    let imm = (self.const_of(c)? & zero_mask) as u64;
                    logical_immediate(imm, size).map(|_| (v, imm))
                }) {
                    let rn = self.get_one(val)?;
                    self.op(
                        Inst::LogicalImm {
                            op: LogicImmOp::Ands,
                            size,
                            rd: Hw::ZR,
                            rn: x(0),
                            imm,
                        },
                        &[use_(rn)],
                    );
                    return Ok(int_cond(cond));
                }
                let rn = self.get_one(bargs[0])?;
                let rm = self.get_one(bargs[1])?;
                self.op(
                    Inst::Logical {
                        op: LogicOp::Ands,
                        size,
                        rd: Hw::ZR,
                        rn: x(0),
                        rm: x(1),
                        shift: Shift::Lsl,
                        amount: 0,
                    },
                    &[use_(rn), use_(rm)],
                );
                return Ok(int_cond(cond));
            }
        }
        let (cond, left, right) = if self.const_of(right).is_none() && self.const_of(left).is_some() {
            (swap_cc(cond), right, left)
        } else {
            (cond, left, right)
        };
        let signed = signed_cc(cond);
        let a = self.get_one(left)?;
        let a = if narrow && (signed || !self.known_zext(left)) {
            self.extended(a, ty, signed, Size::W)
        } else {
            a
        };
        let rd = if narrow { None } else { self.flag_rd() };
        if let Some(imm) = self.const_of(right) {
            let value = if signed {
                ty.sign_extend(imm) as i64 as u64
            } else {
                imm as u64 & bits_mask(ty)
            };
            let width_mask = if size == Size::W { 0xffff_ffff } else { u64::MAX };
            let value = value & width_mask;
            let negated = value.wrapping_neg() & width_mask;
            if value < 4096 || (value & 0xfff == 0 && (value >> 12) < 4096) {
                self.sub_flags_imm(size, rd, a, value);
                return Ok(int_cond(cond));
            }
            if negated != 0 && negated < 4096 {
                self.add_imm_flags(AddOp::Add, size, rd, a, negated as u16, false);
                return Ok(int_cond(cond));
            }
            if negated != 0 && negated & 0xfff == 0 && (negated >> 12) < 4096 {
                self.add_imm_flags(AddOp::Add, size, rd, a, (negated >> 12) as u16, true);
                return Ok(int_cond(cond));
            }
        }
        let b = self.get_one(right)?;
        if narrow {
            let extend = match (ty, signed) {
                (Type::I8, false) => Extend::Uxtb,
                (Type::I8, true) => Extend::Sxtb,
                (_, false) => Extend::Uxth,
                (_, true) => Extend::Sxth,
            };
            let inst = Inst::AddExtended {
                op: AddOp::Sub,
                flags: true,
                size: Size::W,
                rd: Hw::ZR,
                rn: x(0),
                rm: x(1),
                extend,
                amount: 0,
            };
            self.op(inst, &[use_(a), use_(b)]);
        } else {
            self.sub_flags_rr(size, rd, a, b);
        }
        Ok(int_cond(cond))
    }

    fn fcompare(&mut self, left: Value, right: Value) -> Lowered<()> {
        let ty = self.value_type(left);
        let a = self.get_one(left)?;
        let is_zero = matches!(
            self.defining(right),
            Some(InstData::Fconst { bits, .. })
                if (*bits & if ty == Type::F32 { 0x7fff_ffff } else { 0x7fff_ffff_ffff_ffff }) == 0
        );
        if is_zero {
            self.op(
                Inst::FpCompare {
                    ty: fp_of(ty),
                    rn: v(0),
                    rm: None,
                    signaling: false,
                },
                &[use_(a)],
            );
            return Ok(());
        }
        let b = self.get_one(right)?;
        self.op(
            Inst::FpCompare {
                ty: fp_of(ty),
                rn: v(0),
                rm: Some(v(1)),
                signaling: false,
            },
            &[use_(a), use_(b)],
        );
        Ok(())
    }

    fn note_compare(&mut self, inst: IrInst, test: Cond) {
        let value = self.resolve(self.body.inst_results(inst)[0]);
        self.recent_compare = Some((value, test, self.inst_index));
    }

    fn ccmp_imm_of(&self, value: Value, ty: Type, signed: bool) -> Option<(bool, u8)> {
        let imm = self.const_of(value)?;
        let val = if signed {
            ty.sign_extend(imm) as i64 as u64
        } else {
            imm as u64 & bits_mask(ty)
        };
        let size = size_of(ty);
        let width_mask = if size == Size::W { 0xffff_ffff } else { u64::MAX };
        let val = val & width_mask;
        if val <= 31 {
            return Some((false, val as u8));
        }
        if matches!(ty, Type::I32 | Type::I64 | Type::Ptr) || signed {
            let neg = val.wrapping_neg() & width_mask;
            if neg != 0 && neg <= 31 {
                return Some((true, neg as u8));
            }
        }
        None
    }

    fn emit_cond_cmp(&mut self, is_or: bool, mut cc1: IntCC, mut a1: [Value; 2], mut cc2: IntCC, mut a2: [Value; 2]) -> Lowered<Cond> {
        let t1 = self.value_type(a1[0]);
        let t2 = self.value_type(a2[0]);
        let s1 = signed_cc(cc1);
        let s2 = signed_cc(cc2);
        let fits1 = self.ccmp_imm_of(a1[1], t1, s1).is_some() || self.ccmp_imm_of(a1[0], t1, s1).is_some();
        let fits2 = self.ccmp_imm_of(a2[1], t2, s2).is_some() || self.ccmp_imm_of(a2[0], t2, s2).is_some();
        if fits1 && !fits2 {
            std::mem::swap(&mut cc1, &mut cc2);
            std::mem::swap(&mut a1, &mut a2);
        }
        let ty2 = self.value_type(a2[0]);
        let signed2 = signed_cc(cc2);
        let (cc2, l2, r2) = if self.ccmp_imm_of(a2[1], ty2, signed2).is_none() && self.ccmp_imm_of(a2[0], ty2, signed2).is_some() {
            (swap_cc(cc2), a2[1], a2[0])
        } else {
            (cc2, a2[0], a2[1])
        };
        let size2 = size_of(ty2);
        let narrow2 = matches!(ty2, Type::I8 | Type::I16);
        let lhs2_raw = self.get_one(l2)?;
        let lhs2 = if narrow2 {
            self.extended(lhs2_raw, ty2, signed2, Size::W)
        } else {
            lhs2_raw
        };
        let (negate, rhs2_imm, rhs2_reg) = if let Some((neg, imm5)) = self.ccmp_imm_of(r2, ty2, signed2) {
            (neg, Some(imm5), None)
        } else {
            let rhs2_raw = self.get_one(r2)?;
            let rhs2 = if narrow2 {
                self.extended(rhs2_raw, ty2, signed2, Size::W)
            } else {
                rhs2_raw
            };
            (false, None, Some(rhs2))
        };
        let cond1 = self.compare(cc1, a1[0], a1[1])?;
        let cond2 = int_cond(cc2);
        let ccmp_cond = if is_or { cond1.invert() } else { cond1 };
        let nzcv = if is_or {
            nzcv_for_cond(cond2)
        } else {
            nzcv_for_cond(cond2.invert())
        };
        match (rhs2_imm, rhs2_reg) {
            (Some(imm5), None) => {
                self.op(
                    Inst::CondCmp {
                        negate,
                        size: size2,
                        rn: x(0),
                        operand: crate::inst::CcmpOperand::Imm(imm5),
                        nzcv,
                        cond: ccmp_cond,
                    },
                    &[use_(lhs2)],
                );
            }
            (None, Some(rhs2)) => {
                self.op(
                    Inst::CondCmp {
                        negate: false,
                        size: size2,
                        rn: x(0),
                        operand: crate::inst::CcmpOperand::Reg(x(1)),
                        nzcv,
                        cond: ccmp_cond,
                    },
                    &[use_(lhs2), use_(rhs2)],
                );
            }
            _ => unreachable!("ccmp has either an immediate or a register operand"),
        }
        Ok(cond2)
    }

    fn deferred_condition(&mut self, cond: Value) -> Lowered<Option<Cond>> {
        let resolved = self.resolve(cond);
        if let nanorust_ir::ValueDef::Result(def_inst, 0) = self.body.values[resolved].def
            && let Some(Fused::CondCmp { is_or, cc1, a1, cc2, a2 }) = self.fused_of(def_inst)
        {
            return Ok(Some(self.emit_cond_cmp(is_or, cc1, a1, cc2, a2)?));
        }
        if let Some((val, test, rem)) = self.shared_flag
            && val == resolved
            && rem > 0
        {
            self.shared_flag = if rem > 1 { Some((val, test, rem - 1)) } else { None };
            return Ok(Some(test));
        }
        if let Some(flag) = self.flag_conds[resolved].take() {
            return Ok(Some(flag));
        }
        if let Some((value, test, index)) = self.recent_compare
            && value == resolved
            && index + 1 == self.inst_index
        {
            return Ok(Some(test));
        }
        if self.use_count(cond) != 1 {
            return Ok(None);
        }
        match self.defining(cond).copied() {
            Some(InstData::Icmp { cond: cc, args }) if self.deferred.remove(resolved) => {
                let nanorust_ir::ValueDef::Result(cmp, _) = self.body.values[resolved].def else {
                    unreachable!("a compare result is an instruction result");
                };
                Ok(Some(self.compare_planned(cmp, cc, args[0], args[1])?))
            }
            Some(InstData::Fcmp { cond: cc, args }) if self.deferred.remove(resolved) => {
                let FloatTest::One(test) = float_cond(cc) else {
                    unreachable!("two-condition float compares are never deferred");
                };
                self.fcompare(args[0], args[1])?;
                Ok(Some(test))
            }
            _ => Ok(None),
        }
    }

    fn defer_compare(&mut self, inst: IrInst) -> bool {
        let result = self.resolve(self.body.inst_results(inst)[0]);
        if self.use_count(result) != 1 {
            return false;
        }
        if let InstData::Fcmp { cond, .. } = self.body.insts[inst]
            && matches!(float_cond(cond), FloatTest::Either(..))
        {
            return false;
        }
        let later = self.block_insts;
        for next in &later[self.inst_index + 1..] {
            let consumer = match self.body.insts[*next] {
                InstData::Brif { cond, .. } => Some(cond),
                InstData::Select { args } => Some(args[0]),
                _ => None,
            };
            if let Some(consumer) = consumer
                && self.resolve(consumer) == result
            {
                self.deferred.insert(result);
                return true;
            }
        }
        false
    }

    fn shareable_compare_uses(&self, inst: IrInst) -> Option<u32> {
        let result = self.resolve(self.body.inst_results(inst)[0]);
        let total = self.use_count(result);
        if !(2..=8).contains(&total) {
            return None;
        }
        let mut found = 0u32;
        for &next in &self.block_insts[self.inst_index + 1..] {
            if self.absorbed.contains(next) {
                continue;
            }
            match self.body.insts[next] {
                InstData::Select { args } if self.resolve(args[0]) == result => {
                    let ty = self.value_type(args[1]);
                    if !matches!(ty, Type::I8 | Type::I16 | Type::I32 | Type::I64 | Type::Ptr | Type::F32 | Type::F64) {
                        return None;
                    }
                    if self.resolve(args[1]) == result || self.resolve(args[2]) == result {
                        return None;
                    }
                    found += 1;
                    if found == total {
                        return Some(total);
                    }
                }
                InstData::Brif { cond, .. } if self.resolve(cond) == result => {
                    found += 1;
                    if found == total {
                        return Some(total);
                    }
                    return None;
                }
                _ => return None,
            }
        }
        None
    }

    fn overflow_fuses(&self, inst: IrInst) -> bool {
        self.flag_feeds_next(self.body.inst_results(inst)[1])
    }

    fn flag_feeds_next(&self, flag: Value) -> bool {
        let flag = self.resolve(flag);
        if self.use_count(flag) != 1 {
            return false;
        }
        let Some(next) = self.next_inst() else {
            return false;
        };
        let consumer = match self.body.insts[next] {
            InstData::Brif { cond, .. } => cond,
            InstData::Select { args } => args[0],
            _ => return false,
        };
        self.resolve(consumer) == flag
    }

    pub fn lower_inst(&mut self, inst: IrInst) -> Lowered<()> {
        if self.absorbed.contains(inst) {
            return Ok(());
        }
        let data = self.body.insts[inst];
        match data {
            InstData::Iconst { ty: Type::V128, .. } => {
                let res = self.body.inst_results(inst)[0];
                if self.is_remat(res) {
                    Ok(())
                } else {
                    let dst = self.result(inst, 0);
                    self.materialize(&data, dst)
                }
            }
            InstData::Iconst { .. } => {
                let value = self.body.inst_results(inst)[0];
                if self.is_held(value) {
                    self.lower_held(value, &data)?;
                }
                Ok(())
            }
            InstData::Fconst { .. } | InstData::StackAddr { .. } | InstData::FuncAddr { .. } | InstData::DataAddr { .. } => Ok(()),
            InstData::Unary { op, arg } => self.lower_unary(inst, op, arg),
            InstData::Binary { op, args } => {
                if let Some(fused @ Fused::AddCarry { .. }) = self.fused_of(inst) {
                    return self.lower_add_carry(inst, fused);
                }
                self.lower_binary(inst, op, args)
            }
            InstData::Overflow { op, args } => {
                if let Some(fused @ Fused::AddCarry { .. }) = self.fused_of(inst) {
                    return self.lower_add_carry(inst, fused);
                }
                if !self.overflow_fuses(inst) {
                    return self.lower_overflow(inst, op, args);
                }
                let flag = self.result(inst, 1).one();
                self.capture_flag = Some(flag);
                self.captured = None;
                self.lower_overflow(inst, op, args)?;
                self.capture_flag = None;
                let cond = self.captured.take().expect("overflow lowering sets its flag with cset");
                let value = self.resolve(self.body.inst_results(inst)[1]);
                self.flag_conds[value] = Some(cond);
                Ok(())
            }
            InstData::Icmp { cond, args } => {
                if self.defer_compare(inst) {
                    return Ok(());
                }
                if let Some(uses) = self.shareable_compare_uses(inst) {
                    let result = self.resolve(self.body.inst_results(inst)[0]);
                    let test = self.compare_planned(inst, cond, args[0], args[1])?;
                    self.shared_flag = Some((result, test, uses));
                    return Ok(());
                }
                let test = self.compare_planned(inst, cond, args[0], args[1])?;
                let dst = self.result(inst, 0).one();
                self.cset(dst, test);
                self.note_compare(inst, test);
                Ok(())
            }
            InstData::Fcmp { cond, args } => {
                if self.defer_compare(inst) {
                    return Ok(());
                }
                self.fcompare(args[0], args[1])?;
                let dst = self.result(inst, 0).one();
                match float_cond(cond) {
                    FloatTest::One(test) => {
                        self.cset(dst, test);
                        self.note_compare(inst, test);
                    }
                    FloatTest::Either(first, second) => {
                        let a = self.int();
                        let b = self.int();
                        self.cset(a, first);
                        self.cset(b, second);
                        self.logic(LogicOp::Orr, Size::W, dst, a, b);
                    }
                }
                Ok(())
            }
            InstData::Select { args } => self.lower_select(inst, args),
            InstData::Cast { op, to, arg } => self.lower_cast(inst, op, to, arg),
            InstData::Load { ty, offset, addr, .. } => {
                if let Some(Fused::WideSwap { a, off_a, b, off_b, bytes }) = self.fused_of(inst) {
                    if bytes == 32 {
                        let a0 = self.float();
                        let a1 = self.float();
                        let b0 = self.float();
                        let b1 = self.float();
                        let addr_a0 = self.mem_addr(a, i64::from(off_a))?;
                        let addr_a1 = self.mem_addr(a, i64::from(off_a) + 16)?;
                        let addr_b0 = self.mem_addr(b, i64::from(off_b))?;
                        let addr_b1 = self.mem_addr(b, i64::from(off_b) + 16)?;
                        self.mem(MemOp::LdrQ, a0, addr_a0);
                        self.mem(MemOp::LdrQ, a1, addr_a1);
                        self.mem(MemOp::LdrQ, b0, addr_b0);
                        self.mem(MemOp::LdrQ, b1, addr_b1);
                        self.mem(MemOp::StrQ, b0, addr_a0);
                        self.mem(MemOp::StrQ, b1, addr_a1);
                        self.mem(MemOp::StrQ, a0, addr_b0);
                        self.mem(MemOp::StrQ, a1, addr_b1);
                    } else {
                        let a0 = self.float();
                        let b0 = self.float();
                        let addr_a0 = self.mem_addr(a, i64::from(off_a))?;
                        let addr_b0 = self.mem_addr(b, i64::from(off_b))?;
                        self.mem(MemOp::LdrQ, a0, addr_a0);
                        self.mem(MemOp::LdrQ, b0, addr_b0);
                        self.mem(MemOp::StrQ, b0, addr_a0);
                        self.mem(MemOp::StrQ, a0, addr_b0);
                    }
                    return Ok(());
                }
                if let Some(Fused::WideCopyLoad { addr, offset }) = self.fused_of(inst) {
                    let address = self.mem_addr(addr, i64::from(offset))?;
                    let dst = self.float();
                    self.mem(MemOp::LdrQ, dst, address);
                    self.set_val(self.body.inst_results(inst)[0], Vals::One(dst));
                    return Ok(());
                }
                if let Some(Fused::LoadDZeroHi { addr, offset }) = self.fused_of(inst) {
                    let address = self.access_addr(addr, i64::from(offset), Type::F64)?;
                    let dst = self.float();
                    self.mem(MemOp::LdrD, dst, address);
                    self.set_val(self.body.inst_results(inst)[0], Vals::One(dst));
                    return Ok(());
                }
                let address = self.access_addr(addr, i64::from(offset), ty)?;
                match self.result(inst, 0) {
                    Vals::One(dst) => self.mem(load_op(ty), dst, address),
                    Vals::Two(lo, hi) => {
                        self.mem(MemOp::LdrX, lo, address);
                        self.mem(MemOp::LdrX, hi, shifted(address, 8));
                    }
                }
                Ok(())
            }
            InstData::Store { offset, args, .. } => {
                if let Some(Fused::WideCopyStore { val, addr, offset }) = self.fused_of(inst) {
                    let src = self.get_one(val)?;
                    let address = self.mem_addr(addr, i64::from(offset))?;
                    self.mem(MemOp::StrQ, src, address);
                    return Ok(());
                }
                if let Some(Fused::StoreLane0D { vec, addr, offset }) = self.fused_of(inst) {
                    let src = self.get_one(vec)?;
                    let address = self.access_addr(addr, i64::from(offset), Type::F64)?;
                    self.mem(MemOp::StrD, src, address);
                    return Ok(());
                }
                let ty = self.value_type(args[0]);
                let address = self.access_addr(args[1], i64::from(offset), ty)?;
                if ty.is_int()
                    && let Some(imm) = self.const_of(args[0])
                {
                    if ty == Type::I128 {
                        let lo = imm as u64;
                        let hi = (imm >> 64) as u64;
                        if lo == 0 {
                            self.store_zero(MemOp::StrX, address);
                        } else {
                            let reg = self.imm_reg(lo, Size::X);
                            self.mem(MemOp::StrX, reg, address);
                        }
                        if hi == 0 {
                            self.store_zero(MemOp::StrX, shifted(address, 8));
                        } else {
                            let reg = self.imm_reg(hi, Size::X);
                            self.mem(MemOp::StrX, reg, shifted(address, 8));
                        }
                        return Ok(());
                    }
                    if imm & ty.mask() == 0 {
                        self.store_zero(store_op(ty), address);
                        return Ok(());
                    }
                }
                let vals = self.get(args[0])?;
                match vals {
                    Vals::One(src) => self.mem(store_op(ty), src, address),
                    Vals::Two(lo, hi) => {
                        self.mem(MemOp::StrX, lo, address);
                        self.mem(MemOp::StrX, hi, shifted(address, 8));
                    }
                }
                Ok(())
            }
            InstData::TlsAddr { data } => {
                let symbol = self.data_symbol(data);
                let darwin = self.abi == crate::abi::Abi::Darwin;
                let mut clobbers = nanorust_codegen::PRegSet::EMPTY;
                for number in [1u8, 16, 17, 30] {
                    clobbers.insert(crate::minst::int_preg(number));
                }
                self.has_calls = true;
                self.push(MInst::TlsAddr { symbol, darwin, clobbers });
                let offset = self.int();
                self.push(MInst::Copy {
                    class: RegClass::Int,
                    dst: Reg::Virtual(offset),
                    src: crate::minst::int_reg(0),
                });
                let dst = self.result(inst, 0).one();
                if darwin {
                    self.copy(RegClass::Int, dst, offset);
                } else {
                    let thread = self.int();
                    self.op(
                        Inst::Mrs {
                            rt: x(0),
                            sysreg: crate::inst::SysReg::TpidrEl0,
                        },
                        &[def(thread)],
                    );
                    self.add3(AddOp::Add, false, Size::X, dst, thread, offset);
                }
                Ok(())
            }
            InstData::Call { callee, args } => {
                let body = self.body;
                let args = body.list(args);
                let sig = self.callee_signature(callee);
                if self.try_lower_tail_call(inst, callee, sig, args)? {
                    self.tail_called = true;
                    return Ok(());
                }
                let (target, skip) = self.call_target(callee, args)?;
                self.emit_call(target, sig, &args[skip..], Some(inst))
            }
            InstData::TailCall { callee, args } => {
                self.recent_compare = None;
                let args = self.body.list(args);
                self.lower_tail_call(callee, args)
            }
            InstData::Memcpy { args } if self.const_of(args[2]).is_some_and(|n| n <= INLINE_COPY_MAX_BYTES) => self.inline_copy(args, true),
            InstData::Memmove { args } if self.const_of(args[2]).is_some_and(|n| n <= INLINE_COPY_MAX_BYTES) => {
                let grouped = nanorust_sim_core::armed(nanorust_sim_core::Canary::Aarch64InlineMoveGrouped);
                self.inline_copy(args, grouped)
            }
            InstData::Memset { args } if self.const_of(args[2]).is_some_and(|n| n <= INLINE_SET_MAX_BYTES) => self.inline_set(args),
            InstData::Memcpy { args } => self.libcall("memcpy", &[Type::Ptr, Type::Ptr, Type::I64], &[], &args, None),
            InstData::Memmove { args } => self.libcall("memmove", &[Type::Ptr, Type::Ptr, Type::I64], &[], &args, None),
            InstData::Memset { args } => {
                let ty = self.value_type(args[1]);
                self.libcall("memset", &[Type::Ptr, ty, Type::I64], &[], &args, None)
            }
            InstData::AtomicLoad {
                ty: Type::I128,
                order,
                addr,
            } => {
                let addr = self.get_one(addr)?;
                let acquire = ordering_acquires(order);
                let release = order == AtomicOrdering::SeqCst;
                self.pair_loop(inst, PairLoopOp::Load, acquire, release, addr, None, None)
            }
            InstData::AtomicLoad { ty, order, addr } => {
                if !ty.is_int() || ty == Type::I128 {
                    return unsupported(format!("atomic load of {ty}"));
                }
                let base = self.get_one(addr)?;
                let dst = self.result(inst, 0).one();
                if ordering_acquires(order) {
                    self.op(
                        Inst::LoadAcquire {
                            size: mem_size(ty),
                            rt: x(0),
                            rn: x(1),
                        },
                        &[def(dst), use_(base)],
                    );
                } else {
                    self.mem(load_op(ty), dst, MemAddr::Base { base, offset: 0 });
                }
                Ok(())
            }
            InstData::AtomicStore { order, args } if self.value_type(args[0]) == Type::I128 => {
                let value = self.get_two(args[0])?;
                let addr = self.get_one(args[1])?;
                self.pair_loop_store(order, addr, value)
            }
            InstData::AtomicStore { order, args } => {
                let ty = self.value_type(args[0]);
                if !ty.is_int() || ty == Type::I128 {
                    return unsupported(format!("atomic store of {ty}"));
                }
                let src = self.get_one(args[0])?;
                let base = self.get_one(args[1])?;
                if ordering_releases(order) {
                    self.op(
                        Inst::StoreRelease {
                            size: mem_size(ty),
                            rt: x(0),
                            rn: x(1),
                        },
                        &[use_(src), use_(base)],
                    );
                } else {
                    self.mem(store_op(ty), src, MemAddr::Base { base, offset: 0 });
                }
                Ok(())
            }
            InstData::AtomicRmw { ty, op, order, args } => self.lower_rmw(inst, ty, op, order, args),
            InstData::AtomicCas {
                ty,
                success,
                failure,
                args,
            } => self.lower_cas(inst, ty, success, failure, args),
            InstData::Fence { order } => {
                if !matches!(order, AtomicOrdering::Relaxed | AtomicOrdering::Compiler) {
                    let option = if order == AtomicOrdering::Acquire {
                        BarrierOption::Ishld
                    } else {
                        BarrierOption::Ish
                    };
                    self.op(
                        Inst::Barrier {
                            barrier: Barrier::Dmb(option),
                        },
                        &[],
                    );
                }
                Ok(())
            }
            InstData::Jump { dest } => {
                let target = self.block_target(dest, true)?;
                self.push(MInst::Jump { target });
                self.end();
                Ok(())
            }
            InstData::Brif {
                cond,
                then_dest,
                else_dest,
            } => {
                let ty = self.value_type(cond);
                let resolved = self.resolve(cond);
                if let nanorust_ir::ValueDef::Result(def, 0) = self.body.values[resolved].def
                    && let Some(Fused::BitTest { src, amount, bit }) = self.fused_of(def)
                {
                    let value = self.get_one(src)?;
                    let rt = match amount {
                        None => value,
                        Some(amount) => {
                            let src_ty = self.value_type(src);
                            let bits = src_ty.bits();
                            let raw = match self.get(amount)? {
                                Vals::One(reg) => reg,
                                Vals::Two(lo, _) => lo,
                            };
                            let shift = if bits >= 32 || self.shift_amount_in_range(amount, bits) {
                                raw
                            } else {
                                let masked = self.int();
                                self.logic_imm(LogicImmOp::And, Size::W, masked, raw, u64::from(bits - 1));
                                masked
                            };
                            let shifted = self.int();
                            self.dp2(
                                Op2::Lsrv,
                                if src_ty == Type::I64 { Size::X } else { Size::W },
                                shifted,
                                value,
                                shift,
                            );
                            shifted
                        }
                    };
                    let taken = self.block_target(then_dest, false)?;
                    let not_taken = self.block_target(else_dest, false)?;
                    self.push(MInst::TbzJump {
                        nonzero: true,
                        rt: Reg::Virtual(rt),
                        bit,
                        taken,
                        not_taken,
                    });
                    self.end();
                    return Ok(());
                }
                if self.flag_conds[resolved].is_none()
                    && self.use_count(cond) == 1
                    && self.deferred.contains(resolved)
                    && !self.has_fused_value(cond)
                    && let Some(InstData::Icmp { cond: cc, args }) = self.defining(cond).copied()
                {
                    let cmp_ty = self.value_type(args[0]);
                    if cmp_ty.is_int() && cmp_ty != Type::I128 {
                        let wide = matches!(cmp_ty, Type::I32 | Type::I64 | Type::Ptr);
                        let zero_mask = cmp_ty.mask();
                        if matches!(cc, IntCC::Eq | IntCC::Ne) {
                            let other = if self.const_of(args[1]).is_some_and(|imm| imm & zero_mask == 0) {
                                Some(args[0])
                            } else if self.const_of(args[0]).is_some_and(|imm| imm & zero_mask == 0) {
                                Some(args[1])
                            } else {
                                None
                            };
                            if let Some(other) = other {
                                if !self.has_fused_value(other)
                                    && let Some(InstData::Binary {
                                        op: BinaryOp::Band,
                                        args: bargs,
                                    }) = self.defining(other).copied()
                                    && self.value_type(bargs[0]) == cmp_ty
                                {
                                    let bit_src = [(bargs[0], bargs[1]), (bargs[1], bargs[0])].into_iter().find_map(|(v, c)| {
                                        let imm = self.const_of(c)?;
                                        let mask = (imm & zero_mask) as u64;
                                        if mask.is_power_of_two() && mask.trailing_zeros() < cmp_ty.bits() && !self.is_absorbed_value(v) {
                                            Some((v, mask.trailing_zeros() as u8))
                                        } else {
                                            None
                                        }
                                    });
                                    if let Some((src, bit)) = bit_src {
                                        self.deferred.remove(resolved);
                                        let rt = self.get_one(src)?;
                                        let taken = self.block_target(then_dest, false)?;
                                        let not_taken = self.block_target(else_dest, false)?;
                                        self.push(MInst::TbzJump {
                                            nonzero: cc == IntCC::Ne,
                                            rt: Reg::Virtual(rt),
                                            bit,
                                            taken,
                                            not_taken,
                                        });
                                        self.end();
                                        return Ok(());
                                    }
                                }
                                if wide && !self.is_absorbed_value(other) {
                                    self.deferred.remove(resolved);
                                    let rt = self.get_one(other)?;
                                    let taken = self.block_target(then_dest, false)?;
                                    let not_taken = self.block_target(else_dest, false)?;
                                    self.push(MInst::CbzJump {
                                        nonzero: cc == IntCC::Ne,
                                        size: size_of(cmp_ty),
                                        rt: Reg::Virtual(rt),
                                        taken,
                                        not_taken,
                                    });
                                    self.end();
                                    return Ok(());
                                }
                            }
                            let bit_eq = [(args[0], args[1]), (args[1], args[0])].into_iter().find_map(|(val, c)| {
                                let imm = self.const_of(c)?;
                                let mask = (imm & zero_mask) as u64;
                                if !mask.is_power_of_two() || mask.trailing_zeros() >= cmp_ty.bits() {
                                    return None;
                                }
                                if self.has_fused_value(val) {
                                    return None;
                                }
                                let InstData::Binary {
                                    op: BinaryOp::Band,
                                    args: bargs,
                                } = self.defining(val).copied()?
                                else {
                                    return None;
                                };
                                if self.value_type(bargs[0]) != cmp_ty {
                                    return None;
                                }
                                [(bargs[0], bargs[1]), (bargs[1], bargs[0])].into_iter().find_map(|(v, bc)| {
                                    let bimm = self.const_of(bc)?;
                                    if (bimm & zero_mask) as u64 == mask && !self.is_absorbed_value(v) {
                                        Some((v, mask.trailing_zeros() as u8))
                                    } else {
                                        None
                                    }
                                })
                            });
                            if let Some((src, bit)) = bit_eq {
                                self.deferred.remove(resolved);
                                let rt = self.get_one(src)?;
                                let taken = self.block_target(then_dest, false)?;
                                let not_taken = self.block_target(else_dest, false)?;
                                self.push(MInst::TbzJump {
                                    nonzero: cc == IntCC::Eq,
                                    rt: Reg::Virtual(rt),
                                    bit,
                                    taken,
                                    not_taken,
                                });
                                self.end();
                                return Ok(());
                            }
                        }
                        if matches!(cc, IntCC::Slt | IntCC::Sge)
                            && cmp_ty != Type::Ptr
                            && self.const_of(args[1]).is_some_and(|imm| imm & zero_mask == 0)
                        {
                            self.deferred.remove(resolved);
                            let rt = self.get_one(args[0])?;
                            let taken = self.block_target(then_dest, false)?;
                            let not_taken = self.block_target(else_dest, false)?;
                            self.push(MInst::TbzJump {
                                nonzero: cc == IntCC::Slt,
                                rt: Reg::Virtual(rt),
                                bit: (cmp_ty.bits() - 1) as u8,
                                taken,
                                not_taken,
                            });
                            self.end();
                            return Ok(());
                        }
                        if matches!(cc, IntCC::Sgt | IntCC::Sle)
                            && cmp_ty != Type::Ptr
                            && self.const_of(args[0]).is_some_and(|imm| imm & zero_mask == 0)
                        {
                            self.deferred.remove(resolved);
                            let rt = self.get_one(args[1])?;
                            let taken = self.block_target(then_dest, false)?;
                            let not_taken = self.block_target(else_dest, false)?;
                            self.push(MInst::TbzJump {
                                nonzero: cc == IntCC::Sgt,
                                rt: Reg::Virtual(rt),
                                bit: (cmp_ty.bits() - 1) as u8,
                                taken,
                                not_taken,
                            });
                            self.end();
                            return Ok(());
                        }
                    }
                }
                let fused = self.deferred_condition(cond)?;
                if fused.is_none() && (matches!(ty, Type::I32 | Type::I64 | Type::Ptr) || self.known_zext(cond)) {
                    let mut rt = self.get_one(cond)?;
                    let mut cur_else = else_dest;
                    if matches!(ty, Type::I32 | Type::I64) {
                        let then_call = self.body.block_call(then_dest);
                        let then_args: Vec<Value> = self.body.block_call_args(then_dest).iter().map(|&v| self.resolve(v)).collect();
                        let mut steps = 0usize;
                        while steps < 8 {
                            let ec = self.body.block_call(cur_else);
                            let next = ec.block;
                            if !self.body.block_call_args(cur_else).is_empty()
                                || !self.body.blocks[next].params.is_empty()
                                || self.body.blocks[next].insts.len() != 1
                            {
                                break;
                            }
                            let next_inst = self.body.blocks[next].insts[0];
                            let InstData::Brif {
                                cond: c2,
                                then_dest: fail2,
                                else_dest: next2,
                            } = self.body.insts[next_inst]
                            else {
                                break;
                            };
                            let f2 = self.body.block_call(fail2);
                            if f2.block != then_call.block
                                || self.value_type(c2) != ty
                                || self.is_absorbed_value(c2)
                                || self.deferred.contains(self.resolve(c2))
                                || self.flag_conds[self.resolve(c2)].is_some()
                            {
                                break;
                            }
                            let f2_args: Vec<Value> = self.body.block_call_args(fail2).iter().map(|&v| self.resolve(v)).collect();
                            if f2_args != then_args {
                                break;
                            }
                            if !nanorust_sim_core::armed(nanorust_sim_core::Canary::Aarch64ChainDropsSharedBlock)
                                && !self.single_entry_ahead(next)
                            {
                                break;
                            }
                            let r2 = self.get_one(c2)?;
                            let dst = self.int();
                            self.logic(LogicOp::Orr, size_of(ty), dst, rt, r2);
                            self.reachable.remove(next);
                            rt = dst;
                            cur_else = next2;
                            steps += 1;
                        }
                    }
                    let taken = self.block_target(then_dest, false)?;
                    let not_taken = self.block_target(cur_else, false)?;
                    self.push(MInst::CbzJump {
                        nonzero: true,
                        size: size_of(ty),
                        rt: Reg::Virtual(rt),
                        taken,
                        not_taken,
                    });
                    self.end();
                    return Ok(());
                }
                let test = match fused {
                    Some(test) => test,
                    None => self.test_nonzero(cond)?,
                };
                let taken = self.block_target(then_dest, false)?;
                let not_taken = self.block_target(else_dest, false)?;
                self.push(MInst::CondJump {
                    cond: test,
                    taken,
                    not_taken,
                });
                self.end();
                Ok(())
            }
            InstData::Switch { arg, table } => self.lower_switch(arg, table),
            InstData::Return { args } => {
                let body = self.body;
                let args = body.list(args);
                self.lower_return(args)?;
                self.end();
                Ok(())
            }
            InstData::Unreachable | InstData::Trap => {
                self.push(MInst::Trap);
                self.end();
                Ok(())
            }
            InstData::Vector { op, lanes, args } => self.lower_vector(inst, op, lanes, args),
            InstData::VectorShift { op, lanes, args } => self.lower_vector_shift(inst, op, lanes, args),
            InstData::Splat { lanes, arg } => self.lower_splat(inst, lanes, arg),
            InstData::ExtractLane { lanes, lane, arg } => self.lower_extract_lane(inst, lanes, lane, arg),
            InstData::InsertLane { lanes, lane, args } => self.lower_insert_lane(inst, lanes, lane, args),
            InstData::Shuffle { args, mask } => self.lower_shuffle(inst, args, mask),
            InstData::Movemask { lanes, arg } => self.lower_movemask(inst, lanes, arg),
            InstData::VectorReduce { op, lanes, arg } => self.lower_vector_reduce(inst, op, lanes, arg),
            InstData::Arm { op, args } => {
                let body = self.body;
                let args = body.list(args);
                self.lower_arm(inst, op, args)
            }
            InstData::X86 { op, args, .. } => {
                let body = self.body;
                let args = body.list(args);
                self.lower_x86(inst, op, args)
            }
            InstData::Kernel { kernel, args } => {
                let body = self.body;
                let args = body.list(args);
                self.lower_kernel(inst, kernel, args)
            }
            InstData::Invoke {
                callee,
                args,
                normal,
                cleanup,
            } => {
                let body = self.body;
                let args = body.list(args);
                let pad = self.new_block_id();
                let sig = self.callee_signature(callee);
                let (target, skip) = self.call_target(callee, args)?;
                self.emit_call_with(target, sig, &args[skip..], Some(inst), pad)?;
                let next = self.block_target(normal, false)?;
                self.func.edge(pad, &[]);
                self.defer_landing_pad(pad, cleanup);
                self.push(MInst::Jump { target: next });
                self.end();
                Ok(())
            }
        }
    }

    pub(crate) fn call_target(&mut self, callee: Callee, args: &[Value]) -> Lowered<(CallTarget, usize)> {
        match callee {
            Callee::Direct(func) => {
                let symbol = self.symbol(RelocTarget::Symbol(SymbolRef::Func(func)));
                Ok((CallTarget::Symbol(symbol), 0))
            }
            Callee::Indirect(_) => {
                let target = self.get_one(args[0])?;
                Ok((CallTarget::Reg(Reg::Virtual(target)), 1))
            }
        }
    }

    fn libcall(&mut self, name: &'static str, params: &[Type], returns: &[Type], args: &[Value], results: Option<IrInst>) -> Lowered<()> {
        const MAX_LIBCALL_PARAMS: usize = 6;
        const MAX_LIBCALL_RETURNS: usize = 2;
        assert!(params.len() <= MAX_LIBCALL_PARAMS);
        assert!(returns.len() <= MAX_LIBCALL_RETURNS);
        let mut param_buf = [AbiParam::new(Type::I64); MAX_LIBCALL_PARAMS];
        for (slot, &ty) in param_buf.iter_mut().zip(params.iter()) {
            *slot = AbiParam::new(ty);
        }
        let mut ret_buf = [AbiParam::new(Type::I64); MAX_LIBCALL_RETURNS];
        for (slot, &ty) in ret_buf.iter_mut().zip(returns.iter()) {
            *slot = AbiParam::new(ty);
        }
        let symbol = self.extern_symbol(name);
        self.emit_call_parts(
            CallTarget::Symbol(symbol),
            &param_buf[..params.len()],
            &ret_buf[..returns.len()],
            None,
            args,
            results,
            crate::minst::LANDING_PAD_NONE,
        )
    }

    fn lower_unary(&mut self, inst: IrInst, op: UnaryOp, arg: Value) -> Lowered<()> {
        let ty = self.value_type(arg);
        if op.is_float() {
            let src = self.get_one(arg)?;
            let dst = self.result(inst, 0).one();
            let fp_op = match op {
                UnaryOp::Fneg => FpUnOp::Fneg,
                UnaryOp::Fabs => FpUnOp::Fabs,
                UnaryOp::Sqrt => FpUnOp::Fsqrt,
                UnaryOp::Floor => FpUnOp::Frintm,
                UnaryOp::Ceil => FpUnOp::Frintp,
                UnaryOp::Ftrunc => FpUnOp::Frintz,
                _ => FpUnOp::Frintn,
            };
            self.fp_unary(fp_op, ty, dst, src);
            return Ok(());
        }
        if ty == Type::I128 {
            return self.lower_unary_wide(inst, op, arg);
        }
        let size = size_of(ty);
        let bits = ty.bits() as u8;
        if op == UnaryOp::Popcnt
            && let Some(Fused::PopcntMovemaskPair { c0, c1, invert }) = self.fused_of(inst)
        {
            let dst = self.result(inst, 0).one();
            let v0 = self.get_one(c0)?;
            let v1 = self.get_one(c1)?;
            let neg0 = self.v2(crate::neon::Op2::Neg, crate::neon::Arr::B16, v0);
            let sumv = self.v3(crate::neon::Op3::Sub, crate::neon::Arr::B16, neg0, v1);
            let acc = self.v2(crate::neon::Op2::Uaddlv, crate::neon::Arr::B16, sumv);
            if invert {
                let zeros = self.int();
                self.umov(crate::neon::Elem::H, zeros, acc, 0);
                let k32 = self.imm_reg(32, Size::W);
                self.add3(AddOp::Sub, false, Size::W, dst, k32, zeros);
            } else {
                self.umov(crate::neon::Elem::H, dst, acc, 0);
            }
            return Ok(());
        }
        if op == UnaryOp::Ineg
            && let Some(Fused::Mneg { a, b }) = self.fused_of(inst)
        {
            let dst = self.result(inst, 0).one();
            let a = self.get_one(a)?;
            let b = self.get_one(b)?;
            self.op(
                Inst::MulAdd {
                    op: MulOp::Msub,
                    size,
                    rd: x(0),
                    rn: x(1),
                    rm: x(2),
                    ra: Hw::ZR,
                },
                &[def(dst), use_(a), use_(b)],
            );
            return Ok(());
        }
        let src = self.get_one(arg)?;
        let dst = self.result(inst, 0).one();
        match op {
            UnaryOp::Ineg => {
                let inst = Inst::AddShifted {
                    op: AddOp::Sub,
                    flags: false,
                    size,
                    rd: x(0),
                    rn: Hw::ZR,
                    rm: x(1),
                    shift: Shift::Lsl,
                    amount: 0,
                };
                self.rr(inst, dst, src);
            }
            UnaryOp::Bnot => {
                let inst = Inst::Logical {
                    op: LogicOp::Orn,
                    size,
                    rd: x(0),
                    rn: Hw::ZR,
                    rm: x(1),
                    shift: Shift::Lsl,
                    amount: 0,
                };
                self.rr(inst, dst, src);
            }
            UnaryOp::Clz => {
                if bits >= 32 {
                    self.rr(
                        Inst::DataProc1 {
                            op: Op1::Clz,
                            size,
                            rd: x(0),
                            rn: x(1),
                        },
                        dst,
                        src,
                    );
                } else {
                    let wide = self.extended(src, ty, false, Size::W);
                    let count = self.int();
                    self.rr(
                        Inst::DataProc1 {
                            op: Op1::Clz,
                            size: Size::W,
                            rd: x(0),
                            rn: x(1),
                        },
                        count,
                        wide,
                    );
                    let inst = Inst::AddImm {
                        op: AddOp::Sub,
                        flags: false,
                        size: Size::W,
                        rd: x(0),
                        rn: x(1),
                        imm12: u16::from(32 - bits),
                        shift12: false,
                    };
                    self.rr(inst, dst, count);
                }
            }
            UnaryOp::Ctz => {
                let source = if bits >= 32 {
                    src
                } else {
                    let marked = self.int();
                    self.logic_imm(LogicImmOp::Orr, Size::W, marked, src, 1u64 << bits);
                    marked
                };
                let reversed = self.int();
                self.rr(
                    Inst::DataProc1 {
                        op: Op1::Rbit,
                        size,
                        rd: x(0),
                        rn: x(1),
                    },
                    reversed,
                    source,
                );
                self.rr(
                    Inst::DataProc1 {
                        op: Op1::Clz,
                        size,
                        rd: x(0),
                        rn: x(1),
                    },
                    dst,
                    reversed,
                );
            }
            UnaryOp::Popcnt => {
                if bits == 8 {
                    let vector = self.float();
                    self.op(
                        Inst::FmovFromGpr {
                            ty: crate::regs::Fp::S,
                            size: Size::W,
                            rd: v(0),
                            rn: x(1),
                        },
                        &[def(vector), use_(src)],
                    );
                    let counted = self.float();
                    self.op(Inst::Cnt8 { rd: v(0), rn: v(1) }, &[def(counted), use_(vector)]);
                    self.op(
                        Inst::Neon(crate::neon::Neon::Umov {
                            elem: crate::neon::Elem::B,
                            rd: x(0),
                            rn: v(1),
                            index: 0,
                        }),
                        &[def(dst), use_(counted)],
                    );
                } else {
                    let wide = self.extended(src, ty, false, size);
                    self.popcount(dst, wide, size);
                }
            }
            UnaryOp::Bswap => match bits {
                8 => self.copy(RegClass::Int, dst, src),
                16 => self.rr(
                    Inst::DataProc1 {
                        op: Op1::Rev16,
                        size: Size::W,
                        rd: x(0),
                        rn: x(1),
                    },
                    dst,
                    src,
                ),
                _ => self.rr(
                    Inst::DataProc1 {
                        op: Op1::Rev,
                        size,
                        rd: x(0),
                        rn: x(1),
                    },
                    dst,
                    src,
                ),
            },
            UnaryOp::Bitrev => {
                if bits >= 32 {
                    self.rr(
                        Inst::DataProc1 {
                            op: Op1::Rbit,
                            size,
                            rd: x(0),
                            rn: x(1),
                        },
                        dst,
                        src,
                    );
                } else {
                    let reversed = self.int();
                    self.rr(
                        Inst::DataProc1 {
                            op: Op1::Rbit,
                            size: Size::W,
                            rd: x(0),
                            rn: x(1),
                        },
                        reversed,
                        src,
                    );
                    self.lsr_imm(Size::W, dst, reversed, 32 - bits);
                }
            }
            _ => unreachable!("float unary handled above"),
        }
        Ok(())
    }

    fn popcount(&mut self, dst: VReg, src: VReg, size: Size) {
        let vector = self.float();
        let ty = if size == Size::X { crate::regs::Fp::D } else { crate::regs::Fp::S };
        self.op(
            Inst::FmovFromGpr {
                ty,
                size,
                rd: v(0),
                rn: x(1),
            },
            &[def(vector), use_(src)],
        );
        let counted = self.float();
        self.op(Inst::Cnt8 { rd: v(0), rn: v(1) }, &[def(counted), use_(vector)]);
        let summed = self.float();
        self.op(Inst::Uaddlv8 { rd: v(0), rn: v(1) }, &[def(summed), use_(counted)]);
        self.op(
            Inst::FmovToGpr {
                ty: crate::regs::Fp::S,
                size: Size::W,
                rd: x(0),
                rn: v(1),
            },
            &[def(dst), use_(summed)],
        );
    }

    fn lower_unary_wide(&mut self, inst: IrInst, op: UnaryOp, arg: Value) -> Lowered<()> {
        let (lo, hi) = self.get_two(arg)?;
        let (dlo, dhi) = self.result(inst, 0).two();
        match op {
            UnaryOp::Ineg => {
                let inst = Inst::AddShifted {
                    op: AddOp::Sub,
                    flags: true,
                    size: Size::X,
                    rd: x(0),
                    rn: Hw::ZR,
                    rm: x(1),
                    shift: Shift::Lsl,
                    amount: 0,
                };
                self.rr(inst, dlo, lo);
                self.rr(
                    Inst::AddCarry {
                        op: AddOp::Sub,
                        flags: false,
                        size: Size::X,
                        rd: x(0),
                        rn: Hw::ZR,
                        rm: x(1),
                    },
                    dhi,
                    hi,
                );
            }
            UnaryOp::Bnot => {
                let inst = Inst::Logical {
                    op: LogicOp::Orn,
                    size: Size::X,
                    rd: x(0),
                    rn: Hw::ZR,
                    rm: x(1),
                    shift: Shift::Lsl,
                    amount: 0,
                };
                self.rr(inst, dlo, lo);
                self.rr(inst, dhi, hi);
            }
            UnaryOp::Clz | UnaryOp::Ctz => {
                let (first, second, reverse) = if op == UnaryOp::Clz { (hi, lo, false) } else { (lo, hi, true) };
                let count = |lower: &mut Self, src: VReg| -> VReg {
                    let source = if reverse {
                        let reversed = lower.int();
                        lower.rr(
                            Inst::DataProc1 {
                                op: Op1::Rbit,
                                size: Size::X,
                                rd: x(0),
                                rn: x(1),
                            },
                            reversed,
                            src,
                        );
                        reversed
                    } else {
                        src
                    };
                    let out = lower.int();
                    lower.rr(
                        Inst::DataProc1 {
                            op: Op1::Clz,
                            size: Size::X,
                            rd: x(0),
                            rn: x(1),
                        },
                        out,
                        source,
                    );
                    out
                };
                let first_count = count(self, first);
                let second_count = count(self, second);
                let plus = self.int();
                let inst = Inst::AddImm {
                    op: AddOp::Add,
                    flags: false,
                    size: Size::X,
                    rd: x(0),
                    rn: x(1),
                    imm12: 64,
                    shift12: false,
                };
                self.rr(inst, plus, second_count);
                self.cmp_imm(Size::X, first, 0);
                self.csel(Size::X, dlo, plus, first_count, Cond::Eq);
                self.mov_imm(dhi, 0, Size::X);
            }
            UnaryOp::Popcnt => {
                let a = self.int();
                let b = self.int();
                self.popcount(a, lo, Size::X);
                self.popcount(b, hi, Size::X);
                self.add3(AddOp::Add, false, Size::X, dlo, a, b);
                self.mov_imm(dhi, 0, Size::X);
            }
            UnaryOp::Bswap | UnaryOp::Bitrev => {
                let op = if op == UnaryOp::Bswap { Op1::Rev } else { Op1::Rbit };
                self.rr(
                    Inst::DataProc1 {
                        op,
                        size: Size::X,
                        rd: x(0),
                        rn: x(1),
                    },
                    dlo,
                    hi,
                );
                self.rr(
                    Inst::DataProc1 {
                        op,
                        size: Size::X,
                        rd: x(0),
                        rn: x(1),
                    },
                    dhi,
                    lo,
                );
            }
            _ => unreachable!("float unary on i128"),
        }
        Ok(())
    }

    fn stack_addr_plus_const(&self, op: BinaryOp, ty: Type, args: [Value; 2]) -> Option<(u32, i64)> {
        if !matches!(ty, Type::I64 | Type::Ptr) {
            return None;
        }
        let constant = |value: Value| -> Option<i64> {
            let raw = self.const_of(value)?;
            i64::try_from(self.value_type(value).sign_extend(raw)).ok()
        };
        let (base, imm) = match op {
            BinaryOp::Iadd => match constant(args[1]) {
                Some(imm) => (args[0], imm),
                None => (args[1], constant(args[0])?),
            },
            BinaryOp::Isub => (args[0], constant(args[1])?.checked_neg()?),
            _ => return None,
        };
        let InstData::StackAddr { slot, offset } = *self.defining(base)? else {
            return None;
        };
        Some((slot.0, i64::from(offset).checked_add(imm)?))
    }

    fn lower_binary(&mut self, inst: IrInst, op: BinaryOp, args: [Value; 2]) -> Lowered<()> {
        let ty = self.value_type(args[0]);
        if op.is_float() {
            return self.lower_float_binary(inst, op, ty, args);
        }
        if ty == Type::I128 {
            return self.lower_wide_binary(inst, op, args);
        }
        let size = size_of(ty);
        let bits = ty.bits() as u8;
        let dst = self.result(inst, 0).one();
        if self.fused_of(inst).is_none()
            && let Some((slot, offset)) = self.stack_addr_plus_const(op, ty, args)
        {
            self.push(MInst::SlotAddr {
                dst: Reg::Virtual(dst),
                slot,
                offset,
            });
            return Ok(());
        }
        if let Some(fused) = self.fused_of(inst) {
            match fused {
                Fused::Madd { a, b, c } => {
                    let a = self.get_one(a)?;
                    let b = self.get_one(b)?;
                    let c = self.get_one(c)?;
                    self.op(
                        Inst::MulAdd {
                            op: MulOp::Madd,
                            size,
                            rd: x(0),
                            rn: x(1),
                            rm: x(2),
                            ra: x(3),
                        },
                        &[def(dst), use_(a), use_(b), use_(c)],
                    );
                    return Ok(());
                }
                Fused::Msub { a, b, c } => {
                    let a = self.get_one(a)?;
                    let b = self.get_one(b)?;
                    let c = self.get_one(c)?;
                    self.op(
                        Inst::MulAdd {
                            op: MulOp::Msub,
                            size,
                            rd: x(0),
                            rn: x(1),
                            rm: x(2),
                            ra: x(3),
                        },
                        &[def(dst), use_(a), use_(b), use_(c)],
                    );
                    return Ok(());
                }
                Fused::Mneg { a, b } => {
                    let a = self.get_one(a)?;
                    let b = self.get_one(b)?;
                    self.op(
                        Inst::MulAdd {
                            op: MulOp::Msub,
                            size,
                            rd: x(0),
                            rn: x(1),
                            rm: x(2),
                            ra: Hw::ZR,
                        },
                        &[def(dst), use_(a), use_(b)],
                    );
                    return Ok(());
                }
                Fused::AddShifted {
                    op: add_op,
                    lhs,
                    rhs,
                    shift,
                    amount,
                } => {
                    let lhs = self.get_one(lhs)?;
                    let rhs = self.get_one(rhs)?;
                    self.rrr(
                        Inst::AddShifted {
                            op: add_op,
                            flags: false,
                            size,
                            rd: x(0),
                            rn: x(1),
                            rm: x(2),
                            shift,
                            amount,
                        },
                        dst,
                        lhs,
                        rhs,
                    );
                    return Ok(());
                }
                Fused::AddExtended {
                    op: add_op,
                    lhs,
                    rhs,
                    extend,
                    amount,
                } => {
                    let lhs = self.get_one(lhs)?;
                    let rhs = self.get_one(rhs)?;
                    self.rrr(
                        Inst::AddExtended {
                            op: add_op,
                            flags: false,
                            size,
                            rd: x(0),
                            rn: x(1),
                            rm: x(2),
                            extend,
                            amount,
                        },
                        dst,
                        lhs,
                        rhs,
                    );
                    return Ok(());
                }
                Fused::WideMulAdd { op: mul_op, a, b, c } => {
                    let rn = self.get_one(a)?;
                    let rm = self.get_one(b)?;
                    if let Some(acc) = c {
                        let ra = self.get_one(acc)?;
                        self.op(
                            Inst::MulAdd {
                                op: mul_op,
                                size: Size::X,
                                rd: x(0),
                                rn: x(1),
                                rm: x(2),
                                ra: x(3),
                            },
                            &[def(dst), use_(rn), use_(rm), use_(ra)],
                        );
                    } else {
                        self.op(
                            Inst::MulAdd {
                                op: mul_op,
                                size: Size::X,
                                rd: x(0),
                                rn: x(1),
                                rm: x(2),
                                ra: Hw::ZR,
                            },
                            &[def(dst), use_(rn), use_(rm)],
                        );
                    }
                    return Ok(());
                }
                Fused::LogicShifted {
                    op: logic_op,
                    lhs,
                    rhs,
                    shift,
                    amount,
                } => {
                    let lhs = self.get_one(lhs)?;
                    let rhs = self.get_one(rhs)?;
                    self.rrr(
                        Inst::Logical {
                            op: logic_op,
                            size,
                            rd: x(0),
                            rn: x(1),
                            rm: x(2),
                            shift,
                            amount,
                        },
                        dst,
                        lhs,
                        rhs,
                    );
                    return Ok(());
                }
                Fused::Bitfield {
                    op: bf_op,
                    src,
                    immr,
                    imms,
                } => {
                    let src = self.get_one(src)?;
                    self.bitfield(bf_op, size, dst, src, immr, imms);
                    return Ok(());
                }
                Fused::BitfieldInsert {
                    dst: base_val,
                    src,
                    immr,
                    imms,
                } => {
                    let base = self.get_one(base_val)?;
                    let src = self.get_one(src)?;
                    self.copy(RegClass::Int, dst, base);
                    self.op(
                        Inst::Bitfield {
                            op: BitfieldOp::Bfm,
                            size,
                            rd: x(0),
                            rn: x(1),
                            immr,
                            imms,
                        },
                        &[crate::minst::mod_(dst), use_(src)],
                    );
                    return Ok(());
                }
                Fused::Extr { hi, lo, lsb } => {
                    let hi = self.get_one(hi)?;
                    let lo = self.get_one(lo)?;
                    self.op(
                        Inst::Extr {
                            size,
                            rd: x(0),
                            rn: x(1),
                            rm: x(2),
                            lsb,
                        },
                        &[def(dst), use_(hi), use_(lo)],
                    );
                    return Ok(());
                }
                Fused::CondSelOp { .. }
                | Fused::WideCopyLoad { .. }
                | Fused::WideCopyStore { .. }
                | Fused::WideMul { .. }
                | Fused::WideShiftTrunc { .. }
                | Fused::CondCmp { .. }
                | Fused::LoadDZeroHi { .. }
                | Fused::CopyVec { .. }
                | Fused::GprToLowZeroHi { .. }
                | Fused::StoreLane0D { .. }
                | Fused::Ld1r { .. }
                | Fused::CombineLanes64 { .. }
                | Fused::InsertLaneFromVec { .. }
                | Fused::DupLane { .. }
                | Fused::AddCarry { .. }
                | Fused::FlagAdd { .. }
                | Fused::BitTest { .. }
                | Fused::WideSwap { .. }
                | Fused::Rbit8 { .. }
                | Fused::WidenZero { .. }
                | Fused::Umull { .. }
                | Fused::Umlal { .. }
                | Fused::Shrn { .. }
                | Fused::PopcntMovemaskPair { .. }
                | Fused::CombineParams64 { .. } => unreachable!("handled outside scalar lower_binary"),
            }
        }
        let args = if matches!(
            op,
            BinaryOp::Iadd | BinaryOp::Imul | BinaryOp::Band | BinaryOp::Bor | BinaryOp::Bxor
        ) && self.const_of(args[1]).is_none()
            && self.const_of(args[0]).is_some()
        {
            [args[1], args[0]]
        } else {
            args
        };
        let constant = self.const_of(args[1]);
        match op {
            BinaryOp::Iadd | BinaryOp::Isub => {
                if op == BinaryOp::Isub && constant.is_none() && self.const_of(args[0]).is_some_and(|imm| imm & ty.mask() == 0) {
                    let b = self.get_one(args[1])?;
                    self.rr(
                        Inst::AddShifted {
                            op: AddOp::Sub,
                            flags: false,
                            size,
                            rd: x(0),
                            rn: Hw::ZR,
                            rm: x(1),
                            shift: Shift::Lsl,
                            amount: 0,
                        },
                        dst,
                        b,
                    );
                    return Ok(());
                }
                let a = self.get_one(args[0])?;
                if let Some(imm) = constant {
                    let value = ty.sign_extend(imm) as i64;
                    let value = if op == BinaryOp::Isub { value.wrapping_neg() } else { value };
                    let (add, magnitude) = if value < 0 {
                        (AddOp::Sub, value.unsigned_abs())
                    } else {
                        (AddOp::Add, value as u64)
                    };
                    if magnitude == 0 {
                        self.copy(RegClass::Int, dst, a);
                        return Ok(());
                    }
                    if magnitude < 4096 {
                        self.rr(
                            Inst::AddImm {
                                op: add,
                                flags: false,
                                size,
                                rd: x(0),
                                rn: x(1),
                                imm12: magnitude as u16,
                                shift12: false,
                            },
                            dst,
                            a,
                        );
                        return Ok(());
                    }
                    if magnitude % 4096 == 0 && magnitude >> 12 < 4096 {
                        let imm12 = (magnitude >> 12) as u16;
                        self.rr(
                            Inst::AddImm {
                                op: add,
                                flags: false,
                                size,
                                rd: x(0),
                                rn: x(1),
                                imm12,
                                shift12: true,
                            },
                            dst,
                            a,
                        );
                        return Ok(());
                    }
                    let rhs_uses = self.use_counts[self.resolve(args[1])];
                    if magnitude < (1 << 24)
                        && !mov_imm_single(imm as u64 & bits_mask(ty), size)
                        && (rhs_uses == 1 || (magnitude >= 65536 && rhs_uses <= 2))
                    {
                        let hi = (magnitude >> 12) as u16;
                        let lo = (magnitude & 0xfff) as u16;
                        let mid = self.int();
                        self.rr(
                            Inst::AddImm {
                                op: add,
                                flags: false,
                                size,
                                rd: x(0),
                                rn: x(1),
                                imm12: hi,
                                shift12: true,
                            },
                            mid,
                            a,
                        );
                        self.rr(
                            Inst::AddImm {
                                op: add,
                                flags: false,
                                size,
                                rd: x(0),
                                rn: x(1),
                                imm12: lo,
                                shift12: false,
                            },
                            dst,
                            mid,
                        );
                        return Ok(());
                    }
                }
                let b = self.get_one(args[1])?;
                let add = if op == BinaryOp::Iadd { AddOp::Add } else { AddOp::Sub };
                self.add3(add, false, size, dst, a, b);
            }
            BinaryOp::Imul => {
                let a = self.get_one(args[0])?;
                if let Some(imm) = constant {
                    let mask = bits_mask(ty);
                    let val = imm as u64 & mask;
                    if val == 0 {
                        self.mov_imm(dst, 0, size);
                        return Ok(());
                    }
                    if val == 1 {
                        self.copy(RegClass::Int, dst, a);
                        return Ok(());
                    }
                    if val == mask {
                        self.rr(
                            Inst::AddShifted {
                                op: AddOp::Sub,
                                flags: false,
                                size,
                                rd: x(0),
                                rn: Hw::ZR,
                                rm: x(1),
                                shift: Shift::Lsl,
                                amount: 0,
                            },
                            dst,
                            a,
                        );
                        return Ok(());
                    }
                    if val.is_power_of_two() && (val.trailing_zeros() as u8) < bits {
                        self.lsl_imm(size, dst, a, val.trailing_zeros() as u8);
                        return Ok(());
                    }
                    if val > 2 && (val - 1).is_power_of_two() && ((val - 1).trailing_zeros() as u8) < size.bits() as u8 {
                        self.rrr(
                            Inst::AddShifted {
                                op: AddOp::Add,
                                flags: false,
                                size,
                                rd: x(0),
                                rn: x(1),
                                rm: x(2),
                                shift: Shift::Lsl,
                                amount: (val - 1).trailing_zeros() as u8,
                            },
                            dst,
                            a,
                            a,
                        );
                        return Ok(());
                    }
                    let neg = val.wrapping_neg() & mask;
                    if neg.is_power_of_two() && (neg.trailing_zeros() as u8) < size.bits() as u8 {
                        self.rr(
                            Inst::AddShifted {
                                op: AddOp::Sub,
                                flags: false,
                                size,
                                rd: x(0),
                                rn: Hw::ZR,
                                rm: x(1),
                                shift: Shift::Lsl,
                                amount: neg.trailing_zeros() as u8,
                            },
                            dst,
                            a,
                        );
                        return Ok(());
                    }
                    if neg > 2
                        && let Some(p) = neg.checked_add(1)
                        && p.is_power_of_two()
                        && (p.trailing_zeros() as u8) < size.bits() as u8
                    {
                        self.rrr(
                            Inst::AddShifted {
                                op: AddOp::Sub,
                                flags: false,
                                size,
                                rd: x(0),
                                rn: x(1),
                                rm: x(2),
                                shift: Shift::Lsl,
                                amount: p.trailing_zeros() as u8,
                            },
                            dst,
                            a,
                            a,
                        );
                        return Ok(());
                    }
                }
                let b = self.get_one(args[1])?;
                self.op(
                    Inst::MulAdd {
                        op: MulOp::Madd,
                        size,
                        rd: x(0),
                        rn: x(1),
                        rm: x(2),
                        ra: Hw::ZR,
                    },
                    &[def(dst), use_(a), use_(b)],
                );
            }
            BinaryOp::Umulhi | BinaryOp::Smulhi => {
                let signed = op == BinaryOp::Smulhi;
                let a = self.get_one(args[0])?;
                let b = self.get_one(args[1])?;
                if bits == 64 {
                    let mul = if signed { MulOp::Smulh } else { MulOp::Umulh };
                    self.op(
                        Inst::MulAdd {
                            op: mul,
                            size: Size::X,
                            rd: x(0),
                            rn: x(1),
                            rm: x(2),
                            ra: Hw::ZR,
                        },
                        &[def(dst), use_(a), use_(b)],
                    );
                } else if bits == 32 {
                    let wide = self.int();
                    let mul = if signed { MulOp::Smaddl } else { MulOp::Umaddl };
                    self.op(
                        Inst::MulAdd {
                            op: mul,
                            size: Size::X,
                            rd: x(0),
                            rn: x(1),
                            rm: x(2),
                            ra: Hw::ZR,
                        },
                        &[def(wide), use_(a), use_(b)],
                    );
                    self.lsr_imm(Size::X, dst, wide, 32);
                } else {
                    let ea = self.extended(a, ty, signed, Size::W);
                    let eb = self.extended(b, ty, signed, Size::W);
                    let product = self.int();
                    self.op(
                        Inst::MulAdd {
                            op: MulOp::Madd,
                            size: Size::W,
                            rd: x(0),
                            rn: x(1),
                            rm: x(2),
                            ra: Hw::ZR,
                        },
                        &[def(product), use_(ea), use_(eb)],
                    );
                    self.lsr_imm(Size::W, dst, product, bits);
                }
            }
            BinaryOp::Udiv | BinaryOp::Sdiv | BinaryOp::Urem | BinaryOp::Srem => {
                let signed = matches!(op, BinaryOp::Sdiv | BinaryOp::Srem);
                let a = self.get_one(args[0])?;
                if !signed
                    && let Some(imm) = constant
                    && let val = imm as u64 & bits_mask(ty)
                    && val.is_power_of_two()
                {
                    let shift = val.trailing_zeros() as u8;
                    if op == BinaryOp::Udiv {
                        if shift == 0 {
                            self.extend_into(dst, a, ty, false, size);
                        } else {
                            self.bitfield(BitfieldOp::Ubfm, size, dst, a, shift, bits - 1);
                        }
                        return Ok(());
                    }
                    if shift == 0 {
                        self.mov_imm(dst, 0, size);
                    } else {
                        self.logic_imm(LogicImmOp::And, size, dst, a, val - 1);
                    }
                    return Ok(());
                }
                let b = self.get_one(args[1])?;
                let ea = self.extended(a, ty, signed, size);
                let eb = self.extended(b, ty, signed, size);
                let divide = if signed { Op2::Sdiv } else { Op2::Udiv };
                if matches!(op, BinaryOp::Udiv | BinaryOp::Sdiv) {
                    self.dp2(divide, size, dst, ea, eb);
                } else {
                    let quotient = self.int();
                    self.dp2(divide, size, quotient, ea, eb);
                    let inst = Inst::MulAdd {
                        op: MulOp::Msub,
                        size,
                        rd: x(0),
                        rn: x(1),
                        rm: x(2),
                        ra: x(3),
                    };
                    self.op(inst, &[def(dst), use_(quotient), use_(eb), use_(ea)]);
                }
            }
            BinaryOp::Band | BinaryOp::Bor | BinaryOp::Bxor => {
                let a = self.get_one(args[0])?;
                let (logic, logic_imm) = match op {
                    BinaryOp::Band => (LogicOp::And, LogicImmOp::And),
                    BinaryOp::Bor => (LogicOp::Orr, LogicImmOp::Orr),
                    _ => (LogicOp::Eor, LogicImmOp::Eor),
                };
                if let Some(imm) = constant {
                    let mask = bits_mask(ty);
                    let low = imm as u64 & mask;
                    match (op, low == 0, low == mask) {
                        (BinaryOp::Band, true, _) => {
                            self.mov_imm(dst, 0, size);
                            return Ok(());
                        }
                        (BinaryOp::Band, _, true) | (BinaryOp::Bor, true, _) | (BinaryOp::Bxor, true, _) => {
                            self.copy(RegClass::Int, dst, a);
                            return Ok(());
                        }
                        (BinaryOp::Bor, _, true) => {
                            self.mov_imm(dst, mask, size);
                            return Ok(());
                        }
                        (BinaryOp::Bxor, _, true) => {
                            self.rr(
                                Inst::Logical {
                                    op: LogicOp::Orn,
                                    size,
                                    rd: x(0),
                                    rn: Hw::ZR,
                                    rm: x(1),
                                    shift: Shift::Lsl,
                                    amount: 0,
                                },
                                dst,
                                a,
                            );
                            return Ok(());
                        }
                        _ => {}
                    }
                    let width_mask = if size == Size::W { 0xffff_ffff } else { u64::MAX };
                    let sext = ty.sign_extend(imm) as u64 & width_mask;
                    let candidate = if logical_immediate(low, size).is_some() {
                        Some(low)
                    } else if logical_immediate(sext, size).is_some() {
                        Some(sext)
                    } else if ty == Type::I8 {
                        let rep = low * 0x0101_0101;
                        logical_immediate(rep, size).map(|_| rep)
                    } else if ty == Type::I16 {
                        let rep = low * 0x0001_0001;
                        logical_immediate(rep, size).map(|_| rep)
                    } else {
                        None
                    };
                    if let Some(value) = candidate {
                        self.logic_imm(logic_imm, size, dst, a, value);
                        return Ok(());
                    }
                }
                let b = self.get_one(args[1])?;
                self.logic(logic, size, dst, a, b);
            }
            BinaryOp::Ishl | BinaryOp::Ushr | BinaryOp::Sshr | BinaryOp::Rotl | BinaryOp::Rotr => {
                let a = self.get_one(args[0])?;
                if let Some(imm) = constant {
                    let amount = (imm % u128::from(bits)) as u8;
                    self.shift_const(op, ty, dst, a, amount);
                } else {
                    let b = match self.get(args[1])? {
                        Vals::One(reg) => reg,
                        Vals::Two(lo, _) => lo,
                    };
                    let in_range = self.shift_amount_in_range(args[1], u32::from(bits));
                    self.shift_var(op, ty, dst, a, b, in_range);
                }
            }
            _ => unreachable!("float binary handled above"),
        }
        Ok(())
    }

    fn shift_const(&mut self, op: BinaryOp, ty: Type, dst: VReg, a: VReg, amount: u8) {
        let size = size_of(ty);
        let bits = ty.bits() as u8;
        if amount == 0 {
            self.copy(RegClass::Int, dst, a);
            return;
        }
        match op {
            BinaryOp::Ishl => self.lsl_imm(size, dst, a, amount),
            BinaryOp::Ushr => self.bitfield(BitfieldOp::Ubfm, size, dst, a, amount, bits - 1),
            BinaryOp::Sshr => self.bitfield(BitfieldOp::Sbfm, size, dst, a, amount, bits - 1),
            BinaryOp::Rotl | BinaryOp::Rotr => {
                let right = if op == BinaryOp::Rotr { amount } else { bits - amount };
                if bits >= 32 {
                    self.rrr(
                        Inst::Extr {
                            size,
                            rd: x(0),
                            rn: x(1),
                            rm: x(2),
                            lsb: right,
                        },
                        dst,
                        a,
                        a,
                    );
                } else {
                    let wide = self.extended(a, ty, false, Size::W);
                    let low = self.int();
                    self.lsr_imm(Size::W, low, wide, right);
                    let inst = Inst::Logical {
                        op: LogicOp::Orr,
                        size: Size::W,
                        rd: x(0),
                        rn: x(1),
                        rm: x(2),
                        shift: Shift::Lsl,
                        amount: bits - right,
                    };
                    self.rrr(inst, dst, low, wide);
                }
            }
            _ => unreachable!("not a shift"),
        }
    }

    fn shift_var(&mut self, op: BinaryOp, ty: Type, dst: VReg, a: VReg, b: VReg, in_range: bool) {
        let size = size_of(ty);
        let bits = ty.bits() as u8;
        if bits >= 32 {
            match op {
                BinaryOp::Ishl => self.dp2(Op2::Lslv, size, dst, a, b),
                BinaryOp::Ushr => self.dp2(Op2::Lsrv, size, dst, a, b),
                BinaryOp::Sshr => self.dp2(Op2::Asrv, size, dst, a, b),
                BinaryOp::Rotr => self.dp2(Op2::Rorv, size, dst, a, b),
                _ => {
                    let negated = self.int();
                    let inst = Inst::AddShifted {
                        op: AddOp::Sub,
                        flags: false,
                        size,
                        rd: x(0),
                        rn: Hw::ZR,
                        rm: x(1),
                        shift: Shift::Lsl,
                        amount: 0,
                    };
                    self.rr(inst, negated, b);
                    self.dp2(Op2::Rorv, size, dst, a, negated);
                }
            }
            return;
        }
        let amount = if in_range {
            b
        } else {
            let masked = self.int();
            self.logic_imm(LogicImmOp::And, Size::W, masked, b, u64::from(bits - 1));
            masked
        };
        match op {
            BinaryOp::Ishl => self.dp2(Op2::Lslv, Size::W, dst, a, amount),
            BinaryOp::Ushr => {
                let wide = self.extended(a, ty, false, Size::W);
                self.dp2(Op2::Lsrv, Size::W, dst, wide, amount);
            }
            BinaryOp::Sshr => {
                let wide = self.extended(a, ty, true, Size::W);
                self.dp2(Op2::Asrv, Size::W, dst, wide, amount);
            }
            _ => {
                let wide = self.extended(a, ty, false, Size::W);
                let width = self.imm_reg(u64::from(bits), Size::W);
                let inverse = self.int();
                self.add3(AddOp::Sub, false, Size::W, inverse, width, amount);
                let (left_amount, right_amount) = if op == BinaryOp::Rotl {
                    (amount, inverse)
                } else {
                    (inverse, amount)
                };
                let left = self.int();
                let right = self.int();
                self.dp2(Op2::Lslv, Size::W, left, wide, left_amount);
                self.dp2(Op2::Lsrv, Size::W, right, wide, right_amount);
                self.logic(LogicOp::Orr, Size::W, dst, left, right);
            }
        }
    }

    fn wide_shift(&mut self, op: BinaryOp, lo: VReg, hi: VReg, amount: VReg, dlo: VReg, dhi: VReg) {
        let inverse = self.int();
        let inst = Inst::Logical {
            op: LogicOp::Orn,
            size: Size::X,
            rd: x(0),
            rn: Hw::ZR,
            rm: x(1),
            shift: Shift::Lsl,
            amount: 0,
        };
        self.rr(inst, inverse, amount);
        match op {
            BinaryOp::Ishl => {
                let shifted_hi = self.int();
                self.dp2(Op2::Lslv, Size::X, shifted_hi, hi, amount);
                let half = self.int();
                self.lsr_imm(Size::X, half, lo, 1);
                let carried = self.int();
                self.dp2(Op2::Lsrv, Size::X, carried, half, inverse);
                let combined = self.int();
                self.logic(LogicOp::Orr, Size::X, combined, shifted_hi, carried);
                let shifted_lo = self.int();
                self.dp2(Op2::Lslv, Size::X, shifted_lo, lo, amount);
                self.tst_imm(Size::X, amount, 64);
                self.csel(Size::X, dhi, shifted_lo, combined, Cond::Ne);
                self.op(
                    Inst::CondSel {
                        op: CselOp::Csel,
                        size: Size::X,
                        rd: x(0),
                        rn: Hw::ZR,
                        rm: x(1),
                        cond: Cond::Ne,
                    },
                    &[def(dlo), use_(shifted_lo)],
                );
            }
            _ => {
                let signed = op == BinaryOp::Sshr;
                let shifted_lo = self.int();
                self.dp2(Op2::Lsrv, Size::X, shifted_lo, lo, amount);
                let half = self.int();
                self.lsl_imm(Size::X, half, hi, 1);
                let carried = self.int();
                self.dp2(Op2::Lslv, Size::X, carried, half, inverse);
                let combined = self.int();
                self.logic(LogicOp::Orr, Size::X, combined, shifted_lo, carried);
                let shifted_hi = self.int();
                self.dp2(if signed { Op2::Asrv } else { Op2::Lsrv }, Size::X, shifted_hi, hi, amount);
                self.tst_imm(Size::X, amount, 64);
                self.csel(Size::X, dlo, shifted_hi, combined, Cond::Ne);
                if signed {
                    let sign = self.int();
                    self.asr_imm(Size::X, sign, hi, 63);
                    self.csel(Size::X, dhi, sign, shifted_hi, Cond::Ne);
                } else {
                    self.op(
                        Inst::CondSel {
                            op: CselOp::Csel,
                            size: Size::X,
                            rd: x(0),
                            rn: Hw::ZR,
                            rm: x(1),
                            cond: Cond::Ne,
                        },
                        &[def(dhi), use_(shifted_hi)],
                    );
                }
            }
        }
    }

    fn extr_x(&mut self, dst: VReg, hi: VReg, lo: VReg, lsb: u8) {
        self.op(
            Inst::Extr {
                size: Size::X,
                rd: x(0),
                rn: x(1),
                rm: x(2),
                lsb,
            },
            &[def(dst), use_(hi), use_(lo)],
        );
    }

    #[allow(clippy::too_many_arguments)]
    fn lower_wide_shift_const(&mut self, op: BinaryOp, alo: VReg, ahi: VReg, a_zero_hi: bool, amount: u8, dlo: VReg, dhi: VReg) {
        let n = amount & 127;
        match op {
            BinaryOp::Ishl => match n {
                0 => {
                    self.copy(RegClass::Int, dlo, alo);
                    if a_zero_hi {
                        self.mov_imm(dhi, 0, Size::X);
                    } else {
                        self.copy(RegClass::Int, dhi, ahi);
                    }
                }
                1..=63 => {
                    if a_zero_hi {
                        self.lsr_imm(Size::X, dhi, alo, 64 - n);
                    } else {
                        self.extr_x(dhi, ahi, alo, 64 - n);
                    }
                    self.lsl_imm(Size::X, dlo, alo, n);
                }
                64 => {
                    self.copy(RegClass::Int, dhi, alo);
                    self.mov_imm(dlo, 0, Size::X);
                }
                _ => {
                    self.lsl_imm(Size::X, dhi, alo, n - 64);
                    self.mov_imm(dlo, 0, Size::X);
                }
            },
            BinaryOp::Ushr => match n {
                0 => {
                    self.copy(RegClass::Int, dlo, alo);
                    if a_zero_hi {
                        self.mov_imm(dhi, 0, Size::X);
                    } else {
                        self.copy(RegClass::Int, dhi, ahi);
                    }
                }
                1..=63 => {
                    if a_zero_hi {
                        self.lsr_imm(Size::X, dlo, alo, n);
                        self.mov_imm(dhi, 0, Size::X);
                    } else {
                        self.extr_x(dlo, ahi, alo, n);
                        self.lsr_imm(Size::X, dhi, ahi, n);
                    }
                }
                64 => {
                    if a_zero_hi {
                        self.mov_imm(dlo, 0, Size::X);
                    } else {
                        self.copy(RegClass::Int, dlo, ahi);
                    }
                    self.mov_imm(dhi, 0, Size::X);
                }
                _ => {
                    if a_zero_hi {
                        self.mov_imm(dlo, 0, Size::X);
                    } else {
                        self.lsr_imm(Size::X, dlo, ahi, n - 64);
                    }
                    self.mov_imm(dhi, 0, Size::X);
                }
            },
            BinaryOp::Sshr => match n {
                0 => {
                    self.copy(RegClass::Int, dlo, alo);
                    self.copy(RegClass::Int, dhi, ahi);
                }
                1..=63 => {
                    self.extr_x(dlo, ahi, alo, n);
                    self.asr_imm(Size::X, dhi, ahi, n);
                }
                64 => {
                    self.copy(RegClass::Int, dlo, ahi);
                    self.asr_imm(Size::X, dhi, ahi, 63);
                }
                _ => {
                    self.asr_imm(Size::X, dlo, ahi, n - 64);
                    self.asr_imm(Size::X, dhi, ahi, 63);
                }
            },
            BinaryOp::Rotr | BinaryOp::Rotl => {
                let r = if op == BinaryOp::Rotr { n } else { (128 - n) & 127 };
                match r {
                    0 => {
                        self.copy(RegClass::Int, dlo, alo);
                        self.copy(RegClass::Int, dhi, ahi);
                    }
                    1..=63 => {
                        self.extr_x(dlo, ahi, alo, r);
                        self.extr_x(dhi, alo, ahi, r);
                    }
                    64 => {
                        self.copy(RegClass::Int, dlo, ahi);
                        self.copy(RegClass::Int, dhi, alo);
                    }
                    _ => {
                        self.extr_x(dlo, alo, ahi, r - 64);
                        self.extr_x(dhi, ahi, alo, r - 64);
                    }
                }
            }
            _ => unreachable!("non-shift in lower_wide_shift_const"),
        }
    }

    fn lower_wide_mul_parts(&mut self, alo: VReg, ahi: Option<VReg>, blo: VReg, bhi: Option<VReg>, dlo: VReg, dhi: VReg) {
        let mut high = if ahi.is_none() && bhi.is_none() { dhi } else { self.int() };
        self.op(
            Inst::MulAdd {
                op: MulOp::Umulh,
                size: Size::X,
                rd: x(0),
                rn: x(1),
                rm: x(2),
                ra: Hw::ZR,
            },
            &[def(high), use_(alo), use_(blo)],
        );
        if let Some(bhi) = bhi {
            let next = if ahi.is_none() { dhi } else { self.int() };
            self.op(
                Inst::MulAdd {
                    op: MulOp::Madd,
                    size: Size::X,
                    rd: x(0),
                    rn: x(1),
                    rm: x(2),
                    ra: x(3),
                },
                &[def(next), use_(alo), use_(bhi), use_(high)],
            );
            high = next;
        }
        if let Some(ahi) = ahi {
            self.op(
                Inst::MulAdd {
                    op: MulOp::Madd,
                    size: Size::X,
                    rd: x(0),
                    rn: x(1),
                    rm: x(2),
                    ra: x(3),
                },
                &[def(dhi), use_(ahi), use_(blo), use_(high)],
            );
        }
        self.op(
            Inst::MulAdd {
                op: MulOp::Madd,
                size: Size::X,
                rd: x(0),
                rn: x(1),
                rm: x(2),
                ra: Hw::ZR,
            },
            &[def(dlo), use_(alo), use_(blo)],
        );
    }

    fn lower_wide_binary(&mut self, inst: IrInst, op: BinaryOp, args: [Value; 2]) -> Lowered<()> {
        let (dlo, dhi) = self.result(inst, 0).two();
        if let Some(Fused::WideMul {
            a,
            b,
            a_narrow,
            b_narrow,
            a_zero_hi,
            b_zero_hi,
        }) = self.fused_of(inst)
        {
            let (alo, ahi) = if let Some(src) = a_narrow {
                let raw = self.get_one(src)?;
                let ty = self.value_type(src);
                (self.extended(raw, ty, false, Size::X), None)
            } else if a_zero_hi && let Some(imm) = self.const_of(a) {
                (self.imm_reg(imm as u64, Size::X), None)
            } else {
                let (lo, hi) = self.get_two(a)?;
                (lo, (!a_zero_hi).then_some(hi))
            };
            let (blo, bhi) = if let Some(src) = b_narrow {
                let raw = self.get_one(src)?;
                let ty = self.value_type(src);
                (self.extended(raw, ty, false, Size::X), None)
            } else if b_zero_hi && let Some(imm) = self.const_of(b) {
                (self.imm_reg(imm as u64, Size::X), None)
            } else {
                let (lo, hi) = self.get_two(b)?;
                (lo, (!b_zero_hi).then_some(hi))
            };
            self.lower_wide_mul_parts(alo, ahi, blo, bhi, dlo, dhi);
            return Ok(());
        }
        if matches!(op, BinaryOp::Udiv | BinaryOp::Sdiv | BinaryOp::Urem | BinaryOp::Srem) {
            let name = match op {
                BinaryOp::Udiv => "__udivti3",
                BinaryOp::Sdiv => "__divti3",
                BinaryOp::Urem => "__umodti3",
                _ => "__modti3",
            };
            return self.libcall(name, &[Type::I128, Type::I128], &[Type::I128], &args, Some(inst));
        }
        if matches!(op, BinaryOp::Umulhi | BinaryOp::Smulhi) {
            let (alo, ahi) = self.get_two(args[0])?;
            let (blo, bhi) = self.get_two(args[1])?;
            let (rlo, rhi) = self.wide_mulhi(alo, ahi, blo, bhi);
            if op == BinaryOp::Umulhi {
                self.copy(RegClass::Int, dlo, rlo);
                self.copy(RegClass::Int, dhi, rhi);
                return Ok(());
            }
            let (sa, sb) = (self.int(), self.int());
            self.asr_imm(Size::X, sa, ahi, 63);
            self.asr_imm(Size::X, sb, bhi, 63);
            let (tlo, thi, ulo, uhi) = (self.int(), self.int(), self.int(), self.int());
            self.logic(LogicOp::And, Size::X, tlo, blo, sa);
            self.logic(LogicOp::And, Size::X, thi, bhi, sa);
            self.logic(LogicOp::And, Size::X, ulo, alo, sb);
            self.logic(LogicOp::And, Size::X, uhi, ahi, sb);
            let (mlo, mhi) = (self.int(), self.int());
            self.add3(AddOp::Sub, true, Size::X, mlo, rlo, tlo);
            self.carry3(AddOp::Sub, false, mhi, rhi, thi);
            self.add3(AddOp::Sub, true, Size::X, dlo, mlo, ulo);
            self.carry3(AddOp::Sub, false, dhi, mhi, uhi);
            return Ok(());
        }
        if op.is_shift() {
            let (alo, ahi) = self.get_two(args[0])?;
            let a_zero_hi = self.wide_high_is_zero(args[0], 0);
            if let Some(imm) = self.const_of(args[1]) {
                self.lower_wide_shift_const(op, alo, ahi, a_zero_hi, (imm & 127) as u8, dlo, dhi);
                return Ok(());
            }
            let amount = match self.get(args[1])? {
                Vals::One(reg) => reg,
                Vals::Two(lo, _) => lo,
            };
            match op {
                BinaryOp::Ishl | BinaryOp::Ushr | BinaryOp::Sshr => self.wide_shift(op, alo, ahi, amount, dlo, dhi),
                _ => {
                    let masked = self.int();
                    self.logic_imm(LogicImmOp::And, Size::X, masked, amount, 127);
                    let complement = self.int();
                    let inst = Inst::AddShifted {
                        op: AddOp::Sub,
                        flags: false,
                        size: Size::X,
                        rd: x(0),
                        rn: Hw::ZR,
                        rm: x(1),
                        shift: Shift::Lsl,
                        amount: 0,
                    };
                    self.rr(inst, complement, masked);
                    let (first, second) = if op == BinaryOp::Rotl {
                        (BinaryOp::Ishl, BinaryOp::Ushr)
                    } else {
                        (BinaryOp::Ushr, BinaryOp::Ishl)
                    };
                    let (l1, h1, l2, h2) = (self.int(), self.int(), self.int(), self.int());
                    self.wide_shift(first, alo, ahi, masked, l1, h1);
                    let reduced = self.int();
                    self.logic_imm(LogicImmOp::And, Size::X, reduced, complement, 127);
                    self.wide_shift(second, alo, ahi, reduced, l2, h2);
                    self.logic(LogicOp::Orr, Size::X, dlo, l1, l2);
                    self.logic(LogicOp::Orr, Size::X, dhi, h1, h2);
                }
            }
            return Ok(());
        }
        let args = if matches!(
            op,
            BinaryOp::Iadd | BinaryOp::Imul | BinaryOp::Band | BinaryOp::Bor | BinaryOp::Bxor
        ) && self.const_of(args[1]).is_none()
            && self.const_of(args[0]).is_some()
        {
            [args[1], args[0]]
        } else {
            args
        };
        let a_zero_hi = self.wide_high_is_zero(args[0], 0);
        let b_zero_hi = self.wide_high_is_zero(args[1], 0);
        match op {
            BinaryOp::Iadd | BinaryOp::Isub => {
                let add = if op == BinaryOp::Iadd { AddOp::Add } else { AddOp::Sub };
                let (alo, ahi) = self.get_two(args[0])?;
                if let Some(imm) = self.const_of(args[1]) {
                    let lo = imm as u64;
                    let hi = (imm >> 64) as u64;
                    if lo == 0 {
                        self.copy(RegClass::Int, dlo, alo);
                        if hi == 0 {
                            if a_zero_hi {
                                self.mov_imm(dhi, 0, Size::X);
                            } else {
                                self.copy(RegClass::Int, dhi, ahi);
                            }
                        } else if a_zero_hi {
                            let res = if op == BinaryOp::Iadd { hi } else { hi.wrapping_neg() };
                            self.mov_imm(dhi, res, Size::X);
                        } else if hi < 4096 {
                            self.rr(
                                Inst::AddImm {
                                    op: add,
                                    flags: false,
                                    size: Size::X,
                                    rd: x(0),
                                    rn: x(1),
                                    imm12: hi as u16,
                                    shift12: false,
                                },
                                dhi,
                                ahi,
                            );
                        } else if hi & 0xfff == 0 && (hi >> 12) < 4096 {
                            self.rr(
                                Inst::AddImm {
                                    op: add,
                                    flags: false,
                                    size: Size::X,
                                    rd: x(0),
                                    rn: x(1),
                                    imm12: (hi >> 12) as u16,
                                    shift12: true,
                                },
                                dhi,
                                ahi,
                            );
                        } else {
                            let bhi = self.imm_reg(hi, Size::X);
                            self.add3(add, false, Size::X, dhi, ahi, bhi);
                        }
                    } else {
                        if lo < 4096 {
                            self.rr(
                                Inst::AddImm {
                                    op: add,
                                    flags: true,
                                    size: Size::X,
                                    rd: x(0),
                                    rn: x(1),
                                    imm12: lo as u16,
                                    shift12: false,
                                },
                                dlo,
                                alo,
                            );
                        } else if lo & 0xfff == 0 && (lo >> 12) < 4096 {
                            self.rr(
                                Inst::AddImm {
                                    op: add,
                                    flags: true,
                                    size: Size::X,
                                    rd: x(0),
                                    rn: x(1),
                                    imm12: (lo >> 12) as u16,
                                    shift12: true,
                                },
                                dlo,
                                alo,
                            );
                        } else {
                            let blo = self.imm_reg(lo, Size::X);
                            self.add3(add, true, Size::X, dlo, alo, blo);
                        }
                        let a_hi_opt = (!a_zero_hi).then_some(ahi);
                        let b_hi_opt = if hi == 0 { None } else { Some(self.imm_reg(hi, Size::X)) };
                        let (rn_opt, rm_opt) = if op == BinaryOp::Iadd && a_hi_opt.is_none() && b_hi_opt.is_some() {
                            (b_hi_opt, None)
                        } else {
                            (a_hi_opt, b_hi_opt)
                        };
                        self.carry_opt(add, false, Some(dhi), rn_opt, rm_opt);
                    }
                } else {
                    let (blo, bhi) = self.get_two(args[1])?;
                    self.add3(add, true, Size::X, dlo, alo, blo);
                    let a_hi_opt = (!a_zero_hi).then_some(ahi);
                    let b_hi_opt = (!b_zero_hi).then_some(bhi);
                    let (rn_opt, rm_opt) = if op == BinaryOp::Iadd && a_hi_opt.is_none() && b_hi_opt.is_some() {
                        (b_hi_opt, None)
                    } else {
                        (a_hi_opt, b_hi_opt)
                    };
                    self.carry_opt(add, false, Some(dhi), rn_opt, rm_opt);
                }
            }
            BinaryOp::Imul => {
                let (alo, ahi) = if a_zero_hi && let Some(imm) = self.const_of(args[0]) {
                    (self.imm_reg(imm as u64, Size::X), None)
                } else {
                    let (lo, hi) = self.get_two(args[0])?;
                    (lo, (!a_zero_hi).then_some(hi))
                };
                let (blo, bhi) = if b_zero_hi && let Some(imm) = self.const_of(args[1]) {
                    (self.imm_reg(imm as u64, Size::X), None)
                } else {
                    let (lo, hi) = self.get_two(args[1])?;
                    (lo, (!b_zero_hi).then_some(hi))
                };
                self.lower_wide_mul_parts(alo, ahi, blo, bhi, dlo, dhi);
            }
            BinaryOp::Band | BinaryOp::Bor | BinaryOp::Bxor => {
                let (logic, logic_imm) = match op {
                    BinaryOp::Band => (LogicOp::And, LogicImmOp::And),
                    BinaryOp::Bor => (LogicOp::Orr, LogicImmOp::Orr),
                    _ => (LogicOp::Eor, LogicImmOp::Eor),
                };
                let (alo, ahi) = self.get_two(args[0])?;
                if let Some(imm) = self.const_of(args[1]) {
                    let lo_imm = imm as u64;
                    let hi_imm = (imm >> 64) as u64;
                    self.wide_logic_const_half(op, logic, logic_imm, dlo, alo, lo_imm);
                    if a_zero_hi {
                        match op {
                            BinaryOp::Band => self.mov_imm(dhi, 0, Size::X),
                            BinaryOp::Bor | BinaryOp::Bxor => self.mov_imm(dhi, hi_imm, Size::X),
                            _ => unreachable!(),
                        }
                    } else {
                        self.wide_logic_const_half(op, logic, logic_imm, dhi, ahi, hi_imm);
                    }
                } else {
                    let (blo, bhi) = self.get_two(args[1])?;
                    self.logic(logic, Size::X, dlo, alo, blo);
                    match (op, a_zero_hi, b_zero_hi) {
                        (BinaryOp::Band, true, _) | (BinaryOp::Band, _, true) => self.mov_imm(dhi, 0, Size::X),
                        (BinaryOp::Bor | BinaryOp::Bxor, true, true) => self.mov_imm(dhi, 0, Size::X),
                        (BinaryOp::Bor | BinaryOp::Bxor, false, true) => self.copy(RegClass::Int, dhi, ahi),
                        (BinaryOp::Bor | BinaryOp::Bxor, true, false) => self.copy(RegClass::Int, dhi, bhi),
                        _ => self.logic(logic, Size::X, dhi, ahi, bhi),
                    }
                }
            }
            _ => unreachable!("handled above"),
        }
        Ok(())
    }

    fn lower_float_binary(&mut self, inst: IrInst, op: BinaryOp, ty: Type, args: [Value; 2]) -> Lowered<()> {
        if op == BinaryOp::Frem {
            let name = if ty == Type::F32 { "fmodf" } else { "fmod" };
            return self.libcall(name, &[ty, ty], &[ty], &args, Some(inst));
        }
        let a = self.get_one(args[0])?;
        let b = self.get_one(args[1])?;
        let dst = self.result(inst, 0).one();
        let fp = fp_of(ty);
        if op == BinaryOp::Fcopysign {
            let size = size_of(ty);
            let sign = if ty == Type::F32 { 0x8000_0000u64 } else { 1u64 << 63 };
            let (ia, ib) = (self.int(), self.int());
            self.op(
                Inst::FmovToGpr {
                    ty: fp,
                    size,
                    rd: x(0),
                    rn: v(1),
                },
                &[def(ia), use_(a)],
            );
            self.op(
                Inst::FmovToGpr {
                    ty: fp,
                    size,
                    rd: x(0),
                    rn: v(1),
                },
                &[def(ib), use_(b)],
            );
            let (magnitude, signbit, merged) = (self.int(), self.int(), self.int());
            self.logic_imm(LogicImmOp::And, size, magnitude, ia, !sign & bits_mask(ty));
            self.logic_imm(LogicImmOp::And, size, signbit, ib, sign);
            self.logic(LogicOp::Orr, size, merged, magnitude, signbit);
            self.op(
                Inst::FmovFromGpr {
                    ty: fp,
                    size,
                    rd: v(0),
                    rn: x(1),
                },
                &[def(dst), use_(merged)],
            );
            return Ok(());
        }
        let fop = match op {
            BinaryOp::Fadd => FpBinOp::Fadd,
            BinaryOp::Fsub => FpBinOp::Fsub,
            BinaryOp::Fmul => FpBinOp::Fmul,
            BinaryOp::Fdiv => FpBinOp::Fdiv,
            BinaryOp::Fmin => FpBinOp::Fminnm,
            _ => FpBinOp::Fmaxnm,
        };
        self.op(
            Inst::FpBinary {
                op: fop,
                ty: fp,
                rd: v(0),
                rn: v(1),
                rm: v(2),
            },
            &[def(dst), use_(a), use_(b)],
        );
        Ok(())
    }

    fn lower_overflow(&mut self, inst: IrInst, op: OverflowOp, args: [Value; 2]) -> Lowered<()> {
        let ty = self.value_type(args[0]);
        let flag = self.result(inst, 1).one();
        if ty == Type::I128 {
            let (dlo, dhi) = self.result(inst, 0).two();
            let (alo, ahi) = self.get_two(args[0])?;
            let (blo, bhi) = self.get_two(args[1])?;
            let (add, cond) = match op {
                OverflowOp::Uadd => (AddOp::Add, Cond::Hs),
                OverflowOp::Sadd => (AddOp::Add, Cond::Vs),
                OverflowOp::Usub => (AddOp::Sub, Cond::Lo),
                OverflowOp::Ssub => (AddOp::Sub, Cond::Vs),
                OverflowOp::Umul => {
                    let overflow = self.wide_umul_overflow(alo, ahi, blo, bhi, dlo, dhi);
                    self.cmp_imm(Size::X, overflow, 0);
                    self.cset(flag, Cond::Ne);
                    return Ok(());
                }
                OverflowOp::Smul => {
                    self.wide_smul_overflow((alo, ahi), (blo, bhi), (dlo, dhi), flag);
                    return Ok(());
                }
            };
            let a_zero_hi = self.wide_high_is_zero(args[0], 0);
            let b_zero_hi = self.wide_high_is_zero(args[1], 0);
            self.add3(add, true, Size::X, dlo, alo, blo);
            let a_hi_opt = (!a_zero_hi).then_some(ahi);
            let b_hi_opt = (!b_zero_hi).then_some(bhi);
            let (rn_opt, rm_opt) = if add == AddOp::Add && a_hi_opt.is_none() && b_hi_opt.is_some() {
                (b_hi_opt, None)
            } else {
                (a_hi_opt, b_hi_opt)
            };
            self.carry_opt(add, true, Some(dhi), rn_opt, rm_opt);
            self.cset(flag, cond);
            return Ok(());
        }
        let dst = self.result(inst, 0).one();
        let size = size_of(ty);
        let bits = ty.bits() as u8;
        let a = self.get_one(args[0])?;
        let b = self.get_one(args[1])?;
        if bits >= 32 {
            match op {
                OverflowOp::Uadd | OverflowOp::Sadd | OverflowOp::Usub | OverflowOp::Ssub => {
                    let add = if matches!(op, OverflowOp::Uadd | OverflowOp::Sadd) {
                        AddOp::Add
                    } else {
                        AddOp::Sub
                    };
                    self.add3(add, true, size, dst, a, b);
                    let cond = match op {
                        OverflowOp::Uadd => Cond::Hs,
                        OverflowOp::Usub => Cond::Lo,
                        _ => Cond::Vs,
                    };
                    self.cset(flag, cond);
                }
                OverflowOp::Umul if bits == 64 => {
                    let high = self.int();
                    self.op(
                        Inst::MulAdd {
                            op: MulOp::Umulh,
                            size: Size::X,
                            rd: x(0),
                            rn: x(1),
                            rm: x(2),
                            ra: Hw::ZR,
                        },
                        &[def(high), use_(a), use_(b)],
                    );
                    self.op(
                        Inst::MulAdd {
                            op: MulOp::Madd,
                            size: Size::X,
                            rd: x(0),
                            rn: x(1),
                            rm: x(2),
                            ra: Hw::ZR,
                        },
                        &[def(dst), use_(a), use_(b)],
                    );
                    self.cmp_imm(Size::X, high, 0);
                    self.cset(flag, Cond::Ne);
                }
                OverflowOp::Smul if bits == 64 => {
                    let high = self.int();
                    self.op(
                        Inst::MulAdd {
                            op: MulOp::Smulh,
                            size: Size::X,
                            rd: x(0),
                            rn: x(1),
                            rm: x(2),
                            ra: Hw::ZR,
                        },
                        &[def(high), use_(a), use_(b)],
                    );
                    self.op(
                        Inst::MulAdd {
                            op: MulOp::Madd,
                            size: Size::X,
                            rd: x(0),
                            rn: x(1),
                            rm: x(2),
                            ra: Hw::ZR,
                        },
                        &[def(dst), use_(a), use_(b)],
                    );
                    let inst = Inst::AddShifted {
                        op: AddOp::Sub,
                        flags: true,
                        size: Size::X,
                        rd: Hw::ZR,
                        rn: x(0),
                        rm: x(1),
                        shift: Shift::Asr,
                        amount: 63,
                    };
                    self.op(inst, &[use_(high), use_(dst)]);
                    self.cset(flag, Cond::Ne);
                }
                OverflowOp::Umul | OverflowOp::Smul => {
                    let signed = op == OverflowOp::Smul;
                    let wide = self.int();
                    let mul = if signed { MulOp::Smaddl } else { MulOp::Umaddl };
                    self.op(
                        Inst::MulAdd {
                            op: mul,
                            size: Size::X,
                            rd: x(0),
                            rn: x(1),
                            rm: x(2),
                            ra: Hw::ZR,
                        },
                        &[def(wide), use_(a), use_(b)],
                    );
                    self.copy(RegClass::Int, dst, wide);
                    if signed {
                        let inst = Inst::AddExtended {
                            op: AddOp::Sub,
                            flags: true,
                            size: Size::X,
                            rd: Hw::ZR,
                            rn: x(0),
                            rm: x(1),
                            extend: Extend::Sxtw,
                            amount: 0,
                        };
                        self.op(inst, &[use_(wide), use_(wide)]);
                    } else {
                        self.tst_imm(Size::X, wide, 0xffff_ffff_0000_0000);
                    }
                    self.cset(flag, Cond::Ne);
                }
            }
            return Ok(());
        }
        let signed = matches!(op, OverflowOp::Sadd | OverflowOp::Ssub | OverflowOp::Smul);
        let ea = self.extended(a, ty, signed, Size::W);
        let eb = self.extended(b, ty, signed, Size::W);
        match op {
            OverflowOp::Uadd | OverflowOp::Sadd => self.add3(AddOp::Add, false, Size::W, dst, ea, eb),
            OverflowOp::Usub | OverflowOp::Ssub => self.add3(AddOp::Sub, false, Size::W, dst, ea, eb),
            _ => self.op(
                Inst::MulAdd {
                    op: MulOp::Madd,
                    size: Size::W,
                    rd: x(0),
                    rn: x(1),
                    rm: x(2),
                    ra: Hw::ZR,
                },
                &[def(dst), use_(ea), use_(eb)],
            ),
        }
        if signed {
            let extend = if bits == 8 { Extend::Sxtb } else { Extend::Sxth };
            let inst = Inst::AddExtended {
                op: AddOp::Sub,
                flags: true,
                size: Size::W,
                rd: Hw::ZR,
                rn: x(0),
                rm: x(1),
                extend,
                amount: 0,
            };
            self.op(inst, &[use_(dst), use_(dst)]);
        } else {
            self.tst_imm(Size::W, dst, !bits_mask(ty) & 0xffff_ffff);
        }
        self.cset(flag, Cond::Ne);
        Ok(())
    }

    fn lower_select(&mut self, inst: IrInst, args: [Value; 3]) -> Lowered<()> {
        let ty = self.value_type(args[1]);
        if let Some((value, test)) = self.select_keeping_flags(inst, args, ty)? {
            let test = if nanorust_sim_core::armed(nanorust_sim_core::Canary::Aarch64SelectKeepsInvertedFlags) {
                test.invert()
            } else {
                test
            };
            self.recent_compare = Some((self.resolve(value), test, self.inst_index));
        }
        Ok(())
    }

    fn select_keeping_flags(&mut self, inst: IrInst, args: [Value; 3], ty: Type) -> Lowered<Option<(Value, Cond)>> {
        if let Some(Fused::CondSelOp {
            op,
            cond: cond_val,
            rn,
            rm,
            invert,
        }) = self.fused_of(inst)
        {
            let size = size_of(self.value_type(args[1]));
            let rn_reg = self.get_one(rn)?;
            let rm_reg = self.get_one(rm)?;
            let test = match self.deferred_condition(cond_val)? {
                Some(cond) => cond,
                None => self.test_nonzero(cond_val)?,
            };
            let cond = if invert { test.invert() } else { test };
            let dst = self.result(inst, 0).one();
            self.rrr(
                Inst::CondSel {
                    op,
                    size,
                    rd: x(0),
                    rn: x(1),
                    rm: x(2),
                    cond,
                },
                dst,
                rn_reg,
                rm_reg,
            );
            return Ok(Some((cond_val, test)));
        }
        let cond = match self.deferred_condition(args[0])? {
            Some(cond) => cond,
            None => self.test_nonzero(args[0])?,
        };
        if ty.is_int() && ty != Type::I128 {
            self.lower_int_select(inst, args, ty, cond)?;
            return Ok(Some((args[0], cond)));
        }
        self.lower_other_select(inst, args, ty, cond)?;
        Ok(None)
    }

    fn lower_int_select(&mut self, inst: IrInst, args: [Value; 3], ty: Type, cond: Cond) -> Lowered<()> {
        let size = size_of(ty);
        let width_mask = if size == Size::W { 0xffff_ffff } else { u64::MAX };
        let ca = self.const_of(args[1]).map(|imm| imm as u64 & width_mask);
        let cb = self.const_of(args[2]).map(|imm| imm as u64 & width_mask);
        let dst = self.result(inst, 0).one();
        match (ca, cb) {
            (Some(1), Some(0)) => {
                self.op(
                    Inst::CondSel {
                        op: CselOp::Csinc,
                        size,
                        rd: x(0),
                        rn: Hw::ZR,
                        rm: Hw::ZR,
                        cond: cond.invert(),
                    },
                    &[def(dst)],
                );
                return Ok(());
            }
            (Some(0), Some(1)) => {
                self.op(
                    Inst::CondSel {
                        op: CselOp::Csinc,
                        size,
                        rd: x(0),
                        rn: Hw::ZR,
                        rm: Hw::ZR,
                        cond,
                    },
                    &[def(dst)],
                );
                return Ok(());
            }
            (Some(v), Some(0)) if v == width_mask => {
                self.op(
                    Inst::CondSel {
                        op: CselOp::Csinv,
                        size,
                        rd: x(0),
                        rn: Hw::ZR,
                        rm: Hw::ZR,
                        cond: cond.invert(),
                    },
                    &[def(dst)],
                );
                return Ok(());
            }
            (Some(0), Some(v)) if v == width_mask => {
                self.op(
                    Inst::CondSel {
                        op: CselOp::Csinv,
                        size,
                        rd: x(0),
                        rn: Hw::ZR,
                        rm: Hw::ZR,
                        cond,
                    },
                    &[def(dst)],
                );
                return Ok(());
            }
            (_, Some(0)) => {
                let a = self.get_one(args[1])?;
                self.op(
                    Inst::CondSel {
                        op: CselOp::Csel,
                        size,
                        rd: x(0),
                        rn: x(1),
                        rm: Hw::ZR,
                        cond,
                    },
                    &[def(dst), use_(a)],
                );
                return Ok(());
            }
            (Some(0), _) => {
                let b = self.get_one(args[2])?;
                self.op(
                    Inst::CondSel {
                        op: CselOp::Csel,
                        size,
                        rd: x(0),
                        rn: Hw::ZR,
                        rm: x(1),
                        cond,
                    },
                    &[def(dst), use_(b)],
                );
                return Ok(());
            }
            (_, Some(1)) => {
                let a = self.get_one(args[1])?;
                self.op(
                    Inst::CondSel {
                        op: CselOp::Csinc,
                        size,
                        rd: x(0),
                        rn: x(1),
                        rm: Hw::ZR,
                        cond,
                    },
                    &[def(dst), use_(a)],
                );
                return Ok(());
            }
            (Some(1), _) => {
                let b = self.get_one(args[2])?;
                self.op(
                    Inst::CondSel {
                        op: CselOp::Csinc,
                        size,
                        rd: x(0),
                        rn: x(1),
                        rm: Hw::ZR,
                        cond: cond.invert(),
                    },
                    &[def(dst), use_(b)],
                );
                return Ok(());
            }
            (_, Some(v)) if v == width_mask => {
                let a = self.get_one(args[1])?;
                self.op(
                    Inst::CondSel {
                        op: CselOp::Csinv,
                        size,
                        rd: x(0),
                        rn: x(1),
                        rm: Hw::ZR,
                        cond,
                    },
                    &[def(dst), use_(a)],
                );
                return Ok(());
            }
            (Some(v), _) if v == width_mask => {
                let b = self.get_one(args[2])?;
                self.op(
                    Inst::CondSel {
                        op: CselOp::Csinv,
                        size,
                        rd: x(0),
                        rn: x(1),
                        rm: Hw::ZR,
                        cond: cond.invert(),
                    },
                    &[def(dst), use_(b)],
                );
                return Ok(());
            }
            _ => {}
        }
        self.lower_other_select(inst, args, ty, cond)
    }

    fn lower_other_select(&mut self, inst: IrInst, args: [Value; 3], ty: Type, cond: Cond) -> Lowered<()> {
        let a = self.get(args[1])?;
        let b = self.get(args[2])?;
        match (self.result(inst, 0), a, b) {
            (Vals::One(dst), Vals::One(a), Vals::One(b)) if ty == Type::V128 => self.select_vector(dst, cond, a, b),
            (Vals::One(dst), Vals::One(a), Vals::One(b)) => {
                if ty.is_float() {
                    self.op(
                        Inst::FpCondSel {
                            ty: fp_of(ty),
                            rd: v(0),
                            rn: v(1),
                            rm: v(2),
                            cond,
                        },
                        &[def(dst), use_(a), use_(b)],
                    );
                } else {
                    self.csel(size_of(ty), dst, a, b, cond);
                }
            }
            (Vals::Two(dlo, dhi), Vals::Two(alo, ahi), Vals::Two(blo, bhi)) => {
                self.csel(Size::X, dlo, alo, blo, cond);
                self.csel(Size::X, dhi, ahi, bhi, cond);
            }
            _ => unreachable!("select operands share a shape"),
        }
        Ok(())
    }

    fn lower_cast(&mut self, inst: IrInst, op: CastOp, to: Type, arg: Value) -> Lowered<()> {
        if let Some(Fused::WideShiftTrunc { op: sop, src, amount }) = self.fused_of(inst) {
            let (alo, ahi) = self.get_two(src)?;
            let dst = self.result(inst, 0).one();
            let n = amount & 127;
            match sop {
                BinaryOp::Ushr | BinaryOp::Sshr => match n {
                    0 => self.copy(RegClass::Int, dst, alo),
                    1..=63 => self.extr_x(dst, ahi, alo, n),
                    64 => self.copy(RegClass::Int, dst, ahi),
                    _ if sop == BinaryOp::Ushr => self.lsr_imm(Size::X, dst, ahi, n - 64),
                    _ => self.asr_imm(Size::X, dst, ahi, n - 64),
                },
                BinaryOp::Rotr | BinaryOp::Rotl => {
                    let r = if sop == BinaryOp::Rotr { n } else { (128 - n) & 127 };
                    match r {
                        0 => self.copy(RegClass::Int, dst, alo),
                        1..=63 => self.extr_x(dst, ahi, alo, r),
                        64 => self.copy(RegClass::Int, dst, ahi),
                        _ => self.extr_x(dst, alo, ahi, r - 64),
                    }
                }
                _ => unreachable!("non-shift in WideShiftTrunc"),
            }
            return Ok(());
        }
        let from = self.value_type(arg);
        match op {
            CastOp::Zext | CastOp::Sext => {
                let signed = op == CastOp::Sext;
                let src = self.get_one(arg)?;
                let loaded_clean = !signed
                    && matches!(from, Type::I8 | Type::I16 | Type::I32)
                    && ((size_of(to) == Size::W && to != Type::I128 && self.known_zext(arg))
                        || self.known_zext_x(arg)
                        || match self.defining(arg) {
                            Some(InstData::Load { ty, .. } | InstData::AtomicLoad { ty, .. }) => *ty == from,
                            Some(InstData::Cast {
                                op: CastOp::Zext,
                                to: prev_to,
                                arg: inner,
                            }) => *prev_to == from && (!self.known_zext(*inner) || self.known_zext_x(*inner)),
                            _ => false,
                        });
                let from = if loaded_clean { Type::I64 } else { from };
                match self.result(inst, 0) {
                    Vals::One(dst) => self.extend_into(dst, src, from, signed, size_of(to)),
                    Vals::Two(lo, hi) => {
                        self.extend_into(lo, src, from, signed, Size::X);
                        if signed {
                            self.asr_imm(Size::X, hi, lo, 63);
                        } else {
                            self.mov_imm(hi, 0, Size::X);
                        }
                    }
                }
            }
            CastOp::Trunc => {
                let dst = self.result(inst, 0).one();
                let src = match self.get(arg)? {
                    Vals::One(reg) => reg,
                    Vals::Two(lo, _) => lo,
                };
                self.copy(RegClass::Int, dst, src);
            }
            CastOp::Fpromote | CastOp::Fdemote => {
                let src = self.get_one(arg)?;
                let dst = self.result(inst, 0).one();
                self.op(
                    Inst::FpConvert {
                        from: fp_of(from),
                        to: fp_of(to),
                        rd: v(0),
                        rn: v(1),
                    },
                    &[def(dst), use_(src)],
                );
            }
            CastOp::FtoUSat | CastOp::FtoSSat => {
                if to == Type::I128 {
                    return self.float_to_wide(inst, op == CastOp::FtoSSat, from, arg);
                }
                let signed = op == CastOp::FtoSSat;
                let src = self.get_one(arg)?;
                let dst = self.result(inst, 0).one();
                let convert = if signed { FpToIntOp::Fcvtzs } else { FpToIntOp::Fcvtzu };
                let bits = to.bits();
                if bits >= 32 {
                    self.op(
                        Inst::FpToInt {
                            op: convert,
                            ty: fp_of(from),
                            size: size_of(to),
                            rd: x(0),
                            rn: v(1),
                        },
                        &[def(dst), use_(src)],
                    );
                } else {
                    let wide = self.int();
                    self.op(
                        Inst::FpToInt {
                            op: convert,
                            ty: fp_of(from),
                            size: Size::W,
                            rd: x(0),
                            rn: v(1),
                        },
                        &[def(wide), use_(src)],
                    );
                    if signed {
                        let max = (1u64 << (bits - 1)) - 1;
                        let high = self.imm_reg(max, Size::W);
                        let low = self.imm_reg((-(1i64 << (bits - 1))) as u64, Size::W);
                        let clamped = self.int();
                        self.cmp_rr(Size::W, wide, high);
                        self.csel(Size::W, clamped, high, wide, Cond::Gt);
                        self.cmp_rr(Size::W, clamped, low);
                        self.csel(Size::W, dst, low, clamped, Cond::Lt);
                    } else {
                        let max = self.imm_reg((1u64 << bits) - 1, Size::W);
                        self.cmp_rr(Size::W, wide, max);
                        self.csel(Size::W, dst, max, wide, Cond::Hi);
                    }
                }
            }
            CastOp::UtoF | CastOp::StoF => {
                let signed = op == CastOp::StoF;
                if from == Type::I128 {
                    let name = match (signed, to) {
                        (true, Type::F32) => "__floattisf",
                        (true, _) => "__floattidf",
                        (false, Type::F32) => "__floatuntisf",
                        (false, _) => "__floatuntidf",
                    };
                    return self.libcall(name, &[Type::I128], &[to], &[arg], Some(inst));
                }
                let src = self.get_one(arg)?;
                let dst = self.result(inst, 0).one();
                let size = size_of(from);
                let wide = self.extended(src, from, signed, size);
                self.op(
                    Inst::IntToFp {
                        signed,
                        size,
                        ty: fp_of(to),
                        rd: v(0),
                        rn: x(1),
                    },
                    &[def(dst), use_(wide)],
                );
            }
            CastOp::Bitcast if to == Type::V128 => {
                let (lo, hi) = self.get_two(arg)?;
                let dst = self.result(inst, 0).one();
                self.vector_from_pair(dst, lo, hi);
            }
            CastOp::Bitcast if from == Type::V128 => {
                let src = self.get_one(arg)?;
                let (lo, hi) = self.result(inst, 0).two();
                self.vector_to_pair(src, lo, hi);
            }
            CastOp::Bitcast => {
                let src = self.get_one(arg)?;
                let dst = self.result(inst, 0).one();
                match (from.is_float(), to.is_float()) {
                    (true, false) => self.op(
                        Inst::FmovToGpr {
                            ty: fp_of(from),
                            size: size_of(to),
                            rd: x(0),
                            rn: v(1),
                        },
                        &[def(dst), use_(src)],
                    ),
                    (false, true) => self.op(
                        Inst::FmovFromGpr {
                            ty: fp_of(to),
                            size: size_of(from),
                            rd: v(0),
                            rn: x(1),
                        },
                        &[def(dst), use_(src)],
                    ),
                    (true, true) => self.copy(RegClass::Float, dst, src),
                    (false, false) => self.copy(RegClass::Int, dst, src),
                }
            }
        }
        Ok(())
    }

    fn lower_rmw(&mut self, inst: IrInst, ty: Type, op: RmwOp, order: AtomicOrdering, args: [Value; 2]) -> Lowered<()> {
        if !ty.is_int() {
            return unsupported(format!("atomic rmw of {ty}"));
        }
        let kind = rmw_kind(op);
        let addr = self.get_one(args[0])?;
        if ty == Type::I128 {
            let value = self.get_two(args[1])?;
            let (acquire, release) = (ordering_acquires(order), ordering_releases(order));
            return self.pair_loop(inst, PairLoopOp::Rmw(kind), acquire, release, addr, Some(value), None);
        }
        let value = self.get_one(args[1])?;
        let old = self.result(inst, 0).one();
        if self.lse
            && let Some((lse_op, adjust)) = lse_rmw(kind)
        {
            let size = size_of(ty);
            let operand = match adjust {
                Some(_) if nanorust_sim_core::armed(nanorust_sim_core::Canary::Aarch64LseRmwSkipsAdjust) => value,
                Some(adjust) => {
                    let adjusted = self.int();
                    let inst = match adjust {
                        LseAdjust::Negate => Inst::AddShifted {
                            op: AddOp::Sub,
                            flags: false,
                            size,
                            rd: x(0),
                            rn: Hw::ZR,
                            rm: x(1),
                            shift: Shift::Lsl,
                            amount: 0,
                        },
                        LseAdjust::Invert => Inst::Logical {
                            op: LogicOp::Orn,
                            size,
                            rd: x(0),
                            rn: Hw::ZR,
                            rm: x(1),
                            shift: Shift::Lsl,
                            amount: 0,
                        },
                    };
                    self.rr(inst, adjusted, value);
                    adjusted
                }
                None => value,
            };
            self.op(
                Inst::AtomicRmw {
                    op: lse_op,
                    size: mem_size(ty),
                    acquire: ordering_acquires(order),
                    release: ordering_releases(order),
                    rs: x(0),
                    rt: x(1),
                    rn: x(2),
                },
                &[use_(operand), def(old), use_(addr)],
            );
            return Ok(());
        }
        let temp = self.int();
        let status = self.int();
        for reg in [old, temp, status] {
            self.mov_imm(reg, 0, Size::W);
        }
        self.push(MInst::RmwLoop {
            op: kind,
            size: mem_size(ty),
            acquire: ordering_acquires(order),
            release: ordering_releases(order),
            old,
            temp,
            status,
            addr,
            value,
        });
        Ok(())
    }

    #[allow(clippy::too_many_arguments)]
    fn pair_loop(
        &mut self,
        inst: IrInst,
        op: PairLoopOp,
        acquire: bool,
        release: bool,
        addr: VReg,
        a: Option<(VReg, VReg)>,
        b: Option<(VReg, VReg)>,
    ) -> Lowered<()> {
        let (old_lo, old_hi) = self.result(inst, 0).two();
        let written = [old_lo, old_hi, self.int(), self.int(), self.int()];
        for reg in written {
            self.mov_imm(reg, 0, Size::W);
        }
        let (a_lo, a_hi) = a.unwrap_or((addr, addr));
        let (b_lo, b_hi) = b.unwrap_or((addr, addr));
        let regs = [
            written[0], written[1], written[2], written[3], written[4], addr, a_lo, a_hi, b_lo, b_hi,
        ];
        self.push(MInst::PairLoop {
            op,
            acquire,
            release,
            regs,
        });
        Ok(())
    }

    fn pair_loop_store(&mut self, order: AtomicOrdering, addr: VReg, value: (VReg, VReg)) -> Lowered<()> {
        let written = [self.int(), self.int(), self.int(), self.int(), self.int()];
        for reg in written {
            self.mov_imm(reg, 0, Size::W);
        }
        let regs = [
            written[0], written[1], written[2], written[3], written[4], addr, value.0, value.1, addr, addr,
        ];
        self.push(MInst::PairLoop {
            op: PairLoopOp::Store,
            acquire: false,
            release: ordering_releases(order),
            regs,
        });
        Ok(())
    }

    fn lower_cas(&mut self, inst: IrInst, ty: Type, success: AtomicOrdering, failure: AtomicOrdering, args: [Value; 3]) -> Lowered<()> {
        if !ty.is_int() {
            return unsupported(format!("atomic compare-and-swap of {ty}"));
        }
        if ty == Type::I128 {
            let addr = self.get_one(args[0])?;
            let expected = self.get_two(args[1])?;
            let new = self.get_two(args[2])?;
            let acquire = ordering_acquires(success) || ordering_acquires(failure);
            let release = ordering_releases(success);
            self.pair_loop(inst, PairLoopOp::Cas, acquire, release, addr, Some(expected), Some(new))?;
            if self.body.inst_results(inst).len() > 1 {
                let (old_lo, old_hi) = self.result(inst, 0).two();
                let flag = self.result(inst, 1).one();
                self.cmp_rr(Size::X, old_lo, expected.0);
                self.op(
                    Inst::CondCmp {
                        negate: false,
                        size: Size::X,
                        rn: x(0),
                        operand: crate::inst::CcmpOperand::Reg(x(1)),
                        nzcv: 0,
                        cond: Cond::Eq,
                    },
                    &[use_(old_hi), use_(expected.1)],
                );
                self.cset(flag, Cond::Eq);
            }
            return Ok(());
        }
        let addr = self.get_one(args[0])?;
        let expected = self.get_one(args[1])?;
        let new = self.get_one(args[2])?;
        let old = self.result(inst, 0).one();
        let acquire = ordering_acquires(success) || ordering_acquires(failure);
        let release = ordering_releases(success);
        let mut compare = expected;
        if self.lse {
            self.copy(RegClass::Int, old, expected);
            self.op(
                Inst::Cas {
                    size: mem_size(ty),
                    acquire,
                    release,
                    rs: x(0),
                    rt: x(1),
                    rn: x(2),
                },
                &[mod_(old), use_(new), use_(addr)],
            );
            if nanorust_sim_core::armed(nanorust_sim_core::Canary::Aarch64CasLseComparesClobbered) {
                compare = old;
            }
        } else {
            let status = self.int();
            self.mov_imm(old, 0, Size::W);
            self.mov_imm(status, 0, Size::W);
            self.push(MInst::CasLoop {
                size: mem_size(ty),
                acquire,
                release,
                old,
                status,
                addr,
                expected,
                new,
            });
        }
        let results = self.body.inst_results(inst);
        if results.len() > 1 && self.use_count(results[1]) > 0 {
            let expected = compare;
            let flag = self.result(inst, 1).one();
            let size = size_of(ty);
            match ty {
                Type::I8 | Type::I16 => {
                    let extend = if ty == Type::I8 { Extend::Uxtb } else { Extend::Uxth };
                    let inst = Inst::AddExtended {
                        op: AddOp::Sub,
                        flags: true,
                        size: Size::W,
                        rd: Hw::ZR,
                        rn: x(0),
                        rm: x(1),
                        extend,
                        amount: 0,
                    };
                    self.op(inst, &[use_(old), use_(expected)]);
                }
                _ => self.cmp_rr(size, old, expected),
            }
            self.cset(flag, Cond::Eq);
        }
        Ok(())
    }

    fn lower_switch(&mut self, arg: Value, table: nanorust_ir::JumpTable) -> Lowered<()> {
        let body = self.body;
        let data = &body.jump_tables[table];
        let ty = self.value_type(arg);
        if ty == Type::I128 {
            return self.lower_wide_switch(arg, data);
        }
        let size = size_of(ty);
        let src = self.get_one(arg)?;
        let value = self.extended(src, ty, false, size);
        let count = data.cases.len();
        for (index, (case, call)) in data.cases.iter().enumerate() {
            let taken = self.block_target(*call, false)?;
            let masked = *case as u64 & bits_mask(ty);
            let not_taken = if index + 1 == count {
                self.block_target(data.default, false)?
            } else {
                let chain = self.new_block_id();
                self.func.edge(chain, &[]);
                chain
            };
            if masked == 0 {
                self.push(MInst::CbzJump {
                    nonzero: false,
                    size,
                    rt: Reg::Virtual(value),
                    taken,
                    not_taken,
                });
            } else {
                self.cmp_imm(size, value, masked);
                self.push(MInst::CondJump {
                    cond: Cond::Eq,
                    taken,
                    not_taken,
                });
            }
            self.end();
            if index + 1 < count {
                self.begin(not_taken, &[]);
            }
        }
        if count == 0 {
            let target = self.block_target(data.default, true)?;
            self.push(MInst::Jump { target });
            self.end();
        }
        Ok(())
    }

    fn mul_parts(&mut self, a: VReg, b: VReg) -> (VReg, VReg) {
        let (low, high) = (self.int(), self.int());
        self.op(
            Inst::MulAdd {
                op: MulOp::Madd,
                size: Size::X,
                rd: x(0),
                rn: x(1),
                rm: x(2),
                ra: Hw::ZR,
            },
            &[def(low), use_(a), use_(b)],
        );
        self.op(
            Inst::MulAdd {
                op: MulOp::Umulh,
                size: Size::X,
                rd: x(0),
                rn: x(1),
                rm: x(2),
                ra: Hw::ZR,
            },
            &[def(high), use_(a), use_(b)],
        );
        (low, high)
    }

    fn adc_zero(&mut self, dst: VReg, a: VReg) {
        self.rr(
            Inst::AddCarry {
                op: AddOp::Add,
                flags: false,
                size: Size::X,
                rd: x(0),
                rn: x(1),
                rm: Hw::ZR,
            },
            dst,
            a,
        );
    }

    fn wide_mulhi(&mut self, alo: VReg, ahi: VReg, blo: VReg, bhi: VReg) -> (VReg, VReg) {
        let (_, p0h) = self.mul_parts(alo, blo);
        let (p1l, p1h) = self.mul_parts(alo, bhi);
        let (p2l, p2h) = self.mul_parts(ahi, blo);
        let (p3l, p3h) = self.mul_parts(ahi, bhi);
        let (s1, s2, s3) = (self.int(), self.int(), self.int());
        self.add3(AddOp::Add, true, Size::X, s1, p0h, p1l);
        self.carry3(AddOp::Add, true, s2, p3l, p1h);
        self.adc_zero(s3, p3h);
        let (t1, t2, t3) = (self.int(), self.int(), self.int());
        self.add3(AddOp::Add, true, Size::X, t1, s1, p2l);
        self.carry3(AddOp::Add, true, t2, s2, p2h);
        self.adc_zero(t3, s3);
        (t2, t3)
    }

    fn wide_umul_overflow(&mut self, alo: VReg, ahi: VReg, blo: VReg, bhi: VReg, dlo: VReg, dhi: VReg) -> VReg {
        let (p0l, p0h) = self.mul_parts(alo, blo);
        let (p1l, p1h) = self.mul_parts(alo, bhi);
        let (p2l, p2h) = self.mul_parts(ahi, blo);
        let (mid, carry_a, sum, carry_b) = (self.int(), self.int(), self.int(), self.int());
        self.add3(AddOp::Add, true, Size::X, mid, p0h, p1l);
        self.cset(carry_a, Cond::Hs);
        self.add3(AddOp::Add, true, Size::X, sum, mid, p2l);
        self.cset(carry_b, Cond::Hs);
        self.copy(RegClass::Int, dlo, p0l);
        self.copy(RegClass::Int, dhi, sum);
        let (both, any_high, flags) = (self.int(), self.int(), self.int());
        self.cmp_imm(Size::X, ahi, 0);
        let inst = Inst::CondCmp {
            negate: false,
            size: Size::X,
            rn: x(0),
            operand: crate::inst::CcmpOperand::Imm(0),
            nzcv: 4,
            cond: Cond::Ne,
        };
        self.op(inst, &[use_(bhi)]);
        self.cset(both, Cond::Ne);
        self.logic(LogicOp::Orr, Size::X, any_high, p1h, p2h);
        self.logic(LogicOp::Orr, Size::X, flags, carry_a, carry_b);
        let (partial, overflow) = (self.int(), self.int());
        self.logic(LogicOp::Orr, Size::X, partial, both, any_high);
        self.logic(LogicOp::Orr, Size::X, overflow, partial, flags);
        overflow
    }

    fn wide_negate_if(&mut self, lo: VReg, hi: VReg, mask: VReg) -> (VReg, VReg) {
        let (xl, xh, rl, rh) = (self.int(), self.int(), self.int(), self.int());
        self.logic(LogicOp::Eor, Size::X, xl, lo, mask);
        self.logic(LogicOp::Eor, Size::X, xh, hi, mask);
        self.add3(AddOp::Sub, true, Size::X, rl, xl, mask);
        self.carry3(AddOp::Sub, false, rh, xh, mask);
        (rl, rh)
    }

    fn wide_smul_overflow(&mut self, a: (VReg, VReg), b: (VReg, VReg), result: (VReg, VReg), flag: VReg) {
        let ((alo, ahi), (blo, bhi), (dlo, dhi)) = (a, b, result);
        let (sa, sb, negative) = (self.int(), self.int(), self.int());
        self.asr_imm(Size::X, sa, ahi, 63);
        self.asr_imm(Size::X, sb, bhi, 63);
        self.logic(LogicOp::Eor, Size::X, negative, sa, sb);
        let (ual, uah) = self.wide_negate_if(alo, ahi, sa);
        let (ubl, ubh) = self.wide_negate_if(blo, bhi, sb);
        let (ml, mh) = (self.int(), self.int());
        let unsigned_overflow = self.wide_umul_overflow(ual, uah, ubl, ubh, ml, mh);
        let (rl, rh) = self.wide_negate_if(ml, mh, negative);
        self.copy(RegClass::Int, dlo, rl);
        self.copy(RegClass::Int, dhi, rh);
        let (top, limit_lo, exact, too_big) = (self.int(), self.int(), self.int(), self.int());
        self.lsr_imm(Size::X, top, mh, 63);
        self.cmp_imm(Size::X, ml, 0);
        self.cset(limit_lo, Cond::Eq);
        let min_hi = self.imm_reg(1u64 << 63, Size::X);
        self.cmp_rr(Size::X, mh, min_hi);
        self.cset(exact, Cond::Eq);
        let (exact_min, allowed) = (self.int(), self.int());
        self.logic(LogicOp::And, Size::X, exact_min, exact, limit_lo);
        self.logic(LogicOp::And, Size::X, allowed, exact_min, negative);
        self.op(
            Inst::Logical {
                op: LogicOp::Bic,
                size: Size::X,
                rd: x(0),
                rn: x(1),
                rm: x(2),
                shift: Shift::Lsl,
                amount: 0,
            },
            &[def(too_big), use_(top), use_(allowed)],
        );
        let any = self.int();
        self.logic(LogicOp::Orr, Size::X, any, too_big, unsigned_overflow);
        self.cmp_imm(Size::X, any, 0);
        self.cset(flag, Cond::Ne);
    }

    fn float_to_wide(&mut self, inst: IrInst, signed: bool, from: Type, arg: Value) -> Lowered<()> {
        let name = match (signed, from) {
            (true, Type::F32) => "__fixsfti",
            (true, _) => "__fixdfti",
            (false, Type::F32) => "__fixunssfti",
            (false, _) => "__fixunsdfti",
        };
        let params = [AbiParam::new(from)];
        let symbol = self.extern_symbol(name);
        let uses = self.call_args_parts(&params, None, &[arg])?;
        let mut defs = nanorust_codegen::PRegSet::EMPTY;
        defs.insert(crate::minst::int_preg(0));
        defs.insert(crate::minst::int_preg(1));
        self.has_calls = true;
        self.push(MInst::Call {
            target: CallTarget::Symbol(symbol),
            uses,
            defs,
            clobbers: crate::lower::caller_saved(),
            landing_pad: crate::minst::LANDING_PAD_NONE,
        });
        let (raw_lo, raw_hi) = (self.int(), self.int());
        self.push(MInst::Copy {
            class: RegClass::Int,
            dst: Reg::Virtual(raw_lo),
            src: crate::minst::int_reg(0),
        });
        self.push(MInst::Copy {
            class: RegClass::Int,
            dst: Reg::Virtual(raw_hi),
            src: crate::minst::int_reg(1),
        });
        let value = self.get_one(arg)?;
        let fp = fp_of(from);
        let (dlo, dhi) = self.result(inst, 0).two();
        let constant = |lower: &mut Self, f32_bits: u64, f64_bits: u64| -> VReg {
            let bits = if from == Type::F32 { f32_bits } else { f64_bits };
            let size = size_of(from);
            let gpr = lower.imm_reg(bits, size);
            let reg = lower.float();
            lower.op(
                Inst::FmovFromGpr {
                    ty: fp,
                    size,
                    rd: v(0),
                    rn: x(1),
                },
                &[def(reg), use_(gpr)],
            );
            reg
        };
        let zero = self.imm_reg(0, Size::X);
        let ones = self.imm_reg(u64::MAX, Size::X);
        if signed {
            let high = constant(self, 0x7f00_0000, 0x47e0_0000_0000_0000);
            let low = constant(self, 0xff00_0000, 0xc7e0_0000_0000_0000);
            let max_hi = self.imm_reg(i64::MAX as u64, Size::X);
            let min_hi = self.imm_reg(1u64 << 63, Size::X);
            let (l1, h1, l2, h2) = (self.int(), self.int(), self.int(), self.int());
            self.op(
                Inst::FpCompare {
                    ty: fp,
                    rn: v(0),
                    rm: Some(v(1)),
                    signaling: false,
                },
                &[use_(value), use_(high)],
            );
            self.csel(Size::X, l1, ones, raw_lo, Cond::Ge);
            self.csel(Size::X, h1, max_hi, raw_hi, Cond::Ge);
            self.op(
                Inst::FpCompare {
                    ty: fp,
                    rn: v(0),
                    rm: Some(v(1)),
                    signaling: false,
                },
                &[use_(value), use_(low)],
            );
            self.csel(Size::X, l2, zero, l1, Cond::Mi);
            self.csel(Size::X, h2, min_hi, h1, Cond::Mi);
            self.op(
                Inst::FpCompare {
                    ty: fp,
                    rn: v(0),
                    rm: Some(v(1)),
                    signaling: false,
                },
                &[use_(value), use_(value)],
            );
            self.csel(Size::X, dlo, zero, l2, Cond::Vs);
            self.csel(Size::X, dhi, zero, h2, Cond::Vs);
        } else {
            let high = constant(self, 0x7f80_0000, 0x47f0_0000_0000_0000);
            let (l1, h1) = (self.int(), self.int());
            self.op(
                Inst::FpCompare {
                    ty: fp,
                    rn: v(0),
                    rm: Some(v(1)),
                    signaling: false,
                },
                &[use_(value), use_(high)],
            );
            self.csel(Size::X, l1, ones, raw_lo, Cond::Ge);
            self.csel(Size::X, h1, ones, raw_hi, Cond::Ge);
            self.op(
                Inst::FpCompare {
                    ty: fp,
                    rn: v(0),
                    rm: None,
                    signaling: false,
                },
                &[use_(value)],
            );
            self.csel(Size::X, dlo, zero, l1, Cond::Lt);
            self.csel(Size::X, dhi, zero, h1, Cond::Lt);
        }
        Ok(())
    }

    fn lower_wide_switch(&mut self, arg: Value, data: &nanorust_ir::JumpTableData) -> Lowered<()> {
        let (lo, hi) = self.get_two(arg)?;
        let count = data.cases.len();
        for (index, (case, call)) in data.cases.iter().enumerate() {
            let taken = self.block_target(*call, false)?;
            let case_lo = self.imm_reg(*case as u64, Size::X);
            let case_hi = self.imm_reg((*case >> 64) as u64, Size::X);
            self.cmp_rr(Size::X, lo, case_lo);
            let inst = Inst::CondCmp {
                negate: false,
                size: Size::X,
                rn: x(0),
                operand: crate::inst::CcmpOperand::Reg(x(1)),
                nzcv: 0,
                cond: Cond::Eq,
            };
            self.op(inst, &[use_(hi), use_(case_hi)]);
            let not_taken = if index + 1 == count {
                self.block_target(data.default, false)?
            } else {
                let chain = self.new_block_id();
                self.func.edge(chain, &[]);
                chain
            };
            self.push(MInst::CondJump {
                cond: Cond::Eq,
                taken,
                not_taken,
            });
            self.end();
            if index + 1 < count {
                self.begin(not_taken, &[]);
            }
        }
        if count == 0 {
            let target = self.block_target(data.default, true)?;
            self.push(MInst::Jump { target });
            self.end();
        }
        Ok(())
    }

    fn lower_add_carry(&mut self, inst: IrInst, fused: Fused) -> Lowered<()> {
        let Fused::AddCarry {
            op,
            a,
            b,
            carry,
            carry_out,
            carry_in_flags,
            carry_out_in_flags,
        } = fused
        else {
            unreachable!("lower_add_carry takes an AddCarry fusion");
        };
        let dst = self.result(inst, 0).one();
        let a = self.get_one(a)?;
        let b = self.get_one(b)?;
        let flags = carry_out.is_some();
        match carry {
            None => self.add3(op, flags, Size::X, dst, a, b),
            Some(carry) => {
                if !carry_in_flags {
                    let carry = self.get_one(carry)?;
                    if op == AddOp::Add || nanorust_sim_core::armed(nanorust_sim_core::Canary::Aarch64CarryBorrowNotInverted) {
                        self.cmp_imm(Size::W, carry, 1);
                    } else {
                        let inst = Inst::AddShifted {
                            op: AddOp::Sub,
                            flags: true,
                            size: Size::W,
                            rd: Hw::ZR,
                            rn: Hw::ZR,
                            rm: x(0),
                            shift: Shift::Lsl,
                            amount: 0,
                        };
                        self.op(inst, &[use_(carry)]);
                    }
                }
                self.carry3(op, flags, dst, a, b);
            }
        }
        if let Some(out) = carry_out
            && !carry_out_in_flags
        {
            let out = self.result_vals(out).one();
            self.cset(out, if op == AddOp::Add { Cond::Hs } else { Cond::Lo });
        }
        Ok(())
    }
}

pub const INLINE_COPY_MAX_BYTES: u128 = 256;

pub const INLINE_SET_MAX_BYTES: u128 = 512;

const INLINE_SET_WORDS_MAX_BYTES: u64 = 64;

const COPY_GROUP_CHUNKS: usize = 4;

const CHUNKS_MAX: usize = 35;

const WORD_WIDTHS: [u64; 4] = [8, 4, 2, 1];

const VECTOR_WIDTHS: [u64; 5] = [16, 8, 4, 2, 1];

fn chunks(len: u64, widths: &[u64]) -> ([(u64, u64); CHUNKS_MAX], usize) {
    let mut out = [(0, 0); CHUNKS_MAX];
    let mut count = 0;
    let mut at = 0;
    for &width in widths {
        while len - at >= width {
            assert!(
                count < CHUNKS_MAX,
                "inline memory operation of {len} bytes needs more than {CHUNKS_MAX} chunks"
            );
            out[count] = (at, width);
            count += 1;
            at += width;
        }
    }
    (out, count)
}

fn chunk_ops(width: u64) -> (MemOp, MemOp) {
    match width {
        16 => (MemOp::LdrQ, MemOp::StrQ),
        8 => (MemOp::LdrX, MemOp::StrX),
        4 => (MemOp::LdrW, MemOp::StrW),
        2 => (MemOp::Ldrh, MemOp::Strh),
        _ => (MemOp::Ldrb, MemOp::Strb),
    }
}

pub fn inline_memop_uses_q(data: InstData, len: u128) -> bool {
    match data {
        InstData::Memcpy { .. } | InstData::Memmove { .. } => (16..=INLINE_COPY_MAX_BYTES).contains(&len),
        InstData::Memset { .. } => len > u128::from(INLINE_SET_WORDS_MAX_BYTES) && len <= INLINE_SET_MAX_BYTES,
        _ => false,
    }
}

impl Lower<'_> {
    fn inline_copy(&mut self, args: [Value; 3], grouped: bool) -> Lowered<()> {
        let len = self.const_of(args[2]).expect("constant length") as u64;
        assert!(u128::from(len) <= INLINE_COPY_MAX_BYTES);
        let (all, count) = chunks(len, &VECTOR_WIDTHS);
        let group = if grouped { COPY_GROUP_CHUNKS } else { CHUNKS_MAX };
        for pieces in all[..count].chunks(group) {
            let mut loaded = [VReg(0); CHUNKS_MAX];
            for (index, &(at, width)) in pieces.iter().enumerate() {
                let address = self.mem_addr(args[1], at as i64)?;
                let reg = if width == 16 { self.float() } else { self.int() };
                self.mem(chunk_ops(width).0, reg, address);
                loaded[index] = reg;
            }
            for (&(at, width), &reg) in pieces.iter().zip(loaded.iter()) {
                let address = self.mem_addr(args[0], at as i64)?;
                self.mem(chunk_ops(width).1, reg, address);
            }
        }
        Ok(())
    }

    fn inline_set(&mut self, args: [Value; 3]) -> Lowered<()> {
        let len = self.const_of(args[2]).expect("constant length") as u64;
        assert!(u128::from(len) <= INLINE_SET_MAX_BYTES);
        if len > INLINE_SET_WORDS_MAX_BYTES {
            return self.inline_set_vector(args, len);
        }
        if self.const_of(args[1]).is_some_and(|byte| byte & 0xff == 0) {
            let (all, count) = chunks(len, &WORD_WIDTHS);
            for &(at, width) in &all[..count] {
                let address = self.mem_addr(args[0], at as i64)?;
                self.store_zero(chunk_ops(width).1, address);
            }
            return Ok(());
        }
        let pattern = match self.const_of(args[1]) {
            Some(byte) => self.imm_reg((byte as u64 & 0xff).wrapping_mul(0x0101_0101_0101_0101), Size::X),
            None => {
                let byte = self.get_one(args[1])?;
                let low = self.int();
                self.logic_imm(LogicImmOp::And, Size::X, low, byte, 0xff);
                let spread = self.imm_reg(0x0101_0101_0101_0101, Size::X);
                let pattern = self.int();
                self.op(
                    Inst::MulAdd {
                        op: MulOp::Madd,
                        size: Size::X,
                        rd: x(0),
                        rn: x(1),
                        rm: x(2),
                        ra: Hw::ZR,
                    },
                    &[def(pattern), use_(low), use_(spread)],
                );
                pattern
            }
        };
        let (all, count) = chunks(len, &WORD_WIDTHS);
        for &(at, width) in &all[..count] {
            let address = self.mem_addr(args[0], at as i64)?;
            self.mem(chunk_ops(width).1, pattern, address);
        }
        Ok(())
    }

    fn inline_set_vector(&mut self, args: [Value; 3], len: u64) -> Lowered<()> {
        let constant = self.const_of(args[1]).map(|byte| byte & 0xff);
        let pattern = self.float();
        match constant {
            Some(byte) => self.vector_const_into(pattern, byte * (u128::MAX / 0xff)),
            None => {
                let byte = self.get_one(args[1])?;
                self.dup_gpr_into(Arr::B16, pattern, byte);
            }
        }
        let mut word = None;
        let (all, count) = chunks(len, &VECTOR_WIDTHS);
        for &(at, width) in &all[..count] {
            let address = self.mem_addr(args[0], at as i64)?;
            let op = chunk_ops(width).1;
            if width == 16 {
                self.mem(op, pattern, address);
            } else if constant == Some(0) {
                self.store_zero(op, address);
            } else {
                let reg = match word {
                    Some(reg) => reg,
                    None => {
                        let reg = self.int();
                        self.umov(Elem::D, reg, pattern, 0);
                        word = Some(reg);
                        reg
                    }
                };
                self.mem(op, reg, address);
            }
        }
        Ok(())
    }

    fn lower_kernel(&mut self, inst: IrInst, kernel: Kernel, args: &[Value]) -> Lowered<()> {
        let info = kernel.info();
        assert_eq!(args.len(), info.operands.len(), "kernel {kernel} operand count");
        if info.aarch64 == Some(Lowering::Call) {
            return self.kernel_call(inst, info, args);
        }
        let mut operands = Vec::with_capacity(args.len());
        for arg in args {
            operands.push(self.get_one(*arg)?);
        }
        let mut results = Vec::with_capacity(info.results.len());
        for index in 0..info.results.len() {
            results.push(self.result(inst, index).one());
        }
        let limbs = |values: &[VReg], at: usize| -> [VReg; KERNEL_LIMBS] {
            values[at..at + KERNEL_LIMBS].try_into().expect("kernel operands hold whole words")
        };
        let a = limbs(&operands, 0);
        match kernel {
            Kernel::U256Add => {
                let canary = nanorust_sim_core::armed(nanorust_sim_core::Canary::Aarch64KernelCarryDropped);
                self.kernel_carry_chain(AddOp::Add, limbs(&results, 0), a, limbs(&operands, KERNEL_LIMBS), canary);
            }
            Kernel::U256Sub => {
                let canary = nanorust_sim_core::armed(nanorust_sim_core::Canary::Aarch64KernelBorrowDropped);
                self.kernel_carry_chain(AddOp::Sub, limbs(&results, 0), a, limbs(&operands, KERNEL_LIMBS), canary);
            }
            Kernel::U256Mul => self.kernel_mul(limbs(&results, 0), a, limbs(&operands, KERNEL_LIMBS)),
            Kernel::U256Lt => {
                let b = limbs(&operands, KERNEL_LIMBS);
                self.cmp_rr(Size::X, a[0], b[0]);
                for index in 1..KERNEL_LIMBS {
                    self.op(
                        Inst::AddCarry {
                            op: AddOp::Sub,
                            flags: true,
                            size: Size::X,
                            rd: Hw::ZR,
                            rn: x(0),
                            rm: x(1),
                        },
                        &[use_(a[index]), use_(b[index])],
                    );
                }
                let signed = nanorust_sim_core::armed(nanorust_sim_core::Canary::Aarch64KernelLtSigned);
                self.kernel_flag(inst, results[0], if signed { Cond::Lt } else { Cond::Lo });
            }
            Kernel::U256Eq => {
                let b = limbs(&operands, KERNEL_LIMBS);
                let skip = nanorust_sim_core::armed(nanorust_sim_core::Canary::Aarch64KernelEqSkipsLimb);
                let compared = if skip { KERNEL_LIMBS - 1 } else { KERNEL_LIMBS };
                self.cmp_rr(Size::X, a[0], b[0]);
                for index in 1..compared {
                    let inst = Inst::CondCmp {
                        negate: false,
                        size: Size::X,
                        rn: x(0),
                        operand: crate::inst::CcmpOperand::Reg(x(1)),
                        nzcv: 0,
                        cond: Cond::Eq,
                    };
                    self.op(inst, &[use_(a[index]), use_(b[index])]);
                }
                self.kernel_flag(inst, results[0], Cond::Eq);
            }
            Kernel::U256IsZero => {
                let low = self.int();
                self.logic(LogicOp::Orr, Size::X, low, a[0], a[1]);
                let high = if nanorust_sim_core::armed(nanorust_sim_core::Canary::Aarch64KernelIsZeroSkipsLimb) {
                    a[2]
                } else {
                    let high = self.int();
                    self.logic(LogicOp::Orr, Size::X, high, a[2], a[3]);
                    high
                };
                let any = self.int();
                self.logic(LogicOp::Orr, Size::X, any, low, high);
                self.cmp_imm(Size::X, any, 0);
                self.kernel_flag(inst, results[0], Cond::Eq);
            }
            Kernel::U256Shl => self.kernel_shl(limbs(&results, 0), a, operands[KERNEL_LIMBS]),
            Kernel::U256Shr | Kernel::U256Sar => {
                self.kernel_shift_right(kernel == Kernel::U256Sar, limbs(&results, 0), a, operands[KERNEL_LIMBS])
            }
            Kernel::U256DivRem | Kernel::U256AddMod | Kernel::U256MulMod | Kernel::U256Exp => {
                unreachable!("kernel {kernel} is lowered to a call")
            }
        }
        Ok(())
    }

    fn kernel_call(&mut self, inst: IrInst, info: KernelInfo, args: &[Value]) -> Lowered<()> {
        let body = info.body.expect("call kernels name their body");
        let params: Vec<AbiParam> = info.operands.iter().map(|ty| AbiParam::new(*ty)).collect();
        let returns: Vec<AbiParam> = info.results.iter().map(|ty| AbiParam::new(*ty)).collect();
        let target = CallTarget::Symbol(self.extern_symbol(body));
        self.emit_call_parts(target, &params, &returns, None, args, Some(inst), crate::minst::LANDING_PAD_NONE)
    }

    fn kernel_carry_chain(&mut self, op: AddOp, out: [VReg; KERNEL_LIMBS], a: [VReg; KERNEL_LIMBS], b: [VReg; KERNEL_LIMBS], canary: bool) {
        let last = KERNEL_LIMBS - 1;
        self.add3(op, true, Size::X, out[0], a[0], b[0]);
        for index in 1..last {
            self.carry3(op, true, out[index], a[index], b[index]);
        }
        if canary {
            self.add3(op, false, Size::X, out[last], a[last], b[last]);
        } else {
            self.carry3(op, false, out[last], a[last], b[last]);
        }
    }

    fn kernel_mul(&mut self, out: [VReg; KERNEL_LIMBS], a: [VReg; KERNEL_LIMBS], b: [VReg; KERNEL_LIMBS]) {
        let low03 = self.kernel_mul_op(MulOp::Madd, b[0], a[3], None);
        let high02 = self.kernel_mul_op(MulOp::Umulh, b[0], a[2], None);
        let low02 = self.kernel_mul_op(MulOp::Madd, b[0], a[2], None);
        let high01 = self.kernel_mul_op(MulOp::Umulh, b[0], a[1], None);
        let low01 = self.kernel_mul_op(MulOp::Madd, b[0], a[1], None);
        self.op(
            Inst::MulAdd {
                op: MulOp::Madd,
                size: Size::X,
                rd: x(0),
                rn: x(1),
                rm: x(2),
                ra: Hw::ZR,
            },
            &[def(out[0]), use_(b[0]), use_(a[0])],
        );
        let high00 = self.kernel_mul_op(MulOp::Umulh, b[0], a[0], None);
        let sum1 = self.int();
        self.add3(AddOp::Add, true, Size::X, sum1, low01, high00);
        let carry1 = self.int();
        self.kernel_cinc(carry1, high01);
        let sum2 = self.int();
        self.add3(AddOp::Add, true, Size::X, sum2, low02, carry1);
        let sum3 = self.int();
        self.carry3(AddOp::Add, false, sum3, low03, high02);
        let high11 = self.kernel_mul_op(MulOp::Umulh, b[1], a[1], None);
        let low11 = self.kernel_mul_op(MulOp::Madd, b[1], a[1], None);
        let high10 = self.kernel_mul_op(MulOp::Umulh, b[1], a[0], None);
        let low10 = self.kernel_mul_op(MulOp::Madd, b[1], a[0], None);
        self.add3(AddOp::Add, true, Size::X, out[1], low10, sum1);
        let carry2 = self.int();
        self.kernel_cinc(carry2, high10);
        let middle = self.int();
        self.add3(AddOp::Add, true, Size::X, middle, low11, carry2);
        let carry3 = self.int();
        if nanorust_sim_core::armed(nanorust_sim_core::Canary::Aarch64KernelMulCarryDropped) {
            self.copy(RegClass::Int, carry3, high11);
        } else {
            self.kernel_cinc(carry3, high11);
        }
        let sum2b = self.int();
        self.add3(AddOp::Add, true, Size::X, sum2b, middle, sum2);
        let sum3b = self.int();
        self.carry3(AddOp::Add, false, sum3b, sum3, carry3);
        let sum3c = self.kernel_mul_op(MulOp::Madd, b[1], a[2], Some(sum3b));
        let high20 = self.kernel_mul_op(MulOp::Umulh, b[2], a[0], None);
        let low20 = self.kernel_mul_op(MulOp::Madd, b[2], a[0], None);
        self.add3(AddOp::Add, true, Size::X, out[2], low20, sum2b);
        let sum3d = self.int();
        self.carry3(AddOp::Add, false, sum3d, sum3c, high20);
        let sum3e = self.kernel_mul_op(MulOp::Madd, b[2], a[1], Some(sum3d));
        self.op(
            Inst::MulAdd {
                op: MulOp::Madd,
                size: Size::X,
                rd: x(0),
                rn: x(1),
                rm: x(2),
                ra: x(3),
            },
            &[def(out[3]), use_(b[3]), use_(a[0]), use_(sum3e)],
        );
    }

    fn kernel_mul_op(&mut self, op: MulOp, a: VReg, b: VReg, addend: Option<VReg>) -> VReg {
        let dst = self.int();
        let inst = Inst::MulAdd {
            op,
            size: Size::X,
            rd: x(0),
            rn: x(1),
            rm: x(2),
            ra: if addend.is_some() { x(3) } else { Hw::ZR },
        };
        match addend {
            Some(addend) => self.op(inst, &[def(dst), use_(a), use_(b), use_(addend)]),
            None => self.op(inst, &[def(dst), use_(a), use_(b)]),
        }
        dst
    }

    fn kernel_cinc(&mut self, dst: VReg, src: VReg) {
        let inst = Inst::CondSel {
            op: CselOp::Csinc,
            size: Size::X,
            rd: x(0),
            rn: x(1),
            rm: x(1),
            cond: Cond::Lo,
        };
        self.op(inst, &[def(dst), use_(src)]);
    }

    fn kernel_flag(&mut self, kernel: IrInst, dst: VReg, cond: Cond) {
        let flag = self.body.inst_results(kernel)[0];
        if self.flag_feeds_next(flag) {
            let inverted = nanorust_sim_core::armed(nanorust_sim_core::Canary::Aarch64KernelFusedFlagInverted);
            let value = self.resolve(flag);
            self.flag_conds[value] = Some(if inverted { cond.invert() } else { cond });
            return;
        }
        let inst = Inst::CondSel {
            op: CselOp::Csinc,
            size: Size::W,
            rd: x(0),
            rn: Hw::ZR,
            rm: Hw::ZR,
            cond: cond.invert(),
        };
        self.op(inst, &[def(dst)]);
    }

    fn kernel_select_zero(&mut self, dst: VReg, value: VReg, cond: Cond) {
        let inst = Inst::CondSel {
            op: CselOp::Csel,
            size: Size::X,
            rd: x(0),
            rn: Hw::ZR,
            rm: x(1),
            cond,
        };
        self.op(inst, &[def(dst), use_(value)]);
    }

    fn kernel_select_fill(&mut self, dst: VReg, fill: Option<VReg>, value: VReg, cond: Cond) {
        match fill {
            Some(fill) => self.csel(Size::X, dst, fill, value, cond),
            None => self.kernel_select_zero(dst, value, cond),
        }
    }

    fn kernel_inverse(&mut self, amount: VReg) -> VReg {
        let inverse = self.int();
        let inst = Inst::Logical {
            op: LogicOp::Orn,
            size: Size::X,
            rd: x(0),
            rn: Hw::ZR,
            rm: x(1),
            shift: Shift::Lsl,
            amount: 0,
        };
        self.rr(inst, inverse, amount);
        inverse
    }

    fn kernel_wide_test(&mut self, amount: VReg) -> Option<Cond> {
        if nanorust_sim_core::armed(nanorust_sim_core::Canary::Aarch64KernelShiftKeepsWide) {
            return None;
        }
        self.tst_imm(Size::X, amount, !(KERNEL_BITS - 1));
        Some(Cond::Ne)
    }

    fn kernel_shl(&mut self, out: [VReg; KERNEL_LIMBS], a: [VReg; KERNEL_LIMBS], amount: VReg) {
        let inverse = self.kernel_inverse(amount);
        let mut words = Vec::with_capacity(KERNEL_LIMBS);
        for index in 0..KERNEL_LIMBS {
            let shifted = self.int();
            self.dp2(Op2::Lslv, Size::X, shifted, a[index], amount);
            if index == 0 {
                words.push(shifted);
                continue;
            }
            let half = self.int();
            self.lsr_imm(Size::X, half, a[index - 1], 1);
            let carried = self.int();
            self.dp2(Op2::Lsrv, Size::X, carried, half, inverse);
            let combined = self.int();
            self.logic(LogicOp::Orr, Size::X, combined, shifted, carried);
            words.push(combined);
        }
        for (bit, step) in [(64, 1), (128, 2)] {
            self.tst_imm(Size::X, amount, bit);
            let mut moved = Vec::with_capacity(KERNEL_LIMBS);
            for index in 0..KERNEL_LIMBS {
                let word = self.int();
                if index < step {
                    self.kernel_select_zero(word, words[index], Cond::Ne);
                } else {
                    self.csel(Size::X, word, words[index - step], words[index], Cond::Ne);
                }
                moved.push(word);
            }
            words = moved;
        }
        self.kernel_finish_shift(out, &words, None, amount);
    }

    fn kernel_shift_right(&mut self, arithmetic: bool, out: [VReg; KERNEL_LIMBS], a: [VReg; KERNEL_LIMBS], amount: VReg) {
        let inverse = self.kernel_inverse(amount);
        let last = KERNEL_LIMBS - 1;
        let fill = if arithmetic && !nanorust_sim_core::armed(nanorust_sim_core::Canary::Aarch64KernelSarFillsZero) {
            let sign = self.int();
            self.asr_imm(Size::X, sign, a[last], 63);
            Some(sign)
        } else {
            None
        };
        let mut words = Vec::with_capacity(KERNEL_LIMBS);
        for index in 0..KERNEL_LIMBS {
            let shifted = self.int();
            let op = if arithmetic && index == last { Op2::Asrv } else { Op2::Lsrv };
            self.dp2(op, Size::X, shifted, a[index], amount);
            if index == last {
                words.push(shifted);
                continue;
            }
            let half = self.int();
            self.lsl_imm(Size::X, half, a[index + 1], 1);
            let carried = self.int();
            self.dp2(Op2::Lslv, Size::X, carried, half, inverse);
            let combined = self.int();
            self.logic(LogicOp::Orr, Size::X, combined, shifted, carried);
            words.push(combined);
        }
        for (bit, step) in [(64, 1), (128, 2)] {
            self.tst_imm(Size::X, amount, bit);
            let mut moved = Vec::with_capacity(KERNEL_LIMBS);
            for index in 0..KERNEL_LIMBS {
                let word = self.int();
                if index + step > last {
                    self.kernel_select_fill(word, fill, words[index], Cond::Ne);
                } else {
                    self.csel(Size::X, word, words[index + step], words[index], Cond::Ne);
                }
                moved.push(word);
            }
            words = moved;
        }
        self.kernel_finish_shift(out, &words, fill, amount);
    }

    fn kernel_finish_shift(&mut self, out: [VReg; KERNEL_LIMBS], words: &[VReg], fill: Option<VReg>, amount: VReg) {
        let Some(wide) = self.kernel_wide_test(amount) else {
            for index in 0..KERNEL_LIMBS {
                self.copy(RegClass::Int, out[index], words[index]);
            }
            return;
        };
        for index in 0..KERNEL_LIMBS {
            self.kernel_select_fill(out[index], fill, words[index], wide);
        }
    }
}

fn shifted(address: MemAddr, by: i64) -> MemAddr {
    match address {
        MemAddr::Slot { slot, offset } => MemAddr::Slot { slot, offset: offset + by },
        MemAddr::Base { base, offset } => MemAddr::Base { base, offset: offset + by },
        MemAddr::Indexed { .. } | MemAddr::Sym { .. } => {
            unreachable!("indexed or symbol addresses are only planned for single-register accesses")
        }
    }
}

const KERNEL_LIMBS: usize = 4;

const KERNEL_BITS: u64 = 256;

#[derive(Clone, Copy)]
enum LseAdjust {
    Negate,
    Invert,
}

fn lse_rmw(kind: RmwKind) -> Option<(LseOp, Option<LseAdjust>)> {
    Some(match kind {
        RmwKind::Xchg => (LseOp::Swp, None),
        RmwKind::Add => (LseOp::Add, None),
        RmwKind::Sub => (LseOp::Add, Some(LseAdjust::Negate)),
        RmwKind::And => (LseOp::Clr, Some(LseAdjust::Invert)),
        RmwKind::Or => (LseOp::Set, None),
        RmwKind::Xor => (LseOp::Eor, None),
        RmwKind::Smax => (LseOp::Smax, None),
        RmwKind::Smin => (LseOp::Smin, None),
        RmwKind::Umax => (LseOp::Umax, None),
        RmwKind::Umin => (LseOp::Umin, None),
        RmwKind::Nand => return None,
    })
}
