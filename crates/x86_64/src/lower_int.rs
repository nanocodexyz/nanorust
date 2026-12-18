use crate::inst::{AluOp, BitImmOp, DoubleShiftOp, Scale, ShiftOp, UnaryOp as XUnary};
use crate::lower::{Lower, Lowered, Vals, int_width, op_width, unsupported};
use crate::minst::{Amode, MInst, gpr_reg};
use crate::regs::{Cond, Gpr, Width};
use nanorust_codegen::{Reg, RegClass, VReg};
use nanorust_ir::{BinaryOp, CastOp, Inst, InstData, IntCC, OverflowOp, Type, UnaryOp, Value};
use nanorust_sim_core::{Canary, armed};

fn virt(reg: VReg) -> Reg {
    Reg::Virtual(reg)
}

fn bit_imm_for(op: BinaryOp, imm: u64) -> Option<(BitImmOp, u8)> {
    match op {
        BinaryOp::Iadd | BinaryOp::Isub if imm == (1u64 << 63) => Some((BitImmOp::Btc, 63)),
        BinaryOp::Bxor if imm.is_power_of_two() && imm.trailing_zeros() >= 31 => Some((BitImmOp::Btc, imm.trailing_zeros() as u8)),
        BinaryOp::Bor if imm.is_power_of_two() && imm.trailing_zeros() >= 31 => Some((BitImmOp::Bts, imm.trailing_zeros() as u8)),
        BinaryOp::Band if (!imm).is_power_of_two() && (!imm).trailing_zeros() >= 31 => Some((BitImmOp::Btr, (!imm).trailing_zeros() as u8)),
        _ => None,
    }
}

fn alu_of(op: BinaryOp) -> Option<AluOp> {
    match op {
        BinaryOp::Iadd => Some(AluOp::Add),
        BinaryOp::Isub => Some(AluOp::Sub),
        BinaryOp::Band => Some(AluOp::And),
        BinaryOp::Bor => Some(AluOp::Or),
        BinaryOp::Bxor => Some(AluOp::Xor),
        _ => None,
    }
}

impl Lower<'_> {
    pub fn lower_unary(&mut self, inst: Inst, op: UnaryOp, arg: Value) -> Lowered<()> {
        if op.is_float() {
            return self.lower_unary_float(inst, op, arg);
        }
        self.lower_unary_int(inst, op, arg)
    }

    pub fn lower_binary(&mut self, inst: Inst, op: BinaryOp, args: [Value; 2]) -> Lowered<()> {
        if op.is_float() {
            return self.lower_binary_float(inst, op, args);
        }
        let ty = self.value_type(args[0]);
        if ty == Type::I128 {
            return self.lower_binary_wide(inst, op, args);
        }
        let dst = self.result(inst, 0).one();
        if op == BinaryOp::Band
            && ty == Type::I8
            && let Some((x, bit)) = self.try_absorbed_var_bt(args)
        {
            self.emit_var_bt(x, bit)?;
            self.push(MInst::Setcc {
                cond: Cond::B,
                dst: virt(dst),
            });
            return Ok(());
        }
        if let Some((base, index, pre_scale, scale, disp)) = self.scaled_add(inst) {
            let base = self.get_one(base)?;
            let index = self.get_one(index)?;
            let width = op_width(ty);
            let idx_reg = if let Some(ps) = pre_scale {
                let tmp = self.int();
                self.push_lea(
                    width,
                    tmp,
                    Amode::Base {
                        base: virt(index),
                        index: Some((virt(index), ps)),
                        disp: 0,
                    },
                );
                tmp
            } else {
                index
            };
            self.push_lea(
                width,
                dst,
                Amode::Base {
                    base: virt(base),
                    index: Some((virt(idx_reg), scale)),
                    disp,
                },
            );
            return Ok(());
        }
        if op_width(ty) == Width::W64
            && matches!(
                op,
                BinaryOp::Iadd | BinaryOp::Isub | BinaryOp::Bxor | BinaryOp::Bor | BinaryOp::Band
            )
        {
            let comm = matches!(op, BinaryOp::Iadd | BinaryOp::Bxor | BinaryOp::Bor | BinaryOp::Band);
            let matched = self
                .const_of(args[1])
                .and_then(|c| bit_imm_for(op, c as u64).map(|(bop, bit)| (args[0], bop, bit, false)))
                .or_else(|| {
                    if comm {
                        self.const_of(args[0])
                            .and_then(|c| bit_imm_for(op, c as u64).map(|(bop, bit)| (args[1], bop, bit, false)))
                    } else if op == BinaryOp::Isub && self.const_of(args[0]) == Some(1u128 << 63) {
                        Some((args[1], BitImmOp::Btc, 63, true))
                    } else {
                        None
                    }
                });
            if let Some((other, bop, bit, negate)) = matched {
                if let Some((offset, addr)) = self.folded_load_of(other) {
                    let src = self.amode(addr, offset)?;
                    self.push(MInst::Load {
                        width: Width::W64,
                        extend: crate::minst::Extend::None,
                        dst: virt(dst),
                        src,
                    });
                } else {
                    let src = self.get_one(other)?;
                    self.copy(RegClass::Int, dst, src);
                }
                if negate {
                    self.push(MInst::Unary {
                        op: XUnary::Neg,
                        width: Width::W64,
                        dst: virt(dst),
                    });
                }
                self.push(MInst::BitImm {
                    op: bop,
                    width: Width::W64,
                    dst: virt(dst),
                    bit,
                });
                return Ok(());
            }
        }
        if op == BinaryOp::Band && (self.features & nanorust_ir::features::BMI1 != 0) && matches!(ty, Type::I32 | Type::I64) {
            let all_ones = ty.mask();
            let extract_bnot = |val: Value| -> Option<Value> {
                let rv = self.body.resolve(val);
                let nanorust_ir::ValueDef::Result(b_inst, 0) = self.body.values[rv.index()].def else {
                    return None;
                };
                if !self.is_absorbed(b_inst) {
                    return None;
                }
                match self.body.insts[b_inst.index()] {
                    InstData::Unary { op: UnaryOp::Bnot, arg } => Some(arg),
                    InstData::Binary {
                        op: BinaryOp::Bxor,
                        args: xargs,
                    } if self.const_of(xargs[1]) == Some(all_ones) => Some(xargs[0]),
                    InstData::Binary {
                        op: BinaryOp::Bxor,
                        args: xargs,
                    } if self.const_of(xargs[0]) == Some(all_ones) => Some(xargs[1]),
                    _ => None,
                }
            };
            let matched = if let Some(x) = extract_bnot(args[0]) {
                Some((x, args[1]))
            } else {
                extract_bnot(args[1]).map(|x| (x, args[0]))
            };
            if let Some((inv_arg, other_arg)) = matched {
                let width = op_width(ty);
                let src1 = self.get_one(inv_arg)?;
                if let Some((offset, addr)) = self.folded_load_of(other_arg) {
                    let src2 = self.amode(addr, offset)?;
                    self.push(MInst::AndnMem {
                        width,
                        dst: virt(dst),
                        src1: virt(src1),
                        src2,
                    });
                } else {
                    let src2 = self.get_one(other_arg)?;
                    self.push(MInst::Andn {
                        width,
                        dst: virt(dst),
                        src1: virt(src1),
                        src2: virt(src2),
                    });
                }
                return Ok(());
            }
        }
        if let Some(alu) = alu_of(op) {
            let commutative = alu != AluOp::Sub;
            let folded_left = commutative && self.folded_load_of(args[0]).is_some();
            if folded_left || self.folded_load_of(args[1]).is_some() {
                let (left, right) = if folded_left { (args[1], args[0]) } else { (args[0], args[1]) };
                let (offset, addr) = self.folded_load_of(right).expect("the folded operand is on the right");
                let left = self.get_one(left)?;
                let src = self.amode(addr, offset)?;
                self.copy(RegClass::Int, dst, left);
                self.push(MInst::AluMem {
                    op: alu,
                    width: op_width(ty),
                    dst: virt(dst),
                    src,
                });
                return Ok(());
            }
            let constant_left = self.imm32_of(args[0]).is_some() && self.imm32_of(args[1]).is_none();
            let is_dying_here = |v: Value| -> bool {
                let rv = self.body.resolve(v);
                let total = self.use_count(rv);
                if total <= 1 {
                    return true;
                }
                let insts = self.block_insts();
                let end = (self.current_inst_index() + 1).min(insts.len());
                let mut seen = 0u32;
                for &bi in &insts[..end] {
                    self.body.for_each_arg(bi, |a| {
                        if self.body.resolve(a) == rv {
                            seen += 1;
                        }
                    });
                }
                seen >= total
            };
            let dying_right = commutative && self.imm32_of(args[1]).is_none() && !is_dying_here(args[0]) && is_dying_here(args[1]);
            let (left, right) = if commutative && (constant_left || dying_right) {
                (args[1], args[0])
            } else {
                (args[0], args[1])
            };
            if alu == AluOp::Add && self.use_count(left) > 1 {
                return self.add_three_address(dst, left, right);
            }
            if ty == Type::I8
                && matches!(alu, AluOp::And | AluOp::Or | AluOp::Xor)
                && self.const_of(args[0]).is_none()
                && self.const_of(args[1]).is_none()
                && let Some(flag_val) = self.fuses_brif(inst, 0)
            {
                let a = self.get_one(args[0])?;
                let b = self.get_one(args[1])?;
                match alu {
                    AluOp::And => {
                        self.push(MInst::Test {
                            width: Width::W8,
                            left: virt(a),
                            right: virt(b),
                        });
                    }
                    AluOp::Xor => {
                        self.push(MInst::Alu {
                            op: AluOp::Cmp,
                            width: Width::W8,
                            dst: virt(a),
                            src: virt(b),
                        });
                    }
                    AluOp::Or => {
                        let (first, second) = if self.use_count(args[0]) > 1 && self.use_count(args[1]) == 1 {
                            (b, a)
                        } else {
                            (a, b)
                        };
                        self.copy(RegClass::Int, dst, first);
                        self.push(MInst::Alu {
                            op: AluOp::Or,
                            width: Width::W8,
                            dst: virt(dst),
                            src: virt(second),
                        });
                    }
                    _ => unreachable!(),
                }
                self.set_pending_flag(flag_val, Cond::Ne);
                return Ok(());
            }
            if self.features & nanorust_ir::features::LZCNT == 0
                && matches!(alu, AluOp::Sub | AluOp::Xor)
                && matches!(ty, Type::I32 | Type::I64)
            {
                let top = if ty == Type::I64 { 63u128 } else { 31u128 };
                let clz_val = match alu {
                    AluOp::Sub if self.const_of(args[0]) == Some(top) => Some(args[1]),
                    AluOp::Xor if self.const_of(args[0]) == Some(top) => Some(args[1]),
                    AluOp::Xor if self.const_of(args[1]) == Some(top) => Some(args[0]),
                    _ => None,
                };
                if let Some(clz_val) = clz_val
                    && let nanorust_ir::ValueDef::Result(clz_inst, 0) = self.body.values[self.body.resolve(clz_val).index()].def
                    && self.is_absorbed(clz_inst)
                    && let InstData::Unary {
                        op: nanorust_ir::UnaryOp::Clz,
                        arg: clz_arg,
                    } = self.body.insts[clz_inst.index()]
                {
                    let width = if ty == Type::I64 { Width::W64 } else { Width::W32 };
                    let src = self.get_one(clz_arg)?;
                    self.push(MInst::BitScan {
                        op: crate::inst::BitCountOp::Bsr,
                        width,
                        dst: virt(dst),
                        src: virt(src),
                    });
                    if !self.arg_proven_nonzero(clz_inst, clz_arg) {
                        let zero_val = if alu == AluOp::Sub {
                            if ty == Type::I64 { -1i64 } else { 0xffff_ffffi64 }
                        } else if ty == Type::I64 {
                            127i64
                        } else {
                            63i64
                        };
                        let fallback = self.imm_reg(zero_val);
                        self.push(MInst::Cmov {
                            cond: Cond::E,
                            width,
                            dst: virt(dst),
                            src: virt(fallback),
                        });
                    }
                    return Ok(());
                }
            }
            if alu == AluOp::Sub && self.const_of(args[0]) == Some(0) {
                let rhs = self.get_one(args[1])?;
                self.copy(RegClass::Int, dst, rhs);
                self.push(MInst::Unary {
                    op: XUnary::Neg,
                    width: op_width(ty),
                    dst: virt(dst),
                });
                return Ok(());
            }
            if alu == AluOp::Sub
                && self.use_count(left) > 1
                && let Some(imm) = self.imm32_of(right)
                && let Some(neg) = imm.checked_neg()
            {
                let base = self.get_one(left)?;
                self.push_lea(op_width(ty), dst, Amode::base(virt(base), neg));
                return Ok(());
            }
            let alu_w = if ty == Type::I8
                && matches!(alu, AluOp::Add | AluOp::Sub | AluOp::And | AluOp::Or | AluOp::Xor)
                && self.imm32_of(right).is_none()
                && (matches!(self.defining(left), Some(InstData::Icmp { .. } | InstData::Fcmp { .. }))
                    || matches!(self.defining(right), Some(InstData::Icmp { .. } | InstData::Fcmp { .. })))
            {
                Width::W8
            } else {
                op_width(ty)
            };
            return self.alu_into(alu, alu_w, dst, left, right);
        }
        match op {
            BinaryOp::Imul => self.lower_imul(ty, dst, args),
            BinaryOp::Umulhi | BinaryOp::Smulhi => self.lower_mulhi(op == BinaryOp::Smulhi, ty, dst, args),
            BinaryOp::Udiv | BinaryOp::Sdiv | BinaryOp::Urem | BinaryOp::Srem => self.lower_divide(op, ty, dst, args),
            _ => self.lower_shift(op, ty, dst, args),
        }
    }

    fn alu_into(&mut self, op: AluOp, width: Width, dst: VReg, left: Value, right: Value) -> Lowered<()> {
        let left = self.get_one(left)?;
        if let Some(imm) = self.imm32_of(right) {
            self.copy(RegClass::Int, dst, left);
            self.push(MInst::AluImm {
                op,
                width,
                dst: virt(dst),
                imm,
            });
        } else {
            let right = self.get_one(right)?;
            self.copy(RegClass::Int, dst, left);
            self.push(MInst::Alu {
                op,
                width,
                dst: virt(dst),
                src: virt(right),
            });
        }
        Ok(())
    }

    pub fn lower_sunk_add(&mut self, inst: Inst) -> Lowered<()> {
        let InstData::Binary { op: BinaryOp::Iadd, args } = self.body.insts[inst.index()] else {
            unreachable!("only adds sink to the terminator");
        };
        let dst = self.result(inst, 0).one();
        if let Some((base, index, pre_scale, scale, disp)) = self.scaled_add(inst) {
            let base = self.get_one(base)?;
            let index = self.get_one(index)?;
            let idx_reg = if let Some(ps) = pre_scale {
                let tmp = self.int();
                self.push(MInst::Lea {
                    dst: virt(tmp),
                    src: Amode::Base {
                        base: virt(index),
                        index: Some((virt(index), ps)),
                        disp: 0,
                    },
                });
                tmp
            } else {
                index
            };
            self.push(MInst::Lea {
                dst: virt(dst),
                src: Amode::Base {
                    base: virt(base),
                    index: Some((virt(idx_reg), scale)),
                    disp,
                },
            });
            return Ok(());
        }
        let (left, right) = if self.imm32_of(args[0]).is_some() {
            (args[1], args[0])
        } else {
            (args[0], args[1])
        };
        self.add_three_address(dst, left, right)
    }

    fn push_lea(&mut self, width: Width, dst: VReg, src: Amode) {
        if width == Width::W32 {
            self.push(MInst::Lea32 { dst: virt(dst), src });
        } else {
            self.push(MInst::Lea { dst: virt(dst), src });
        }
    }

    fn add_three_address(&mut self, dst: VReg, left: Value, right: Value) -> Lowered<()> {
        let width = op_width(self.value_type(left));
        if let Some(imm) = self.imm32_of(right) {
            if let Some(InstData::StackAddr { slot, offset: base }) = self.defining(left).copied()
                && let Some(total) = base.checked_add(imm)
            {
                self.push(MInst::Lea {
                    dst: virt(dst),
                    src: Amode::Slot {
                        slot: slot.0,
                        offset: total,
                    },
                });
                return Ok(());
            }
            let base = self.get_one(left)?;
            self.push_lea(width, dst, Amode::base(virt(base), imm));
            return Ok(());
        }
        if let Some(InstData::StackAddr { slot, offset }) = self.defining(left).copied() {
            let index = self.get_one(right)?;
            self.push(MInst::Lea {
                dst: virt(dst),
                src: Amode::SlotIndexed {
                    slot: slot.0,
                    offset,
                    index: virt(index),
                    scale: Scale::S1,
                },
            });
            return Ok(());
        }
        if let Some(InstData::StackAddr { slot, offset }) = self.defining(right).copied() {
            let index = self.get_one(left)?;
            self.push(MInst::Lea {
                dst: virt(dst),
                src: Amode::SlotIndexed {
                    slot: slot.0,
                    offset,
                    index: virt(index),
                    scale: Scale::S1,
                },
            });
            return Ok(());
        }
        let base = self.get_one(left)?;
        let index = self.get_one(right)?;
        let src = Amode::Base {
            base: virt(base),
            index: Some((virt(index), Scale::S1)),
            disp: 0,
        };
        self.push_lea(width, dst, src);
        Ok(())
    }

    fn lower_imul(&mut self, ty: Type, dst: VReg, args: [Value; 2]) -> Lowered<()> {
        let width = op_width(ty);
        if let Some((offset, addr)) = self.folded_load_of(args[1]) {
            let src = self.amode(addr, offset)?;
            if let Some(imm) = self.imm32_of(args[0]) {
                self.push(MInst::ImulMemImm {
                    width,
                    dst: virt(dst),
                    src,
                    imm,
                });
                return Ok(());
            }
            let left = self.get_one(args[0])?;
            self.copy(RegClass::Int, dst, left);
            self.push(MInst::ImulMem {
                width,
                dst: virt(dst),
                src,
            });
            return Ok(());
        }
        if let Some((offset, addr)) = self.folded_load_of(args[0]) {
            let src = self.amode(addr, offset)?;
            if let Some(imm) = self.imm32_of(args[1]) {
                self.push(MInst::ImulMemImm {
                    width,
                    dst: virt(dst),
                    src,
                    imm,
                });
                return Ok(());
            }
            let left = self.get_one(args[1])?;
            self.copy(RegClass::Int, dst, left);
            self.push(MInst::ImulMem {
                width,
                dst: virt(dst),
                src,
            });
            return Ok(());
        }
        let (left, right) = if self.imm32_of(args[0]).is_some()
            || (self.imm32_of(args[1]).is_none() && self.use_count(args[0]) > 1 && self.use_count(args[1]) == 1)
        {
            (args[1], args[0])
        } else {
            (args[0], args[1])
        };
        let left = self.get_one(left)?;
        if let Some(imm) = self.imm32_of(right) {
            if imm == 0 {
                self.mov_imm(dst, 0);
                return Ok(());
            }
            if imm == 1 {
                self.copy(RegClass::Int, dst, left);
                return Ok(());
            }
            if imm == -1 {
                self.copy(RegClass::Int, dst, left);
                self.push(MInst::Unary {
                    op: XUnary::Neg,
                    width,
                    dst: virt(dst),
                });
                return Ok(());
            }
            if let Some(scale) = match imm {
                2 => Some(Scale::S1),
                3 => Some(Scale::S2),
                5 => Some(Scale::S4),
                9 => Some(Scale::S8),
                _ => None,
            } {
                self.push_lea(
                    width,
                    dst,
                    Amode::Base {
                        base: virt(left),
                        index: Some((virt(left), scale)),
                        disp: 0,
                    },
                );
                return Ok(());
            }
            if let Some((shift, sub)) = match imm {
                7 => Some((3u8, true)),
                15 => Some((4, true)),
                _ => None,
            } {
                self.copy(RegClass::Int, dst, left);
                self.push(MInst::Shift {
                    op: ShiftOp::Shl,
                    width,
                    dst: virt(dst),
                    amount: shift,
                });
                if sub {
                    self.push(MInst::Alu {
                        op: AluOp::Sub,
                        width,
                        dst: virt(dst),
                        src: virt(left),
                    });
                }
                return Ok(());
            }
            if let Some((lea_scale, shl)) = match imm {
                6 => Some((Scale::S2, 1u8)),
                10 => Some((Scale::S4, 1)),
                12 => Some((Scale::S2, 2)),
                24 => Some((Scale::S2, 3)),
                40 => Some((Scale::S4, 3)),
                _ => None,
            } {
                self.push_lea(
                    width,
                    dst,
                    Amode::Base {
                        base: virt(left),
                        index: Some((virt(left), lea_scale)),
                        disp: 0,
                    },
                );
                self.push(MInst::Shift {
                    op: ShiftOp::Shl,
                    width,
                    dst: virt(dst),
                    amount: shl,
                });
                return Ok(());
            }
            if imm > 2 && (imm as u32).is_power_of_two() {
                self.copy(RegClass::Int, dst, left);
                self.push(MInst::Shift {
                    op: ShiftOp::Shl,
                    width,
                    dst: virt(dst),
                    amount: (imm as u32).trailing_zeros() as u8,
                });
                return Ok(());
            }
            self.push(MInst::ImulImm {
                width,
                dst: virt(dst),
                src: virt(left),
                imm,
            });
            return Ok(());
        }
        let right = self.get_one(right)?;
        self.copy(RegClass::Int, dst, left);
        self.push(MInst::Imul {
            width,
            dst: virt(dst),
            src: virt(right),
        });
        Ok(())
    }

    fn lower_mulhi(&mut self, signed: bool, ty: Type, dst: VReg, args: [Value; 2]) -> Lowered<()> {
        let left = self.get_one(args[0])?;
        let right = self.get_one(args[1])?;
        if int_width(ty) == Width::W64 {
            if !signed && (self.features & nanorust_ir::features::BMI2) != 0 {
                let dead_lo = self.int();
                self.push(MInst::Copy {
                    class: RegClass::Int,
                    dst: gpr_reg(Gpr::Rdx),
                    src: virt(left),
                });
                self.push(MInst::Mulx {
                    width: Width::W64,
                    dst_hi: virt(dst),
                    dst_lo: virt(dead_lo),
                    src: virt(right),
                });
                return Ok(());
            }
            self.push(MInst::Copy {
                class: RegClass::Int,
                dst: gpr_reg(Gpr::Rax),
                src: virt(left),
            });
            let op = if signed { XUnary::Imul } else { XUnary::Mul };
            self.push(MInst::MulDiv {
                op,
                width: Width::W64,
                src: virt(right),
            });
            self.push(MInst::Copy {
                class: RegClass::Int,
                dst: virt(dst),
                src: gpr_reg(Gpr::Rdx),
            });
            return Ok(());
        }
        let wide_left = self.widen(signed, ty, left);
        let wide_right = self.widen(signed, ty, right);
        let product = self.int();
        self.copy(RegClass::Int, product, wide_left);
        self.push(MInst::Imul {
            width: Width::W64,
            dst: virt(product),
            src: virt(wide_right),
        });
        let op = if signed { ShiftOp::Sar } else { ShiftOp::Shr };
        self.push(MInst::Shift {
            op,
            width: Width::W64,
            dst: virt(product),
            amount: ty.bits() as u8,
        });
        self.copy(RegClass::Int, dst, product);
        Ok(())
    }

    fn lower_divide(&mut self, op: BinaryOp, ty: Type, dst: VReg, args: [Value; 2]) -> Lowered<()> {
        let signed = matches!(op, BinaryOp::Sdiv | BinaryOp::Srem);
        if let Some(divisor) = self.const_of(args[1])
            && self.divide_by_constant(op, ty, dst, args[0], divisor)?
        {
            return Ok(());
        }
        let left = self.get_one(args[0])?;
        let right = self.get_one(args[1])?;
        let width = op_width(ty);
        let left = self.widen32(signed, ty, left);
        let right = self.widen32(signed, ty, right);
        self.push(MInst::Copy {
            class: RegClass::Int,
            dst: gpr_reg(Gpr::Rax),
            src: virt(left),
        });
        if signed {
            self.push(MInst::SignExtendAccumulator { width });
        } else {
            self.push(MInst::MovImm {
                width: Width::W32,
                dst: gpr_reg(Gpr::Rdx),
                imm: 0,
            });
        }
        let divide = if signed { XUnary::Idiv } else { XUnary::Div };
        self.push(MInst::MulDiv {
            op: divide,
            width,
            src: virt(right),
        });
        let source = if matches!(op, BinaryOp::Udiv | BinaryOp::Sdiv) {
            Gpr::Rax
        } else {
            Gpr::Rdx
        };
        self.push(MInst::Copy {
            class: RegClass::Int,
            dst: virt(dst),
            src: gpr_reg(source),
        });
        Ok(())
    }

    fn divide_by_constant(&mut self, op: BinaryOp, ty: Type, dst: VReg, dividend: Value, divisor: u128) -> Lowered<bool> {
        let signed = matches!(op, BinaryOp::Sdiv | BinaryOp::Srem);
        let quotient_wanted = matches!(op, BinaryOp::Udiv | BinaryOp::Sdiv);
        let width = op_width(ty);
        let bits = width.bits();
        let raw = self.get_one(dividend)?;
        let n = self.widen32(signed, ty, raw);
        let magnitude: u128 = if signed {
            let value = ty.sign_extend(divisor);
            value.unsigned_abs()
        } else {
            divisor & ty.mask()
        };
        let negative = signed && ty.sign_extend(divisor) < 0;
        if magnitude == 0 {
            return Ok(false);
        }
        if magnitude.is_power_of_two() {
            let k = magnitude.trailing_zeros();
            if !signed {
                self.copy(RegClass::Int, dst, n);
                if quotient_wanted {
                    if k > 0 {
                        self.push(MInst::Shift {
                            op: ShiftOp::Shr,
                            width,
                            dst: virt(dst),
                            amount: k as u8,
                        });
                    }
                } else {
                    self.and_mask(width, dst, magnitude - 1);
                }
                return Ok(true);
            }
            let truncated = self.int();
            self.copy(RegClass::Int, truncated, n);
            if k > 0 {
                let bias = self.int();
                self.copy(RegClass::Int, bias, n);
                self.push(MInst::Shift {
                    op: ShiftOp::Sar,
                    width,
                    dst: virt(bias),
                    amount: (bits - 1) as u8,
                });
                self.push(MInst::Shift {
                    op: ShiftOp::Shr,
                    width,
                    dst: virt(bias),
                    amount: (bits - k) as u8,
                });
                self.push(MInst::Alu {
                    op: AluOp::Add,
                    width,
                    dst: virt(truncated),
                    src: virt(bias),
                });
                self.push(MInst::Shift {
                    op: ShiftOp::Sar,
                    width,
                    dst: virt(truncated),
                    amount: k as u8,
                });
            }
            if quotient_wanted {
                self.copy(RegClass::Int, dst, truncated);
                if negative {
                    self.push(MInst::Unary {
                        op: XUnary::Neg,
                        width,
                        dst: virt(dst),
                    });
                }
            } else {
                if k > 0 {
                    self.push(MInst::Shift {
                        op: ShiftOp::Shl,
                        width,
                        dst: virt(truncated),
                        amount: k as u8,
                    });
                }
                self.copy(RegClass::Int, dst, n);
                self.push(MInst::Alu {
                    op: AluOp::Sub,
                    width,
                    dst: virt(dst),
                    src: virt(truncated),
                });
            }
            return Ok(true);
        }
        if signed {
            let half = 1u128 << (bits - 1);
            let neg_d = negative;
            let t = half + u128::from(neg_d);
            let anc = t - 1 - (t % magnitude);
            let mut p = bits - 1;
            let mut q1 = half / anc;
            let mut r1 = half - q1 * anc;
            let mut q2 = half / magnitude;
            let mut r2 = half - q2 * magnitude;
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
                if r2 >= magnitude {
                    q2 += 1;
                    r2 -= magnitude;
                }
                let delta = magnitude - r2;
                if q1 > delta || (q1 == delta && r1 != 0) {
                    break;
                }
            }
            let mag_u = if neg_d { (1u128 << bits) - (q2 + 1) } else { q2 + 1 };
            let mag_s = if width == Width::W64 {
                mag_u as u64 as i64
            } else {
                i64::from(mag_u as u32 as i32)
            };
            let shift = (p - bits) as u8;
            let high = self.int();
            if width == Width::W64 {
                let factor = self.imm_reg(mag_s);
                self.push(MInst::Copy {
                    class: RegClass::Int,
                    dst: gpr_reg(Gpr::Rax),
                    src: virt(factor),
                });
                self.push(MInst::MulDiv {
                    op: XUnary::Imul,
                    width: Width::W64,
                    src: virt(n),
                });
                self.push(MInst::Copy {
                    class: RegClass::Int,
                    dst: virt(high),
                    src: gpr_reg(Gpr::Rdx),
                });
            } else {
                let wide = self.int();
                self.push(MInst::Extend {
                    signed: true,
                    from: Width::W32,
                    to: Width::W64,
                    dst: virt(wide),
                    src: virt(n),
                });
                let factor = self.imm_reg(mag_s);
                self.copy(RegClass::Int, high, wide);
                self.push(MInst::Imul {
                    width: Width::W64,
                    dst: virt(high),
                    src: virt(factor),
                });
                self.push(MInst::Shift {
                    op: ShiftOp::Sar,
                    width: Width::W64,
                    dst: virt(high),
                    amount: 32,
                });
            }
            let quotient = self.int();
            self.copy(RegClass::Int, quotient, high);
            if !neg_d && mag_s < 0 {
                self.push(MInst::Alu {
                    op: AluOp::Add,
                    width,
                    dst: virt(quotient),
                    src: virt(n),
                });
            } else if neg_d && mag_s > 0 {
                self.push(MInst::Alu {
                    op: AluOp::Sub,
                    width,
                    dst: virt(quotient),
                    src: virt(n),
                });
            }
            if shift > 0 {
                self.push(MInst::Shift {
                    op: ShiftOp::Sar,
                    width,
                    dst: virt(quotient),
                    amount: shift,
                });
            }
            if !nanorust_sim_core::armed(nanorust_sim_core::Canary::X86MagicDivide) {
                let sign = self.int();
                self.copy(RegClass::Int, sign, quotient);
                self.push(MInst::Shift {
                    op: ShiftOp::Shr,
                    width,
                    dst: virt(sign),
                    amount: (bits - 1) as u8,
                });
                self.push(MInst::Alu {
                    op: AluOp::Add,
                    width,
                    dst: virt(quotient),
                    src: virt(sign),
                });
            }
            if quotient_wanted {
                self.copy(RegClass::Int, dst, quotient);
                return Ok(true);
            }
            let product = self.int();
            let signed_d = if neg_d { -(magnitude as i128) } else { magnitude as i128 };
            match i32::try_from(signed_d) {
                Ok(imm) => self.push(MInst::ImulImm {
                    width,
                    dst: virt(product),
                    src: virt(quotient),
                    imm,
                }),
                Err(_) => {
                    let factor = self.imm_reg(signed_d as i64);
                    self.copy(RegClass::Int, product, quotient);
                    self.push(MInst::Imul {
                        width,
                        dst: virt(product),
                        src: virt(factor),
                    });
                }
            }
            self.copy(RegClass::Int, dst, n);
            self.push(MInst::Alu {
                op: AluOp::Sub,
                width,
                dst: virt(dst),
                src: virt(product),
            });
            return Ok(true);
        }
        let shift = 128 - (magnitude - 1).leading_zeros();
        let magic = (((1u128 << bits) * ((1u128 << shift) - magnitude)) / magnitude + 1) & ((1u128 << bits) - 1);
        let high = self.int();
        if width == Width::W64 {
            let factor = self.imm_reg(magic as u64 as i64);
            self.push(MInst::Copy {
                class: RegClass::Int,
                dst: gpr_reg(Gpr::Rax),
                src: virt(factor),
            });
            self.push(MInst::MulDiv {
                op: XUnary::Mul,
                width: Width::W64,
                src: virt(n),
            });
            self.push(MInst::Copy {
                class: RegClass::Int,
                dst: virt(high),
                src: gpr_reg(Gpr::Rdx),
            });
        } else {
            let wide = self.int();
            self.push(MInst::Extend {
                signed: false,
                from: Width::W32,
                to: Width::W64,
                dst: virt(wide),
                src: virt(n),
            });
            let factor = self.imm_reg(magic as u64 as i64);
            self.copy(RegClass::Int, high, wide);
            self.push(MInst::Imul {
                width: Width::W64,
                dst: virt(high),
                src: virt(factor),
            });
            self.push(MInst::Shift {
                op: ShiftOp::Shr,
                width: Width::W64,
                dst: virt(high),
                amount: 32,
            });
        }
        let quotient = self.int();
        self.copy(RegClass::Int, quotient, n);
        self.push(MInst::Alu {
            op: AluOp::Sub,
            width,
            dst: virt(quotient),
            src: virt(high),
        });
        self.push(MInst::Shift {
            op: ShiftOp::Shr,
            width,
            dst: virt(quotient),
            amount: 1,
        });
        if !nanorust_sim_core::armed(nanorust_sim_core::Canary::X86MagicDivide) {
            self.push(MInst::Alu {
                op: AluOp::Add,
                width,
                dst: virt(quotient),
                src: virt(high),
            });
        }
        if shift > 1 {
            self.push(MInst::Shift {
                op: ShiftOp::Shr,
                width,
                dst: virt(quotient),
                amount: (shift - 1) as u8,
            });
        }
        if quotient_wanted {
            self.copy(RegClass::Int, dst, quotient);
            return Ok(true);
        }
        let product = self.int();
        match i32::try_from(magnitude) {
            Ok(imm) => self.push(MInst::ImulImm {
                width,
                dst: virt(product),
                src: virt(quotient),
                imm,
            }),
            Err(_) => {
                let factor = self.imm_reg(magnitude as u64 as i64);
                self.copy(RegClass::Int, product, quotient);
                self.push(MInst::Imul {
                    width,
                    dst: virt(product),
                    src: virt(factor),
                });
            }
        }
        self.copy(RegClass::Int, dst, n);
        self.push(MInst::Alu {
            op: AluOp::Sub,
            width,
            dst: virt(dst),
            src: virt(product),
        });
        Ok(true)
    }

    fn and_mask(&mut self, width: Width, dst: VReg, mask: u128) {
        match i32::try_from(mask) {
            Ok(imm) if width == Width::W32 || imm >= 0 => self.push(MInst::AluImm {
                op: AluOp::And,
                width,
                dst: virt(dst),
                imm,
            }),
            _ => {
                let wide = self.imm_reg(mask as u64 as i64);
                self.push(MInst::Alu {
                    op: AluOp::And,
                    width,
                    dst: virt(dst),
                    src: virt(wide),
                });
            }
        }
    }

    fn lower_shift(&mut self, op: BinaryOp, ty: Type, dst: VReg, args: [Value; 2]) -> Lowered<()> {
        let shift = Lower::shift_op(op);
        let bits = ty.bits();
        let rotate = matches!(op, BinaryOp::Rotl | BinaryOp::Rotr);
        let value = self.get_one(args[0])?;
        let (width, prepared) = if rotate {
            (int_width(ty), value)
        } else {
            match op {
                BinaryOp::Ushr => (op_width(ty), self.widen32(false, ty, value)),
                BinaryOp::Sshr => (op_width(ty), self.widen32(true, ty, value)),
                _ => (op_width(ty), value),
            }
        };
        let amount_ty = self.value_type(args[1]);
        let constant = if amount_ty == Type::I128 {
            self.const_of(args[1]).map(|imm| imm as u64)
        } else {
            self.const_of(args[1]).map(|imm| imm as u64)
        };
        if let Some(amount) = constant {
            let amount = (amount % u64::from(bits)) as u8;
            if op == BinaryOp::Ishl && amount == 1 && self.use_count(args[0]) > 1 {
                self.push(MInst::Lea {
                    dst: virt(dst),
                    src: Amode::Base {
                        base: virt(prepared),
                        index: Some((virt(prepared), Scale::S1)),
                        disp: 0,
                    },
                });
                return Ok(());
            }
            if rotate && amount != 0 && (self.features & nanorust_ir::features::BMI2 != 0) && matches!(width, Width::W32 | Width::W64) {
                let ror_amount = if op == BinaryOp::Rotl { (bits as u8) - amount } else { amount };
                self.push(MInst::Rorx {
                    width,
                    dst: virt(dst),
                    src: virt(prepared),
                    amount: ror_amount,
                });
                return Ok(());
            }
            self.copy(RegClass::Int, dst, prepared);
            if amount != 0 {
                self.push(MInst::Shift {
                    op: shift,
                    width,
                    dst: virt(dst),
                    amount,
                });
            }
            return Ok(());
        }
        let mask_bits = if rotate { 32 } else { bits };
        self.shift_amount_to_rcx(args[1], mask_bits)?;
        self.copy(RegClass::Int, dst, prepared);
        self.push(MInst::ShiftCl {
            op: shift,
            width,
            dst: virt(dst),
        });
        Ok(())
    }

    pub fn lower_overflow(&mut self, inst: Inst, op: OverflowOp, args: [Value; 2]) -> Lowered<()> {
        let ty = self.value_type(args[0]);
        let flag = self.result(inst, 1).one();
        if ty == Type::I128 && matches!(op, OverflowOp::Umul | OverflowOp::Smul) {
            let (lo, hi) = self.result(inst, 0).two();
            if op == OverflowOp::Umul {
                return self.umul_overflow_wide(lo, hi, flag, args);
            }
            return self.smul_overflow_wide(lo, hi, flag, args);
        }
        if ty == Type::I128 {
            let (left_lo, left_hi) = self.get_two(args[0])?;
            let (right_lo, right_hi) = self.get_two(args[1])?;
            let (lo, hi) = self.result(inst, 0).two();
            let (low_op, high_op, cond) = match op {
                OverflowOp::Uadd => (AluOp::Add, AluOp::Adc, Cond::B),
                OverflowOp::Sadd => (AluOp::Add, AluOp::Adc, Cond::O),
                OverflowOp::Usub => (AluOp::Sub, AluOp::Sbb, Cond::B),
                OverflowOp::Ssub => (AluOp::Sub, AluOp::Sbb, Cond::O),
                OverflowOp::Umul | OverflowOp::Smul => return unsupported("128-bit multiplication with overflow"),
            };
            self.copy(RegClass::Int, lo, left_lo);
            self.copy(RegClass::Int, hi, left_hi);
            self.push(MInst::Alu {
                op: low_op,
                width: Width::W64,
                dst: virt(lo),
                src: virt(right_lo),
            });
            self.push(MInst::Alu {
                op: high_op,
                width: Width::W64,
                dst: virt(hi),
                src: virt(right_hi),
            });
            self.emit_flag(inst, 1, cond);
            return Ok(());
        }
        let width = int_width(ty);
        let dst = self.result(inst, 0).one();
        let commutative = matches!(op, OverflowOp::Uadd | OverflowOp::Sadd | OverflowOp::Umul | OverflowOp::Smul);
        let imm_allowed = matches!(op, OverflowOp::Uadd | OverflowOp::Sadd | OverflowOp::Usub | OverflowOp::Ssub)
            || (op == OverflowOp::Smul && width != Width::W8);
        let (lhs_val, rhs_val) = if commutative
            && ((imm_allowed && self.imm32_of(args[0]).is_some() && self.imm32_of(args[1]).is_none())
                || (self.imm32_of(args[1]).is_none() && self.use_count(args[0]) > 1 && self.use_count(args[1]) == 1))
        {
            (args[1], args[0])
        } else {
            (args[0], args[1])
        };
        let left = self.get_one(lhs_val)?;
        let right_imm = if imm_allowed { self.imm32_of(rhs_val) } else { None };
        let right = if right_imm.is_some() { left } else { self.get_one(rhs_val)? };
        match op {
            OverflowOp::Uadd | OverflowOp::Sadd | OverflowOp::Usub | OverflowOp::Ssub => {
                let alu = if matches!(op, OverflowOp::Uadd | OverflowOp::Sadd) {
                    AluOp::Add
                } else {
                    AluOp::Sub
                };
                let cond = if matches!(op, OverflowOp::Uadd | OverflowOp::Usub) {
                    Cond::B
                } else {
                    Cond::O
                };
                self.copy(RegClass::Int, dst, left);
                match right_imm {
                    Some(imm) => self.push(MInst::AluImm {
                        op: alu,
                        width,
                        dst: virt(dst),
                        imm,
                    }),
                    None => self.push(MInst::Alu {
                        op: alu,
                        width,
                        dst: virt(dst),
                        src: virt(right),
                    }),
                }
                self.emit_flag(inst, 1, cond);
            }
            OverflowOp::Umul => {
                let const_rhs = if matches!(width, Width::W32 | Width::W64) {
                    self.const_of(rhs_val)
                        .map(|c| (lhs_val, c))
                        .or_else(|| self.const_of(lhs_val).map(|c| (rhs_val, c)))
                } else {
                    None
                };
                if let Some((var_val, c)) = const_rhs
                    && (c <= 1 || c.is_power_of_two())
                {
                    let bits = if width == Width::W64 { 64u32 } else { 32u32 };
                    let c_masked = if width == Width::W64 { c as u64 } else { c as u32 as u64 };
                    if c_masked == 0 {
                        self.mov_imm(dst, 0);
                        let ov = self.result(inst, 1).one();
                        self.mov_imm(ov, 0);
                    } else if c_masked == 1 {
                        let v = self.get_one(var_val)?;
                        self.copy(RegClass::Int, dst, v);
                        let ov = self.result(inst, 1).one();
                        self.mov_imm(ov, 0);
                    } else if c_masked.is_power_of_two() {
                        let k = c_masked.trailing_zeros();
                        let v = self.get_one(var_val)?;
                        if k == 1 {
                            self.copy(RegClass::Int, dst, v);
                            self.push(MInst::Alu {
                                op: AluOp::Add,
                                width,
                                dst: virt(dst),
                                src: virt(dst),
                            });
                            self.emit_flag(inst, 1, Cond::B);
                        } else {
                            self.copy(RegClass::Int, dst, v);
                            self.push(MInst::Shift {
                                op: ShiftOp::Shl,
                                width,
                                dst: virt(dst),
                                amount: k as u8,
                            });
                            let hi = self.int();
                            self.copy(RegClass::Int, hi, v);
                            self.push(MInst::Shift {
                                op: ShiftOp::Shr,
                                width,
                                dst: virt(hi),
                                amount: (bits - k) as u8,
                            });
                            self.emit_flag(inst, 1, Cond::Ne);
                        }
                    }
                    return Ok(());
                }
                self.push(MInst::Copy {
                    class: RegClass::Int,
                    dst: gpr_reg(Gpr::Rax),
                    src: virt(left),
                });
                self.push(MInst::MulDiv {
                    op: XUnary::Mul,
                    width,
                    src: virt(right),
                });
                self.emit_flag(inst, 1, Cond::O);
                self.push(MInst::Copy {
                    class: RegClass::Int,
                    dst: virt(dst),
                    src: gpr_reg(Gpr::Rax),
                });
            }
            OverflowOp::Smul => {
                if width == Width::W8 {
                    self.push(MInst::Copy {
                        class: RegClass::Int,
                        dst: gpr_reg(Gpr::Rax),
                        src: virt(left),
                    });
                    self.push(MInst::MulDiv {
                        op: XUnary::Imul,
                        width,
                        src: virt(right),
                    });
                    self.emit_flag(inst, 1, Cond::O);
                    self.push(MInst::Copy {
                        class: RegClass::Int,
                        dst: virt(dst),
                        src: gpr_reg(Gpr::Rax),
                    });
                } else {
                    match right_imm {
                        Some(imm) => self.push(MInst::ImulImm {
                            width,
                            dst: virt(dst),
                            src: virt(left),
                            imm,
                        }),
                        None => {
                            self.copy(RegClass::Int, dst, left);
                            self.push(MInst::Imul {
                                width,
                                dst: virt(dst),
                                src: virt(right),
                            });
                        }
                    }
                    self.emit_flag(inst, 1, Cond::O);
                }
            }
        }
        Ok(())
    }

    pub fn emit_icmp_wide(&mut self, cond: IntCC, args: [Value; 2]) -> Lowered<Cond> {
        if matches!(cond, IntCC::Eq | IntCC::Ne) {
            let nonzero = if self.const_of(args[1]) == Some(0) {
                Some(args[0])
            } else if self.const_of(args[0]) == Some(0) {
                Some(args[1])
            } else {
                None
            };
            if let Some(val) = nonzero {
                let resolved = self.body.resolve(val);
                if let nanorust_ir::ValueDef::Result(band_inst, 0) = self.body.values[resolved.index()].def
                    && self.is_absorbed(band_inst)
                    && let InstData::Binary {
                        op: BinaryOp::Band,
                        args: band_args,
                    } = self.body.insts[band_inst.index()]
                {
                    let (src_val, mask) = if let Some(c) = self.const_of(band_args[1]) {
                        (band_args[0], c)
                    } else {
                        (
                            band_args[1],
                            self.const_of(band_args[0]).expect("absorbed wide band has const mask"),
                        )
                    };
                    let (src_lo, src_hi) = self.get_two(src_val)?;
                    let mask_lo = mask as u64;
                    let mask_hi = (mask >> 64) as u64;
                    let (reg, imm) = if mask_hi == 0 {
                        (src_lo, mask_lo as i32)
                    } else {
                        (src_hi, mask_hi as i32)
                    };
                    self.push(MInst::TestImm {
                        width: Width::W64,
                        left: virt(reg),
                        imm,
                    });
                    return Ok(if cond == IntCC::Eq { Cond::E } else { Cond::Ne });
                }
                let (lo, hi) = self.get_two(val)?;
                let merged = self.int();
                self.copy(RegClass::Int, merged, lo);
                self.push(MInst::Alu {
                    op: AluOp::Or,
                    width: Width::W64,
                    dst: virt(merged),
                    src: virt(hi),
                });
                return Ok(if cond == IntCC::Eq { Cond::E } else { Cond::Ne });
            }
        }
        let (a, b) = match cond {
            IntCC::Sgt | IntCC::Sle | IntCC::Ugt | IntCC::Ule => (args[1], args[0]),
            _ => (args[0], args[1]),
        };
        let (left_lo, left_hi) = self.get_two(a)?;
        let (right_lo, right_hi) = self.get_two(b)?;
        match cond {
            IntCC::Eq | IntCC::Ne => {
                let low = self.int();
                let high = self.int();
                self.copy(RegClass::Int, low, left_lo);
                self.copy(RegClass::Int, high, left_hi);
                self.push(MInst::Alu {
                    op: AluOp::Xor,
                    width: Width::W64,
                    dst: virt(low),
                    src: virt(right_lo),
                });
                self.push(MInst::Alu {
                    op: AluOp::Xor,
                    width: Width::W64,
                    dst: virt(high),
                    src: virt(right_hi),
                });
                self.push(MInst::Alu {
                    op: AluOp::Or,
                    width: Width::W64,
                    dst: virt(low),
                    src: virt(high),
                });
                Ok(if cond == IntCC::Eq { Cond::E } else { Cond::Ne })
            }
            _ => {
                let high = self.int();
                self.copy(RegClass::Int, high, left_hi);
                self.push(MInst::Alu {
                    op: AluOp::Cmp,
                    width: Width::W64,
                    dst: virt(left_lo),
                    src: virt(right_lo),
                });
                self.push(MInst::Alu {
                    op: AluOp::Sbb,
                    width: Width::W64,
                    dst: virt(high),
                    src: virt(right_hi),
                });
                Ok(match cond {
                    IntCC::Slt | IntCC::Sgt => Cond::L,
                    IntCC::Sge | IntCC::Sle => Cond::Ge,
                    IntCC::Ult | IntCC::Ugt => Cond::B,
                    _ => Cond::Ae,
                })
            }
        }
    }

    fn wide_high_is_zero(&self, value: Value) -> bool {
        if let Some(c) = self.const_of(value) {
            return (c >> 64) == 0;
        }
        let resolved = self.body.resolve(value);
        match self.body.values[resolved.index()].def {
            nanorust_ir::ValueDef::Result(inst, 0) => match self.body.insts[inst.index()] {
                InstData::Cast {
                    op: nanorust_ir::CastOp::Zext,
                    ..
                } => true,
                InstData::Binary { op: BinaryOp::Band, args } => self.wide_high_is_zero(args[0]) || self.wide_high_is_zero(args[1]),
                InstData::Binary { op: BinaryOp::Ushr, args } => {
                    self.const_of(args[1]).is_some_and(|n| (n & 127) >= 64) || self.wide_high_is_zero(args[0])
                }
                _ => false,
            },
            _ => false,
        }
    }

    fn lower_binary_wide(&mut self, inst: Inst, op: BinaryOp, args: [Value; 2]) -> Lowered<()> {
        let (lo, hi) = self.result(inst, 0).two();
        if op.is_shift() {
            return self.lower_shift_wide(op, lo, hi, args);
        }
        if matches!(op, BinaryOp::Udiv | BinaryOp::Sdiv | BinaryOp::Urem | BinaryOp::Srem) {
            return self.lower_wide_divide(op, lo, hi, args);
        }
        if matches!(op, BinaryOp::Umulhi | BinaryOp::Smulhi) {
            return self.mulhi_wide(op == BinaryOp::Smulhi, lo, hi, args);
        }
        if matches!(op, BinaryOp::Band | BinaryOp::Bor | BinaryOp::Bxor) {
            let const_pair = self
                .const_of(args[1])
                .map(|c| (args[0], c))
                .or_else(|| self.const_of(args[0]).map(|c| (args[1], c)));
            if let Some((src_val, c)) = const_pair {
                let (src_lo, src_hi) = self.get_two(src_val)?;
                let alu = match op {
                    BinaryOp::Band => AluOp::And,
                    BinaryOp::Bor => AluOp::Or,
                    _ => AluOp::Xor,
                };
                for (dst, src, mask) in [(lo, src_lo, c as u64), (hi, src_hi, (c >> 64) as u64)] {
                    match (op, mask) {
                        (BinaryOp::Band, 0) => self.mov_imm(dst, 0),
                        (BinaryOp::Band, u64::MAX) | (BinaryOp::Bor | BinaryOp::Bxor, 0) => self.copy(RegClass::Int, dst, src),
                        (BinaryOp::Bor, u64::MAX) => self.mov_imm(dst, -1),
                        (_, m) if i32::try_from(m as i64).is_ok() => {
                            self.copy(RegClass::Int, dst, src);
                            self.push(MInst::AluImm {
                                op: alu,
                                width: Width::W64,
                                dst: virt(dst),
                                imm: m as i32,
                            });
                        }
                        (_, m) => {
                            let imm_reg = self.imm_reg(m as i64);
                            self.copy(RegClass::Int, dst, src);
                            self.push(MInst::Alu {
                                op: alu,
                                width: Width::W64,
                                dst: virt(dst),
                                src: virt(imm_reg),
                            });
                        }
                    }
                }
                return Ok(());
            }
        }
        if op == BinaryOp::Iadd && crate::lower::has_adx(self.features) {
            let match_inner_add = |v: Value| -> Option<[Value; 2]> {
                let rv = self.body.resolve(v);
                let nanorust_ir::ValueDef::Result(def_inst, 0) = self.body.values[rv.index()].def else {
                    return None;
                };
                if !self.is_absorbed(def_inst) {
                    return None;
                }
                if let InstData::Binary {
                    op: BinaryOp::Iadd,
                    args: inner,
                } = self.body.insts[def_inst.index()]
                {
                    return Some(inner);
                }
                None
            };
            let triple = if let Some([a, b]) = match_inner_add(args[0]) {
                Some((a, b, args[1]))
            } else if let Some([a, b]) = match_inner_add(args[1]) {
                Some((a, b, args[0]))
            } else {
                None
            };
            if let Some((a, b, c)) = triple {
                let (a_lo, a_hi) = self.get_two(a)?;
                let (b_lo, b_hi) = self.get_two(b)?;
                let (c_lo, c_hi) = self.get_two(c)?;
                self.copy(RegClass::Int, lo, a_lo);
                self.copy(RegClass::Int, hi, a_hi);
                let b_hi_zero = self.wide_high_is_zero(b);
                let c_hi_zero = self.wide_high_is_zero(c);
                let (b_hi_reg, c_hi_reg) = if b_hi_zero || c_hi_zero {
                    let zero = self.int();
                    self.push(MInst::MovImm {
                        width: Width::W32,
                        dst: virt(zero),
                        imm: 0,
                    });
                    self.push(MInst::TestImm {
                        width: Width::W8,
                        left: virt(zero),
                        imm: 0,
                    });
                    (if b_hi_zero { zero } else { b_hi }, if c_hi_zero { zero } else { c_hi })
                } else {
                    self.push(MInst::TestImm {
                        width: Width::W8,
                        left: virt(lo),
                        imm: 0,
                    });
                    (b_hi, c_hi)
                };
                self.push(MInst::Adcx {
                    width: Width::W64,
                    dst: virt(lo),
                    src: virt(b_lo),
                });
                self.push(MInst::Adox {
                    width: Width::W64,
                    dst: virt(lo),
                    src: virt(c_lo),
                });
                self.push(MInst::Adcx {
                    width: Width::W64,
                    dst: virt(hi),
                    src: virt(b_hi_reg),
                });
                self.push(MInst::Adox {
                    width: Width::W64,
                    dst: virt(hi),
                    src: virt(c_hi_reg),
                });
                return Ok(());
            }
        }
        let (left_lo, left_hi) = self.get_two(args[0])?;
        let (right_lo, right_hi) = self.get_two(args[1])?;
        let (low_op, high_op) = match op {
            BinaryOp::Iadd => (AluOp::Add, AluOp::Adc),
            BinaryOp::Isub => (AluOp::Sub, AluOp::Sbb),
            BinaryOp::Band => (AluOp::And, AluOp::And),
            BinaryOp::Bor => (AluOp::Or, AluOp::Or),
            BinaryOp::Bxor => (AluOp::Xor, AluOp::Xor),
            BinaryOp::Imul => {
                let left_hi_zero = self.wide_high_is_zero(args[0]);
                let right_hi_zero = self.wide_high_is_zero(args[1]);
                if (self.features & nanorust_ir::features::BMI2) != 0 {
                    self.push(MInst::Copy {
                        class: RegClass::Int,
                        dst: gpr_reg(Gpr::Rdx),
                        src: virt(left_lo),
                    });
                    self.push(MInst::Mulx {
                        width: Width::W64,
                        dst_hi: virt(hi),
                        dst_lo: virt(lo),
                        src: virt(right_lo),
                    });
                } else {
                    self.push(MInst::Copy {
                        class: RegClass::Int,
                        dst: gpr_reg(Gpr::Rax),
                        src: virt(left_lo),
                    });
                    self.push(MInst::MulDiv {
                        op: XUnary::Mul,
                        width: Width::W64,
                        src: virt(right_lo),
                    });
                    self.push(MInst::Copy {
                        class: RegClass::Int,
                        dst: virt(lo),
                        src: gpr_reg(Gpr::Rax),
                    });
                    self.push(MInst::Copy {
                        class: RegClass::Int,
                        dst: virt(hi),
                        src: gpr_reg(Gpr::Rdx),
                    });
                }
                if !left_hi_zero {
                    let cross_a = self.int();
                    self.copy(RegClass::Int, cross_a, left_hi);
                    self.push(MInst::Imul {
                        width: Width::W64,
                        dst: virt(cross_a),
                        src: virt(right_lo),
                    });
                    self.push(MInst::Alu {
                        op: AluOp::Add,
                        width: Width::W64,
                        dst: virt(hi),
                        src: virt(cross_a),
                    });
                }
                if !right_hi_zero {
                    let cross_b = self.int();
                    self.copy(RegClass::Int, cross_b, left_lo);
                    self.push(MInst::Imul {
                        width: Width::W64,
                        dst: virt(cross_b),
                        src: virt(right_hi),
                    });
                    self.push(MInst::Alu {
                        op: AluOp::Add,
                        width: Width::W64,
                        dst: virt(hi),
                        src: virt(cross_b),
                    });
                }
                return Ok(());
            }
            other => return unsupported(format!("128-bit {other}")),
        };
        self.copy(RegClass::Int, lo, left_lo);
        self.copy(RegClass::Int, hi, left_hi);
        self.push(MInst::Alu {
            op: low_op,
            width: Width::W64,
            dst: virt(lo),
            src: virt(right_lo),
        });
        self.push(MInst::Alu {
            op: high_op,
            width: Width::W64,
            dst: virt(hi),
            src: virt(right_hi),
        });
        Ok(())
    }

    fn lower_shift_wide(&mut self, op: BinaryOp, lo: VReg, hi: VReg, args: [Value; 2]) -> Lowered<()> {
        if matches!(op, BinaryOp::Rotl | BinaryOp::Rotr) {
            return self.rotate_wide(op, lo, hi, args[0], args[1]);
        }
        let (src_lo, src_hi) = self.get_two(args[0])?;
        if let Some(amount) = self.const_of(args[1]) {
            let amount = (amount % 128) as u8;
            self.shift_wide_const(op, lo, hi, src_lo, src_hi, amount);
            return Ok(());
        }
        let fill = self.int();
        match op {
            BinaryOp::Sshr => {
                self.copy(RegClass::Int, fill, src_hi);
                self.push(MInst::Shift {
                    op: ShiftOp::Sar,
                    width: Width::W64,
                    dst: virt(fill),
                    amount: 63,
                });
            }
            _ => self.mov_imm(fill, 0),
        }
        self.shift_amount_to_rcx(args[1], 128)?;
        self.copy(RegClass::Int, lo, src_lo);
        self.copy(RegClass::Int, hi, src_hi);
        let rcx = gpr_reg(Gpr::Rcx);
        match op {
            BinaryOp::Ishl => {
                self.push(MInst::DoubleShiftCl {
                    op: DoubleShiftOp::Shld,
                    width: Width::W64,
                    dst: virt(hi),
                    src: virt(lo),
                });
                self.push(MInst::ShiftCl {
                    op: ShiftOp::Shl,
                    width: Width::W64,
                    dst: virt(lo),
                });
                self.push(MInst::TestImm {
                    width: Width::W8,
                    left: rcx,
                    imm: 64,
                });
                self.push(MInst::Cmov {
                    cond: Cond::Ne,
                    width: Width::W64,
                    dst: virt(hi),
                    src: virt(lo),
                });
                self.push(MInst::Cmov {
                    cond: Cond::Ne,
                    width: Width::W64,
                    dst: virt(lo),
                    src: virt(fill),
                });
            }
            _ => {
                let shift = if op == BinaryOp::Sshr { ShiftOp::Sar } else { ShiftOp::Shr };
                self.push(MInst::DoubleShiftCl {
                    op: DoubleShiftOp::Shrd,
                    width: Width::W64,
                    dst: virt(lo),
                    src: virt(hi),
                });
                self.push(MInst::ShiftCl {
                    op: shift,
                    width: Width::W64,
                    dst: virt(hi),
                });
                self.push(MInst::TestImm {
                    width: Width::W8,
                    left: rcx,
                    imm: 64,
                });
                self.push(MInst::Cmov {
                    cond: Cond::Ne,
                    width: Width::W64,
                    dst: virt(lo),
                    src: virt(hi),
                });
                self.push(MInst::Cmov {
                    cond: Cond::Ne,
                    width: Width::W64,
                    dst: virt(hi),
                    src: virt(fill),
                });
            }
        }
        Ok(())
    }

    fn shift_wide_const(&mut self, op: BinaryOp, lo: VReg, hi: VReg, src_lo: VReg, src_hi: VReg, amount: u8) {
        self.copy(RegClass::Int, lo, src_lo);
        self.copy(RegClass::Int, hi, src_hi);
        if amount == 0 {
            return;
        }
        match op {
            BinaryOp::Ishl if amount < 64 => {
                self.push(MInst::DoubleShift {
                    op: DoubleShiftOp::Shld,
                    width: Width::W64,
                    dst: virt(hi),
                    src: virt(lo),
                    amount,
                });
                self.push(MInst::Shift {
                    op: ShiftOp::Shl,
                    width: Width::W64,
                    dst: virt(lo),
                    amount,
                });
            }
            BinaryOp::Ishl => {
                self.copy(RegClass::Int, hi, src_lo);
                if amount > 64 {
                    self.push(MInst::Shift {
                        op: ShiftOp::Shl,
                        width: Width::W64,
                        dst: virt(hi),
                        amount: amount - 64,
                    });
                }
                self.mov_imm(lo, 0);
            }
            _ if amount < 64 => {
                let shift = if op == BinaryOp::Sshr { ShiftOp::Sar } else { ShiftOp::Shr };
                self.push(MInst::DoubleShift {
                    op: DoubleShiftOp::Shrd,
                    width: Width::W64,
                    dst: virt(lo),
                    src: virt(hi),
                    amount,
                });
                self.push(MInst::Shift {
                    op: shift,
                    width: Width::W64,
                    dst: virt(hi),
                    amount,
                });
            }
            _ => {
                let shift = if op == BinaryOp::Sshr { ShiftOp::Sar } else { ShiftOp::Shr };
                self.copy(RegClass::Int, lo, src_hi);
                if amount > 64 {
                    self.push(MInst::Shift {
                        op: shift,
                        width: Width::W64,
                        dst: virt(lo),
                        amount: amount - 64,
                    });
                }
                if op == BinaryOp::Sshr {
                    self.push(MInst::Shift {
                        op: ShiftOp::Sar,
                        width: Width::W64,
                        dst: virt(hi),
                        amount: 63,
                    });
                } else {
                    self.mov_imm(hi, 0);
                }
            }
        }
    }

    pub fn lower_unary_wide(&mut self, inst: Inst, op: UnaryOp, arg: Value) -> Lowered<()> {
        let (src_lo, src_hi) = self.get_two(arg)?;
        let (lo, hi) = self.result(inst, 0).two();
        match op {
            UnaryOp::Bnot => {
                self.copy(RegClass::Int, lo, src_lo);
                self.copy(RegClass::Int, hi, src_hi);
                self.unary(XUnary::Not, Width::W64, lo);
                self.unary(XUnary::Not, Width::W64, hi);
            }
            UnaryOp::Ineg => {
                let zero = self.imm_reg(0);
                self.copy(RegClass::Int, lo, zero);
                self.copy(RegClass::Int, hi, zero);
                self.push(MInst::Alu {
                    op: AluOp::Sub,
                    width: Width::W64,
                    dst: virt(lo),
                    src: virt(src_lo),
                });
                self.push(MInst::Alu {
                    op: AluOp::Sbb,
                    width: Width::W64,
                    dst: virt(hi),
                    src: virt(src_hi),
                });
            }
            UnaryOp::Bswap => {
                self.copy(RegClass::Int, lo, src_hi);
                self.copy(RegClass::Int, hi, src_lo);
                self.push(MInst::Bswap {
                    width: Width::W64,
                    dst: virt(lo),
                });
                self.push(MInst::Bswap {
                    width: Width::W64,
                    dst: virt(hi),
                });
            }
            UnaryOp::Popcnt => {
                let low = self.int();
                let high = self.int();
                self.popcount64(low, src_lo);
                self.popcount64(high, src_hi);
                self.copy(RegClass::Int, lo, low);
                self.push(MInst::Alu {
                    op: AluOp::Add,
                    width: Width::W64,
                    dst: virt(lo),
                    src: virt(high),
                });
                self.mov_imm(hi, 0);
            }
            UnaryOp::Clz | UnaryOp::Ctz => self.count_wide(op, lo, hi, src_lo, src_hi),
            UnaryOp::Bitrev => {
                let low = self.int();
                let high = self.int();
                self.bit_reverse64(low, src_hi);
                self.bit_reverse64(high, src_lo);
                self.copy(RegClass::Int, lo, low);
                self.copy(RegClass::Int, hi, high);
            }
            other => return unsupported(format!("128-bit {other}")),
        }
        Ok(())
    }

    pub fn lower_select(&mut self, inst: Inst, args: [Value; 3]) -> Lowered<()> {
        let ty = self.value_type(args[1]);
        let cond_ty = self.value_type(args[0]);
        if self.body.resolve(args[1]) == self.body.resolve(args[2]) {
            let val = self.get(args[1])?;
            match (self.result(inst, 0), val) {
                (Vals::One(dst), Vals::One(src)) => {
                    let class = if ty.is_float() || ty.is_vector() {
                        RegClass::Float
                    } else {
                        RegClass::Int
                    };
                    self.copy(class, dst, src);
                }
                (Vals::Two(lo, hi), Vals::Two(slo, shi)) => {
                    self.copy(RegClass::Int, lo, slo);
                    self.copy(RegClass::Int, hi, shi);
                }
                _ => unreachable!(),
            }
            return Ok(());
        }
        let int_or_ptr = ty.is_int() || ty == Type::Ptr;
        if int_or_ptr
            && ty != Type::I128
            && let Some(InstData::Icmp {
                cond: code,
                args: compared,
            }) = self.defining(args[0])
            && matches!(*code, IntCC::Ne | IntCC::Eq)
        {
            let code = *code;
            let compared = *compared;
            let pair = if let Some(c) = self.const_of(compared[1]) {
                Some((self.body.resolve(compared[0]), c))
            } else if let Some(c) = self.const_of(compared[0]) {
                Some((self.body.resolve(compared[1]), c))
            } else {
                None
            };
            if let Some((x, c)) = pair
                && (self.value_type(x) == ty
                    || (matches!(self.value_type(x), Type::I64 | Type::Ptr) && matches!(ty, Type::I64 | Type::Ptr)))
                && ((code == IntCC::Ne && self.body.resolve(args[1]) == x && self.const_of(args[2]) == Some(c))
                    || (code == IntCC::Eq && self.const_of(args[1]) == Some(c) && self.body.resolve(args[2]) == x))
            {
                let src = self.get_one(x)?;
                let dst = self.result(inst, 0).one();
                self.copy(RegClass::Int, dst, src);
                return Ok(());
            }
        }
        let fused = match self.defining(args[0]) {
            Some(InstData::Icmp {
                cond: code,
                args: compared,
            }) if int_or_ptr && self.use_count(args[0]) == 1 && self.fused_icmp_before(args[0]) => Some((*code, *compared)),
            _ => None,
        };
        let has_absorbed_cond = ty != Type::V128 && self.absorbed_band_of(self.body.resolve(args[0])).is_some();
        if (fused.is_some() || has_absorbed_cond)
            && int_or_ptr
            && ty != Type::I128
            && let (Some(ct), Some(cf)) = (self.const_of(args[1]), self.const_of(args[2]))
            && ((ct == 1 && cf == 0) || (ct == 0 && cf == 1))
        {
            let flag = match fused {
                Some((code, compared)) => self.emit_icmp(code, compared)?,
                None => self.emit_cond_flag(args[0])?,
            };
            let cond = if ct == 1 { flag } else { flag.invert() };
            let dst = self.result(inst, 0).one();
            if ty == Type::I8 {
                self.push(MInst::Setcc { cond, dst: virt(dst) });
            } else {
                let byte = self.int();
                self.push(MInst::Setcc { cond, dst: virt(byte) });
                self.push(MInst::Extend {
                    signed: false,
                    from: Width::W8,
                    to: Width::W32,
                    dst: virt(dst),
                    src: virt(byte),
                });
            }
            return Ok(());
        }
        if matches!(ty, Type::I32 | Type::I64 | Type::Ptr) {
            let folded_true = self.folded_load_of(args[1]);
            let folded_false = if folded_true.is_none() {
                self.folded_load_of(args[2])
            } else {
                None
            };
            if let Some((offset, addr)) = folded_true.or(folded_false) {
                let dst = self.result(inst, 0).one();
                let mem_is_true = folded_true.is_some();
                let base_val = if mem_is_true { args[2] } else { args[1] };
                let base = self.get_one(base_val)?;
                let src = self.amode(addr, offset)?;
                self.copy(RegClass::Int, dst, base);
                let flag = match fused {
                    Some((code, compared)) => self.emit_icmp(code, compared)?,
                    None => self.emit_cond_flag(args[0])?,
                };
                let cc = if mem_is_true { flag } else { flag.invert() };
                self.push(MInst::CmovMem {
                    cond: cc,
                    width: op_width(ty),
                    dst: virt(dst),
                    src,
                });
                return Ok(());
            }
        }
        let when_true = self.get(args[1])?;
        let when_false = self.get(args[2])?;
        let dst = self.result(inst, 0);
        if ty == Type::V128 {
            let (cond, cond_ty) = if cond_ty == Type::I128 {
                let (lo, hi) = self.get_two(args[0])?;
                let merged = self.int();
                self.copy(RegClass::Int, merged, lo);
                self.push(MInst::Alu {
                    op: AluOp::Or,
                    width: Width::W64,
                    dst: virt(merged),
                    src: virt(hi),
                });
                (merged, Type::I64)
            } else {
                (self.get_one(args[0])?, cond_ty)
            };
            self.select_vector(dst.one(), cond, cond_ty, when_true.one(), when_false.one());
            return Ok(());
        }
        if ty.is_float() {
            let width = int_width(ty);
            let true_bits = self.int();
            let false_bits = self.int();
            self.push(MInst::MovFromXmm {
                width,
                dst: virt(true_bits),
                src: virt(when_true.one()),
            });
            self.push(MInst::MovFromXmm {
                width,
                dst: virt(false_bits),
                src: virt(when_false.one()),
            });
            let flag = match fused {
                Some((code, compared)) => self.emit_icmp(code, compared)?,
                None => self.emit_cond_flag(args[0])?,
            };
            self.push(MInst::Cmov {
                cond: flag,
                width: Width::W64,
                dst: virt(false_bits),
                src: virt(true_bits),
            });
            self.push(MInst::MovToXmm {
                width,
                dst: virt(dst.one()),
                src: virt(false_bits),
            });
            return Ok(());
        }
        match (dst, when_true, when_false) {
            (Vals::Two(lo, hi), Vals::Two(true_lo, true_hi), Vals::Two(false_lo, false_hi)) => {
                self.copy(RegClass::Int, lo, false_lo);
                self.copy(RegClass::Int, hi, false_hi);
                let flag = match fused {
                    Some((code, compared)) => self.emit_icmp(code, compared)?,
                    None => self.emit_cond_flag(args[0])?,
                };
                self.push(MInst::Cmov {
                    cond: flag,
                    width: Width::W64,
                    dst: virt(lo),
                    src: virt(true_lo),
                });
                self.push(MInst::Cmov {
                    cond: flag,
                    width: Width::W64,
                    dst: virt(hi),
                    src: virt(true_hi),
                });
            }
            (Vals::One(dst), Vals::One(when_true), Vals::One(when_false)) => {
                let t_param = matches!(
                    self.body.values[self.body.resolve(args[1]).index()].def,
                    nanorust_ir::ValueDef::Param(b, _) if self.s.block_ids[b.index()] == self.current_block
                );
                let f_param = matches!(
                    self.body.values[self.body.resolve(args[2]).index()].def,
                    nanorust_ir::ValueDef::Param(b, _) if self.s.block_ids[b.index()] == self.current_block
                );
                let swap = if t_param && !f_param {
                    true
                } else if f_param && !t_param {
                    false
                } else {
                    self.use_count(args[2]) > 1 && self.use_count(args[1]) == 1
                };
                let (base, alt) = if swap { (when_true, when_false) } else { (when_false, when_true) };
                self.copy(RegClass::Int, dst, base);
                let flag = match fused {
                    Some((code, compared)) => self.emit_icmp(code, compared)?,
                    None => self.emit_cond_flag(args[0])?,
                };
                let cond = if swap { flag.invert() } else { flag };
                self.push(MInst::Cmov {
                    cond,
                    width: op_width(ty),
                    dst: virt(dst),
                    src: virt(alt),
                });
            }
            _ => unreachable!("select operands share a shape"),
        }
        Ok(())
    }

    pub fn lower_cast(&mut self, inst: Inst, op: CastOp, to: Type, arg: Value) -> Lowered<()> {
        let from = self.value_type(arg);
        match op {
            CastOp::Zext | CastOp::Sext => {
                let signed = op == CastOp::Sext;
                if let Some(imm) = self.const_of(arg) {
                    let value = if signed { from.sign_extend(imm) as u128 } else { imm };
                    match self.result(inst, 0) {
                        Vals::Two(lo, hi) => {
                            self.mov_imm(lo, value as u64 as i64);
                            self.mov_imm(hi, (value >> 64) as u64 as i64);
                        }
                        Vals::One(dst) => {
                            self.mov_imm(dst, value as u64 as i64);
                        }
                    }
                    return Ok(());
                }
                if signed
                    && to != Type::I128
                    && let Some((offset, addr)) = self.folded_load_of(arg)
                {
                    let src = self.amode(addr, offset)?;
                    let dst = self.result(inst, 0).one();
                    self.push(MInst::Load {
                        width: int_width(from),
                        extend: crate::minst::Extend::Sign,
                        dst: virt(dst),
                        src,
                    });
                    return Ok(());
                }
                let src = self.get_one(arg)?;
                let loaded_narrow = matches!(
                    self.defining(arg),
                    Some(InstData::Load {
                        ty: Type::I8 | Type::I16 | Type::I32,
                        ..
                    })
                );
                let extended = loaded_narrow || armed(Canary::X86ZextAliasesAnyValue);
                if !signed && to != Type::I128 && extended && self.alias_result(inst, Vals::One(src)) {
                    return Ok(());
                }
                match self.result(inst, 0) {
                    Vals::Two(lo, hi) => {
                        let wide = self.widen(signed, from, src);
                        self.copy(RegClass::Int, lo, wide);
                        if signed {
                            self.copy(RegClass::Int, hi, wide);
                            self.push(MInst::Shift {
                                op: ShiftOp::Sar,
                                width: Width::W64,
                                dst: virt(hi),
                                amount: 63,
                            });
                        } else {
                            self.mov_imm(hi, 0);
                        }
                    }
                    Vals::One(dst) => {
                        let target = if to == Type::I64 || to == Type::Ptr {
                            Width::W64
                        } else {
                            Width::W32
                        };
                        self.push(MInst::Extend {
                            signed,
                            from: int_width(from),
                            to: target,
                            dst: virt(dst),
                            src: virt(src),
                        });
                    }
                }
                Ok(())
            }
            CastOp::Trunc => {
                if to == Type::I8
                    && let Some((_, band_args)) = self.absorbed_band_of(self.body.resolve(arg))
                    && let Some((x, bit)) = self.try_absorbed_var_bt(band_args)
                {
                    let dst = self.result(inst, 0).one();
                    self.emit_var_bt(x, bit)?;
                    self.push(MInst::Setcc {
                        cond: Cond::B,
                        dst: virt(dst),
                    });
                    return Ok(());
                }
                let src = match self.get(arg)? {
                    Vals::Two(lo, _) => lo,
                    Vals::One(reg) => reg,
                };
                if self.alias_result(inst, Vals::One(src)) {
                    return Ok(());
                }
                let dst = self.result(inst, 0).one();
                self.copy(RegClass::Int, dst, src);
                Ok(())
            }
            CastOp::Bitcast => {
                let src = self.get(arg)?;
                let scalar = |ty: Type| ty != Type::V128 && !ty.is_float();
                if scalar(from) && scalar(to) && self.alias_result(inst, src) {
                    return Ok(());
                }
                let dst = self.result(inst, 0);
                if from == Type::V128 || to == Type::V128 {
                    if from == Type::V128 {
                        self.unpack_vector(src.one(), dst);
                    } else {
                        let packed = self.pack_vector(src);
                        self.copy(RegClass::Float, dst.one(), packed);
                    }
                    return Ok(());
                }
                match (from.is_float(), to.is_float()) {
                    (false, false) => self.copy_vals(dst, src),
                    (true, false) => self.push(MInst::MovFromXmm {
                        width: int_width(from),
                        dst: virt(dst.one()),
                        src: virt(src.one()),
                    }),
                    (false, true) => self.push(MInst::MovToXmm {
                        width: int_width(to),
                        dst: virt(dst.one()),
                        src: virt(src.one()),
                    }),
                    (true, true) if from == to => self.copy(RegClass::Float, dst.one(), src.one()),
                    (true, true) => return unsupported("bitcast between float types"),
                }
                Ok(())
            }
            _ => self.lower_cast_float(inst, op, from, to, arg),
        }
    }
}
