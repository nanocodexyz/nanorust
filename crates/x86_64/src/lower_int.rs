use crate::inst::{AluOp, BitImmOp, DoubleShiftOp, Scale, ShiftOp, UnaryOp as XUnary};
use crate::lower::{INST_ABSORBED, Lower, Lowered, MulAddRow, MulAddStep, Vals, int_width, op_width, unsupported};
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
        if self.is_xmm64(self.body.inst_results(inst)[0]) {
            if let Some((a, b, c, imm)) = self.xmm64_ternlog_of(inst) {
                let ra = self.get_one(a)?;
                let rb = self.get_one(b)?;
                let rc = self.get_one(c)?;
                self.copy(RegClass::Float, dst, ra);
                self.push(MInst::EvexTernlog {
                    qword: true,
                    width: crate::inst::EvexWidth::W128,
                    dst: virt(dst),
                    src1: virt(rb),
                    src2: virt(rc),
                    imm,
                });
                return Ok(());
            }
            match op {
                BinaryOp::Bxor | BinaryOp::Band | BinaryOp::Bor | BinaryOp::Iadd | BinaryOp::Isub => {
                    let s1 = self.get_one(args[0])?;
                    let s2 = self.get_one(args[1])?;
                    let eop = match op {
                        BinaryOp::Bxor => crate::inst::EvexPackedOp::Vpxord,
                        BinaryOp::Band => crate::inst::EvexPackedOp::Vpandd,
                        BinaryOp::Bor => crate::inst::EvexPackedOp::Vpord,
                        BinaryOp::Iadd => crate::inst::EvexPackedOp::Vpaddq,
                        BinaryOp::Isub => crate::inst::EvexPackedOp::Vpsubq,
                        _ => unreachable!(),
                    };
                    self.push(MInst::EvexPackedRR {
                        op: eop,
                        width: crate::inst::EvexWidth::W128,
                        dst: virt(dst),
                        src1: virt(s1),
                        src2: virt(s2),
                    });
                    return Ok(());
                }
                BinaryOp::Rotl | BinaryOp::Rotr => {
                    let s = self.get_one(args[0])?;
                    let imm = (self.const_of(args[1]).unwrap_or(0) as u8) & 63;
                    if imm == 0 {
                        self.copy(RegClass::Float, dst, s);
                    } else {
                        self.push(MInst::EvexRotateImm {
                            right: op == BinaryOp::Rotr,
                            qword: true,
                            width: crate::inst::EvexWidth::W128,
                            dst: virt(dst),
                            src: virt(s),
                            imm,
                        });
                    }
                    return Ok(());
                }
                BinaryOp::Ishl | BinaryOp::Ushr => {
                    let s = self.get_one(args[0])?;
                    let imm = (self.const_of(args[1]).unwrap_or(0) as u8) & 63;
                    if imm == 0 {
                        self.copy(RegClass::Float, dst, s);
                    } else {
                        self.push(MInst::EvexShiftImm {
                            op: if op == BinaryOp::Ishl {
                                crate::inst::VexShiftImmOp::Vpsllq
                            } else {
                                crate::inst::VexShiftImmOp::Vpsrlq
                            },
                            width: crate::inst::EvexWidth::W128,
                            dst: virt(dst),
                            src: virt(s),
                            imm,
                        });
                    }
                    return Ok(());
                }
                _ => {}
            }
        }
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
                let nanorust_ir::ValueDef::Result(b_inst, 0) = self.body.values[rv].def else {
                    return None;
                };
                if !self.is_absorbed(b_inst) {
                    return None;
                }
                match self.body.insts[b_inst] {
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
                    && let nanorust_ir::ValueDef::Result(clz_inst, 0) = self.body.values[self.body.resolve(clz_val)].def
                    && self.is_absorbed(clz_inst)
                    && let InstData::Unary {
                        op: nanorust_ir::UnaryOp::Clz,
                        arg: clz_arg,
                    } = self.body.insts[clz_inst]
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
        let InstData::Binary { op: BinaryOp::Iadd, args } = self.body.insts[inst] else {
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
                if let nanorust_ir::ValueDef::Result(band_inst, 0) = self.body.values[resolved].def
                    && self.is_absorbed(band_inst)
                    && let InstData::Binary {
                        op: BinaryOp::Band,
                        args: band_args,
                    } = self.body.insts[band_inst]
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
        match self.body.values[resolved].def {
            nanorust_ir::ValueDef::Result(inst, 0) => match self.body.insts[inst] {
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
                let nanorust_ir::ValueDef::Result(def_inst, 0) = self.body.values[rv].def else {
                    return None;
                };
                if !self.is_absorbed(def_inst) {
                    return None;
                }
                if let InstData::Binary {
                    op: BinaryOp::Iadd,
                    args: inner,
                } = self.body.insts[def_inst]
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
                    self.body.values[self.body.resolve(args[1])].def,
                    nanorust_ir::ValueDef::Param(b, _) if self.s.block_ids[b] == self.current_block
                );
                let f_param = matches!(
                    self.body.values[self.body.resolve(args[2])].def,
                    nanorust_ir::ValueDef::Param(b, _) if self.s.block_ids[b] == self.current_block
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

    pub(crate) fn detect_muladd_rows(&mut self, insts: &[Inst]) {
        use nanorust_ir::ValueDef;
        let mut pos_of: Vec<u32> = vec![u32::MAX; self.body.insts.len()];
        for (idx, &inst) in insts.iter().enumerate() {
            pos_of[inst.index()] = idx as u32;
        }
        let mut has_mem_write_prefix: Vec<u32> = Vec::with_capacity(insts.len() + 1);
        let mut writes = 0u32;
        has_mem_write_prefix.push(0);
        for &inst in insts {
            let writes_mem = matches!(
                self.body.insts[inst],
                InstData::Store { .. }
                    | InstData::Call { .. }
                    | InstData::Invoke { .. }
                    | InstData::AtomicRmw { .. }
                    | InstData::AtomicCas { .. }
                    | InstData::Fence { .. }
                    | InstData::Memcpy { .. }
                    | InstData::Memmove { .. }
                    | InstData::Memset { .. }
            );
            if writes_mem {
                writes += 1;
            }
            has_mem_write_prefix.push(writes);
        }

        let as_zext_u64 = |v: Value| -> Option<(Value, Inst)> {
            let rv = self.body.resolve(v);
            let ValueDef::Result(di, 0) = self.body.values[rv].def else {
                return None;
            };
            if let InstData::Cast {
                op: CastOp::Zext,
                to: Type::I128,
                arg,
            } = self.body.insts[di]
                && self.value_type(arg) == Type::I64
            {
                return Some((self.body.resolve(arg), di));
            }
            None
        };

        let is_ushr64 = |v: Value| -> Option<(Value, Inst)> {
            let rv = self.body.resolve(v);
            let ValueDef::Result(di, 0) = self.body.values[rv].def else {
                return None;
            };
            if let InstData::Binary {
                op: BinaryOp::Ushr,
                args: [src, sh],
            } = self.body.insts[di]
                && self.value_type(rv) == Type::I128
                && self.const_of(sh) == Some(64)
            {
                return Some((self.body.resolve(src), di));
            }
            None
        };

        struct StepCand {
            x64: Value,
            x_zext: Inst,
            y64: Value,
            y_zext: Inst,
            mul_inst: Inst,
            add1_inst: Option<Inst>,
            add2_inst: Option<Inst>,
            acc_val: Option<Value>,
            acc_zext: Option<Inst>,
            in_carry_val: Option<Value>,
            out_lo: Option<(Value, Inst)>,
            carry_out: (Value, Inst),
        }

        let mut trunc_user: Vec<Option<(Value, Inst)>> = vec![None; self.body.values.len()];
        let mut ushr_user: Vec<Option<(Value, Inst)>> = vec![None; self.body.values.len()];
        let mut add_users: Vec<Vec<Inst>> = vec![Vec::new(); self.body.values.len()];
        for &inst in insts {
            match self.body.insts[inst] {
                InstData::Cast {
                    op: CastOp::Trunc,
                    to: Type::I64,
                    arg,
                } => {
                    let ra = self.body.resolve(arg);
                    if self.value_type(ra) == Type::I128 && trunc_user[ra.index()].is_none() {
                        trunc_user[ra.index()] = Some((self.body.inst_results(inst)[0], inst));
                    }
                }
                InstData::Binary {
                    op: BinaryOp::Ushr,
                    args: [arg, sh],
                } if self.const_of(sh) == Some(64) => {
                    let ra = self.body.resolve(arg);
                    if self.value_type(ra) == Type::I128 && ushr_user[ra.index()].is_none() {
                        ushr_user[ra.index()] = Some((self.body.inst_results(inst)[0], inst));
                    }
                }
                InstData::Binary {
                    op: BinaryOp::Iadd,
                    args: [a, b],
                } if self.value_type(self.body.inst_results(inst)[0]) == Type::I128 => {
                    let ra = self.body.resolve(a);
                    let rb = self.body.resolve(b);
                    add_users[ra.index()].push(inst);
                    if rb != ra {
                        add_users[rb.index()].push(inst);
                    }
                }
                _ => {}
            }
        }

        let mut steps: Vec<StepCand> = Vec::new();
        for &inst in insts {
            let InstData::Binary {
                op: BinaryOp::Imul,
                args: [ma, mb],
            } = self.body.insts[inst]
            else {
                continue;
            };
            let mul_val = self.body.inst_results(inst)[0];
            if self.value_type(mul_val) != Type::I128 {
                continue;
            }
            let (Some((x64, x_zext)), Some((y64, y_zext))) = (as_zext_u64(ma), as_zext_u64(mb)) else {
                continue;
            };
            if self.use_count(mul_val) == 0 {
                continue;
            }

            let mut matched: Option<StepCand> = None;
            let try_sum = |sum_v: Value,
                           add1_inst: Option<Inst>,
                           add2_inst: Option<Inst>,
                           acc_val: Option<Value>,
                           acc_zext: Option<Inst>,
                           in_carry_val: Option<Value>|
             -> Option<StepCand> {
                let carry_out = ushr_user[sum_v.index()]?;
                let out_lo = trunc_user[sum_v.index()];
                let expected_uses = 1 + u32::from(out_lo.is_some());
                if self.use_count(sum_v) != expected_uses {
                    return None;
                }
                let mut last_pos = pos_of[carry_out.1.index()];
                if let Some((_, ti)) = out_lo {
                    last_pos = last_pos.max(pos_of[ti.index()]);
                }
                if last_pos == u32::MAX {
                    return None;
                }
                Some(StepCand {
                    x64,
                    x_zext,
                    y64,
                    y_zext,
                    mul_inst: inst,
                    add1_inst,
                    add2_inst,
                    acc_val,
                    acc_zext,
                    in_carry_val,
                    out_lo,
                    carry_out,
                })
            };

            if add_users[mul_val.index()].is_empty() {
                matched = try_sum(mul_val, None, None, None, None, None);
            } else if self.use_count(mul_val) == 1 && add_users[mul_val.index()].len() == 1 {
                let a1 = add_users[mul_val.index()][0];
                let a1_val = self.body.inst_results(a1)[0];
                let InstData::Binary { args: [aa, ab], .. } = self.body.insts[a1] else {
                    continue;
                };
                let other1 = if self.body.resolve(aa) == mul_val {
                    self.body.resolve(ab)
                } else {
                    self.body.resolve(aa)
                };
                if add_users[a1_val.index()].is_empty() {
                    if let Some((acc64, az)) = as_zext_u64(other1) {
                        matched = try_sum(a1_val, Some(a1), None, Some(acc64), Some(az), None);
                    } else if is_ushr64(other1).is_some() {
                        matched = try_sum(a1_val, Some(a1), None, None, None, Some(other1));
                    }
                } else if self.use_count(a1_val) == 1 && add_users[a1_val.index()].len() == 1 {
                    let a2 = add_users[a1_val.index()][0];
                    let a2_val = self.body.inst_results(a2)[0];
                    let InstData::Binary { args: [ba, bb], .. } = self.body.insts[a2] else {
                        continue;
                    };
                    let other2 = if self.body.resolve(ba) == a1_val {
                        self.body.resolve(bb)
                    } else {
                        self.body.resolve(ba)
                    };
                    if let Some((acc64, az)) = as_zext_u64(other1) {
                        if is_ushr64(other2).is_some() {
                            matched = try_sum(a2_val, Some(a1), Some(a2), Some(acc64), Some(az), Some(other2));
                        }
                    } else if let Some((acc64, az)) = as_zext_u64(other2) {
                        if is_ushr64(other1).is_some() {
                            matched = try_sum(a2_val, Some(a1), Some(a2), Some(acc64), Some(az), Some(other1));
                        }
                    } else if is_ushr64(other1).is_some() && is_ushr64(other2).is_some() {
                        matched = try_sum(a2_val, Some(a1), Some(a2), Some(other1), None, Some(other2));
                    }
                }
            }
            if let Some(sc) = matched {
                steps.push(sc);
            }
        }

        if steps.len() < 2 {
            return;
        }

        let mut step_by_carry: Vec<u32> = vec![u32::MAX; self.body.values.len()];
        for (si, st) in steps.iter().enumerate() {
            step_by_carry[st.carry_out.0.index()] = si as u32;
        }
        let mut step_used: Vec<bool> = vec![false; steps.len()];
        let mut inst_claimed: Vec<bool> = vec![false; self.body.insts.len()];
        let mut absorbed_val_uses: Vec<u32> = vec![0; self.body.values.len()];
        type CandidateRow = (MulAddRow, Vec<Inst>, Vec<(Value, Inst)>);
        let mut candidate_rows: Vec<CandidateRow> = Vec::new();

        for start in 0..steps.len() {
            if step_used[start] {
                continue;
            }
            if let Some(ic) = steps[start].in_carry_val {
                let prev = step_by_carry[ic.index()];
                if prev != u32::MAX && !step_used[prev as usize] {
                    continue;
                }
            }
            let first = &steps[start];
            let has_acc = first.acc_val.is_some();
            if first.in_carry_val.is_some() {
                continue;
            }

            let mut best_chain: Vec<usize> = Vec::new();
            let mut best_mult = first.x64;
            for cand_m in [first.x64, first.y64] {
                let mut chain = vec![start];
                let mut cur_carry = first.carry_out.0;
                loop {
                    if self.use_count(cur_carry) != 1 {
                        break;
                    }
                    let mut next_idx = None;
                    for (si, st) in steps.iter().enumerate() {
                        if step_used[si] || chain.contains(&si) {
                            continue;
                        }
                        if st.x64 != cand_m && st.y64 != cand_m {
                            continue;
                        }
                        if has_acc {
                            if st.acc_val.is_none() {
                                continue;
                            }
                            let matches_c = st.in_carry_val == Some(cur_carry) || (st.acc_zext.is_none() && st.acc_val == Some(cur_carry));
                            if matches_c {
                                next_idx = Some(si);
                                break;
                            }
                        } else if st.acc_val.is_none() && st.in_carry_val == Some(cur_carry) {
                            next_idx = Some(si);
                            break;
                        }
                    }
                    let Some(ni) = next_idx else {
                        break;
                    };
                    chain.push(ni);
                    cur_carry = steps[ni].carry_out.0;
                }
                if chain.len() > best_chain.len() {
                    best_chain = chain;
                    best_mult = cand_m;
                }
            }
            if best_chain.len() < 2 {
                continue;
            }

            let mut row_insts: Vec<Inst> = Vec::new();
            let mut max_pos = 0u32;
            let mut trigger_inst = steps[best_chain[0]].carry_out.1;
            let mut valid = true;
            for (ci, &si) in best_chain.iter().enumerate() {
                let st = &steps[si];
                row_insts.push(st.mul_inst);
                if let Some(a1) = st.add1_inst {
                    row_insts.push(a1);
                }
                if let Some(a2) = st.add2_inst {
                    row_insts.push(a2);
                }
                if let Some((_, ti)) = st.out_lo {
                    row_insts.push(ti);
                }
                row_insts.push(st.carry_out.1);
                if ci + 1 < best_chain.len() && self.use_count(st.carry_out.0) != 1 {
                    valid = false;
                    break;
                }
                for &ri in &[
                    Some(st.mul_inst),
                    st.add1_inst,
                    st.add2_inst,
                    st.out_lo.map(|x| x.1),
                    Some(st.carry_out.1),
                ] {
                    if let Some(ii) = ri {
                        let p = pos_of[ii.index()];
                        if p == u32::MAX || inst_claimed[ii.index()] {
                            valid = false;
                            break;
                        }
                        if p >= max_pos {
                            max_pos = p;
                            trigger_inst = ii;
                        }
                    }
                }
                if !valid {
                    break;
                }
            }
            if !valid {
                continue;
            }

            let last_step = &steps[*best_chain.last().unwrap()];
            let mut final_carry_i128 = Some(last_step.carry_out.0);
            let mut final_carry_i64 = None;
            if self.use_count(last_step.carry_out.0) == 1
                && let Some((c64, c64_inst)) = trunc_user[last_step.carry_out.0.index()]
                && pos_of[c64_inst.index()] != u32::MAX
                && !inst_claimed[c64_inst.index()]
            {
                let cp = pos_of[c64_inst.index()];
                if cp >= max_pos {
                    max_pos = cp;
                    trigger_inst = c64_inst;
                }
                row_insts.push(c64_inst);
                final_carry_i128 = None;
                final_carry_i64 = Some(c64);
            }

            let mut outputs: Vec<Value> = Vec::new();
            for &si in &best_chain {
                if let Some((ov, _)) = steps[si].out_lo {
                    outputs.push(ov);
                }
            }
            if let Some(v) = final_carry_i128 {
                outputs.push(v);
            }
            if let Some(v) = final_carry_i64 {
                outputs.push(v);
            }
            let mut early_use = false;
            for &ii in &insts[..max_pos as usize] {
                if row_insts.contains(&ii) {
                    continue;
                }
                self.body.for_each_arg(ii, |a| {
                    let ra = self.body.resolve(a);
                    if outputs.contains(&ra) {
                        early_use = true;
                    }
                });
                if early_use {
                    break;
                }
            }
            if early_use {
                continue;
            }

            let mut row_steps: Vec<MulAddStep> = Vec::with_capacity(best_chain.len());
            let mut zext_refs: Vec<(Value, Inst)> = Vec::new();
            for (ci, &si) in best_chain.iter().enumerate() {
                let st = &steps[si];
                let (b_val, b_zext, m_zext) = if st.x64 == best_mult {
                    (st.y64, st.y_zext, st.x_zext)
                } else {
                    (st.x64, st.x_zext, st.y_zext)
                };
                zext_refs.push((self.body.inst_results(m_zext)[0], m_zext));
                zext_refs.push((self.body.inst_results(b_zext)[0], b_zext));
                if let Some(az) = st.acc_zext {
                    zext_refs.push((self.body.inst_results(az)[0], az));
                }
                let mut acc_val = st.acc_val;
                if has_acc && ci > 0 && st.acc_zext.is_none() {
                    let prev_carry = steps[best_chain[ci - 1]].carry_out.0;
                    if st.acc_val == Some(prev_carry) {
                        acc_val = st.in_carry_val;
                    }
                }
                let mut b_mem = None;
                if let ValueDef::Result(ld_inst, 0) = self.body.values[b_val].def
                    && let InstData::Load {
                        ty: Type::I64,
                        addr,
                        offset,
                        flags,
                    } = self.body.insts[ld_inst]
                    && !flags.volatile
                {
                    let lp = pos_of[ld_inst.index()];
                    if lp != u32::MAX && lp < max_pos && has_mem_write_prefix[lp as usize] == has_mem_write_prefix[max_pos as usize] {
                        b_mem = Some((self.body.resolve(addr), offset));
                    }
                }
                row_steps.push(MulAddStep {
                    b_val,
                    b_mem,
                    acc_val,
                    out_lo: st.out_lo.map(|x| x.0),
                });
            }

            let mut inputs_ready = true;
            let mut check_before = |v: Value| {
                if let ValueDef::Result(di, _) = self.body.values[v].def {
                    let p = pos_of[di.index()];
                    if p != u32::MAX && p > max_pos {
                        inputs_ready = false;
                    }
                }
            };
            check_before(best_mult);
            for rs in &row_steps {
                if let Some((addr, _)) = rs.b_mem {
                    check_before(addr);
                } else {
                    check_before(rs.b_val);
                }
                if let Some(av) = rs.acc_val {
                    check_before(av);
                }
            }
            if !inputs_ready {
                continue;
            }

            for &si in &best_chain {
                step_used[si] = true;
            }
            for &ri in &row_insts {
                inst_claimed[ri.index()] = true;
            }
            for &(zv, _) in &zext_refs {
                absorbed_val_uses[zv.index()] += 1;
            }
            candidate_rows.push((
                MulAddRow {
                    trigger_inst: trigger_inst.0,
                    multiplier: best_mult,
                    steps: row_steps,
                    final_carry_i128,
                    final_carry_i64,
                },
                row_insts,
                zext_refs,
            ));
        }

        if candidate_rows.is_empty() {
            return;
        }

        let mut absorbed_b_uses: Vec<u32> = vec![0; self.body.values.len()];
        let mut zext_insts_to_check: Vec<(Value, Inst)> = Vec::new();
        for (row, row_insts, zext_refs) in &candidate_rows {
            for &ri in row_insts {
                if ri.0 == row.trigger_inst {
                    self.s.inst_flags[ri] &= !INST_ABSORBED;
                } else {
                    self.s.inst_flags[ri] |= INST_ABSORBED;
                }
            }
            for &(zv, zi) in zext_refs {
                if pos_of[zi.index()] != u32::MAX
                    && absorbed_val_uses[zv.index()] == self.use_count(zv)
                    && (self.s.inst_flags[zi] & INST_ABSORBED) == 0
                {
                    self.s.inst_flags[zi] |= INST_ABSORBED;
                    zext_insts_to_check.push((zv, zi));
                }
            }
            for rs in &row.steps {
                if rs.b_mem.is_some() {
                    absorbed_b_uses[rs.b_val.index()] += 1;
                }
            }
            self.s.muladd_rows.push(row.clone());
        }

        let mut b_zext_absorbed_uses: Vec<u32> = vec![0; self.body.values.len()];
        for &(_, zi) in &zext_insts_to_check {
            if let InstData::Cast { arg, .. } = self.body.insts[zi] {
                let ra = self.body.resolve(arg);
                b_zext_absorbed_uses[ra.index()] += 1;
            }
        }
        for (row, _, _) in &candidate_rows {
            for rs in &row.steps {
                if rs.b_mem.is_some()
                    && let ValueDef::Result(ld_inst, 0) = self.body.values[rs.b_val].def
                    && pos_of[ld_inst.index()] != u32::MAX
                    && b_zext_absorbed_uses[rs.b_val.index()] == self.use_count(rs.b_val)
                    && !candidate_rows.iter().any(|(r, _, _)| r.multiplier == rs.b_val)
                {
                    self.s.inst_flags[ld_inst] |= INST_ABSORBED;
                }
            }
        }
    }

    pub(crate) fn try_lower_muladd_row(&mut self, inst: Inst) -> Lowered<bool> {
        let Some(pos) = self.s.muladd_rows.iter().position(|r| r.trigger_inst == inst.0) else {
            return Ok(false);
        };
        let row = self.s.muladd_rows[pos].clone();
        let all_no_acc = row.steps.iter().all(|s| s.acc_val.is_none());
        let k = row.steps.len();

        let m_reg = self.get_one(row.multiplier)?;
        let mut b_ops: Vec<Result<(VReg, i32), VReg>> = Vec::with_capacity(k);
        for step in &row.steps {
            if let Some((addr, disp)) = step.b_mem {
                b_ops.push(Ok((self.get_one(addr)?, disp)));
            } else {
                b_ops.push(Err(self.get_one(step.b_val)?));
            }
        }

        if all_no_acc {
            self.push(MInst::Copy {
                class: RegClass::Int,
                dst: gpr_reg(Gpr::Rdx),
                src: virt(m_reg),
            });
            let mut prev_hi: Option<VReg> = None;
            for (j, step) in row.steps.iter().enumerate() {
                let lo = if j == 0 {
                    step.out_lo.map(|v| self.result_vals(v).one()).unwrap_or_else(|| self.int())
                } else {
                    self.int()
                };
                let hi = self.int();
                match b_ops[j] {
                    Ok((base, disp)) => self.push(MInst::MulxMem {
                        width: Width::W64,
                        dst_hi: virt(hi),
                        dst_lo: virt(lo),
                        src: Amode::Base {
                            base: virt(base),
                            index: None,
                            disp,
                        },
                    }),
                    Err(br) => self.push(MInst::Mulx {
                        width: Width::W64,
                        dst_hi: virt(hi),
                        dst_lo: virt(lo),
                        src: virt(br),
                    }),
                }
                if let Some(ph) = prev_hi {
                    let dst = step.out_lo.map(|v| self.result_vals(v).one()).unwrap_or_else(|| self.int());
                    self.copy(RegClass::Int, dst, ph);
                    self.push(MInst::Alu {
                        op: if j == 1 { AluOp::Add } else { AluOp::Adc },
                        width: Width::W64,
                        dst: virt(dst),
                        src: virt(lo),
                    });
                }
                prev_hi = Some(hi);
            }
            let carry_out = self.int();
            self.copy(RegClass::Int, carry_out, prev_hi.expect("row nonempty"));
            self.push(MInst::AluImm {
                op: AluOp::Adc,
                width: Width::W64,
                dst: virt(carry_out),
                imm: 0,
            });
            if let Some(c64) = row.final_carry_i64 {
                let dst = self.result_vals(c64).one();
                self.copy(RegClass::Int, dst, carry_out);
            }
            if let Some(c128) = row.final_carry_i128 {
                let (c_lo, c_hi) = self.result_vals(c128).two();
                self.copy(RegClass::Int, c_lo, carry_out);
                self.mov_imm(c_hi, 0);
            }
            return Ok(true);
        }

        let mut acc_regs: Vec<VReg> = Vec::with_capacity(k);
        for step in &row.steps {
            let av = step.acc_val.expect("muladd acc");
            let src_lo = if self.value_type(av) == Type::I128 {
                self.get_two(av)?.0
            } else {
                self.get_one(av)?
            };
            let dst = step.out_lo.map(|v| self.result_vals(v).one()).unwrap_or_else(|| self.int());
            self.copy(RegClass::Int, dst, src_lo);
            acc_regs.push(dst);
        }
        let flag_reg = match b_ops[0] {
            Ok((base, _)) => base,
            Err(br) => br,
        };
        self.push(MInst::Test {
            width: Width::W32,
            left: virt(flag_reg),
            right: virt(flag_reg),
        });
        self.push(MInst::Copy {
            class: RegClass::Int,
            dst: gpr_reg(Gpr::Rdx),
            src: virt(m_reg),
        });
        let mut last_hi: Option<VReg> = None;
        for (j, b_op) in b_ops.iter().enumerate() {
            let lo = self.int();
            let hi = self.int();
            match *b_op {
                Ok((base, disp)) => self.push(MInst::MulxMem {
                    width: Width::W64,
                    dst_hi: virt(hi),
                    dst_lo: virt(lo),
                    src: Amode::Base {
                        base: virt(base),
                        index: None,
                        disp,
                    },
                }),
                Err(br) => self.push(MInst::Mulx {
                    width: Width::W64,
                    dst_hi: virt(hi),
                    dst_lo: virt(lo),
                    src: virt(br),
                }),
            }
            self.push(MInst::Adcx {
                width: Width::W64,
                dst: virt(acc_regs[j]),
                src: virt(lo),
            });
            if j + 1 < k {
                self.push(MInst::Adox {
                    width: Width::W64,
                    dst: virt(acc_regs[j + 1]),
                    src: virt(hi),
                });
            } else {
                last_hi = Some(hi);
            }
        }
        let zero = self.int();
        self.push(MInst::MovImm {
            width: Width::W32,
            dst: virt(zero),
            imm: 0,
        });
        let carry_out = self.int();
        self.copy(RegClass::Int, carry_out, last_hi.expect("row nonempty"));
        self.push(MInst::Adox {
            width: Width::W64,
            dst: virt(carry_out),
            src: virt(zero),
        });
        self.push(MInst::Adcx {
            width: Width::W64,
            dst: virt(carry_out),
            src: virt(zero),
        });
        if let Some(c64) = row.final_carry_i64 {
            let dst = self.result_vals(c64).one();
            self.copy(RegClass::Int, dst, carry_out);
        }
        if let Some(c128) = row.final_carry_i128 {
            let (c_lo, c_hi) = self.result_vals(c128).two();
            self.copy(RegClass::Int, c_lo, carry_out);
            self.copy(RegClass::Int, c_hi, zero);
        }
        Ok(true)
    }

    pub(crate) fn detect_ifma_batches(&mut self, insts: &[Inst]) {
        use crate::inst::{EvexIfmaOp, EvexWidth};
        use crate::lower::{IfmaBatch, IfmaGroup, IfmaTerm};
        use nanorust_ir::ValueDef;
        const MASK52: u128 = (1u128 << 52) - 1;
        let body = self.body;

        let mut pos_map: std::collections::BTreeMap<u32, usize> = std::collections::BTreeMap::new();
        for (idx, &inst) in insts.iter().enumerate() {
            pos_map.insert(inst.0, idx);
        }

        let match_mask52 = |v: Value| -> Option<(Value, Inst)> {
            let rv = body.resolve(v);
            let ValueDef::Result(i, 0) = body.values[rv].def else {
                return None;
            };
            let InstData::Binary {
                op: BinaryOp::Band,
                args: [a, b],
            } = body.insts[i]
            else {
                return None;
            };
            if self.const_of(b) == Some(MASK52) {
                Some((body.resolve(a), i))
            } else if self.const_of(a) == Some(MASK52) {
                Some((body.resolve(b), i))
            } else {
                None
            }
        };

        let match_load64 = |v: Value| -> Option<(Value, i32, Inst, usize)> {
            let rv = body.resolve(v);
            let ValueDef::Result(i, 0) = body.values[rv].def else {
                return None;
            };
            let &pos = pos_map.get(&i.0)?;
            let InstData::Load {
                ty: Type::I64,
                flags,
                offset,
                addr,
            } = body.insts[i]
            else {
                return None;
            };
            if flags.volatile {
                return None;
            }
            Some((body.resolve(addr), offset, i, pos))
        };

        let match_prod52 = |v: Value| -> Option<(EvexIfmaOp, Value, Value, Vec<Inst>)> {
            let rv = body.resolve(v);
            let mut chain: Vec<Inst> = Vec::new();
            let (op, prod_v) = if let Some((inner, bi)) = match_mask52(rv) {
                chain.push(bi);
                let ValueDef::Result(ti, 0) = body.values[inner].def else {
                    return None;
                };
                if let InstData::Binary {
                    op: BinaryOp::Imul,
                    args: [ma, mb],
                } = body.insts[ti]
                    && body.value_type(inner) == Type::I64
                {
                    chain.push(ti);
                    let (a_raw, am_i) = match_mask52(ma)?;
                    let (b_raw, bm_i) = match_mask52(mb)?;
                    chain.push(am_i);
                    chain.push(bm_i);
                    if chain.iter().any(|ci| !pos_map.contains_key(&ci.0)) {
                        return None;
                    }
                    return Some((EvexIfmaOp::Vpmadd52luq, a_raw, b_raw, chain));
                }
                let InstData::Cast {
                    op: CastOp::Trunc,
                    to: Type::I64,
                    arg,
                } = body.insts[ti]
                else {
                    return None;
                };
                chain.push(ti);
                let rarg = body.resolve(arg);
                if let ValueDef::Result(si, 0) = body.values[rarg].def
                    && let InstData::Binary {
                        op: BinaryOp::Ushr,
                        args: [sa, sb],
                    } = body.insts[si]
                    && self.const_of(sb) == Some(52)
                {
                    chain.push(si);
                    (EvexIfmaOp::Vpmadd52huq, body.resolve(sa))
                } else {
                    (EvexIfmaOp::Vpmadd52luq, rarg)
                }
            } else {
                let ValueDef::Result(ti, 0) = body.values[rv].def else {
                    return None;
                };
                let InstData::Cast {
                    op: CastOp::Trunc,
                    to: Type::I64,
                    arg,
                } = body.insts[ti]
                else {
                    return None;
                };
                chain.push(ti);
                let rarg = body.resolve(arg);
                let ValueDef::Result(si, 0) = body.values[rarg].def else {
                    return None;
                };
                let InstData::Binary {
                    op: BinaryOp::Ushr,
                    args: [sa, sb],
                } = body.insts[si]
                else {
                    return None;
                };
                if self.const_of(sb) != Some(52) {
                    return None;
                }
                chain.push(si);
                (EvexIfmaOp::Vpmadd52huq, body.resolve(sa))
            };
            let ValueDef::Result(mi, 0) = body.values[prod_v].def else {
                return None;
            };
            let InstData::Binary {
                op: BinaryOp::Imul,
                args: [za, zb],
            } = body.insts[mi]
            else {
                return None;
            };
            chain.push(mi);
            let peel_zext = |z: Value, ch: &mut Vec<Inst>| -> Option<Value> {
                let rz = body.resolve(z);
                let ValueDef::Result(zi, 0) = body.values[rz].def else {
                    return None;
                };
                let InstData::Cast {
                    op: CastOp::Zext,
                    to: Type::I128,
                    arg,
                } = body.insts[zi]
                else {
                    return None;
                };
                if body.value_type(arg) != Type::I64 {
                    return None;
                }
                ch.push(zi);
                Some(body.resolve(arg))
            };
            let a52 = peel_zext(za, &mut chain)?;
            let b52 = peel_zext(zb, &mut chain)?;
            let (a_raw, am_i) = match_mask52(a52)?;
            let (b_raw, bm_i) = match_mask52(b52)?;
            chain.push(am_i);
            chain.push(bm_i);
            if chain.iter().any(|ci| !pos_map.contains_key(&ci.0)) {
                return None;
            }
            Some((op, a_raw, b_raw, chain))
        };

        type Load64 = (Value, i32, Inst, usize);
        type LaneTerm = (EvexIfmaOp, Load64, Load64);

        struct IfmaLane {
            store_inst: Inst,
            store_pos: usize,
            dst_addr: Value,
            dst_off: i32,
            acc: Option<Load64>,
            terms: Vec<LaneTerm>,
            chain: Vec<Inst>,
        }

        let mut lanes: Vec<IfmaLane> = Vec::new();
        for (pos, &inst) in insts.iter().enumerate() {
            if self.s.inst_flags[inst] != 0 {
                continue;
            }
            let InstData::Store {
                flags,
                offset: dst_off,
                args: [sv, dst_addr],
            } = body.insts[inst]
            else {
                continue;
            };
            if flags.volatile || body.value_type(sv) != Type::I64 {
                continue;
            }
            let mut acc: Option<Load64> = None;
            let mut terms: Vec<LaneTerm> = Vec::new();
            let mut chain: Vec<Inst> = Vec::new();
            let mut stack: Vec<Value> = vec![body.resolve(sv)];
            let mut ok = true;
            while let Some(cur) = stack.pop() {
                if terms.len() >= 16 {
                    ok = false;
                    break;
                }
                if let Some((op, a_raw, b_raw, ch)) = match_prod52(cur) {
                    let (Some(al), Some(bl)) = (match_load64(a_raw), match_load64(b_raw)) else {
                        ok = false;
                        break;
                    };
                    chain.extend(ch);
                    terms.push((op, al, bl));
                    continue;
                }
                if let ValueDef::Result(ai, 0) = body.values[cur].def
                    && pos_map.contains_key(&ai.0)
                    && let InstData::Binary {
                        op: BinaryOp::Iadd,
                        args: [x, y],
                    } = body.insts[ai]
                {
                    chain.push(ai);
                    stack.push(body.resolve(y));
                    stack.push(body.resolve(x));
                    continue;
                }
                if acc.is_none()
                    && let Some(ld) = match_load64(cur)
                {
                    acc = Some(ld);
                    continue;
                }
                ok = false;
                break;
            }
            if !ok || terms.is_empty() {
                continue;
            }
            lanes.push(IfmaLane {
                store_inst: inst,
                store_pos: pos,
                dst_addr: body.resolve(dst_addr),
                dst_off,
                acc,
                terms,
                chain,
            });
        }
        if lanes.len() < 2 {
            return;
        }
        let sig_params = &self.sig.params;
        let is_noalias_param = |v: Value| -> Option<u32> {
            if let ValueDef::Param(blk, idx) = body.values[body.resolve(v)].def
                && blk.0 == 0
                && sig_params
                    .get(idx as usize)
                    .is_some_and(|p| matches!(p.kind, nanorust_ir::ParamKind::NoAlias { .. }))
            {
                Some(idx)
            } else {
                None
            }
        };
        let stack_slot_of = |v: Value| -> Option<u32> {
            if let ValueDef::Result(i, 0) = body.values[body.resolve(v)].def
                && let InstData::StackAddr { slot, .. } = body.insts[i]
            {
                Some(slot.0)
            } else {
                None
            }
        };
        let range_disjoint = |a: Value, a_off: i32, a_len: i64, b: Value, b_off: i32, b_len: i64| -> bool {
            let ra = body.resolve(a);
            let rb = body.resolve(b);
            if ra == rb {
                let ao = i64::from(a_off);
                let bo = i64::from(b_off);
                return ao.checked_add(a_len).is_some_and(|e| e <= bo) || bo.checked_add(b_len).is_some_and(|e| e <= ao);
            }
            if let (Some(sa), Some(sb)) = (stack_slot_of(ra), stack_slot_of(rb)) {
                return sa != sb;
            }
            if (stack_slot_of(ra).is_some() && matches!(body.values[rb].def, ValueDef::Param(blk, _) if blk.0 == 0))
                || (stack_slot_of(rb).is_some() && matches!(body.values[ra].def, ValueDef::Param(blk, _) if blk.0 == 0))
            {
                return true;
            }
            if let (ValueDef::Param(ba, pa), ValueDef::Param(bb, pb)) = (body.values[ra].def, body.values[rb].def)
                && ba.0 == 0
                && bb.0 == 0
                && pa != pb
                && (is_noalias_param(ra).is_some() || is_noalias_param(rb).is_some())
            {
                return true;
            }
            false
        };

        struct CandBatch {
            slice: Vec<usize>,
            batch: IfmaBatch,
            min_load_pos: usize,
            max_load_pos: usize,
            min_store_pos: usize,
            max_store_pos: usize,
            w_lanes: usize,
        }

        let mut used = vec![false; lanes.len()];
        let mut cands: Vec<CandBatch> = Vec::new();
        let mut by_dst: std::collections::BTreeMap<(u32, usize), Vec<usize>> = std::collections::BTreeMap::new();
        for (idx, ln) in lanes.iter().enumerate() {
            by_dst.entry((ln.dst_addr.0, ln.terms.len())).or_default().push(idx);
        }
        for (_, mut idxs) in by_dst {
            idxs.sort_by_key(|&i| (lanes[i].dst_off, lanes[i].store_pos));
            for &(w_lanes, evex_w) in &[(8usize, EvexWidth::W512), (4usize, EvexWidth::W256), (2usize, EvexWidth::W128)] {
                let mut g = 0usize;
                while g + w_lanes <= idxs.len() {
                    let slice = &idxs[g..g + w_lanes];
                    if slice.iter().any(|&i| used[i]) {
                        g += 1;
                        continue;
                    }
                    let d0 = lanes[slice[0]].dst_off;
                    let dst_contig = slice
                        .iter()
                        .enumerate()
                        .all(|(k, &i)| lanes[i].dst_off == d0.wrapping_add((k as i32) * 8));
                    if !dst_contig {
                        g += 1;
                        continue;
                    }
                    let acc_src = if lanes[slice[0]].acc.is_none() {
                        if slice.iter().all(|&i| lanes[i].acc.is_none()) {
                            Some(None)
                        } else {
                            None
                        }
                    } else if let Some((ac0_addr, ac0_off, _, _)) = lanes[slice[0]].acc {
                        let ok_acc = slice.iter().enumerate().all(|(k, &i)| {
                            matches!(lanes[i].acc, Some((aa, ao, _, _)) if aa == ac0_addr && ao == ac0_off.wrapping_add((k as i32) * 8))
                        });
                        if ok_acc { Some(Some((ac0_addr, ac0_off))) } else { None }
                    } else {
                        None
                    };
                    let Some(acc_src) = acc_src else {
                        g += 1;
                        continue;
                    };
                    let n_terms = lanes[slice[0]].terms.len();
                    let mut batch_terms: Vec<IfmaTerm> = Vec::with_capacity(n_terms);
                    let mut terms_ok = true;
                    for ti in 0..n_terms {
                        let op0 = lanes[slice[0]].terms[ti].0;
                        if !slice.iter().all(|&i| lanes[i].terms[ti].0 == op0) {
                            terms_ok = false;
                            break;
                        }
                        let check_ab = |swap: bool| -> Option<(Value, i32, Value, i32)> {
                            let first = lanes[slice[0]].terms[ti];
                            let (a0_addr, a0_off, _, _) = if swap { first.2 } else { first.1 };
                            let (b0_addr, b0_off, _, _) = if swap { first.1 } else { first.2 };
                            for (k, &i) in slice.iter().enumerate() {
                                let t = lanes[i].terms[ti];
                                let (aa, ao, _, _) = if swap { t.2 } else { t.1 };
                                let (ba, bo, _, _) = if swap { t.1 } else { t.2 };
                                if aa != a0_addr || ao != a0_off.wrapping_add((k as i32) * 8) {
                                    return None;
                                }
                                if ba != b0_addr || bo != b0_off.wrapping_add((k as i32) * 8) {
                                    return None;
                                }
                            }
                            Some((a0_addr, a0_off, b0_addr, b0_off))
                        };
                        let Some((a_addr, a_off, b_addr, b_off)) = check_ab(false).or_else(|| check_ab(true)) else {
                            terms_ok = false;
                            break;
                        };
                        batch_terms.push(IfmaTerm {
                            op: op0,
                            a_addr,
                            a_off,
                            b_addr,
                            b_off,
                        });
                    }
                    if !terms_ok {
                        g += 1;
                        continue;
                    }
                    let mut min_load_pos = usize::MAX;
                    let mut max_load_pos = 0usize;
                    let mut min_store_pos = usize::MAX;
                    let mut max_store_pos = 0usize;
                    for &i in slice {
                        let ln = &lanes[i];
                        min_store_pos = min_store_pos.min(ln.store_pos);
                        max_store_pos = max_store_pos.max(ln.store_pos);
                        if let Some((_, _, _, ap)) = ln.acc {
                            min_load_pos = min_load_pos.min(ap);
                            max_load_pos = max_load_pos.max(ap);
                        }
                        for &(_, al, bl) in &ln.terms {
                            min_load_pos = min_load_pos.min(al.3).min(bl.3);
                            max_load_pos = max_load_pos.max(al.3).max(bl.3);
                        }
                    }
                    for &i in slice {
                        used[i] = true;
                    }
                    cands.push(CandBatch {
                        slice: slice.to_vec(),
                        batch: IfmaBatch {
                            width: evex_w,
                            dst_addr: lanes[slice[0]].dst_addr,
                            dst_off: d0,
                            acc_src,
                            terms: batch_terms,
                        },
                        min_load_pos,
                        max_load_pos,
                        min_store_pos,
                        max_store_pos,
                        w_lanes,
                    });
                    g += w_lanes;
                }
            }
        }
        if cands.is_empty() {
            return;
        }
        cands.sort_by_key(|c| (c.min_store_pos, c.max_store_pos));

        let is_barrier = |d: InstData| -> bool {
            matches!(
                d,
                InstData::Call { .. }
                    | InstData::TailCall { .. }
                    | InstData::Memcpy { .. }
                    | InstData::Memmove { .. }
                    | InstData::Memset { .. }
                    | InstData::Fence { .. }
                    | InstData::AtomicLoad { .. }
                    | InstData::AtomicStore { .. }
                    | InstData::AtomicRmw { .. }
                    | InstData::AtomicCas { .. }
            )
        };

        let mut absorb_candidates: std::collections::BTreeSet<u32> = std::collections::BTreeSet::new();
        let mut replaced_stores: std::collections::BTreeSet<u32> = std::collections::BTreeSet::new();
        let mut commit_group = |chosen: &[usize], cands: &[CandBatch]| {
            let max_p = chosen.iter().map(|&ci| cands[ci].max_store_pos).max().unwrap();
            let emit_at = insts[max_p];
            let mut batches = Vec::with_capacity(chosen.len());
            for &ci in chosen {
                let c = &cands[ci];
                for &li in &c.slice {
                    let ln = &lanes[li];
                    replaced_stores.insert(ln.store_inst.0);
                    if ln.store_inst != emit_at {
                        self.s.inst_flags[ln.store_inst] |= INST_ABSORBED;
                    }
                    for &chi in &ln.chain {
                        absorb_candidates.insert(chi.0);
                    }
                    if let Some((_, _, acc_i, _)) = ln.acc {
                        absorb_candidates.insert(acc_i.0);
                    }
                    for &(_, al, bl) in &ln.terms {
                        absorb_candidates.insert(al.2.0);
                        absorb_candidates.insert(bl.2.0);
                    }
                }
                batches.push(c.batch.clone());
            }
            self.s.ifma_batches.push(IfmaGroup { emit_at, batches });
        };

        let mut ci = 0usize;
        while ci < cands.len() {
            let mut end = ci;
            if cands[ci].max_load_pos < cands[ci].min_store_pos {
                let mut g_min_load = cands[ci].min_load_pos;
                let mut g_first_store = cands[ci].min_store_pos;
                let mut g_last_store = cands[ci].max_store_pos;
                let mut uniq_inputs: std::collections::BTreeSet<(u32, i32)> = std::collections::BTreeSet::new();
                let add_inputs = |b: &IfmaBatch, set: &mut std::collections::BTreeSet<(u32, i32)>| {
                    if let Some((aa, ao)) = b.acc_src {
                        set.insert((aa.0, ao));
                    }
                    for t in &b.terms {
                        set.insert((t.a_addr.0, t.a_off));
                        set.insert((t.b_addr.0, t.b_off));
                    }
                };
                add_inputs(&cands[ci].batch, &mut uniq_inputs);
                while end + 1 < cands.len() {
                    let nxt = &cands[end + 1];
                    if nxt.max_load_pos >= g_first_store || nxt.min_store_pos <= g_last_store {
                        break;
                    }
                    let mut test_inputs = uniq_inputs.clone();
                    add_inputs(&nxt.batch, &mut test_inputs);
                    if test_inputs.len() > 24 {
                        break;
                    }
                    g_min_load = g_min_load.min(nxt.min_load_pos);
                    g_first_store = g_first_store.min(nxt.min_store_pos);
                    g_last_store = g_last_store.max(nxt.max_store_pos);
                    uniq_inputs = test_inputs;
                    end += 1;
                }
                let mut group_store_pos: std::collections::BTreeSet<usize> = std::collections::BTreeSet::new();
                for c in &cands[ci..=end] {
                    for &li in &c.slice {
                        group_store_pos.insert(lanes[li].store_pos);
                    }
                }
                let mut group_clean = true;
                for p in (g_min_load + 1)..g_last_store {
                    if group_store_pos.contains(&p) {
                        continue;
                    }
                    let d = body.insts[insts[p]];
                    if matches!(d, InstData::Store { .. }) || is_barrier(d) {
                        group_clean = false;
                        break;
                    }
                }
                if group_clean {
                    let idxs: Vec<usize> = (ci..=end).collect();
                    commit_group(&idxs, &cands);
                    ci = end + 1;
                    continue;
                }
            }
            let c = &cands[ci];
            let batch_bytes = (c.w_lanes as i64) * 8;
            let mut group_stores: Vec<usize> = Vec::with_capacity(c.slice.len());
            for &li in &c.slice {
                group_stores.push(lanes[li].store_pos);
            }
            let min_p = c.min_load_pos.min(c.min_store_pos);
            let max_p = c.max_store_pos;
            let mut clean = true;
            for p in (min_p + 1)..max_p {
                if group_stores.contains(&p) {
                    continue;
                }
                let d = body.insts[insts[p]];
                match d {
                    InstData::Store {
                        flags,
                        offset: soff,
                        args: [sv, saddr],
                    } => {
                        let slen = i64::from(body.value_type(body.resolve(sv)).bytes());
                        let disj = !flags.volatile
                            && range_disjoint(saddr, soff, slen, c.batch.dst_addr, c.batch.dst_off, batch_bytes)
                            && c.batch
                                .acc_src
                                .is_none_or(|(aa, ao)| range_disjoint(saddr, soff, slen, aa, ao, batch_bytes))
                            && c.batch.terms.iter().all(|t| {
                                range_disjoint(saddr, soff, slen, t.a_addr, t.a_off, batch_bytes)
                                    && range_disjoint(saddr, soff, slen, t.b_addr, t.b_off, batch_bytes)
                            });
                        if !disj {
                            clean = false;
                            break;
                        }
                    }
                    _ if is_barrier(d) => {
                        clean = false;
                        break;
                    }
                    _ => {}
                }
            }
            if clean {
                commit_group(&[ci], &cands);
            }
            ci += 1;
        }
        if !replaced_stores.is_empty() {
            let mut dead_uses: std::collections::BTreeMap<u32, u32> = std::collections::BTreeMap::new();
            for &ci in insts.iter().rev() {
                if replaced_stores.contains(&ci.0) {
                    if let InstData::Store { args: [sv, _], .. } = body.insts[ci] {
                        *dead_uses.entry(body.resolve(sv).0).or_insert(0) += 1;
                    }
                    continue;
                }
                if !absorb_candidates.contains(&ci.0) {
                    continue;
                }
                let results = body.inst_results(ci);
                if results.len() != 1 {
                    continue;
                }
                let res = results[0];
                if dead_uses.get(&res.0).copied().unwrap_or(0) != self.use_count(res) {
                    continue;
                }
                self.s.inst_flags[ci] |= INST_ABSORBED;
                match body.insts[ci] {
                    InstData::Binary { args: [x, y], .. } => {
                        *dead_uses.entry(body.resolve(x).0).or_insert(0) += 1;
                        *dead_uses.entry(body.resolve(y).0).or_insert(0) += 1;
                    }
                    InstData::Cast { arg, .. } => {
                        *dead_uses.entry(body.resolve(arg).0).or_insert(0) += 1;
                    }
                    InstData::Load { addr, .. } => {
                        *dead_uses.entry(body.resolve(addr).0).or_insert(0) += 1;
                    }
                    _ => {}
                }
            }
        }
    }

    pub(crate) fn try_lower_ifma_batch(&mut self, inst: Inst) -> Lowered<bool> {
        use crate::inst::{EvexPackedOp, EvexWidth};
        let Some(pos) = self.s.ifma_batches.iter().position(|g| g.emit_at == inst) else {
            return Ok(false);
        };
        let group = self.s.ifma_batches[pos].clone();
        let emit_vec_load = |this: &mut Self, width: EvexWidth, addr: Value, off: i32| -> Lowered<VReg> {
            let r = this.float();
            let mem = this.amode(addr, off)?;
            match width {
                EvexWidth::W512 => this.push(MInst::EvexLoadZmm {
                    dst: virt(r),
                    src: mem,
                    fp: false,
                }),
                EvexWidth::W256 => this.push(MInst::VexLoadDquYmm { dst: virt(r), src: mem }),
                EvexWidth::W128 => this.push(MInst::VectorLoad { dst: virt(r), src: mem }),
            }
            Ok(r)
        };
        let emit_vec_store = |this: &mut Self, width: EvexWidth, reg: VReg, addr: Value, off: i32| -> Lowered<()> {
            let mem = this.amode(addr, off)?;
            match width {
                EvexWidth::W512 => this.push(MInst::EvexStoreZmm {
                    src: virt(reg),
                    dst: mem,
                    fp: false,
                }),
                EvexWidth::W256 => this.push(MInst::VexStoreDquYmm { src: virt(reg), dst: mem }),
                EvexWidth::W128 => this.push(MInst::VectorStore { src: virt(reg), dst: mem }),
            }
            Ok(())
        };

        let multi = group.batches.len() > 1;
        let mut uses: std::collections::BTreeMap<(u32, i32, u8), u32> = std::collections::BTreeMap::new();
        let wkey = |w: EvexWidth| match w {
            EvexWidth::W128 => 0u8,
            EvexWidth::W256 => 1u8,
            EvexWidth::W512 => 2u8,
        };
        for b in &group.batches {
            let wk = wkey(b.width);
            if let Some((aa, ao)) = b.acc_src {
                *uses.entry((self.body.resolve(aa).0, ao, wk)).or_insert(0) += 1;
            }
            for t in &b.terms {
                *uses.entry((self.body.resolve(t.a_addr).0, t.a_off, wk)).or_insert(0) += 1;
                *uses.entry((self.body.resolve(t.b_addr).0, t.b_off, wk)).or_insert(0) += 1;
            }
        }
        let mut cache: std::collections::BTreeMap<(u32, i32, u8), VReg> = std::collections::BTreeMap::new();
        for b in &group.batches {
            let wk = wkey(b.width);
            if multi && let Some((aa, ao)) = b.acc_src {
                let k = (self.body.resolve(aa).0, ao, wk);
                if let std::collections::btree_map::Entry::Vacant(e) = cache.entry(k) {
                    let r = emit_vec_load(self, b.width, aa, ao)?;
                    e.insert(r);
                }
            }
            for t in &b.terms {
                let ka = (self.body.resolve(t.a_addr).0, t.a_off, wk);
                if (multi || uses.get(&ka).copied().unwrap_or(0) >= 2)
                    && let std::collections::btree_map::Entry::Vacant(e) = cache.entry(ka)
                {
                    let r = emit_vec_load(self, b.width, t.a_addr, t.a_off)?;
                    e.insert(r);
                }
                let kb = (self.body.resolve(t.b_addr).0, t.b_off, wk);
                if (multi || uses.get(&kb).copied().unwrap_or(0) >= 2)
                    && let std::collections::btree_map::Entry::Vacant(e) = cache.entry(kb)
                {
                    let r = emit_vec_load(self, b.width, t.b_addr, t.b_off)?;
                    e.insert(r);
                }
            }
        }
        for b in &group.batches {
            let wk = wkey(b.width);
            let acc_reg = if let Some((acc_addr, acc_off)) = b.acc_src {
                let k = (self.body.resolve(acc_addr).0, acc_off, wk);
                if let Some(&pre) = cache.get(&k) {
                    if uses.get(&k).copied().unwrap_or(0) == 1 {
                        pre
                    } else {
                        let r = self.float();
                        self.copy(RegClass::Float, r, pre);
                        r
                    }
                } else {
                    emit_vec_load(self, b.width, acc_addr, acc_off)?
                }
            } else {
                let r = self.float();
                self.push(MInst::EvexPackedRR {
                    op: EvexPackedOp::Vpxord,
                    width: b.width,
                    dst: virt(r),
                    src1: virt(r),
                    src2: virt(r),
                });
                r
            };
            for t in &b.terms {
                let ka = (self.body.resolve(t.a_addr).0, t.a_off, wk);
                let kb = (self.body.resolve(t.b_addr).0, t.b_off, wk);
                let a_reg = if let Some(&r) = cache.get(&ka) {
                    r
                } else {
                    emit_vec_load(self, b.width, t.a_addr, t.a_off)?
                };
                if let Some(&b_reg) = cache.get(&kb) {
                    self.push(MInst::EvexIfma {
                        op: t.op,
                        width: b.width,
                        dst: virt(acc_reg),
                        src1: virt(a_reg),
                        src2: virt(b_reg),
                    });
                } else {
                    let b_mem = self.amode(t.b_addr, t.b_off)?;
                    self.push(MInst::EvexIfmaMem {
                        op: t.op,
                        width: b.width,
                        dst: virt(acc_reg),
                        src1: virt(a_reg),
                        src2: b_mem,
                    });
                }
            }
            emit_vec_store(self, b.width, acc_reg, b.dst_addr, b.dst_off)?;
        }
        Ok(true)
    }
}
