use crate::inst::{AluOp, BitCountOp, DoubleShiftOp, ShiftOp, SseOp, UnaryOp as XUnary};
use crate::lower::{Lower, Lowered, caller_saved};
use crate::minst::{CallTarget, LANDING_PAD_NONE, MInst, gpr_preg, gpr_reg, xmm_preg, xmm_reg};
use crate::regs::{Cond, Gpr, Precision, Width};
use nanorust_codegen::{PRegSet, Reg, RegClass, VReg};
use nanorust_ir::{BinaryOp, Inst, Type, UnaryOp, Value};

const INT_ARGS: [Gpr; 6] = [Gpr::Rdi, Gpr::Rsi, Gpr::Rdx, Gpr::Rcx, Gpr::R8, Gpr::R9];
const INT_RETS: [Gpr; 2] = [Gpr::Rax, Gpr::Rdx];

fn virt(reg: VReg) -> Reg {
    Reg::Virtual(reg)
}

impl Lower<'_> {
    pub fn call_extern(&mut self, name: &'static str, int_args: &[VReg], float_args: &[VReg], int_rets: &[VReg], float_rets: &[VReg]) {
        assert!(int_args.len() <= INT_ARGS.len());
        assert!(float_args.len() <= 8);
        assert!(int_rets.len() <= INT_RETS.len());
        assert!(float_rets.len() <= 2);
        let symbol = self.extern_symbol(name);
        let mut uses = PRegSet::EMPTY;
        for (index, arg) in int_args.iter().enumerate() {
            self.push(MInst::Copy {
                class: RegClass::Int,
                dst: gpr_reg(INT_ARGS[index]),
                src: virt(*arg),
            });
            uses.insert(gpr_preg(INT_ARGS[index]));
        }
        for (index, arg) in float_args.iter().enumerate() {
            self.push(MInst::Copy {
                class: RegClass::Float,
                dst: xmm_reg(index as u8),
                src: virt(*arg),
            });
            uses.insert(xmm_preg(index as u8));
        }
        let mut defs = PRegSet::EMPTY;
        for gpr in &INT_RETS[..int_rets.len()] {
            defs.insert(gpr_preg(*gpr));
        }
        for index in 0..float_rets.len() {
            defs.insert(xmm_preg(index as u8));
        }
        let target = if self.use_got_call_extern() {
            CallTarget::GotSymbol(symbol)
        } else {
            CallTarget::Symbol(symbol)
        };
        self.push(MInst::Call {
            target,
            uses,
            defs,
            clobbers: caller_saved(),
            landing_pad: LANDING_PAD_NONE,
        });
        for (index, ret) in int_rets.iter().enumerate() {
            self.push(MInst::Copy {
                class: RegClass::Int,
                dst: virt(*ret),
                src: gpr_reg(INT_RETS[index]),
            });
        }
        for (index, ret) in float_rets.iter().enumerate() {
            self.push(MInst::Copy {
                class: RegClass::Float,
                dst: virt(*ret),
                src: xmm_reg(index as u8),
            });
        }
    }

    pub fn pack_vector(&mut self, vals: crate::lower::Vals) -> VReg {
        if let crate::lower::Vals::One(reg) = vals
            && self.s.func.vreg_class(reg) == RegClass::Float
        {
            return reg;
        }
        let packed = self.float();
        match vals {
            crate::lower::Vals::One(reg) => {
                self.push(MInst::MovToXmm {
                    width: Width::W64,
                    dst: virt(packed),
                    src: virt(reg),
                });
            }
            crate::lower::Vals::Two(lo, hi) => {
                let high = self.float();
                self.push(MInst::MovToXmm {
                    width: Width::W64,
                    dst: virt(packed),
                    src: virt(lo),
                });
                self.push(MInst::MovToXmm {
                    width: Width::W64,
                    dst: virt(high),
                    src: virt(hi),
                });
                self.push(MInst::Punpcklqdq {
                    dst: virt(packed),
                    src: virt(high),
                });
            }
        }
        packed
    }

    pub fn unpack_vector(&mut self, packed: VReg, vals: crate::lower::Vals) {
        if let crate::lower::Vals::One(reg) = vals
            && self.s.func.vreg_class(reg) == RegClass::Float
        {
            self.copy(RegClass::Float, reg, packed);
            return;
        }
        match vals {
            crate::lower::Vals::One(reg) => {
                self.push(MInst::MovFromXmm {
                    width: Width::W64,
                    dst: virt(reg),
                    src: virt(packed),
                });
            }
            crate::lower::Vals::Two(lo, hi) => {
                let high = self.float();
                self.push(MInst::MovFromXmm {
                    width: Width::W64,
                    dst: virt(lo),
                    src: virt(packed),
                });
                self.copy(RegClass::Float, high, packed);
                self.push(MInst::Movhlps {
                    dst: virt(high),
                    src: virt(packed),
                });
                self.push(MInst::MovFromXmm {
                    width: Width::W64,
                    dst: virt(hi),
                    src: virt(high),
                });
            }
        }
    }

    fn mul_full(&mut self, a: VReg, b: VReg) -> (VReg, VReg) {
        let (lo, hi) = (self.int(), self.int());
        self.push(MInst::Copy {
            class: RegClass::Int,
            dst: gpr_reg(Gpr::Rax),
            src: virt(a),
        });
        self.push(MInst::MulDiv {
            op: XUnary::Mul,
            width: Width::W64,
            src: virt(b),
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
        (lo, hi)
    }

    pub fn mulhi_wide(&mut self, signed: bool, lo: VReg, hi: VReg, args: [Value; 2]) -> Lowered<()> {
        let (a0, a1) = self.get_two(args[0])?;
        let (b0, b1) = self.get_two(args[1])?;
        let (_, p00h) = self.mul_full(a0, b0);
        let (p01l, p01h) = self.mul_full(a0, b1);
        let (p10l, p10h) = self.mul_full(a1, b0);
        let (p11l, p11h) = self.mul_full(a1, b1);
        let zero = self.imm_reg(0);
        let carries = self.imm_reg(0);
        let middle = self.int();
        self.copy(RegClass::Int, middle, p00h);
        self.push(MInst::Alu {
            op: AluOp::Add,
            width: Width::W64,
            dst: virt(middle),
            src: virt(p01l),
        });
        self.push(MInst::Alu {
            op: AluOp::Adc,
            width: Width::W64,
            dst: virt(carries),
            src: virt(zero),
        });
        self.push(MInst::Alu {
            op: AluOp::Add,
            width: Width::W64,
            dst: virt(middle),
            src: virt(p10l),
        });
        self.push(MInst::Alu {
            op: AluOp::Adc,
            width: Width::W64,
            dst: virt(carries),
            src: virt(zero),
        });
        self.copy(RegClass::Int, lo, p11l);
        self.copy(RegClass::Int, hi, p11h);
        for part in [p01h, p10h, carries] {
            self.push(MInst::Alu {
                op: AluOp::Add,
                width: Width::W64,
                dst: virt(lo),
                src: virt(part),
            });
            self.push(MInst::Alu {
                op: AluOp::Adc,
                width: Width::W64,
                dst: virt(hi),
                src: virt(zero),
            });
        }
        if signed {
            for (sign_source, (other_lo, other_hi)) in [(a1, (b0, b1)), (b1, (a0, a1))] {
                let mask = self.int();
                self.copy(RegClass::Int, mask, sign_source);
                self.push(MInst::Shift {
                    op: ShiftOp::Sar,
                    width: Width::W64,
                    dst: virt(mask),
                    amount: 63,
                });
                let (t_lo, t_hi) = (self.int(), self.int());
                self.copy(RegClass::Int, t_lo, other_lo);
                self.copy(RegClass::Int, t_hi, other_hi);
                self.push(MInst::Alu {
                    op: AluOp::And,
                    width: Width::W64,
                    dst: virt(t_lo),
                    src: virt(mask),
                });
                self.push(MInst::Alu {
                    op: AluOp::And,
                    width: Width::W64,
                    dst: virt(t_hi),
                    src: virt(mask),
                });
                self.push(MInst::Alu {
                    op: AluOp::Sub,
                    width: Width::W64,
                    dst: virt(lo),
                    src: virt(t_lo),
                });
                self.push(MInst::Alu {
                    op: AluOp::Sbb,
                    width: Width::W64,
                    dst: virt(hi),
                    src: virt(t_hi),
                });
            }
        }
        Ok(())
    }

    fn cmpxchg16b(&mut self, amode: crate::minst::Amode, expected: (VReg, VReg), new: (VReg, VReg)) {
        self.push(MInst::Copy {
            class: RegClass::Int,
            dst: gpr_reg(Gpr::Rax),
            src: virt(expected.0),
        });
        self.push(MInst::Copy {
            class: RegClass::Int,
            dst: gpr_reg(Gpr::Rdx),
            src: virt(expected.1),
        });
        self.push(MInst::Copy {
            class: RegClass::Int,
            dst: gpr_reg(Gpr::Rbx),
            src: virt(new.0),
        });
        self.push(MInst::Copy {
            class: RegClass::Int,
            dst: gpr_reg(Gpr::Rcx),
            src: virt(new.1),
        });
        self.push(MInst::LockCmpxchg16b { dst: amode });
        self.push(MInst::Copy {
            class: RegClass::Int,
            dst: virt(expected.0),
            src: gpr_reg(Gpr::Rax),
        });
        self.push(MInst::Copy {
            class: RegClass::Int,
            dst: virt(expected.1),
            src: gpr_reg(Gpr::Rdx),
        });
    }

    pub fn atomic_cas_wide(&mut self, inst: Inst, args: [Value; 3]) -> Lowered<()> {
        let (expected_lo, expected_hi) = self.get_two(args[1])?;
        let new = self.get_two(args[2])?;
        let amode = self.amode(args[0], 0)?;
        let (lo, hi) = self.result(inst, 0).two();
        let flag = self.result(inst, 1).one();
        self.copy(RegClass::Int, lo, expected_lo);
        self.copy(RegClass::Int, hi, expected_hi);
        self.cmpxchg16b(amode, (lo, hi), new);
        self.push(MInst::Setcc {
            cond: Cond::E,
            dst: virt(flag),
        });
        Ok(())
    }

    pub fn atomic_load_wide(&mut self, inst: Inst, addr: Value) -> Lowered<()> {
        let amode = self.amode(addr, 0)?;
        let (lo, hi) = self.result(inst, 0).two();
        let (zero_lo, zero_hi) = (self.imm_reg(0), self.imm_reg(0));
        self.mov_imm(lo, 0);
        self.mov_imm(hi, 0);
        self.cmpxchg16b(amode, (lo, hi), (zero_lo, zero_hi));
        Ok(())
    }

    fn wide_loop<F: FnMut(&mut Self, (VReg, VReg)) -> (VReg, VReg)>(
        &mut self,
        amode: crate::minst::Amode,
        old: (VReg, VReg),
        mut compute: F,
    ) {
        self.mov_imm(old.0, 0);
        self.mov_imm(old.1, 0);
        let head = self.new_block_id();
        let done = self.new_block_id();
        self.s.func.edge(head, &[]);
        self.push(MInst::Jmp { target: head });
        self.end();
        self.begin(head, &[]);
        let new = compute(self, old);
        self.cmpxchg16b(amode, old, new);
        self.s.func.edge(head, &[]);
        self.s.func.edge(done, &[]);
        self.push(MInst::Jcc {
            cond: Cond::Ne,
            taken: head,
            not_taken: done,
        });
        self.end();
        self.begin(done, &[]);
    }

    pub fn atomic_store_wide(&mut self, args: [Value; 2]) -> Lowered<()> {
        let value = self.get_two(args[0])?;
        let amode = self.amode(args[1], 0)?;
        let old = (self.int(), self.int());
        self.wide_loop(amode, old, |_, _| value);
        Ok(())
    }

    pub fn atomic_rmw_wide(&mut self, inst: Inst, op: nanorust_ir::RmwOp, args: [Value; 2]) -> Lowered<()> {
        use nanorust_ir::RmwOp;
        let value = self.get_two(args[1])?;
        let amode = self.amode(args[0], 0)?;
        let old = (self.int(), self.int());
        self.wide_loop(amode, old, |this, old| {
            let (lo, hi) = (this.int(), this.int());
            this.copy(RegClass::Int, lo, old.0);
            this.copy(RegClass::Int, hi, old.1);
            let pair = |this: &mut Self, low: AluOp, high: AluOp| {
                this.push(MInst::Alu {
                    op: low,
                    width: Width::W64,
                    dst: virt(lo),
                    src: virt(value.0),
                });
                this.push(MInst::Alu {
                    op: high,
                    width: Width::W64,
                    dst: virt(hi),
                    src: virt(value.1),
                });
            };
            match op {
                RmwOp::Xchg => {
                    this.copy(RegClass::Int, lo, value.0);
                    this.copy(RegClass::Int, hi, value.1);
                }
                RmwOp::Add => pair(this, AluOp::Add, AluOp::Adc),
                RmwOp::Sub => pair(this, AluOp::Sub, AluOp::Sbb),
                RmwOp::And | RmwOp::Nand => {
                    pair(this, AluOp::And, AluOp::And);
                    if op == RmwOp::Nand {
                        this.push(MInst::Unary {
                            op: XUnary::Not,
                            width: Width::W64,
                            dst: virt(lo),
                        });
                        this.push(MInst::Unary {
                            op: XUnary::Not,
                            width: Width::W64,
                            dst: virt(hi),
                        });
                    }
                }
                RmwOp::Or => pair(this, AluOp::Or, AluOp::Or),
                RmwOp::Xor => pair(this, AluOp::Xor, AluOp::Xor),
                RmwOp::Smax | RmwOp::Smin | RmwOp::Umax | RmwOp::Umin => {
                    let scratch = this.int();
                    this.copy(RegClass::Int, scratch, old.1);
                    this.push(MInst::Alu {
                        op: AluOp::Cmp,
                        width: Width::W64,
                        dst: virt(old.0),
                        src: virt(value.0),
                    });
                    this.push(MInst::Alu {
                        op: AluOp::Sbb,
                        width: Width::W64,
                        dst: virt(scratch),
                        src: virt(value.1),
                    });
                    let cond = match op {
                        RmwOp::Smax => Cond::L,
                        RmwOp::Smin => Cond::Ge,
                        RmwOp::Umax => Cond::B,
                        _ => Cond::Ae,
                    };
                    this.push(MInst::Cmov {
                        cond,
                        width: Width::W64,
                        dst: virt(lo),
                        src: virt(value.0),
                    });
                    this.push(MInst::Cmov {
                        cond,
                        width: Width::W64,
                        dst: virt(hi),
                        src: virt(value.1),
                    });
                }
            }
            (lo, hi)
        });
        let (dst_lo, dst_hi) = self.result(inst, 0).two();
        self.copy(RegClass::Int, dst_lo, old.0);
        self.copy(RegClass::Int, dst_hi, old.1);
        Ok(())
    }

    pub fn lower_wide_divide(&mut self, op: BinaryOp, lo: VReg, hi: VReg, args: [Value; 2]) -> Lowered<()> {
        let (left_lo, left_hi) = self.get_two(args[0])?;
        let (right_lo, right_hi) = self.get_two(args[1])?;
        let name = match op {
            BinaryOp::Udiv => "__udivti3",
            BinaryOp::Sdiv => "__divti3",
            BinaryOp::Urem => "__umodti3",
            _ => "__modti3",
        };
        self.call_extern(name, &[left_lo, left_hi, right_lo, right_hi], &[], &[lo, hi], &[]);
        Ok(())
    }

    pub fn lower_float_libcall(&mut self, inst: Inst, op_name: &'static str, ty: Type, args: &[Value]) -> Lowered<()> {
        assert!(args.len() <= 8);
        let mut regs = [VReg(0); 8];
        for (slot, arg) in regs.iter_mut().zip(args.iter()) {
            *slot = self.get_one(*arg)?;
        }
        let dst = self.result(inst, 0).one();
        assert!(ty.is_float());
        self.call_extern(op_name, &[], &regs[..args.len()], &[], &[dst]);
        Ok(())
    }

    pub fn float_libcall_name(op: UnaryOp, ty: Type) -> &'static str {
        let single = ty == Type::F32;
        match (op, single) {
            (UnaryOp::Floor, false) => "floor",
            (UnaryOp::Floor, true) => "floorf",
            (UnaryOp::Ceil, false) => "ceil",
            (UnaryOp::Ceil, true) => "ceilf",
            (UnaryOp::Ftrunc, false) => "trunc",
            (UnaryOp::Ftrunc, true) => "truncf",
            (UnaryOp::Nearest, false) => "roundeven",
            (UnaryOp::Nearest, true) => "roundevenf",
            _ => unreachable!("only rounding operations call libm"),
        }
    }

    pub fn wide_to_float(&mut self, signed: bool, to: Type, dst: VReg, src: Value) -> Lowered<()> {
        let (lo, hi) = self.get_two(src)?;
        let name = match (signed, to) {
            (true, Type::F64) => "__floattidf",
            (true, _) => "__floattisf",
            (false, Type::F64) => "__floatuntidf",
            (false, _) => "__floatuntisf",
        };
        self.call_extern(name, &[lo, hi], &[], &[], &[dst]);
        Ok(())
    }

    pub fn float_to_wide(&mut self, signed: bool, from: Type, lo: VReg, hi: VReg, src: Value) -> Lowered<()> {
        let raw = self.get_one(src)?;
        let value = if from == Type::F32 {
            let wide = self.float();
            self.push(MInst::CvtFloatToFloat {
                from: Precision::F32,
                dst: virt(wide),
                src: virt(raw),
            });
            wide
        } else {
            raw
        };
        let (low_bound, high_bound, limit) = if signed {
            (-(2f64.powi(127)), f64::from_bits(2f64.powi(127).to_bits() - 1), 2f64.powi(127))
        } else {
            (0.0, f64::from_bits(2f64.powi(128).to_bits() - 1), 2f64.powi(128))
        };
        let low = self.float_const(Type::F64, low_bound.to_bits());
        let high = self.float_const(Type::F64, high_bound.to_bits());
        let clamped = self.float();
        self.copy(RegClass::Float, clamped, value);
        self.push(MInst::Sse {
            op: SseOp::Max,
            precision: Precision::F64,
            dst: virt(clamped),
            src: virt(low),
        });
        self.push(MInst::Sse {
            op: SseOp::Min,
            precision: Precision::F64,
            dst: virt(clamped),
            src: virt(high),
        });
        let name = if signed { "__fixdfti" } else { "__fixunsdfti" };
        self.call_extern(name, &[], &[clamped], &[lo, hi], &[]);
        let limit = self.float_const(Type::F64, limit.to_bits());
        let zero = self.imm_reg(0);
        let (max_lo, max_hi) = if signed {
            (self.imm_reg(-1), self.imm_reg(i64::MAX))
        } else {
            (self.imm_reg(-1), self.imm_reg(-1))
        };
        self.push(MInst::Ucomi {
            precision: Precision::F64,
            left: virt(value),
            right: virt(limit),
        });
        self.push(MInst::Cmov {
            cond: Cond::Ae,
            width: Width::W64,
            dst: virt(lo),
            src: virt(max_lo),
        });
        self.push(MInst::Cmov {
            cond: Cond::Ae,
            width: Width::W64,
            dst: virt(hi),
            src: virt(max_hi),
        });
        self.push(MInst::Ucomi {
            precision: Precision::F64,
            left: virt(value),
            right: virt(value),
        });
        self.push(MInst::Cmov {
            cond: Cond::P,
            width: Width::W64,
            dst: virt(lo),
            src: virt(zero),
        });
        self.push(MInst::Cmov {
            cond: Cond::P,
            width: Width::W64,
            dst: virt(hi),
            src: virt(zero),
        });
        Ok(())
    }

    pub fn umul_overflow_wide(&mut self, lo: VReg, hi: VReg, flag: VReg, args: [Value; 2]) -> Lowered<()> {
        let (a_lo, a_hi) = self.get_two(args[0])?;
        let (b_lo, b_hi) = self.get_two(args[1])?;
        self.umul_overflow_regs(lo, hi, flag, a_lo, a_hi, b_lo, b_hi);
        Ok(())
    }

    #[allow(clippy::too_many_arguments)]
    fn umul_overflow_regs(&mut self, lo: VReg, hi: VReg, flag: VReg, a_lo: VReg, a_hi: VReg, b_lo: VReg, b_hi: VReg) {
        let rax = gpr_reg(Gpr::Rax);
        let rdx = gpr_reg(Gpr::Rdx);
        let cross_a = self.int();
        let cross_b = self.int();
        let parts = [self.int(), self.int(), self.int(), self.int()];
        let both = self.int();
        let other = self.int();
        self.push(MInst::Test {
            width: Width::W64,
            left: virt(a_hi),
            right: virt(a_hi),
        });
        self.push(MInst::Setcc {
            cond: Cond::Ne,
            dst: virt(both),
        });
        self.push(MInst::Test {
            width: Width::W64,
            left: virt(b_hi),
            right: virt(b_hi),
        });
        self.push(MInst::Setcc {
            cond: Cond::Ne,
            dst: virt(other),
        });
        self.push(MInst::Alu {
            op: AluOp::And,
            width: Width::W32,
            dst: virt(both),
            src: virt(other),
        });
        self.push(MInst::Copy {
            class: RegClass::Int,
            dst: rax,
            src: virt(a_hi),
        });
        self.push(MInst::MulDiv {
            op: XUnary::Mul,
            width: Width::W64,
            src: virt(b_lo),
        });
        self.push(MInst::Setcc {
            cond: Cond::O,
            dst: virt(parts[0]),
        });
        self.push(MInst::Copy {
            class: RegClass::Int,
            dst: virt(cross_a),
            src: rax,
        });
        self.push(MInst::Copy {
            class: RegClass::Int,
            dst: rax,
            src: virt(b_hi),
        });
        self.push(MInst::MulDiv {
            op: XUnary::Mul,
            width: Width::W64,
            src: virt(a_lo),
        });
        self.push(MInst::Setcc {
            cond: Cond::O,
            dst: virt(parts[1]),
        });
        self.push(MInst::Copy {
            class: RegClass::Int,
            dst: virt(cross_b),
            src: rax,
        });
        self.push(MInst::Alu {
            op: AluOp::Add,
            width: Width::W64,
            dst: virt(cross_a),
            src: virt(cross_b),
        });
        self.push(MInst::Setcc {
            cond: Cond::B,
            dst: virt(parts[2]),
        });
        self.push(MInst::Copy {
            class: RegClass::Int,
            dst: rax,
            src: virt(a_lo),
        });
        self.push(MInst::MulDiv {
            op: XUnary::Mul,
            width: Width::W64,
            src: virt(b_lo),
        });
        self.push(MInst::Copy {
            class: RegClass::Int,
            dst: virt(lo),
            src: rax,
        });
        self.push(MInst::Copy {
            class: RegClass::Int,
            dst: virt(hi),
            src: rdx,
        });
        self.push(MInst::Alu {
            op: AluOp::Add,
            width: Width::W64,
            dst: virt(hi),
            src: virt(cross_a),
        });
        self.push(MInst::Setcc {
            cond: Cond::B,
            dst: virt(parts[3]),
        });
        self.copy(RegClass::Int, flag, both);
        for part in parts {
            self.push(MInst::Alu {
                op: AluOp::Or,
                width: Width::W32,
                dst: virt(flag),
                src: virt(part),
            });
        }
        self.push(MInst::AluImm {
            op: AluOp::And,
            width: Width::W32,
            dst: virt(flag),
            imm: 1,
        });
    }

    fn magnitude(&mut self, lo: VReg, hi: VReg) -> (VReg, VReg, VReg) {
        let sign = self.int();
        self.copy(RegClass::Int, sign, hi);
        self.push(MInst::Shift {
            op: ShiftOp::Sar,
            width: Width::W64,
            dst: virt(sign),
            amount: 63,
        });
        let (out_lo, out_hi) = (self.int(), self.int());
        self.copy(RegClass::Int, out_lo, lo);
        self.copy(RegClass::Int, out_hi, hi);
        self.push(MInst::Alu {
            op: AluOp::Xor,
            width: Width::W64,
            dst: virt(out_lo),
            src: virt(sign),
        });
        self.push(MInst::Alu {
            op: AluOp::Xor,
            width: Width::W64,
            dst: virt(out_hi),
            src: virt(sign),
        });
        self.push(MInst::Alu {
            op: AluOp::Sub,
            width: Width::W64,
            dst: virt(out_lo),
            src: virt(sign),
        });
        self.push(MInst::Alu {
            op: AluOp::Sbb,
            width: Width::W64,
            dst: virt(out_hi),
            src: virt(sign),
        });
        (out_lo, out_hi, sign)
    }

    pub fn smul_overflow_wide(&mut self, lo: VReg, hi: VReg, flag: VReg, args: [Value; 2]) -> Lowered<()> {
        let (a_lo, a_hi) = self.get_two(args[0])?;
        let (b_lo, b_hi) = self.get_two(args[1])?;
        let (abs_a_lo, abs_a_hi, sign_a) = self.magnitude(a_lo, a_hi);
        let (abs_b_lo, abs_b_hi, sign_b) = self.magnitude(b_lo, b_hi);
        let (product_lo, product_hi, unsigned_flag) = (self.int(), self.int(), self.int());
        self.umul_overflow_regs(product_lo, product_hi, unsigned_flag, abs_a_lo, abs_a_hi, abs_b_lo, abs_b_hi);
        let sign = self.int();
        self.copy(RegClass::Int, sign, sign_a);
        self.push(MInst::Alu {
            op: AluOp::Xor,
            width: Width::W64,
            dst: virt(sign),
            src: virt(sign_b),
        });
        let nonzero = self.int();
        let merged = self.int();
        self.copy(RegClass::Int, merged, product_lo);
        self.push(MInst::Alu {
            op: AluOp::Or,
            width: Width::W64,
            dst: virt(merged),
            src: virt(product_hi),
        });
        self.push(MInst::Setcc {
            cond: Cond::Ne,
            dst: virt(nonzero),
        });
        self.copy(RegClass::Int, lo, product_lo);
        self.copy(RegClass::Int, hi, product_hi);
        self.push(MInst::Alu {
            op: AluOp::Xor,
            width: Width::W64,
            dst: virt(lo),
            src: virt(sign),
        });
        self.push(MInst::Alu {
            op: AluOp::Xor,
            width: Width::W64,
            dst: virt(hi),
            src: virt(sign),
        });
        self.push(MInst::Alu {
            op: AluOp::Sub,
            width: Width::W64,
            dst: virt(lo),
            src: virt(sign),
        });
        self.push(MInst::Alu {
            op: AluOp::Sbb,
            width: Width::W64,
            dst: virt(hi),
            src: virt(sign),
        });
        let mismatch = self.int();
        self.copy(RegClass::Int, mismatch, hi);
        self.push(MInst::Alu {
            op: AluOp::Xor,
            width: Width::W64,
            dst: virt(mismatch),
            src: virt(sign),
        });
        self.push(MInst::Shift {
            op: ShiftOp::Shr,
            width: Width::W64,
            dst: virt(mismatch),
            amount: 63,
        });
        self.push(MInst::Alu {
            op: AluOp::And,
            width: Width::W32,
            dst: virt(mismatch),
            src: virt(nonzero),
        });
        self.copy(RegClass::Int, flag, unsigned_flag);
        self.push(MInst::Alu {
            op: AluOp::Or,
            width: Width::W32,
            dst: virt(flag),
            src: virt(mismatch),
        });
        Ok(())
    }

    pub fn count_wide(&mut self, op: UnaryOp, lo: VReg, hi: VReg, src_lo: VReg, src_hi: VReg) {
        let low = self.int();
        let high = self.int();
        let fallback = self.imm_reg(127);
        match op {
            UnaryOp::Clz => {
                self.push(MInst::BitScan {
                    op: BitCountOp::Bsr,
                    width: Width::W64,
                    dst: virt(low),
                    src: virt(src_lo),
                });
                self.push(MInst::Cmov {
                    cond: Cond::E,
                    width: Width::W64,
                    dst: virt(low),
                    src: virt(fallback),
                });
                self.push(MInst::AluImm {
                    op: AluOp::Xor,
                    width: Width::W64,
                    dst: virt(low),
                    imm: 63,
                });
                self.push(MInst::AluImm {
                    op: AluOp::Add,
                    width: Width::W64,
                    dst: virt(low),
                    imm: 64,
                });
                self.push(MInst::BitScan {
                    op: BitCountOp::Bsr,
                    width: Width::W64,
                    dst: virt(high),
                    src: virt(src_hi),
                });
                self.push(MInst::AluImm {
                    op: AluOp::Xor,
                    width: Width::W64,
                    dst: virt(high),
                    imm: 63,
                });
                self.push(MInst::Test {
                    width: Width::W64,
                    left: virt(src_hi),
                    right: virt(src_hi),
                });
                self.push(MInst::Cmov {
                    cond: Cond::E,
                    width: Width::W64,
                    dst: virt(high),
                    src: virt(low),
                });
            }
            _ => {
                self.push(MInst::BitScan {
                    op: BitCountOp::Bsf,
                    width: Width::W64,
                    dst: virt(high),
                    src: virt(src_hi),
                });
                let wide = self.imm_reg(64);
                self.push(MInst::Cmov {
                    cond: Cond::E,
                    width: Width::W64,
                    dst: virt(high),
                    src: virt(wide),
                });
                self.push(MInst::AluImm {
                    op: AluOp::Add,
                    width: Width::W64,
                    dst: virt(high),
                    imm: 64,
                });
                self.push(MInst::BitScan {
                    op: BitCountOp::Bsf,
                    width: Width::W64,
                    dst: virt(low),
                    src: virt(src_lo),
                });
                self.push(MInst::Test {
                    width: Width::W64,
                    left: virt(src_lo),
                    right: virt(src_lo),
                });
                self.push(MInst::Cmov {
                    cond: Cond::E,
                    width: Width::W64,
                    dst: virt(low),
                    src: virt(high),
                });
                let _ = fallback;
                self.copy(RegClass::Int, high, low);
            }
        }
        self.copy(RegClass::Int, lo, high);
        self.mov_imm(hi, 0);
    }

    pub fn shift_wide_rcx(&mut self, op: BinaryOp, lo: VReg, hi: VReg, src_lo: VReg, src_hi: VReg) {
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
        self.copy(RegClass::Int, lo, src_lo);
        self.copy(RegClass::Int, hi, src_hi);
        let rcx = gpr_reg(Gpr::Rcx);
        if op == BinaryOp::Ishl {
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
        } else {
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

    pub fn rotate_wide(&mut self, op: BinaryOp, lo: VReg, hi: VReg, value: Value, amount: Value) -> Lowered<()> {
        let (src_lo, src_hi) = self.get_two(value)?;
        let amount_ty = self.value_type(amount);
        let raw = if amount_ty == Type::I128 {
            self.get_two(amount)?.0
        } else {
            self.get_one(amount)?
        };
        let first = self.int();
        self.copy(RegClass::Int, first, raw);
        self.push(MInst::AluImm {
            op: AluOp::And,
            width: Width::W32,
            dst: virt(first),
            imm: 127,
        });
        let second = self.imm_reg(128);
        self.push(MInst::Alu {
            op: AluOp::Sub,
            width: Width::W32,
            dst: virt(second),
            src: virt(first),
        });
        self.push(MInst::AluImm {
            op: AluOp::And,
            width: Width::W32,
            dst: virt(second),
            imm: 127,
        });
        let (first_op, second_op) = if op == BinaryOp::Rotl {
            (BinaryOp::Ishl, BinaryOp::Ushr)
        } else {
            (BinaryOp::Ushr, BinaryOp::Ishl)
        };
        let (a_lo, a_hi, b_lo, b_hi) = (self.int(), self.int(), self.int(), self.int());
        self.push(MInst::Copy {
            class: RegClass::Int,
            dst: gpr_reg(Gpr::Rcx),
            src: virt(first),
        });
        self.shift_wide_rcx(first_op, a_lo, a_hi, src_lo, src_hi);
        self.push(MInst::Copy {
            class: RegClass::Int,
            dst: gpr_reg(Gpr::Rcx),
            src: virt(second),
        });
        self.shift_wide_rcx(second_op, b_lo, b_hi, src_lo, src_hi);
        self.copy(RegClass::Int, lo, a_lo);
        self.copy(RegClass::Int, hi, a_hi);
        self.push(MInst::Alu {
            op: AluOp::Or,
            width: Width::W64,
            dst: virt(lo),
            src: virt(b_lo),
        });
        self.push(MInst::Alu {
            op: AluOp::Or,
            width: Width::W64,
            dst: virt(hi),
            src: virt(b_hi),
        });
        Ok(())
    }

    pub fn lower_tls_addr(&mut self, inst: Inst, data: nanorust_ir::DataId) -> Lowered<()> {
        let symbol = self.data_symbol(data);
        let get_addr = self.extern_symbol("__tls_get_addr");
        let dst = self.result(inst, 0).one();
        self.push(MInst::TlsGetAddr {
            symbol,
            get_addr,
            clobbers: caller_saved(),
        });
        self.push(MInst::Copy {
            class: RegClass::Int,
            dst: virt(dst),
            src: gpr_reg(Gpr::Rax),
        });
        Ok(())
    }
}
