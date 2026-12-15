use crate::inst::{AluOp, FloatPredicate, LogicOp, ShiftOp, SseOp};
use crate::lower::{Lower, Lowered, int_width, precision, unsupported};
use crate::minst::MInst;
use crate::regs::{Cond, Precision, Width};
use nanorust_codegen::{Reg, RegClass, VReg};
use nanorust_ir::{BinaryOp, CastOp, FloatCC, Inst, Type, UnaryOp, Value};

fn virt(reg: VReg) -> Reg {
    Reg::Virtual(reg)
}

fn sign_mask(ty: Type) -> i64 {
    if ty == Type::F32 { 0x8000_0000 } else { i64::MIN }
}

impl Lower<'_> {
    pub fn float_const(&mut self, ty: Type, bits: u64) -> VReg {
        let dst = self.float();
        if bits == 0 {
            self.push(MInst::FloatZero { dst: Reg::Virtual(dst) });
            return dst;
        }
        let tmp = self.imm_reg(bits as i64);
        self.push(MInst::MovToXmm {
            width: int_width(ty),
            dst: virt(dst),
            src: virt(tmp),
        });
        dst
    }

    fn f64_const(&mut self, value: f64) -> VReg {
        self.float_const(Type::F64, value.to_bits())
    }

    pub fn lower_unary_float(&mut self, inst: Inst, op: UnaryOp, arg: Value) -> Lowered<()> {
        let ty = self.value_type(arg);
        let precision = precision(ty);
        let src = self.get_one(arg)?;
        let dst = self.result(inst, 0).one();
        match op {
            UnaryOp::Fneg | UnaryOp::Fabs => {
                let mask_bits = if op == UnaryOp::Fneg {
                    sign_mask(ty)
                } else {
                    !sign_mask(ty) & if ty == Type::F32 { 0xffff_ffff } else { -1 }
                };
                let mask = self.float_const(ty, mask_bits as u64);
                self.copy(RegClass::Float, dst, src);
                let logic = if op == UnaryOp::Fneg { LogicOp::Xor } else { LogicOp::And };
                self.push(MInst::Logic {
                    op: logic,
                    precision: Precision::F32,
                    dst: virt(dst),
                    src: virt(mask),
                });
            }
            UnaryOp::Sqrt => {
                self.copy(RegClass::Float, dst, src);
                self.push(MInst::Sse {
                    op: SseOp::Sqrt,
                    precision,
                    dst: virt(dst),
                    src: virt(src),
                });
            }
            UnaryOp::Floor | UnaryOp::Ceil | UnaryOp::Ftrunc | UnaryOp::Nearest => {
                if self.features & nanorust_ir::features::SSE41 != 0 {
                    let mode = match op {
                        UnaryOp::Nearest => 0x08,
                        UnaryOp::Floor => 0x09,
                        UnaryOp::Ceil => 0x0a,
                        UnaryOp::Ftrunc => 0x0b,
                        _ => unreachable!(),
                    };
                    self.push(MInst::FloatRound {
                        precision,
                        dst: virt(dst),
                        src: virt(src),
                        mode,
                    });
                    return Ok(());
                }
                let name = Lower::float_libcall_name(op, ty);
                self.call_extern(name, &[], &[src], &[], &[dst]);
            }
            other => return unsupported(format!("float {other}")),
        }
        Ok(())
    }

    pub fn lower_binary_float(&mut self, inst: Inst, op: BinaryOp, args: [Value; 2]) -> Lowered<()> {
        let ty = self.value_type(args[0]);
        let precision = precision(ty);
        let dst = self.result(inst, 0).one();
        if matches!(op, BinaryOp::Fadd | BinaryOp::Fsub | BinaryOp::Fmul | BinaryOp::Fdiv) {
            let sse = match op {
                BinaryOp::Fadd => SseOp::Add,
                BinaryOp::Fsub => SseOp::Sub,
                BinaryOp::Fmul => SseOp::Mul,
                _ => SseOp::Div,
            };
            if let Some((offset, addr)) = self.folded_load_of(args[1]) {
                let left = self.get_one(args[0])?;
                let src = self.amode(addr, offset)?;
                self.copy(RegClass::Float, dst, left);
                self.push(MInst::SseMem {
                    op: sse,
                    precision,
                    dst: virt(dst),
                    src,
                });
                return Ok(());
            }
            if matches!(op, BinaryOp::Fadd | BinaryOp::Fmul)
                && let Some((offset, addr)) = self.folded_load_of(args[0])
            {
                let right = self.get_one(args[1])?;
                let src = self.amode(addr, offset)?;
                self.copy(RegClass::Float, dst, right);
                self.push(MInst::SseMem {
                    op: sse,
                    precision,
                    dst: virt(dst),
                    src,
                });
                return Ok(());
            }
        }
        let left = self.get_one(args[0])?;
        let right = self.get_one(args[1])?;
        let sse = match op {
            BinaryOp::Fadd => SseOp::Add,
            BinaryOp::Fsub => SseOp::Sub,
            BinaryOp::Fmul => SseOp::Mul,
            BinaryOp::Fdiv => SseOp::Div,
            BinaryOp::Fmin | BinaryOp::Fmax => {
                let sse = if op == BinaryOp::Fmin { SseOp::Min } else { SseOp::Max };
                let picked = self.float();
                self.copy(RegClass::Float, picked, left);
                self.push(MInst::Sse {
                    op: sse,
                    precision,
                    dst: virt(picked),
                    src: virt(right),
                });
                let mask = self.float();
                self.copy(RegClass::Float, mask, right);
                self.push(MInst::CmpScalar {
                    predicate: FloatPredicate::Unord,
                    precision,
                    dst: virt(mask),
                    src: virt(mask),
                });
                let keep = self.float();
                self.copy(RegClass::Float, keep, left);
                self.push(MInst::Logic {
                    op: LogicOp::And,
                    precision: Precision::F32,
                    dst: virt(keep),
                    src: virt(mask),
                });
                self.push(MInst::Logic {
                    op: LogicOp::Andn,
                    precision: Precision::F32,
                    dst: virt(mask),
                    src: virt(picked),
                });
                self.push(MInst::Logic {
                    op: LogicOp::Or,
                    precision: Precision::F32,
                    dst: virt(mask),
                    src: virt(keep),
                });
                self.copy(RegClass::Float, dst, mask);
                return Ok(());
            }
            BinaryOp::Fcopysign => {
                let sign = self.float_const(ty, sign_mask(ty) as u64);
                let magnitude = self.float();
                self.copy(RegClass::Float, magnitude, left);
                self.push(MInst::Logic {
                    op: LogicOp::Andn,
                    precision: Precision::F32,
                    dst: virt(sign),
                    src: virt(magnitude),
                });
                let sign_bits = self.float_const(ty, sign_mask(ty) as u64);
                self.push(MInst::Logic {
                    op: LogicOp::And,
                    precision: Precision::F32,
                    dst: virt(sign_bits),
                    src: virt(right),
                });
                self.push(MInst::Logic {
                    op: LogicOp::Or,
                    precision: Precision::F32,
                    dst: virt(sign),
                    src: virt(sign_bits),
                });
                self.copy(RegClass::Float, dst, sign);
                return Ok(());
            }
            BinaryOp::Frem => {
                let name = if ty == Type::F32 { "fmodf" } else { "fmod" };
                self.call_extern(name, &[], &[left, right], &[], &[dst]);
                return Ok(());
            }
            other => return unsupported(format!("float {other}")),
        };
        self.copy(RegClass::Float, dst, left);
        self.push(MInst::Sse {
            op: sse,
            precision,
            dst: virt(dst),
            src: virt(right),
        });
        Ok(())
    }

    pub fn lower_fcmp(&mut self, inst: Inst, cond: FloatCC, args: [Value; 2]) -> Lowered<()> {
        let ty = self.value_type(args[0]);
        let precision = precision(ty);
        let dst = self.result(inst, 0).one();
        let (swap, flag) = match cond {
            FloatCC::Ogt => (false, Cond::A),
            FloatCC::Oge => (false, Cond::Ae),
            FloatCC::Olt => (true, Cond::A),
            FloatCC::Ole => (true, Cond::Ae),
            FloatCC::Ule => (false, Cond::Be),
            FloatCC::Ult => (false, Cond::B),
            FloatCC::Uge => (true, Cond::Be),
            FloatCC::Ugt => (true, Cond::B),
            FloatCC::One => (false, Cond::Ne),
            FloatCC::Ueq => (false, Cond::E),
            FloatCC::Ord => (false, Cond::Np),
            FloatCC::Uno => (false, Cond::P),
            FloatCC::Oeq | FloatCC::Une => {
                let parity = self.int();
                if let Some((offset, addr)) = self.folded_load_of(args[1]) {
                    let left = self.get_one(args[0])?;
                    let right = self.amode(addr, offset)?;
                    self.push(MInst::UcomiMem {
                        precision,
                        left: virt(left),
                        right,
                    });
                } else if let Some((offset, addr)) = self.folded_load_of(args[0]) {
                    let right = self.get_one(args[1])?;
                    let left = self.amode(addr, offset)?;
                    self.push(MInst::UcomiMem {
                        precision,
                        left: virt(right),
                        right: left,
                    });
                } else {
                    let left = self.get_one(args[0])?;
                    let right = self.get_one(args[1])?;
                    self.push(MInst::Ucomi {
                        precision,
                        left: virt(left),
                        right: virt(right),
                    });
                }
                if cond == FloatCC::Oeq {
                    self.push(MInst::Setcc {
                        cond: Cond::E,
                        dst: virt(dst),
                    });
                    self.push(MInst::Setcc {
                        cond: Cond::Np,
                        dst: virt(parity),
                    });
                    self.push(MInst::Alu {
                        op: AluOp::And,
                        width: Width::W32,
                        dst: virt(dst),
                        src: virt(parity),
                    });
                } else {
                    self.push(MInst::Setcc {
                        cond: Cond::Ne,
                        dst: virt(dst),
                    });
                    self.push(MInst::Setcc {
                        cond: Cond::P,
                        dst: virt(parity),
                    });
                    self.push(MInst::Alu {
                        op: AluOp::Or,
                        width: Width::W32,
                        dst: virt(dst),
                        src: virt(parity),
                    });
                }
                return Ok(());
            }
        };
        let (a_val, b_val) = if swap { (args[1], args[0]) } else { (args[0], args[1]) };
        let symmetric = matches!(cond, FloatCC::One | FloatCC::Ueq | FloatCC::Ord | FloatCC::Uno);
        if let Some((offset, addr)) = self.folded_load_of(b_val) {
            let a = self.get_one(a_val)?;
            let b = self.amode(addr, offset)?;
            self.push(MInst::UcomiMem {
                precision,
                left: virt(a),
                right: b,
            });
        } else if symmetric && let Some((offset, addr)) = self.folded_load_of(a_val) {
            let b = self.get_one(b_val)?;
            let a = self.amode(addr, offset)?;
            self.push(MInst::UcomiMem {
                precision,
                left: virt(b),
                right: a,
            });
        } else {
            let a = self.get_one(a_val)?;
            let b = self.get_one(b_val)?;
            self.push(MInst::Ucomi {
                precision,
                left: virt(a),
                right: virt(b),
            });
        }
        self.push(MInst::Setcc {
            cond: flag,
            dst: virt(dst),
        });
        Ok(())
    }

    pub fn lower_cast_float(&mut self, inst: Inst, op: CastOp, from: Type, to: Type, arg: Value) -> Lowered<()> {
        if from == Type::I128 && matches!(op, CastOp::StoF | CastOp::UtoF) {
            let dst = self.result(inst, 0).one();
            return self.wide_to_float(op == CastOp::StoF, to, dst, arg);
        }
        if to == Type::I128 && matches!(op, CastOp::FtoSSat | CastOp::FtoUSat) {
            let (lo, hi) = self.result(inst, 0).two();
            return self.float_to_wide(op == CastOp::FtoSSat, from, lo, hi, arg);
        }
        if from == Type::I128 || to == Type::I128 {
            return unsupported(format!("{op} with a 128-bit operand"));
        }
        let src = self.get_one(arg)?;
        let dst = self.result(inst, 0).one();
        match op {
            CastOp::Fpromote | CastOp::Fdemote => {
                self.push(MInst::CvtFloatToFloat {
                    from: precision(from),
                    dst: virt(dst),
                    src: virt(src),
                });
            }
            CastOp::StoF => {
                let width = if from == Type::I64 || from == Type::Ptr {
                    Width::W64
                } else {
                    Width::W32
                };
                let wide = self.widen32(true, from, src);
                self.push(MInst::CvtIntToFloat {
                    width,
                    precision: precision(to),
                    dst: virt(dst),
                    src: virt(wide),
                });
            }
            CastOp::UtoF => self.unsigned_to_float(from, to, dst, src),
            CastOp::FtoSSat | CastOp::FtoUSat => self.float_to_int_saturating(op == CastOp::FtoSSat, from, to, dst, src),
            _ => unreachable!("integer casts are lowered elsewhere"),
        }
        Ok(())
    }

    fn unsigned_to_float(&mut self, from: Type, to: Type, dst: VReg, src: VReg) {
        let precision = precision(to);
        if from != Type::I64 && from != Type::Ptr {
            let wide = self.widen(false, from, src);
            self.push(MInst::CvtIntToFloat {
                width: Width::W64,
                precision,
                dst: virt(dst),
                src: virt(wide),
            });
            return;
        }
        let small = self.new_block_id();
        let large = self.new_block_id();
        let done = self.new_block_id();
        self.push(MInst::Test {
            width: Width::W64,
            left: virt(src),
            right: virt(src),
        });
        self.s.func.edge(large, &[]);
        self.s.func.edge(small, &[]);
        self.push(MInst::Jcc {
            cond: Cond::S,
            taken: large,
            not_taken: small,
        });
        self.end();
        self.begin(small, &[]);
        self.push(MInst::CvtIntToFloat {
            width: Width::W64,
            precision,
            dst: virt(dst),
            src: virt(src),
        });
        self.s.func.edge(done, &[]);
        self.push(MInst::Jmp { target: done });
        self.end();
        self.begin(large, &[]);
        let half = self.int();
        let low_bit = self.int();
        self.copy(RegClass::Int, half, src);
        self.copy(RegClass::Int, low_bit, src);
        self.push(MInst::Shift {
            op: ShiftOp::Shr,
            width: Width::W64,
            dst: virt(half),
            amount: 1,
        });
        self.push(MInst::AluImm {
            op: AluOp::And,
            width: Width::W32,
            dst: virt(low_bit),
            imm: 1,
        });
        self.push(MInst::Alu {
            op: AluOp::Or,
            width: Width::W64,
            dst: virt(half),
            src: virt(low_bit),
        });
        self.push(MInst::CvtIntToFloat {
            width: Width::W64,
            precision,
            dst: virt(dst),
            src: virt(half),
        });
        self.push(MInst::Sse {
            op: SseOp::Add,
            precision,
            dst: virt(dst),
            src: virt(dst),
        });
        self.s.func.edge(done, &[]);
        self.push(MInst::Jmp { target: done });
        self.end();
        self.begin(done, &[]);
    }

    fn float_to_int_saturating(&mut self, signed: bool, from: Type, to: Type, dst: VReg, src: VReg) {
        let value = if from == Type::F32 {
            let wide = self.float();
            self.push(MInst::CvtFloatToFloat {
                from: Precision::F32,
                dst: virt(wide),
                src: virt(src),
            });
            wide
        } else {
            src
        };
        let bits = to.bits();
        let zero = self.imm_reg(0);
        if bits <= 32 {
            let (low, high) = if signed {
                (-(2f64.powi(bits as i32 - 1)), 2f64.powi(bits as i32 - 1) - 1.0)
            } else {
                (0.0, 2f64.powi(bits as i32) - 1.0)
            };
            let low = self.f64_const(low);
            let high = self.f64_const(high);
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
            self.push(MInst::CvtFloatToInt {
                width: Width::W64,
                precision: Precision::F64,
                dst: virt(dst),
                src: virt(clamped),
            });
            self.push(MInst::Ucomi {
                precision: Precision::F64,
                left: virt(value),
                right: virt(value),
            });
            self.push(MInst::Cmov {
                cond: Cond::P,
                width: Width::W64,
                dst: virt(dst),
                src: virt(zero),
            });
            return;
        }
        if signed {
            let limit = self.f64_const(2f64.powi(63));
            let max = self.imm_reg(i64::MAX);
            self.push(MInst::CvtFloatToInt {
                width: Width::W64,
                precision: Precision::F64,
                dst: virt(dst),
                src: virt(value),
            });
            self.push(MInst::Ucomi {
                precision: Precision::F64,
                left: virt(value),
                right: virt(limit),
            });
            self.push(MInst::Cmov {
                cond: Cond::Ae,
                width: Width::W64,
                dst: virt(dst),
                src: virt(max),
            });
            self.push(MInst::Ucomi {
                precision: Precision::F64,
                left: virt(value),
                right: virt(value),
            });
            self.push(MInst::Cmov {
                cond: Cond::P,
                width: Width::W64,
                dst: virt(dst),
                src: virt(zero),
            });
            return;
        }
        let floor = self.f64_const(0.0);
        let clamped = self.float();
        self.copy(RegClass::Float, clamped, value);
        self.push(MInst::Sse {
            op: SseOp::Max,
            precision: Precision::F64,
            dst: virt(clamped),
            src: virt(floor),
        });
        let half = self.f64_const(2f64.powi(63));
        let full = self.f64_const(2f64.powi(64));
        let shifted = self.float();
        self.copy(RegClass::Float, shifted, clamped);
        self.push(MInst::Sse {
            op: SseOp::Sub,
            precision: Precision::F64,
            dst: virt(shifted),
            src: virt(half),
        });
        let high = self.int();
        self.push(MInst::CvtFloatToInt {
            width: Width::W64,
            precision: Precision::F64,
            dst: virt(high),
            src: virt(shifted),
        });
        let top = self.imm_reg(i64::MIN);
        self.push(MInst::Alu {
            op: AluOp::Xor,
            width: Width::W64,
            dst: virt(high),
            src: virt(top),
        });
        let max = self.imm_reg(-1);
        self.push(MInst::CvtFloatToInt {
            width: Width::W64,
            precision: Precision::F64,
            dst: virt(dst),
            src: virt(clamped),
        });
        self.push(MInst::Ucomi {
            precision: Precision::F64,
            left: virt(clamped),
            right: virt(half),
        });
        self.push(MInst::Cmov {
            cond: Cond::Ae,
            width: Width::W64,
            dst: virt(dst),
            src: virt(high),
        });
        self.push(MInst::Ucomi {
            precision: Precision::F64,
            left: virt(clamped),
            right: virt(full),
        });
        self.push(MInst::Cmov {
            cond: Cond::Ae,
            width: Width::W64,
            dst: virt(dst),
            src: virt(max),
        });
    }
}
