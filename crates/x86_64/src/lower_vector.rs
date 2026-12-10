use crate::inst::{AluOp, ShiftOp};
use crate::lower::{Lower, Lowered, Vals, unsupported};
use crate::minst::{Amode, Extend, MInst, xmm_reg};
use crate::packed::{MovmskOp, PackedImmOp, PackedOp, PackedShiftOp};
use crate::regs::{Cond, Width};
use nanorust_codegen::{Reg, RegClass, VReg};
use nanorust_ir::{Inst, Lanes, Type, Value, VectorOp, VectorShiftOp, X86Op, features};

fn virt(reg: VReg) -> Reg {
    Reg::Virtual(reg)
}

fn by_lane(lanes: Lanes, ops: [PackedOp; 4]) -> PackedOp {
    match lanes {
        Lanes::I8x16 => ops[0],
        Lanes::I16x8 => ops[1],
        Lanes::I32x4 | Lanes::F32x4 => ops[2],
        Lanes::I64x2 | Lanes::F64x2 => ops[3],
    }
}

impl Lower<'_> {
    fn has(&self, feature: u64) -> bool {
        self.features & feature == feature
    }

    fn packed(&mut self, op: PackedOp, a: VReg, b: VReg) -> VReg {
        let dst = self.float();
        self.copy(RegClass::Float, dst, a);
        self.push(MInst::Packed {
            op,
            dst: virt(dst),
            src: virt(b),
        });
        dst
    }

    fn packed_imm(&mut self, op: PackedImmOp, a: VReg, b: VReg, imm: u8) -> VReg {
        let dst = self.float();
        self.copy(RegClass::Float, dst, a);
        self.push(MInst::PackedImm {
            op,
            dst: virt(dst),
            src: virt(b),
            imm,
        });
        dst
    }

    fn pshufd(&mut self, a: VReg, imm: u8) -> VReg {
        let dst = self.float();
        self.push(MInst::PackedImm {
            op: PackedImmOp::Pshufd,
            dst: virt(dst),
            src: virt(a),
            imm,
        });
        dst
    }

    fn blend(&mut self, mask: VReg, when_set: VReg, when_clear: VReg) -> VReg {
        if self.has(features::SSE41) {
            let dst = self.float();
            self.push(MInst::Copy {
                class: RegClass::Float,
                dst: crate::minst::xmm_reg(0),
                src: virt(mask),
            });
            self.copy(RegClass::Float, dst, when_clear);
            self.push(MInst::Packed {
                op: PackedOp::Pblendvb,
                dst: virt(dst),
                src: virt(when_set),
            });
            return dst;
        }
        let set = self.packed(PackedOp::Pand, mask, when_set);
        let clear = self.packed(PackedOp::Pandn, mask, when_clear);
        self.packed(PackedOp::Por, set, clear)
    }

    pub fn vector_const(&mut self, bits: u128) -> VReg {
        let dst = self.float();
        self.load_vector_const(dst, bits);
        dst
    }

    fn lane_pattern(lanes: Lanes, lane: u128) -> u128 {
        let mut out = 0u128;
        for index in 0..lanes.count() {
            out = lanes.set(out, index, lane);
        }
        out
    }

    fn signed_gt(&mut self, lanes: Lanes, a: VReg, b: VReg, unsigned: bool) -> Option<VReg> {
        let op = match lanes {
            Lanes::I8x16 => PackedOp::Pcmpgtb,
            Lanes::I16x8 => PackedOp::Pcmpgtw,
            Lanes::I32x4 => PackedOp::Pcmpgtd,
            _ => return None,
        };
        if !unsigned {
            return Some(self.packed(op, a, b));
        }
        let bias = self.vector_const(Self::lane_pattern(lanes, 1u128 << (lanes.lane_bits() - 1)));
        let left = self.packed(PackedOp::Pxor, a, bias);
        let right = self.packed(PackedOp::Pxor, b, bias);
        Some(self.packed(op, left, right))
    }

    fn lanes_via_gprs(&mut self, op: VectorOp, a: VReg, b: VReg) -> Lowered<VReg> {
        let (a0, a1) = (self.int(), self.int());
        let (b0, b1) = (self.int(), self.int());
        self.unpack_vector(a, Vals::Two(a0, a1));
        self.unpack_vector(b, Vals::Two(b0, b1));
        let mut out = [self.int(), self.int()];
        for (index, (x, y)) in [(a0, b0), (a1, b1)].into_iter().enumerate() {
            let dst = out[index];
            match op {
                VectorOp::Mul => {
                    self.copy(RegClass::Int, dst, x);
                    self.push(MInst::Imul {
                        width: Width::W64,
                        dst: virt(dst),
                        src: virt(y),
                    });
                }
                VectorOp::MinS | VectorOp::MaxS | VectorOp::MinU | VectorOp::MaxU => {
                    self.copy(RegClass::Int, dst, x);
                    self.push(MInst::Alu {
                        op: AluOp::Cmp,
                        width: Width::W64,
                        dst: virt(x),
                        src: virt(y),
                    });
                    let cond = match op {
                        VectorOp::MinS => Cond::G,
                        VectorOp::MaxS => Cond::L,
                        VectorOp::MinU => Cond::A,
                        _ => Cond::B,
                    };
                    self.push(MInst::Cmov {
                        cond,
                        width: Width::W64,
                        dst: virt(dst),
                        src: virt(y),
                    });
                }
                VectorOp::CmpGtS | VectorOp::CmpEq => {
                    let flag = self.int();
                    self.mov_imm(dst, 0);
                    self.push(MInst::Alu {
                        op: AluOp::Cmp,
                        width: Width::W64,
                        dst: virt(x),
                        src: virt(y),
                    });
                    let cond = if op == VectorOp::CmpEq { Cond::E } else { Cond::G };
                    self.push(MInst::Setcc { cond, dst: virt(flag) });
                    self.push(MInst::Extend {
                        signed: false,
                        from: Width::W8,
                        to: Width::W32,
                        dst: virt(dst),
                        src: virt(flag),
                    });
                    self.push(MInst::Unary {
                        op: crate::inst::UnaryOp::Neg,
                        width: Width::W64,
                        dst: virt(dst),
                    });
                }
                other => return unsupported(format!("vector {other} on 64-bit lanes")),
            }
            out[index] = dst;
        }
        Ok(self.pack_vector(Vals::Two(out[0], out[1])))
    }

    pub fn lower_vector(&mut self, inst: Inst, op: VectorOp, lanes: Lanes, args: [Value; 2]) -> Lowered<()> {
        let commutative = matches!(
            op,
            VectorOp::And
                | VectorOp::Or
                | VectorOp::Xor
                | VectorOp::Add
                | VectorOp::Mul
                | VectorOp::AvgU
                | VectorOp::AddSatS
                | VectorOp::AddSatU
                | VectorOp::MulHiS
                | VectorOp::MulHiU
                | VectorOp::MinS
                | VectorOp::MaxS
                | VectorOp::MinU
                | VectorOp::MaxU
                | VectorOp::CmpEq
        );
        let (a_val, b_val) = if commutative && self.use_count(args[0]) > 1 && self.use_count(args[1]) == 1 {
            (args[1], args[0])
        } else {
            (args[0], args[1])
        };
        let a = self.get_one(a_val)?;
        let b = self.get_one(b_val)?;
        let result = self.vector_op(op, lanes, a, b)?;
        if !self.alias_result(inst, Vals::One(result)) {
            let dst = self.result(inst, 0).one();
            self.copy(RegClass::Float, dst, result);
        }
        Ok(())
    }

    fn vector_op(&mut self, op: VectorOp, lanes: Lanes, a: VReg, b: VReg) -> Lowered<VReg> {
        use PackedOp as P;
        let float = lanes.is_float();
        let single = lanes == Lanes::F32x4;
        let pick = |single_op: P, double_op: P| if single { single_op } else { double_op };
        Ok(match op {
            VectorOp::And => self.packed(P::Pand, a, b),
            VectorOp::Or => self.packed(P::Por, a, b),
            VectorOp::Xor => self.packed(P::Pxor, a, b),
            VectorOp::AndNot => self.packed(P::Pandn, a, b),
            VectorOp::Add if float => self.packed(pick(P::Addps, P::Addpd), a, b),
            VectorOp::Sub if float => self.packed(pick(P::Subps, P::Subpd), a, b),
            VectorOp::Mul if float => self.packed(pick(P::Mulps, P::Mulpd), a, b),
            VectorOp::Div => self.packed(pick(P::Divps, P::Divpd), a, b),
            VectorOp::FMin => self.packed(pick(P::Minps, P::Minpd), a, b),
            VectorOp::FMax => self.packed(pick(P::Maxps, P::Maxpd), a, b),
            VectorOp::CmpEq if float => self.packed_imm(if single { PackedImmOp::Cmpps } else { PackedImmOp::Cmppd }, a, b, 0),
            VectorOp::CmpLt => self.packed_imm(if single { PackedImmOp::Cmpps } else { PackedImmOp::Cmppd }, a, b, 1),
            VectorOp::CmpLe => self.packed_imm(if single { PackedImmOp::Cmpps } else { PackedImmOp::Cmppd }, a, b, 2),
            VectorOp::CmpUnord => self.packed_imm(if single { PackedImmOp::Cmpps } else { PackedImmOp::Cmppd }, a, b, 3),
            VectorOp::UnpackLo if float => self.packed(pick(P::Unpcklps, P::Unpcklpd), a, b),
            VectorOp::UnpackHi if float => self.packed(pick(P::Unpckhps, P::Unpckhpd), a, b),
            VectorOp::Add => self.packed(by_lane(lanes, [P::Paddb, P::Paddw, P::Paddd, P::Paddq]), a, b),
            VectorOp::Sub => self.packed(by_lane(lanes, [P::Psubb, P::Psubw, P::Psubd, P::Psubq]), a, b),
            VectorOp::UnpackLo => self.packed(by_lane(lanes, [P::Punpcklbw, P::Punpcklwd, P::Punpckldq, P::Punpcklqdq]), a, b),
            VectorOp::UnpackHi => self.packed(by_lane(lanes, [P::Punpckhbw, P::Punpckhwd, P::Punpckhdq, P::Punpckhqdq]), a, b),
            VectorOp::AvgU => self.packed(if lanes == Lanes::I8x16 { P::Pavgb } else { P::Pavgw }, a, b),
            VectorOp::AddSatS => self.packed(if lanes == Lanes::I8x16 { P::Paddsb } else { P::Paddsw }, a, b),
            VectorOp::AddSatU => self.packed(if lanes == Lanes::I8x16 { P::Paddusb } else { P::Paddusw }, a, b),
            VectorOp::SubSatS => self.packed(if lanes == Lanes::I8x16 { P::Psubsb } else { P::Psubsw }, a, b),
            VectorOp::SubSatU => self.packed(if lanes == Lanes::I8x16 { P::Psubusb } else { P::Psubusw }, a, b),
            VectorOp::MulHiS => self.packed(P::Pmulhw, a, b),
            VectorOp::MulHiU => self.packed(P::Pmulhuw, a, b),
            VectorOp::PackS => self.packed(if lanes == Lanes::I16x8 { P::Packsswb } else { P::Packssdw }, a, b),
            VectorOp::PackU if lanes == Lanes::I16x8 => self.packed(P::Packuswb, a, b),
            VectorOp::PackU if self.has(features::SSE41) => self.packed(P::Packusdw, a, b),
            VectorOp::PackU => {
                let bias32 = self.vector_const(0x0000_8000_0000_8000_0000_8000_0000_8000);
                let bias16 = self.vector_const(0x8000_8000_8000_8000_8000_8000_8000_8000);
                let mut prep = |v: VReg| -> VReg {
                    let sign = self.float();
                    self.copy(RegClass::Float, sign, v);
                    self.push(MInst::PackedShiftImm {
                        op: PackedShiftOp::Psrad,
                        dst: virt(sign),
                        imm: 31,
                    });
                    let nonneg = self.packed(P::Pandn, sign, v);
                    self.packed(P::Psubd, nonneg, bias32)
                };
                let lo = prep(a);
                let hi = prep(b);
                let packed = self.packed(P::Packssdw, lo, hi);
                self.packed(P::Pxor, packed, bias16)
            }
            VectorOp::CmpEq => match lanes {
                Lanes::I64x2 if self.has(features::SSE41) => self.packed(P::Pcmpeqq, a, b),
                Lanes::I64x2 => {
                    let equal = self.packed(P::Pcmpeqd, a, b);
                    let swapped = self.pshufd(equal, 0xb1);
                    self.packed(P::Pand, equal, swapped)
                }
                _ => self.packed(by_lane(lanes, [P::Pcmpeqb, P::Pcmpeqw, P::Pcmpeqd, P::Pcmpeqq]), a, b),
            },
            VectorOp::CmpGtS => match lanes {
                Lanes::I64x2 if self.has(features::SSE42) => self.packed(P::Pcmpgtq, a, b),
                Lanes::I64x2 => self.lanes_via_gprs(op, a, b)?,
                _ => self.signed_gt(lanes, a, b, false).expect("narrow lanes compare"),
            },
            VectorOp::Mul => match lanes {
                Lanes::I16x8 => self.packed(P::Pmullw, a, b),
                Lanes::I32x4 if self.has(features::SSE41) => self.packed(P::Pmulld, a, b),
                Lanes::I32x4 => {
                    let even = self.packed(P::Pmuludq, a, b);
                    let a_odd = self.float();
                    self.copy(RegClass::Float, a_odd, a);
                    self.push(MInst::PackedShiftImm {
                        op: PackedShiftOp::Psrlq,
                        dst: virt(a_odd),
                        imm: 32,
                    });
                    let b_odd = self.float();
                    self.copy(RegClass::Float, b_odd, b);
                    self.push(MInst::PackedShiftImm {
                        op: PackedShiftOp::Psrlq,
                        dst: virt(b_odd),
                        imm: 32,
                    });
                    let odd = self.packed(P::Pmuludq, a_odd, b_odd);
                    let even = self.pshufd(even, 0x08);
                    let odd = self.pshufd(odd, 0x08);
                    self.packed(P::Punpckldq, even, odd)
                }
                Lanes::I8x16 => {
                    let zero = self.vector_const(0);
                    let a_lo = self.packed(P::Punpcklbw, a, zero);
                    let b_lo = self.packed(P::Punpcklbw, b, zero);
                    let lo = self.packed(P::Pmullw, a_lo, b_lo);
                    let a_hi = self.packed(P::Punpckhbw, a, zero);
                    let b_hi = self.packed(P::Punpckhbw, b, zero);
                    let hi = self.packed(P::Pmullw, a_hi, b_hi);
                    let mask = self.vector_const(Self::lane_pattern(Lanes::I16x8, 0xff));
                    let lo = self.packed(P::Pand, lo, mask);
                    let hi = self.packed(P::Pand, hi, mask);
                    self.packed(P::Packuswb, lo, hi)
                }
                _ => self.lanes_via_gprs(op, a, b)?,
            },
            VectorOp::MinS | VectorOp::MaxS | VectorOp::MinU | VectorOp::MaxU => self.min_max(op, lanes, a, b)?,
        })
    }

    fn min_max(&mut self, op: VectorOp, lanes: Lanes, a: VReg, b: VReg) -> Lowered<VReg> {
        use PackedOp as P;
        let sse41 = self.has(features::SSE41);
        let direct = match (op, lanes) {
            (VectorOp::MinS, Lanes::I16x8) => Some(P::Pminsw),
            (VectorOp::MaxS, Lanes::I16x8) => Some(P::Pmaxsw),
            (VectorOp::MinU, Lanes::I8x16) => Some(P::Pminub),
            (VectorOp::MaxU, Lanes::I8x16) => Some(P::Pmaxub),
            (VectorOp::MinS, Lanes::I8x16) if sse41 => Some(P::Pminsb),
            (VectorOp::MaxS, Lanes::I8x16) if sse41 => Some(P::Pmaxsb),
            (VectorOp::MinS, Lanes::I32x4) if sse41 => Some(P::Pminsd),
            (VectorOp::MaxS, Lanes::I32x4) if sse41 => Some(P::Pmaxsd),
            (VectorOp::MinU, Lanes::I16x8) if sse41 => Some(P::Pminuw),
            (VectorOp::MaxU, Lanes::I16x8) if sse41 => Some(P::Pmaxuw),
            (VectorOp::MinU, Lanes::I32x4) if sse41 => Some(P::Pminud),
            (VectorOp::MaxU, Lanes::I32x4) if sse41 => Some(P::Pmaxud),
            _ => None,
        };
        if let Some(direct) = direct {
            return Ok(self.packed(direct, a, b));
        }
        if lanes == Lanes::I64x2 {
            return self.lanes_via_gprs(op, a, b);
        }
        let unsigned = matches!(op, VectorOp::MinU | VectorOp::MaxU);
        let greater = self.signed_gt(lanes, a, b, unsigned).expect("narrow lanes compare");
        Ok(if matches!(op, VectorOp::MinS | VectorOp::MinU) {
            self.blend(greater, b, a)
        } else {
            self.blend(greater, a, b)
        })
    }

    pub fn lower_vector_shift(&mut self, inst: Inst, op: VectorShiftOp, lanes: Lanes, args: [Value; 2]) -> Lowered<()> {
        let vector = self.get_one(args[0])?;
        let bits = lanes.lane_bits();
        let dst = self.result(inst, 0).one();
        let (immediate, register) = match (op, lanes) {
            (VectorShiftOp::Shl, Lanes::I16x8) => (PackedShiftOp::Psllw, PackedOp::Psllw),
            (VectorShiftOp::Shl, Lanes::I32x4) => (PackedShiftOp::Pslld, PackedOp::Pslld),
            (VectorShiftOp::Shl, _) => (PackedShiftOp::Psllq, PackedOp::Psllq),
            (VectorShiftOp::ShrU, Lanes::I16x8) => (PackedShiftOp::Psrlw, PackedOp::Psrlw),
            (VectorShiftOp::ShrU, Lanes::I32x4) => (PackedShiftOp::Psrld, PackedOp::Psrld),
            (VectorShiftOp::ShrU, _) => (PackedShiftOp::Psrlq, PackedOp::Psrlq),
            (VectorShiftOp::ShrS, Lanes::I16x8) => (PackedShiftOp::Psraw, PackedOp::Psraw),
            (VectorShiftOp::ShrS, _) => (PackedShiftOp::Psrad, PackedOp::Psrad),
        };
        let amount_ty = self.value_type(args[1]);
        if let Some(amount) = self.const_of(args[1]) {
            let amount = amount & amount_ty.mask();
            if amount < u128::from(bits) || op == VectorShiftOp::ShrS {
                let amount = amount.min(u128::from(bits) - 1) as u8;
                self.copy(RegClass::Float, dst, vector);
                self.push(MInst::PackedShiftImm {
                    op: immediate,
                    dst: virt(dst),
                    imm: amount,
                });
            } else {
                self.push(MInst::FloatZero { dst: virt(dst) });
            }
            return Ok(());
        }
        let raw = if amount_ty == Type::I128 {
            self.get_two(args[1])?.0
        } else {
            self.get_one(args[1])?
        };
        let wide = if amount_ty == Type::I128 {
            raw
        } else {
            self.widen(false, amount_ty, raw)
        };
        let count = self.float();
        self.push(MInst::MovToXmm {
            width: Width::W64,
            dst: virt(count),
            src: virt(wide),
        });
        if amount_ty == Type::I128 {
            let (_, high) = self.get_two(args[1])?;
            let saturated = self.int();
            self.mov_imm(saturated, -1);
            self.push(MInst::Test {
                width: Width::W64,
                left: virt(high),
                right: virt(high),
            });
            let low = self.int();
            self.copy(RegClass::Int, low, raw);
            self.push(MInst::Cmov {
                cond: Cond::Ne,
                width: Width::W64,
                dst: virt(low),
                src: virt(saturated),
            });
            self.push(MInst::MovToXmm {
                width: Width::W64,
                dst: virt(count),
                src: virt(low),
            });
        }
        self.copy(RegClass::Float, dst, vector);
        self.push(MInst::Packed {
            op: register,
            dst: virt(dst),
            src: virt(count),
        });
        Ok(())
    }

    pub fn lower_splat(&mut self, inst: Inst, lanes: Lanes, arg: Value) -> Lowered<()> {
        let dst = self.result(inst, 0).one();
        let constant = match self.defining(arg) {
            Some(nanorust_ir::InstData::Iconst { imm, .. }) => Some(*imm),
            Some(nanorust_ir::InstData::Fconst { bits, .. }) => Some(u128::from(*bits)),
            _ => None,
        };
        if let Some(lane) = constant {
            let pattern = Self::lane_pattern(lanes, lane);
            if pattern == 0 {
                self.push(MInst::FloatZero { dst: virt(dst) });
            } else {
                self.load_vector_const(dst, pattern);
            }
            return Ok(());
        }
        let scalar = self.get_one(arg)?;
        match lanes {
            Lanes::F32x4 => {
                self.copy(RegClass::Float, dst, scalar);
                self.push(MInst::PackedImm {
                    op: PackedImmOp::Shufps,
                    dst: virt(dst),
                    src: virt(dst),
                    imm: 0,
                });
            }
            Lanes::F64x2 => {
                self.copy(RegClass::Float, dst, scalar);
                self.push(MInst::Packed {
                    op: PackedOp::Unpcklpd,
                    dst: virt(dst),
                    src: virt(dst),
                });
            }
            Lanes::I64x2 => {
                self.push(MInst::MovToXmm {
                    width: Width::W64,
                    dst: virt(dst),
                    src: virt(scalar),
                });
                self.push(MInst::Packed {
                    op: PackedOp::Punpcklqdq,
                    dst: virt(dst),
                    src: virt(dst),
                });
            }
            _ => {
                let moved = self.float();
                self.push(MInst::MovToXmm {
                    width: Width::W32,
                    dst: virt(moved),
                    src: virt(scalar),
                });
                if lanes == Lanes::I8x16 {
                    self.push(MInst::Packed {
                        op: PackedOp::Punpcklbw,
                        dst: virt(moved),
                        src: virt(moved),
                    });
                }
                if lanes != Lanes::I32x4 {
                    let low = self.float();
                    self.push(MInst::PackedImm {
                        op: PackedImmOp::Pshuflw,
                        dst: virt(low),
                        src: virt(moved),
                        imm: 0,
                    });
                    self.push(MInst::PackedImm {
                        op: PackedImmOp::Pshufd,
                        dst: virt(dst),
                        src: virt(low),
                        imm: 0,
                    });
                } else {
                    self.push(MInst::PackedImm {
                        op: PackedImmOp::Pshufd,
                        dst: virt(dst),
                        src: virt(moved),
                        imm: 0,
                    });
                }
            }
        }
        Ok(())
    }

    fn vector_temp(&mut self, vector: VReg) -> u32 {
        let slot = self.temp_slot(32, 16);
        self.push(MInst::VectorStore {
            src: virt(vector),
            dst: Amode::Slot { slot, offset: 0 },
        });
        slot
    }

    pub fn lower_extract_lane(&mut self, inst: Inst, lanes: Lanes, lane: u8, arg: Value) -> Lowered<()> {
        let vector = self.get_one(arg)?;
        let dst = self.result(inst, 0).one();
        match lanes {
            Lanes::I16x8 => self.push(MInst::Pextrw {
                dst: virt(dst),
                src: virt(vector),
                imm: lane,
            }),
            Lanes::I32x4 if lane != 0 && self.has(features::SSE41) => {
                self.push(MInst::Pextr {
                    width: Width::W32,
                    dst: virt(dst),
                    src: virt(vector),
                    imm: lane,
                });
            }
            Lanes::I32x4 | Lanes::F32x4 => {
                let shuffled = if lane == 0 { vector } else { self.pshufd(vector, lane) };
                if lanes == Lanes::F32x4 {
                    self.copy(RegClass::Float, dst, shuffled);
                } else {
                    self.push(MInst::MovFromXmm {
                        width: Width::W32,
                        dst: virt(dst),
                        src: virt(shuffled),
                    });
                }
            }
            Lanes::I64x2 if lane == 1 && self.has(features::SSE41) => {
                self.push(MInst::Pextr {
                    width: Width::W64,
                    dst: virt(dst),
                    src: virt(vector),
                    imm: 1,
                });
            }
            Lanes::I64x2 | Lanes::F64x2 => {
                let source = if lane == 0 {
                    vector
                } else {
                    let high = self.float();
                    self.copy(RegClass::Float, high, vector);
                    self.push(MInst::Movhlps {
                        dst: virt(high),
                        src: virt(vector),
                    });
                    high
                };
                if lanes == Lanes::F64x2 {
                    self.copy(RegClass::Float, dst, source);
                } else {
                    self.push(MInst::MovFromXmm {
                        width: Width::W64,
                        dst: virt(dst),
                        src: virt(source),
                    });
                }
            }
            Lanes::I8x16 if self.has(features::SSE41) => {
                self.push(MInst::Pextr {
                    width: Width::W8,
                    dst: virt(dst),
                    src: virt(vector),
                    imm: lane,
                });
            }
            Lanes::I8x16 => {
                self.push(MInst::Pextrw {
                    dst: virt(dst),
                    src: virt(vector),
                    imm: lane / 2,
                });
                if lane % 2 == 1 {
                    self.push(MInst::Shift {
                        op: ShiftOp::Shr,
                        width: Width::W32,
                        dst: virt(dst),
                        amount: 8,
                    });
                }
            }
        }
        Ok(())
    }

    pub fn lower_insert_lane(&mut self, inst: Inst, lanes: Lanes, lane: u8, args: [Value; 2]) -> Lowered<()> {
        let dst = self.result(inst, 0).one();
        if lanes == Lanes::I64x2 && lane == 1 {
            let vec_val = self.body.resolve(args[0]);
            if let nanorust_ir::ValueDef::Result(splat_inst, 0) = self.body.values[vec_val.index()].def
                && self.is_absorbed(splat_inst)
                && let nanorust_ir::InstData::Splat {
                    lanes: Lanes::I64x2,
                    arg: lo_val,
                } = self.body.insts[splat_inst.index()]
            {
                let lo = self.get_one(lo_val)?;
                let hi = self.get_one(args[1])?;
                self.push(MInst::MovToXmm {
                    width: Width::W64,
                    dst: virt(dst),
                    src: virt(lo),
                });
                if self.has(features::SSE41) {
                    self.push(MInst::Pinsr {
                        width: Width::W64,
                        dst: virt(dst),
                        src: virt(hi),
                        imm: 1,
                    });
                } else {
                    let tmp = self.float();
                    self.push(MInst::MovToXmm {
                        width: Width::W64,
                        dst: virt(tmp),
                        src: virt(hi),
                    });
                    self.push(MInst::Packed {
                        op: PackedOp::Punpcklqdq,
                        dst: virt(dst),
                        src: virt(tmp),
                    });
                }
                return Ok(());
            }
        }
        let vector = self.get_one(args[0])?;
        let scalar = self.get_one(args[1])?;
        match lanes {
            Lanes::I16x8 => {
                self.copy(RegClass::Float, dst, vector);
                self.push(MInst::Pinsrw {
                    dst: virt(dst),
                    src: virt(scalar),
                    imm: lane,
                });
                return Ok(());
            }
            Lanes::I64x2 if self.has(features::SSE41) => {
                self.copy(RegClass::Float, dst, vector);
                self.push(MInst::Pinsr {
                    width: Width::W64,
                    dst: virt(dst),
                    src: virt(scalar),
                    imm: lane,
                });
                return Ok(());
            }
            Lanes::I64x2 => {
                if lane == 1 {
                    let tmp = self.float();
                    self.copy(RegClass::Float, dst, vector);
                    self.push(MInst::MovToXmm {
                        width: Width::W64,
                        dst: virt(tmp),
                        src: virt(scalar),
                    });
                    self.push(MInst::Packed {
                        op: PackedOp::Punpcklqdq,
                        dst: virt(dst),
                        src: virt(tmp),
                    });
                } else {
                    self.push(MInst::MovToXmm {
                        width: Width::W64,
                        dst: virt(dst),
                        src: virt(scalar),
                    });
                    self.push(MInst::PackedImm {
                        op: PackedImmOp::Shufps,
                        dst: virt(dst),
                        src: virt(vector),
                        imm: 0xe4,
                    });
                }
                return Ok(());
            }
            Lanes::F64x2 => {
                if lane == 1 {
                    self.copy(RegClass::Float, dst, vector);
                    self.push(MInst::Packed {
                        op: PackedOp::Punpcklqdq,
                        dst: virt(dst),
                        src: virt(scalar),
                    });
                } else {
                    self.copy(RegClass::Float, dst, scalar);
                    self.push(MInst::PackedImm {
                        op: PackedImmOp::Shufps,
                        dst: virt(dst),
                        src: virt(vector),
                        imm: 0xe4,
                    });
                }
                return Ok(());
            }
            Lanes::I32x4 if self.has(features::SSE41) => {
                self.copy(RegClass::Float, dst, vector);
                self.push(MInst::Pinsr {
                    width: Width::W32,
                    dst: virt(dst),
                    src: virt(scalar),
                    imm: lane,
                });
                return Ok(());
            }
            Lanes::I32x4 | Lanes::F32x4 => {
                let elem = if lanes == Lanes::I32x4 {
                    let tmp = self.float();
                    self.push(MInst::MovToXmm {
                        width: Width::W32,
                        dst: virt(tmp),
                        src: virt(scalar),
                    });
                    tmp
                } else {
                    scalar
                };
                match lane {
                    0 => {
                        self.copy(RegClass::Float, dst, elem);
                        self.push(MInst::PackedImm {
                            op: PackedImmOp::Shufps,
                            dst: virt(dst),
                            src: virt(vector),
                            imm: 0x10,
                        });
                        self.push(MInst::PackedImm {
                            op: PackedImmOp::Shufps,
                            dst: virt(dst),
                            src: virt(vector),
                            imm: 0xe8,
                        });
                    }
                    1 => {
                        self.copy(RegClass::Float, dst, vector);
                        self.push(MInst::PackedImm {
                            op: PackedImmOp::Shufps,
                            dst: virt(dst),
                            src: virt(elem),
                            imm: 0x00,
                        });
                        self.push(MInst::PackedImm {
                            op: PackedImmOp::Shufps,
                            dst: virt(dst),
                            src: virt(vector),
                            imm: 0xe8,
                        });
                    }
                    2 => {
                        let tmp = self.float();
                        self.copy(RegClass::Float, tmp, elem);
                        self.push(MInst::PackedImm {
                            op: PackedImmOp::Shufps,
                            dst: virt(tmp),
                            src: virt(vector),
                            imm: 0xc0,
                        });
                        self.copy(RegClass::Float, dst, vector);
                        self.push(MInst::PackedImm {
                            op: PackedImmOp::Shufps,
                            dst: virt(dst),
                            src: virt(tmp),
                            imm: 0xc4,
                        });
                    }
                    3 => {
                        let tmp = self.float();
                        self.copy(RegClass::Float, tmp, vector);
                        self.push(MInst::PackedImm {
                            op: PackedImmOp::Shufps,
                            dst: virt(tmp),
                            src: virt(elem),
                            imm: 0x0a,
                        });
                        self.copy(RegClass::Float, dst, vector);
                        self.push(MInst::PackedImm {
                            op: PackedImmOp::Shufps,
                            dst: virt(dst),
                            src: virt(tmp),
                            imm: 0x84,
                        });
                    }
                    _ => unreachable!("lane out of range"),
                }
                return Ok(());
            }
            Lanes::I8x16 if self.has(features::SSE41) => {
                self.copy(RegClass::Float, dst, vector);
                self.push(MInst::Pinsr {
                    width: Width::W8,
                    dst: virt(dst),
                    src: virt(scalar),
                    imm: lane,
                });
                return Ok(());
            }
            Lanes::I8x16 => {}
        }
        let slot = self.vector_temp(vector);
        let offset = i32::from(lane) * (lanes.lane_bits() / 8) as i32;
        let at = Amode::Slot { slot, offset };
        self.push(MInst::Store {
            width: crate::lower::int_width(lanes.lane()),
            src: virt(scalar),
            dst: at,
        });
        self.push(MInst::VectorLoad {
            dst: virt(dst),
            src: Amode::Slot { slot, offset: 0 },
        });
        Ok(())
    }

    pub fn lower_movemask(&mut self, inst: Inst, lanes: Lanes, arg: Value) -> Lowered<()> {
        let vector = self.get_one(arg)?;
        let dst = self.result(inst, 0).one();
        let op = match lanes {
            Lanes::I8x16 => MovmskOp::Pmovmskb,
            Lanes::I32x4 | Lanes::F32x4 => MovmskOp::Movmskps,
            Lanes::I64x2 | Lanes::F64x2 => MovmskOp::Movmskpd,
            Lanes::I16x8 => unreachable!("the verifier refuses movemask.i16x8"),
        };
        self.push(MInst::Movmsk {
            op,
            dst: virt(dst),
            src: virt(vector),
        });
        Ok(())
    }

    pub fn lower_shuffle(&mut self, inst: Inst, args: [Value; 2], mask: u32) -> Lowered<()> {
        let a = self.get_one(args[0])?;
        let b = self.get_one(args[1])?;
        let bytes = self.body.shuffles[mask as usize];
        let result = self.shuffle_bytes(a, b, &bytes);
        if !self.alias_result(inst, Vals::One(result)) {
            let dst = self.result(inst, 0).one();
            self.copy(RegClass::Float, dst, result);
        }
        Ok(())
    }

    fn shuffle_bytes(&mut self, a: VReg, b: VReg, bytes: &[u8; 16]) -> VReg {
        if bytes.iter().enumerate().all(|(index, &select)| select == index as u8) {
            return a;
        }
        if bytes.iter().enumerate().all(|(index, &select)| select == (index as u8) + 16) {
            return b;
        }
        let dwords: Option<[u8; 4]> = (|| {
            let mut out = [0u8; 4];
            for (index, chunk) in bytes.chunks(4).enumerate() {
                if chunk[0] % 4 != 0 || (0..4).any(|k| chunk[k] != chunk[0] + k as u8) {
                    return None;
                }
                out[index] = chunk[0] / 4;
            }
            Some(out)
        })();
        if let Some(dwords) = dwords {
            match dwords {
                [0, 1, 4, 5] => return self.packed(PackedOp::Punpcklqdq, a, b),
                [4, 5, 0, 1] => return self.packed(PackedOp::Punpcklqdq, b, a),
                [2, 3, 6, 7] => return self.packed(PackedOp::Punpckhqdq, a, b),
                [6, 7, 2, 3] => return self.packed(PackedOp::Punpckhqdq, b, a),
                [0, 4, 1, 5] => return self.packed(PackedOp::Punpckldq, a, b),
                [4, 0, 5, 1] => return self.packed(PackedOp::Punpckldq, b, a),
                [2, 6, 3, 7] => return self.packed(PackedOp::Punpckhdq, a, b),
                [6, 2, 7, 3] => return self.packed(PackedOp::Punpckhdq, b, a),
                _ => {}
            }
            let imm = |selection: [u8; 4]| {
                selection
                    .iter()
                    .enumerate()
                    .fold(0u8, |acc, (index, lane)| acc | ((lane % 4) << (2 * index)))
            };
            if dwords.iter().all(|lane| *lane < 4) {
                return self.pshufd(a, imm(dwords));
            }
            if dwords.iter().all(|lane| *lane >= 4) {
                return self.pshufd(b, imm(dwords));
            }
            let low_a = dwords[0] < 4 && dwords[1] < 4;
            let low_b = dwords[0] >= 4 && dwords[1] >= 4;
            let high_a = dwords[2] < 4 && dwords[3] < 4;
            let high_b = dwords[2] >= 4 && dwords[3] >= 4;
            if low_a && high_b {
                return self.packed_imm(PackedImmOp::Shufps, a, b, imm(dwords));
            }
            if low_b && high_a {
                return self.packed_imm(PackedImmOp::Shufps, b, a, imm(dwords));
            }
        }
        let words: Option<[u8; 8]> = (|| {
            let mut out = [0u8; 8];
            for (index, chunk) in bytes.chunks(2).enumerate() {
                if chunk[0] % 2 != 0 || chunk[1] != chunk[0] + 1 {
                    return None;
                }
                out[index] = chunk[0] / 2;
            }
            Some(out)
        })();
        if let Some(words) = words {
            match words {
                [0, 8, 1, 9, 2, 10, 3, 11] => return self.packed(PackedOp::Punpcklwd, a, b),
                [8, 0, 9, 1, 10, 2, 11, 3] => return self.packed(PackedOp::Punpcklwd, b, a),
                [4, 12, 5, 13, 6, 14, 7, 15] => return self.packed(PackedOp::Punpckhwd, a, b),
                [12, 4, 13, 5, 14, 6, 15, 7] => return self.packed(PackedOp::Punpckhwd, b, a),
                _ => {}
            }
            let one_src = if words.iter().all(|&w| w < 8) {
                Some((a, 0u8))
            } else if words.iter().all(|&w| w >= 8) {
                Some((b, 8u8))
            } else {
                None
            };
            if let Some((src, base)) = one_src {
                let norm = [
                    words[0] - base,
                    words[1] - base,
                    words[2] - base,
                    words[3] - base,
                    words[4] - base,
                    words[5] - base,
                    words[6] - base,
                    words[7] - base,
                ];
                if norm[4] == 4 && norm[5] == 5 && norm[6] == 6 && norm[7] == 7 && norm[..4].iter().all(|&w| w < 4) {
                    let imm = norm[0] | (norm[1] << 2) | (norm[2] << 4) | (norm[3] << 6);
                    let dst = self.float();
                    self.push(MInst::PackedImm {
                        op: PackedImmOp::Pshuflw,
                        dst: virt(dst),
                        src: virt(src),
                        imm,
                    });
                    return dst;
                }
                if norm[0] == 0 && norm[1] == 1 && norm[2] == 2 && norm[3] == 3 && norm[4..].iter().all(|&w| w >= 4) {
                    let imm = (norm[4] - 4) | ((norm[5] - 4) << 2) | ((norm[6] - 4) << 4) | ((norm[7] - 4) << 6);
                    let dst = self.float();
                    self.push(MInst::PackedImm {
                        op: PackedImmOp::Pshufhw,
                        dst: virt(dst),
                        src: virt(src),
                        imm,
                    });
                    return dst;
                }
            }
        }
        if bytes == &[0, 16, 1, 17, 2, 18, 3, 19, 4, 20, 5, 21, 6, 22, 7, 23] {
            return self.packed(PackedOp::Punpcklbw, a, b);
        }
        if bytes == &[16, 0, 17, 1, 18, 2, 19, 3, 20, 4, 21, 5, 22, 6, 23, 7] {
            return self.packed(PackedOp::Punpcklbw, b, a);
        }
        if bytes == &[8, 24, 9, 25, 10, 26, 11, 27, 12, 28, 13, 29, 14, 30, 15, 31] {
            return self.packed(PackedOp::Punpckhbw, a, b);
        }
        if bytes == &[24, 8, 25, 9, 26, 10, 27, 11, 28, 12, 29, 13, 30, 14, 31, 15] {
            return self.packed(PackedOp::Punpckhbw, b, a);
        }
        if self.has(features::SSSE3) {
            let start = bytes[0];
            if start > 0 && start < 16 {
                if bytes.iter().enumerate().all(|(index, &select)| select == start + index as u8) {
                    return self.packed_imm(PackedImmOp::Palignr, b, a, start);
                }
                if bytes
                    .iter()
                    .enumerate()
                    .all(|(index, &select)| usize::from(select) == (usize::from(start) + index) % 16)
                {
                    return self.packed_imm(PackedImmOp::Palignr, a, a, start);
                }
            }
            if start > 16 && start < 32 {
                let k = start - 16;
                if bytes
                    .iter()
                    .enumerate()
                    .all(|(index, &select)| usize::from(select) == (usize::from(start) + index) % 32)
                {
                    return self.packed_imm(PackedImmOp::Palignr, a, b, k);
                }
                if bytes
                    .iter()
                    .enumerate()
                    .all(|(index, &select)| usize::from(select) == 16 + ((usize::from(k) + index) % 16))
                {
                    return self.packed_imm(PackedImmOp::Palignr, b, b, k);
                }
            }
        }
        if self.has(features::SSE41) {
            let mut mask = 0u8;
            let mut words_ok = true;
            for word in 0..8usize {
                let lo = bytes[word * 2];
                let hi = bytes[word * 2 + 1];
                let base = (word * 2) as u8;
                if lo == base && hi == base + 1 {
                    continue;
                }
                if lo == base + 16 && hi == base + 17 {
                    mask |= 1u8 << word;
                } else {
                    words_ok = false;
                    break;
                }
            }
            if words_ok {
                return self.packed_imm(PackedImmOp::Pblendw, a, b, mask);
            }
        }
        if self.has(features::SSSE3) {
            let mut from_a = [0x80u8; 16];
            let mut from_b = [0x80u8; 16];
            for (index, select) in bytes.iter().enumerate() {
                if *select < 16 {
                    from_a[index] = *select;
                } else {
                    from_b[index] = select - 16;
                }
            }
            if bytes.iter().all(|select| *select < 16) {
                let mask_a = self.vector_const(u128::from_le_bytes(from_a));
                return self.packed(PackedOp::Pshufb, a, mask_a);
            }
            if bytes.iter().all(|select| *select >= 16) {
                let mask_b = self.vector_const(u128::from_le_bytes(from_b));
                return self.packed(PackedOp::Pshufb, b, mask_b);
            }
            let mask_a = self.vector_const(u128::from_le_bytes(from_a));
            let left = self.packed(PackedOp::Pshufb, a, mask_a);
            let mask_b = self.vector_const(u128::from_le_bytes(from_b));
            let right = self.packed(PackedOp::Pshufb, b, mask_b);
            return self.packed(PackedOp::Por, left, right);
        }
        let source = self.temp_slot(32, 16);
        self.push(MInst::VectorStore {
            src: virt(a),
            dst: Amode::Slot { slot: source, offset: 0 },
        });
        self.push(MInst::VectorStore {
            src: virt(b),
            dst: Amode::Slot { slot: source, offset: 16 },
        });
        let target = self.temp_slot(16, 16);
        for (index, select) in bytes.iter().enumerate() {
            let byte = self.int();
            self.push(MInst::Load {
                width: Width::W8,
                extend: Extend::None,
                dst: virt(byte),
                src: Amode::Slot {
                    slot: source,
                    offset: i32::from(*select),
                },
            });
            self.push(MInst::Store {
                width: Width::W8,
                src: virt(byte),
                dst: Amode::Slot {
                    slot: target,
                    offset: index as i32,
                },
            });
        }
        let out = self.float();
        self.push(MInst::VectorLoad {
            dst: virt(out),
            src: Amode::Slot { slot: target, offset: 0 },
        });
        out
    }

    pub fn lower_x86(&mut self, inst: Inst, op: X86Op, imm: u8, args: nanorust_ir::ValueList) -> Lowered<()> {
        let values = self.body.list(args);
        let dst = self.result(inst, 0).one();
        if matches!(op, X86Op::Fmadd64 | X86Op::Fmadd32) {
            let a = self.get_one(values[0])?;
            let b = self.get_one(values[1])?;
            let c = self.get_one(values[2])?;
            let name = if op == X86Op::Fmadd64 { "fma" } else { "fmaf" };
            self.call_extern(name, &[], &[a, b, c], &[], &[dst]);
            return Ok(());
        }
        if !self.has(op.feature()) {
            return unsupported(format!("x86.{op} without its target feature"));
        }
        match op {
            X86Op::Crc32U8 | X86Op::Crc32U16 | X86Op::Crc32U32 | X86Op::Crc32U64 => {
                let crc = self.get_one(values[0])?;
                let data = self.get_one(values[1])?;
                let width = match op {
                    X86Op::Crc32U8 => Width::W8,
                    X86Op::Crc32U16 => Width::W16,
                    X86Op::Crc32U32 => Width::W32,
                    _ => Width::W64,
                };
                self.copy(RegClass::Int, dst, crc);
                self.push(MInst::Crc32 {
                    width,
                    dst: virt(dst),
                    src: virt(data),
                });
                return Ok(());
            }
            _ => {}
        }
        assert!(values.len() <= 4);
        let mut regs = [VReg(0); 4];
        for (slot, value) in regs.iter_mut().zip(values.iter()) {
            *slot = self.get_one(*value)?;
        }
        let result = match op {
            X86Op::Sha256Rnds2 | X86Op::Pblendvb => {
                let packed = if op == X86Op::Sha256Rnds2 {
                    PackedOp::Sha256rnds2
                } else {
                    PackedOp::Pblendvb
                };
                self.push(MInst::Copy {
                    class: RegClass::Float,
                    dst: xmm_reg(0),
                    src: virt(regs[2]),
                });
                self.packed(packed, regs[0], regs[1])
            }
            X86Op::Sha256Msg1 => self.packed(PackedOp::Sha256msg1, regs[0], regs[1]),
            X86Op::Sha256Msg2 => self.packed(PackedOp::Sha256msg2, regs[0], regs[1]),
            X86Op::Pshufb => self.packed(PackedOp::Pshufb, regs[0], regs[1]),
            X86Op::Pmaddwd => self.packed(PackedOp::Pmaddwd, regs[0], regs[1]),
            X86Op::Psadbw => self.packed(PackedOp::Psadbw, regs[0], regs[1]),
            X86Op::Palignr => self.packed_imm(PackedImmOp::Palignr, regs[0], regs[1], imm),
            X86Op::Pblendw => self.packed_imm(PackedImmOp::Pblendw, regs[0], regs[1], imm),
            X86Op::Aesenc => self.packed(PackedOp::Aesenc, regs[0], regs[1]),
            X86Op::Aesenclast => self.packed(PackedOp::Aesenclast, regs[0], regs[1]),
            X86Op::Aesdec => self.packed(PackedOp::Aesdec, regs[0], regs[1]),
            X86Op::Aesdeclast => self.packed(PackedOp::Aesdeclast, regs[0], regs[1]),
            X86Op::Aesimc => self.packed(PackedOp::Aesimc, regs[0], regs[0]),
            X86Op::Aeskeygenassist => self.packed_imm(PackedImmOp::Aeskeygenassist, regs[0], regs[0], imm),
            X86Op::Pclmulqdq => self.packed_imm(PackedImmOp::Pclmulqdq, regs[0], regs[1], imm),
            _ => unreachable!("crc32 handled above"),
        };
        self.copy(RegClass::Float, dst, result);
        Ok(())
    }

    pub fn select_vector(&mut self, dst: VReg, cond: VReg, cond_ty: Type, when_true: VReg, when_false: VReg) {
        let zero = self.imm_reg(0);
        let ones = self.imm_reg(-1);
        let mask_bits = self.int();
        self.copy(RegClass::Int, mask_bits, zero);
        self.push(MInst::Test {
            width: crate::lower::int_width(cond_ty),
            left: virt(cond),
            right: virt(cond),
        });
        self.push(MInst::Cmov {
            cond: Cond::Ne,
            width: Width::W64,
            dst: virt(mask_bits),
            src: virt(ones),
        });
        let mask = self.float();
        self.push(MInst::MovToXmm {
            width: Width::W64,
            dst: virt(mask),
            src: virt(mask_bits),
        });
        self.push(MInst::Packed {
            op: PackedOp::Punpcklqdq,
            dst: virt(mask),
            src: virt(mask),
        });
        let blended = self.blend(mask, when_true, when_false);
        self.copy(RegClass::Float, dst, blended);
    }
}
