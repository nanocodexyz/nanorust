use crate::asm::text;
use crate::encode::encode;
use crate::inst::{
    AddOp, Addr, Barrier, BarrierOption, BitfieldOp, CcmpOperand, CselOp, Extend, FpBinOp, FpMulAddOp, FpToIntOp, FpUnOp, IndexExtend,
    Inst, LogicImmOp, LogicOp, MEM_OPS, MemOp, MemSize, MovOp, MulOp, Op1, Op2, PairClass, PairMode, PairOp, RmwOp, Shift, SysReg,
};
use crate::regs::{CONDS, Fp, Reg, Size};

pub const SAMPLE_INSTRUCTIONS_MAX: u32 = 1 << 16;
pub const SAMPLE_INSTRUCTION_KINDS: u64 = 56;
pub const LLVM_MC_ARGS: [&str; 3] = ["-triple=aarch64", "-mattr=+lse,+fullfp16,+aes,+sha2,+sha3,+crc", "-show-encoding"];

pub struct Rng(u64);

impl Rng {
    pub fn new(seed: u64) -> Rng {
        Rng(seed)
    }

    pub fn next_u64(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }

    pub fn below(&mut self, bound: u64) -> u64 {
        assert!(bound > 0);
        self.next_u64() % bound
    }

    pub fn pick<T: Copy>(&mut self, items: &[T]) -> T {
        items[self.below(items.len() as u64) as usize]
    }

    pub fn chance(&mut self, numerator: u64, denominator: u64) -> bool {
        self.below(denominator) < numerator
    }

    pub fn signed(&mut self, bits: u32) -> i64 {
        let raw = self.next_u64() >> (64 - bits);
        ((raw << (64 - bits)) as i64) >> (64 - bits)
    }
}

pub struct EncodedSample {
    pub instructions: Vec<Inst>,
    pub words: Vec<u32>,
    pub text: Vec<String>,
}

fn gpr(rng: &mut Rng) -> Reg {
    Reg::x(rng.below(31) as u8)
}

fn gz(rng: &mut Rng) -> Reg {
    if rng.chance(1, 8) { Reg::ZR } else { gpr(rng) }
}

fn gs(rng: &mut Rng) -> Reg {
    if rng.chance(1, 8) { Reg::SP } else { gpr(rng) }
}

fn vreg(rng: &mut Rng) -> Reg {
    Reg::v(rng.below(32) as u8)
}

fn size(rng: &mut Rng) -> Size {
    if rng.chance(1, 2) { Size::W } else { Size::X }
}

fn fp(rng: &mut Rng) -> Fp {
    rng.pick(&[Fp::H, Fp::S, Fp::D])
}

fn bits_below(rng: &mut Rng, size: Size) -> u8 {
    rng.below(u64::from(size.bits())) as u8
}

fn branch_offset(rng: &mut Rng, bits: u32) -> i32 {
    let words = match rng.below(4) {
        0 => rng.signed(bits),
        1 => -(1i64 << (bits - 1)),
        2 => (1i64 << (bits - 1)) - 1,
        _ => rng.signed(6),
    };
    (words * 4) as i32
}

fn logical_value(rng: &mut Rng, size: Size) -> u64 {
    let elements: &[u32] = if size == Size::X {
        &[2, 4, 8, 16, 32, 64]
    } else {
        &[2, 4, 8, 16, 32]
    };
    let element = rng.pick(elements);
    let ones = 1 + rng.below(u64::from(element) - 1) as u32;
    let rotation = rng.below(u64::from(element)) as u32;
    let mask = if element == 64 { u64::MAX } else { (1u64 << element) - 1 };
    let low = (1u64 << ones) - 1;
    let pattern = if rotation == 0 {
        low
    } else {
        ((low >> rotation) | (low << (element - rotation))) & mask
    };
    let mut value = 0u64;
    let mut at = 0;
    while at < size.bits() {
        value |= pattern << at;
        at += element;
    }
    value
}

fn mem_rt(rng: &mut Rng, op: MemOp) -> Reg {
    if op.info().vector { vreg(rng) } else { gz(rng) }
}

fn mem_size(rng: &mut Rng) -> MemSize {
    rng.pick(&[MemSize::B, MemSize::H, MemSize::W, MemSize::X])
}

fn distinct_gpr(rng: &mut Rng, avoid: &[Reg]) -> Reg {
    loop {
        let candidate = gz(rng);
        if !avoid.contains(&candidate) {
            return candidate;
        }
    }
}

pub fn random_instruction(rng: &mut Rng) -> Inst {
    let s = size(rng);
    match rng.below(SAMPLE_INSTRUCTION_KINDS) {
        0 | 1 => {
            let flags = rng.chance(1, 2);
            let rd = if flags { gz(rng) } else { gs(rng) };
            Inst::AddImm {
                op: rng.pick(&[AddOp::Add, AddOp::Sub]),
                flags,
                size: s,
                rd,
                rn: gs(rng),
                imm12: rng.below(4096) as u16,
                shift12: rng.chance(1, 3),
            }
        }
        2 | 3 => Inst::AddShifted {
            op: rng.pick(&[AddOp::Add, AddOp::Sub]),
            flags: rng.chance(1, 2),
            size: s,
            rd: gz(rng),
            rn: gz(rng),
            rm: gz(rng),
            shift: rng.pick(&[Shift::Lsl, Shift::Lsr, Shift::Asr]),
            amount: bits_below(rng, s),
        },
        4 => {
            let flags = rng.chance(1, 2);
            let extends: &[Extend] = if s == Size::X {
                &[
                    Extend::Uxtb,
                    Extend::Uxth,
                    Extend::Uxtw,
                    Extend::Uxtx,
                    Extend::Sxtb,
                    Extend::Sxth,
                    Extend::Sxtw,
                    Extend::Sxtx,
                ]
            } else {
                &[Extend::Uxtb, Extend::Uxth, Extend::Uxtw, Extend::Sxtb, Extend::Sxth, Extend::Sxtw]
            };
            Inst::AddExtended {
                op: rng.pick(&[AddOp::Add, AddOp::Sub]),
                flags,
                size: s,
                rd: if flags { gz(rng) } else { gs(rng) },
                rn: gs(rng),
                rm: gz(rng),
                extend: rng.pick(extends),
                amount: rng.below(5) as u8,
            }
        }
        5 => Inst::AddCarry {
            op: rng.pick(&[AddOp::Add, AddOp::Sub]),
            flags: rng.chance(1, 2),
            size: s,
            rd: gz(rng),
            rn: gz(rng),
            rm: gz(rng),
        },
        6 | 7 => Inst::Logical {
            op: rng.pick(&[
                LogicOp::And,
                LogicOp::Bic,
                LogicOp::Orr,
                LogicOp::Orn,
                LogicOp::Eor,
                LogicOp::Eon,
                LogicOp::Ands,
                LogicOp::Bics,
            ]),
            size: s,
            rd: gz(rng),
            rn: gz(rng),
            rm: gz(rng),
            shift: rng.pick(&[Shift::Lsl, Shift::Lsr, Shift::Asr, Shift::Ror]),
            amount: bits_below(rng, s),
        },
        8 | 9 => {
            let op = rng.pick(&[LogicImmOp::And, LogicImmOp::Orr, LogicImmOp::Eor, LogicImmOp::Ands]);
            let rd = if op == LogicImmOp::Ands { gz(rng) } else { gs(rng) };
            Inst::LogicalImm {
                op,
                size: s,
                rd,
                rn: gz(rng),
                imm: logical_value(rng, s),
            }
        }
        10 | 11 => {
            let shifts: &[u8] = if s == Size::X { &[0, 16, 32, 48] } else { &[0, 16] };
            Inst::MovWide {
                op: rng.pick(&[MovOp::Movn, MovOp::Movz, MovOp::Movk]),
                size: s,
                rd: gz(rng),
                imm16: rng.next_u64() as u16,
                shift: rng.pick(shifts),
            }
        }
        12 => Inst::Bitfield {
            op: rng.pick(&[BitfieldOp::Sbfm, BitfieldOp::Bfm, BitfieldOp::Ubfm]),
            size: s,
            rd: gz(rng),
            rn: gz(rng),
            immr: bits_below(rng, s),
            imms: bits_below(rng, s),
        },
        13 => Inst::Extr {
            size: s,
            rd: gz(rng),
            rn: gz(rng),
            rm: gz(rng),
            lsb: bits_below(rng, s),
        },
        14 => Inst::DataProc2 {
            op: rng.pick(&[Op2::Udiv, Op2::Sdiv, Op2::Lslv, Op2::Lsrv, Op2::Asrv, Op2::Rorv]),
            size: s,
            rd: gz(rng),
            rn: gz(rng),
            rm: gz(rng),
        },
        15 => {
            let ops: &[Op1] = if s == Size::X {
                &[Op1::Rbit, Op1::Rev16, Op1::Rev32, Op1::Rev, Op1::Clz, Op1::Cls]
            } else {
                &[Op1::Rbit, Op1::Rev16, Op1::Rev, Op1::Clz, Op1::Cls]
            };
            Inst::DataProc1 {
                op: rng.pick(ops),
                size: s,
                rd: gz(rng),
                rn: gz(rng),
            }
        }
        16 => {
            let op = rng.pick(&[
                MulOp::Madd,
                MulOp::Msub,
                MulOp::Smaddl,
                MulOp::Smsubl,
                MulOp::Umaddl,
                MulOp::Umsubl,
                MulOp::Smulh,
                MulOp::Umulh,
            ]);
            let size = if matches!(op, MulOp::Madd | MulOp::Msub) { s } else { Size::X };
            let ra = if matches!(op, MulOp::Smulh | MulOp::Umulh) {
                Reg::ZR
            } else {
                gz(rng)
            };
            Inst::MulAdd {
                op,
                size,
                rd: gz(rng),
                rn: gz(rng),
                rm: gz(rng),
                ra,
            }
        }
        17 => Inst::CondSel {
            op: rng.pick(&[CselOp::Csel, CselOp::Csinc, CselOp::Csinv, CselOp::Csneg]),
            size: s,
            rd: gz(rng),
            rn: gz(rng),
            rm: gz(rng),
            cond: rng.pick(&CONDS),
        },
        18 => Inst::CondCmp {
            negate: rng.chance(1, 2),
            size: s,
            rn: gz(rng),
            operand: if rng.chance(1, 2) {
                CcmpOperand::Reg(gz(rng))
            } else {
                CcmpOperand::Imm(rng.below(32) as u8)
            },
            nzcv: rng.below(16) as u8,
            cond: rng.pick(&CONDS),
        },
        19 => Inst::Adr {
            rd: gz(rng),
            offset: rng.signed(21) as i32,
        },
        20 => Inst::Adrp {
            rd: gz(rng),
            pages: rng.signed(21) as i32,
        },
        21 => match rng.below(3) {
            0 => Inst::B {
                offset: branch_offset(rng, 26),
            },
            1 => Inst::Bl {
                offset: branch_offset(rng, 26),
            },
            _ => Inst::BCond {
                cond: rng.pick(&CONDS),
                offset: branch_offset(rng, 19),
            },
        },
        22 => Inst::Cbz {
            nonzero: rng.chance(1, 2),
            size: s,
            rt: gz(rng),
            offset: branch_offset(rng, 19),
        },
        23 => Inst::Tbz {
            nonzero: rng.chance(1, 2),
            rt: gz(rng),
            bit: rng.below(64) as u8,
            offset: branch_offset(rng, 14),
        },
        24 => match rng.below(3) {
            0 => Inst::Br { rn: gpr(rng) },
            1 => Inst::Blr { rn: gpr(rng) },
            _ => Inst::Ret { rn: gpr(rng) },
        },
        25..=27 => {
            let op = rng.pick(&MEM_OPS);
            let scale = op.info().access_bytes;
            Inst::Mem {
                op,
                rt: mem_rt(rng, op),
                addr: Addr::Scaled {
                    base: gs(rng),
                    offset: rng.below(4096) as u32 * scale,
                },
            }
        }
        28 => {
            let op = rng.pick(&MEM_OPS);
            Inst::Mem {
                op,
                rt: mem_rt(rng, op),
                addr: Addr::Unscaled {
                    base: gs(rng),
                    offset: rng.signed(9) as i16,
                },
            }
        }
        29 | 30 => {
            let op = rng.pick(&MEM_OPS);
            let rt = mem_rt(rng, op);
            let base = loop {
                let candidate = gs(rng);
                if op.info().vector || candidate != rt {
                    break candidate;
                }
            };
            let offset = rng.signed(9) as i16;
            let addr = if rng.chance(1, 2) {
                Addr::PreIndex { base, offset }
            } else {
                Addr::PostIndex { base, offset }
            };
            Inst::Mem { op, rt, addr }
        }
        31 | 32 => {
            let op = rng.pick(&MEM_OPS);
            Inst::Mem {
                op,
                rt: mem_rt(rng, op),
                addr: Addr::Register {
                    base: gs(rng),
                    index: gz(rng),
                    extend: rng.pick(&[IndexExtend::Lsl, IndexExtend::Uxtw, IndexExtend::Sxtw, IndexExtend::Sxtx]),
                    shift: rng.chance(1, 2),
                },
            }
        }
        33 => {
            let op = rng.pick(&[MemOp::LdrW, MemOp::LdrX, MemOp::Ldrsw, MemOp::LdrS, MemOp::LdrD, MemOp::LdrQ]);
            Inst::Mem {
                op,
                rt: mem_rt(rng, op),
                addr: Addr::Literal {
                    offset: branch_offset(rng, 19),
                },
            }
        }
        34 | 35 => {
            let op = rng.pick(&[PairOp::Stp, PairOp::Ldp, PairOp::Ldpsw]);
            let class = if op == PairOp::Ldpsw {
                PairClass::X
            } else {
                rng.pick(&[PairClass::W, PairClass::X, PairClass::S, PairClass::D, PairClass::Q])
            };
            let vector = matches!(class, PairClass::S | PairClass::D | PairClass::Q);
            let scale: i64 = match (op, class) {
                (PairOp::Ldpsw, _) | (_, PairClass::W) | (_, PairClass::S) => 4,
                (_, PairClass::X) | (_, PairClass::D) => 8,
                (_, PairClass::Q) => 16,
            };
            let mode = rng.pick(&[PairMode::Offset, PairMode::PreIndex, PairMode::PostIndex]);
            let base = gs(rng);
            let (rt, rt2) = loop {
                let (a, b) = if vector { (vreg(rng), vreg(rng)) } else { (gz(rng), gz(rng)) };
                let clash_pair = op != PairOp::Stp && a == b;
                let clash_base = mode != PairMode::Offset && !vector && !base.is_sp() && (a == base || b == base);
                if !clash_pair && !clash_base {
                    break (a, b);
                }
            };
            Inst::Pair {
                op,
                class,
                rt,
                rt2,
                base,
                offset: (rng.signed(7) * scale) as i16,
                mode,
            }
        }
        36 if rng.chance(1, 2) => {
            let rn = gs(rng);
            let rt = gz(rng);
            let rt2 = distinct_gpr(rng, &[rt]);
            if rng.chance(1, 2) {
                Inst::LoadExclusivePair {
                    acquire: rng.chance(1, 2),
                    rt,
                    rt2,
                    rn,
                }
            } else {
                let rs = distinct_gpr(rng, &[rt, rt2, rn]);
                Inst::StoreExclusivePair {
                    release: rng.chance(1, 2),
                    rs,
                    rt,
                    rt2,
                    rn,
                }
            }
        }
        36 => Inst::LoadExclusive {
            acquire: rng.chance(1, 2),
            size: mem_size(rng),
            rt: gz(rng),
            rn: gs(rng),
        },
        37 => {
            let rn = gs(rng);
            let rt = gz(rng);
            let rs = distinct_gpr(rng, &[rt, rn]);
            Inst::StoreExclusive {
                release: rng.chance(1, 2),
                size: mem_size(rng),
                rs,
                rt,
                rn,
            }
        }
        38 => {
            if rng.chance(1, 2) {
                Inst::LoadAcquire {
                    size: mem_size(rng),
                    rt: gz(rng),
                    rn: gs(rng),
                }
            } else {
                Inst::StoreRelease {
                    size: mem_size(rng),
                    rt: gz(rng),
                    rn: gs(rng),
                }
            }
        }
        39 | 40 => Inst::AtomicRmw {
            op: rng.pick(&[
                RmwOp::Add,
                RmwOp::Clr,
                RmwOp::Eor,
                RmwOp::Set,
                RmwOp::Smax,
                RmwOp::Smin,
                RmwOp::Umax,
                RmwOp::Umin,
                RmwOp::Swp,
            ]),
            size: mem_size(rng),
            acquire: rng.chance(1, 2),
            release: rng.chance(1, 2),
            rs: gz(rng),
            rt: gz(rng),
            rn: gs(rng),
        },
        41 => Inst::Cas {
            size: mem_size(rng),
            acquire: rng.chance(1, 2),
            release: rng.chance(1, 2),
            rs: gz(rng),
            rt: gz(rng),
            rn: gs(rng),
        },
        42 => {
            let option = rng.pick(&[BarrierOption::Sy, BarrierOption::Ish, BarrierOption::Ishld, BarrierOption::Ishst]);
            match rng.below(7) {
                0 => Inst::Barrier {
                    barrier: Barrier::Dmb(option),
                },
                1 => Inst::Barrier {
                    barrier: Barrier::Dsb(option),
                },
                2 => Inst::Barrier { barrier: Barrier::Isb },
                3 => Inst::Nop,
                4 => Inst::Brk {
                    imm: rng.next_u64() as u16,
                },
                5 => Inst::Udf {
                    imm: rng.next_u64() as u16,
                },
                _ => Inst::Svc {
                    imm: rng.next_u64() as u16,
                },
            }
        }
        43 => {
            let sysreg = rng.pick(&[SysReg::TpidrEl0, SysReg::Nzcv, SysReg::Fpcr, SysReg::Fpsr]);
            if rng.chance(1, 2) {
                Inst::Mrs { rt: gz(rng), sysreg }
            } else {
                Inst::Msr { sysreg, rt: gz(rng) }
            }
        }
        44 => Inst::FpBinary {
            op: rng.pick(&[
                FpBinOp::Fmul,
                FpBinOp::Fdiv,
                FpBinOp::Fadd,
                FpBinOp::Fsub,
                FpBinOp::Fmax,
                FpBinOp::Fmin,
                FpBinOp::Fmaxnm,
                FpBinOp::Fminnm,
                FpBinOp::Fnmul,
            ]),
            ty: fp(rng),
            rd: vreg(rng),
            rn: vreg(rng),
            rm: vreg(rng),
        },
        45 => Inst::FpUnary {
            op: rng.pick(&[
                FpUnOp::Fmov,
                FpUnOp::Fabs,
                FpUnOp::Fneg,
                FpUnOp::Fsqrt,
                FpUnOp::Frintn,
                FpUnOp::Frintp,
                FpUnOp::Frintm,
                FpUnOp::Frintz,
                FpUnOp::Frinta,
                FpUnOp::Frintx,
                FpUnOp::Frinti,
            ]),
            ty: fp(rng),
            rd: vreg(rng),
            rn: vreg(rng),
        },
        46 => {
            let from = fp(rng);
            let to = loop {
                let candidate = fp(rng);
                if candidate != from {
                    break candidate;
                }
            };
            Inst::FpConvert {
                from,
                to,
                rd: vreg(rng),
                rn: vreg(rng),
            }
        }
        47 => match rng.below(3) {
            0 => Inst::FpCompare {
                ty: fp(rng),
                rn: vreg(rng),
                rm: if rng.chance(1, 3) { None } else { Some(vreg(rng)) },
                signaling: rng.chance(1, 2),
            },
            1 => Inst::FpCondSel {
                ty: fp(rng),
                rd: vreg(rng),
                rn: vreg(rng),
                rm: vreg(rng),
                cond: rng.pick(&CONDS),
            },
            _ => Inst::FpMulAdd {
                op: rng.pick(&[FpMulAddOp::Fmadd, FpMulAddOp::Fmsub, FpMulAddOp::Fnmadd, FpMulAddOp::Fnmsub]),
                ty: fp(rng),
                rd: vreg(rng),
                rn: vreg(rng),
                rm: vreg(rng),
                ra: vreg(rng),
            },
        },
        48 => Inst::FpToInt {
            op: rng.pick(&[
                FpToIntOp::Fcvtns,
                FpToIntOp::Fcvtnu,
                FpToIntOp::Fcvtps,
                FpToIntOp::Fcvtpu,
                FpToIntOp::Fcvtms,
                FpToIntOp::Fcvtmu,
                FpToIntOp::Fcvtzs,
                FpToIntOp::Fcvtzu,
                FpToIntOp::Fcvtas,
                FpToIntOp::Fcvtau,
            ]),
            ty: fp(rng),
            size: s,
            rd: gz(rng),
            rn: vreg(rng),
        },
        49 => Inst::IntToFp {
            signed: rng.chance(1, 2),
            size: s,
            ty: fp(rng),
            rd: vreg(rng),
            rn: gz(rng),
        },
        50 => {
            let (ty, size) = rng.pick(&[(Fp::S, Size::W), (Fp::D, Size::X), (Fp::H, Size::W), (Fp::H, Size::X)]);
            match rng.below(3) {
                0 => Inst::FmovToGpr {
                    ty,
                    size,
                    rd: gz(rng),
                    rn: vreg(rng),
                },
                1 => Inst::FmovFromGpr {
                    ty,
                    size,
                    rd: vreg(rng),
                    rn: gz(rng),
                },
                _ => Inst::FmovImm {
                    ty,
                    rd: vreg(rng),
                    imm8: rng.next_u64() as u8,
                },
            }
        }
        52..=54 => Inst::Neon(crate::neon::Neon::sample(rng)),
        _ => match rng.below(3) {
            0 => Inst::VecMov {
                rd: vreg(rng),
                rn: vreg(rng),
            },
            1 => Inst::Cnt8 {
                rd: vreg(rng),
                rn: vreg(rng),
            },
            _ => Inst::Uaddlv8 {
                rd: vreg(rng),
                rn: vreg(rng),
            },
        },
    }
}

pub fn encode_sample(seed: u64, count: u32) -> Result<EncodedSample, String> {
    assert!(count <= SAMPLE_INSTRUCTIONS_MAX);
    let mut rng = Rng::new(seed);
    let mut sample = EncodedSample {
        instructions: Vec::new(),
        words: Vec::new(),
        text: Vec::new(),
    };
    for _ in 0..count {
        let inst = random_instruction(&mut rng);
        let word = encode(&inst).map_err(|error| format!("seed {seed}: {} rejected: {error}", text(&inst)))?;
        sample.text.push(text(&inst));
        sample.words.push(word);
        sample.instructions.push(inst);
    }
    Ok(sample)
}

pub fn llvm_mc_input(sample: &EncodedSample) -> String {
    let mut input = String::new();
    for line in &sample.text {
        input.push_str(line);
        input.push('\n');
    }
    input
}

pub fn parse_llvm_mc_encodings(stdout: &str) -> Vec<Option<u32>> {
    let mut words = Vec::new();
    for line in stdout.lines() {
        let Some((_, rest)) = line.split_once("encoding: [") else {
            continue;
        };
        let body = rest.split(']').next().unwrap_or("");
        let bytes: Vec<Option<u8>> = body
            .split(',')
            .map(|b| u8::from_str_radix(b.trim().trim_start_matches("0x"), 16).ok())
            .collect();
        if bytes.len() == 4 && bytes.iter().all(Option::is_some) {
            let b: Vec<u8> = bytes.into_iter().flatten().collect();
            words.push(Some(u32::from_le_bytes([b[0], b[1], b[2], b[3]])));
        } else {
            words.push(None);
        }
    }
    words
}

pub fn check_llvm_mc(sample: &EncodedSample, stdout: &str) -> Result<(), String> {
    let words = parse_llvm_mc_encodings(stdout);
    for (index, (ours, theirs)) in sample.words.iter().zip(&words).enumerate() {
        if Some(*ours) != *theirs {
            return Err(format!(
                "instruction {index} '{}': ours {ours:#010x}, llvm-mc {theirs:x?}",
                sample.text[index]
            ));
        }
    }
    if words.len() != sample.words.len() {
        return Err(format!(
            "llvm-mc returned {} encodings for {} instructions",
            words.len(),
            sample.words.len()
        ));
    }
    Ok(())
}
