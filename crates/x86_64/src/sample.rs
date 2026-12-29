use crate::encode::Encoder;
use crate::inst::{
    ALU_OPS, AluOp, BIT_COUNT_OPS, BitImmOp, DoubleShiftOp, EVEX_CMP_MASK_OPS, EVEX_PACKED_OPS, EVEX_WIDTHS, EvexWidth, ExtendFrom,
    FLOAT_PREDICATES, Inst, LOGIC_OPS, Label, Mem, SHIFT_OPS, SSE_OPS, Scale, Symbol, SymbolAccess, UNARY_OPS, VEX_BROADCAST_OPS,
    VEX_PACKED_IMM_OPS, VEX_PACKED_OPS, VEX_SHIFT_IMM_OPS, VEX_SHUFFLE_IMM_OPS,
};
use crate::regs::{CONDS, GPRS, Gpr, Precision, WIDTHS, Width, Xmm};

pub const SAMPLE_INSTRUCTIONS_MAX: u32 = 1 << 16;
pub const SAMPLE_INSTRUCTION_KINDS: u64 = 68;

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
}

pub struct EncodedSample {
    pub instructions: Vec<Inst>,
    pub bytes: Vec<u8>,
    pub expected: Vec<String>,
}

fn gpr(rng: &mut Rng) -> Gpr {
    rng.pick(&GPRS)
}

fn xmm(rng: &mut Rng) -> Xmm {
    Xmm::new(rng.below(16) as u8)
}

fn index_gpr(rng: &mut Rng) -> Gpr {
    loop {
        let candidate = gpr(rng);
        if candidate != Gpr::Rsp {
            return candidate;
        }
    }
}

fn disp(rng: &mut Rng) -> i32 {
    match rng.below(4) {
        0 => 0,
        1 => rng.below(256) as i32 - 128,
        2 => rng.next_u64() as i32,
        _ => (rng.below(64) as i32 - 32) * 8,
    }
}

fn mem(rng: &mut Rng) -> Mem {
    match rng.below(8) {
        0 => Mem::Symbol {
            symbol: Symbol(rng.below(8) as u32),
            addend: rng.below(64) as i32,
            access: if rng.chance(1, 2) {
                SymbolAccess::Direct
            } else {
                SymbolAccess::Got
            },
        },
        1..=4 => Mem::base(gpr(rng), disp(rng)),
        _ => {
            let scale = rng.pick(&[Scale::S1, Scale::S2, Scale::S4, Scale::S8]);
            Mem::indexed(gpr(rng), index_gpr(rng), scale, disp(rng))
        }
    }
}

fn imm(rng: &mut Rng, width: Width) -> i32 {
    let small = rng.chance(1, 2);
    match width {
        Width::W8 => rng.below(256) as i32 - 128,
        _ if small => rng.below(256) as i32 - 128,
        Width::W16 => rng.below(65536) as i32 - 32768,
        Width::W32 | Width::W64 => rng.next_u64() as i32,
    }
}

fn wide(rng: &mut Rng) -> Width {
    rng.pick(&[Width::W16, Width::W32, Width::W64])
}

fn extension(rng: &mut Rng, signed: bool) -> (ExtendFrom, Width) {
    loop {
        let from = rng.pick(&[ExtendFrom::W8, ExtendFrom::W16, ExtendFrom::W32]);
        let to = rng.pick(&[Width::W16, Width::W32, Width::W64]);
        let valid = match from {
            ExtendFrom::W8 => true,
            ExtendFrom::W16 => to != Width::W16,
            ExtendFrom::W32 => signed && to == Width::W64,
        };
        if valid {
            return (from, to);
        }
    }
}

fn mov_imm(rng: &mut Rng, width: Width) -> i64 {
    match width {
        Width::W64 => match rng.below(3) {
            0 => rng.next_u64() as u32 as i64,
            1 => rng.next_u64() as i32 as i64,
            _ => rng.next_u64() as i64,
        },
        Width::W32 => rng.next_u64() as u32 as i64,
        _ => imm(rng, width) as i64,
    }
}

pub fn sample_instruction(rng: &mut Rng, labels: &[Label]) -> Inst {
    let width = rng.pick(&WIDTHS);
    let precision = rng.pick(&[Precision::F32, Precision::F64]);
    let op = rng.pick(&ALU_OPS);
    match rng.below(SAMPLE_INSTRUCTION_KINDS) {
        0 => Inst::AluRR {
            op,
            width,
            dst: gpr(rng),
            src: gpr(rng),
        },
        1 => Inst::AluRI {
            op,
            width,
            dst: gpr(rng),
            imm: imm(rng, width),
        },
        2 => Inst::AluRM {
            op,
            width,
            dst: gpr(rng),
            src: mem(rng),
        },
        3 => Inst::AluMR {
            op,
            width,
            dst: mem(rng),
            src: gpr(rng),
        },
        4 => Inst::AluMI {
            op,
            width,
            dst: mem(rng),
            imm: imm(rng, width),
        },
        5 => {
            let op = if op == AluOp::Cmp { AluOp::Add } else { op };
            Inst::LockAluMR {
                op,
                width,
                dst: mem(rng),
                src: gpr(rng),
            }
        }
        6 => Inst::TestRR {
            width,
            dst: gpr(rng),
            src: gpr(rng),
        },
        7 => match rng.below(6) {
            0 => Inst::TestRI {
                width,
                dst: gpr(rng),
                imm: imm(rng, width),
            },
            1 => Inst::TestMI {
                width,
                dst: mem(rng),
                imm: imm(rng, width),
            },
            2 => Inst::TestMR {
                width,
                dst: mem(rng),
                src: gpr(rng),
            },
            3 => {
                let w = if rng.below(2) == 0 { Width::W64 } else { Width::W32 };
                let bit = rng.below(if w == Width::W64 { 64 } else { 32 }) as u8;
                Inst::BtRI {
                    width: w,
                    dst: gpr(rng),
                    bit,
                }
            }
            4 => Inst::BtRR {
                width: wide(rng),
                dst: gpr(rng),
                bit: gpr(rng),
            },
            _ => {
                let w = if rng.below(2) == 0 { Width::W64 } else { Width::W32 };
                let bit = rng.below(if w == Width::W64 { 64 } else { 32 }) as u8;
                let op = match rng.below(3) {
                    0 => BitImmOp::Bts,
                    1 => BitImmOp::Btr,
                    _ => BitImmOp::Btc,
                };
                Inst::BitRI {
                    op,
                    width: w,
                    dst: gpr(rng),
                    bit,
                }
            }
        },
        8 => Inst::MovRR {
            width,
            dst: gpr(rng),
            src: gpr(rng),
        },
        9 => Inst::MovRI {
            width,
            dst: gpr(rng),
            imm: mov_imm(rng, width),
        },
        10 => Inst::Load {
            width,
            dst: gpr(rng),
            src: mem(rng),
        },
        11 => Inst::Store {
            width,
            dst: mem(rng),
            src: gpr(rng),
        },
        12 => Inst::StoreI {
            width,
            dst: mem(rng),
            imm: imm(rng, width),
        },
        13 => {
            let (from, to) = extension(rng, false);
            Inst::MovzxRR {
                from,
                to,
                dst: gpr(rng),
                src: gpr(rng),
            }
        }
        14 => {
            let (from, to) = extension(rng, false);
            Inst::MovzxRM {
                from,
                to,
                dst: gpr(rng),
                src: mem(rng),
            }
        }
        15 => {
            let (from, to) = extension(rng, true);
            Inst::MovsxRR {
                from,
                to,
                dst: gpr(rng),
                src: gpr(rng),
            }
        }
        16 => {
            let (from, to) = extension(rng, true);
            Inst::MovsxRM {
                from,
                to,
                dst: gpr(rng),
                src: mem(rng),
            }
        }
        17 => Inst::Lea {
            width: rng.pick(&[Width::W32, Width::W64]),
            dst: gpr(rng),
            src: mem(rng),
        },
        18 => Inst::ShiftRI {
            op: rng.pick(&SHIFT_OPS),
            width,
            dst: gpr(rng),
            amount: rng.below(width.bits() as u64) as u8,
        },
        19 => Inst::ShiftRCl {
            op: rng.pick(&SHIFT_OPS),
            width,
            dst: gpr(rng),
        },
        20 => {
            let width = wide(rng);
            let op = rng.pick(&[DoubleShiftOp::Shld, DoubleShiftOp::Shrd]);
            Inst::DoubleShiftRI {
                op,
                width,
                dst: gpr(rng),
                src: gpr(rng),
                amount: rng.below(width.bits() as u64) as u8,
            }
        }
        21 => Inst::DoubleShiftRCl {
            op: rng.pick(&[DoubleShiftOp::Shld, DoubleShiftOp::Shrd]),
            width: wide(rng),
            dst: gpr(rng),
            src: gpr(rng),
        },
        22 => Inst::Unary {
            op: rng.pick(&UNARY_OPS),
            width,
            dst: gpr(rng),
        },
        23 => Inst::ImulRR {
            width: wide(rng),
            dst: gpr(rng),
            src: gpr(rng),
        },
        24 => Inst::ImulRM {
            width: wide(rng),
            dst: gpr(rng),
            src: mem(rng),
        },
        25 => {
            let width = wide(rng);
            if rng.below(2) == 0 {
                Inst::ImulRRI {
                    width,
                    dst: gpr(rng),
                    src: gpr(rng),
                    imm: imm(rng, width),
                }
            } else {
                Inst::ImulRMI {
                    width,
                    dst: gpr(rng),
                    src: mem(rng),
                    imm: imm(rng, width),
                }
            }
        }
        26 => Inst::SignExtendAccumulator { width },
        27 => Inst::Setcc {
            cond: rng.pick(&CONDS),
            dst: gpr(rng),
        },
        28 => Inst::CmovRR {
            cond: rng.pick(&CONDS),
            width: wide(rng),
            dst: gpr(rng),
            src: gpr(rng),
        },
        29 => Inst::CmovRM {
            cond: rng.pick(&CONDS),
            width: wide(rng),
            dst: gpr(rng),
            src: mem(rng),
        },
        30 => Inst::BitCount {
            op: rng.pick(&BIT_COUNT_OPS),
            width: wide(rng),
            dst: gpr(rng),
            src: gpr(rng),
        },
        31 => Inst::Bswap {
            width: rng.pick(&[Width::W32, Width::W64]),
            dst: gpr(rng),
        },
        32 => Inst::Push { src: gpr(rng) },
        33 => Inst::Pop { dst: gpr(rng) },
        34 => Inst::XchgMR {
            width,
            dst: mem(rng),
            src: gpr(rng),
        },
        35 => Inst::LockXadd {
            width,
            dst: mem(rng),
            src: gpr(rng),
        },
        36 => Inst::LockCmpxchg {
            width,
            dst: mem(rng),
            src: gpr(rng),
        },
        37 => match rng.below(16) {
            8 => Inst::LockCmpxchg16b { dst: mem(rng) },
            9 => Inst::Cld,
            10 => Inst::Inc { width, dst: gpr(rng) },
            11 => Inst::Dec { width, dst: gpr(rng) },
            12 => Inst::IncM { width, dst: mem(rng) },
            13 => Inst::DecM { width, dst: mem(rng) },
            14 => Inst::PrefetchT0 { src: mem(rng) },
            0 => Inst::Mfence,
            1 => Inst::Ret,
            2 => Inst::Ud2,
            3 => Inst::Int3,
            4 => Inst::Nop,
            5 => Inst::RepMovsb,
            6 => Inst::RepStosb,
            _ => Inst::Call {
                target: Symbol(rng.below(8) as u32),
            },
        },
        38 => Inst::Jmp { target: rng.pick(labels) },
        39 => Inst::Jcc {
            cond: rng.pick(&CONDS),
            target: rng.pick(labels),
        },
        40 => match rng.below(4) {
            0 => Inst::JmpR { target: gpr(rng) },
            1 => Inst::JmpM { target: mem(rng) },
            2 => Inst::CallR { target: gpr(rng) },
            _ => Inst::CallM { target: mem(rng) },
        },
        41 => Inst::SseRR {
            op: rng.pick(&SSE_OPS),
            precision,
            dst: xmm(rng),
            src: xmm(rng),
        },
        42 => Inst::SseRM {
            op: rng.pick(&SSE_OPS),
            precision,
            dst: xmm(rng),
            src: mem(rng),
        },
        43 => Inst::MovapsRR {
            dst: xmm(rng),
            src: xmm(rng),
        },
        44 => Inst::LoadScalar {
            precision,
            dst: xmm(rng),
            src: mem(rng),
        },
        45 => Inst::StoreScalar {
            precision,
            dst: mem(rng),
            src: xmm(rng),
        },
        46 => Inst::LoadVector {
            dst: xmm(rng),
            src: mem(rng),
        },
        47 => Inst::StoreVector {
            dst: mem(rng),
            src: xmm(rng),
        },
        48 => Inst::MovToXmm {
            width: rng.pick(&[Width::W32, Width::W64]),
            dst: xmm(rng),
            src: gpr(rng),
        },
        49 => Inst::MovFromXmm {
            width: rng.pick(&[Width::W32, Width::W64]),
            dst: gpr(rng),
            src: xmm(rng),
        },
        50 => Inst::Ucomi {
            precision,
            left: xmm(rng),
            right: xmm(rng),
        },
        51 => Inst::UcomiRM {
            precision,
            left: xmm(rng),
            right: mem(rng),
        },
        52 => Inst::CvtIntToFloat {
            width: rng.pick(&[Width::W32, Width::W64]),
            precision,
            dst: xmm(rng),
            src: gpr(rng),
        },
        53 => Inst::CvtFloatToInt {
            width: rng.pick(&[Width::W32, Width::W64]),
            precision,
            dst: gpr(rng),
            src: xmm(rng),
        },
        54 => Inst::CvtFloatToFloat {
            from: precision,
            dst: xmm(rng),
            src: xmm(rng),
        },
        56 => match rng.below(2) {
            0 => Inst::PushM { src: mem(rng) },
            _ => Inst::PopM { dst: mem(rng) },
        },
        57 => Inst::CmpScalar {
            predicate: rng.pick(&FLOAT_PREDICATES),
            precision,
            dst: xmm(rng),
            src: xmm(rng),
        },
        59 => match rng.below(6) {
            0 => Inst::Packed {
                op: rng.pick(&crate::packed::PACKED_OPS),
                dst: xmm(rng),
                src: xmm(rng),
            },
            1 => Inst::PackedRM {
                op: rng.pick(&crate::packed::PACKED_OPS),
                dst: xmm(rng),
                src: mem(rng),
            },
            2 => Inst::PackedImm {
                op: rng.pick(&crate::packed::PACKED_IMM_OPS),
                dst: xmm(rng),
                src: xmm(rng),
                imm: rng.below(256) as u8,
            },
            3 => Inst::PackedImmRM {
                op: rng.pick(&crate::packed::PACKED_IMM_OPS),
                dst: xmm(rng),
                src: mem(rng),
                imm: rng.below(256) as u8,
            },
            4 => Inst::PackedShiftImm {
                op: rng.pick(&crate::packed::PACKED_SHIFT_OPS),
                dst: xmm(rng),
                imm: rng.below(256) as u8,
            },
            _ => Inst::Movmsk {
                op: rng.pick(&[
                    crate::packed::MovmskOp::Pmovmskb,
                    crate::packed::MovmskOp::Movmskps,
                    crate::packed::MovmskOp::Movmskpd,
                ]),
                dst: gpr(rng),
                src: xmm(rng),
            },
        },
        60 => match rng.below(5) {
            0 => Inst::Pextrw {
                dst: gpr(rng),
                src: xmm(rng),
                imm: rng.below(8) as u8,
            },
            1 => Inst::Pinsrw {
                dst: xmm(rng),
                src: gpr(rng),
                imm: rng.below(8) as u8,
            },
            2 => {
                let w = rng.pick(&[Width::W8, Width::W32, Width::W64]);
                let lim = match w {
                    Width::W8 => 16,
                    Width::W32 => 4,
                    _ => 2,
                };
                Inst::Pextr {
                    width: w,
                    dst: gpr(rng),
                    src: xmm(rng),
                    imm: rng.below(lim) as u8,
                }
            }
            3 => {
                let w = rng.pick(&[Width::W8, Width::W32, Width::W64]);
                let lim = match w {
                    Width::W8 => 16,
                    Width::W32 => 4,
                    _ => 2,
                };
                Inst::Pinsr {
                    width: w,
                    dst: xmm(rng),
                    src: gpr(rng),
                    imm: rng.below(lim) as u8,
                }
            }
            _ => Inst::Crc32 {
                width: rng.pick(&WIDTHS),
                dst: gpr(rng),
                src: gpr(rng),
            },
        },
        58 => match rng.below(2) {
            0 => Inst::Punpcklqdq {
                dst: xmm(rng),
                src: xmm(rng),
            },
            _ => Inst::Movhlps {
                dst: xmm(rng),
                src: xmm(rng),
            },
        },
        61 => match rng.below(6) {
            0 => Inst::VexLoadDquYmm {
                dst: xmm(rng),
                src: mem(rng),
            },
            1 => Inst::VexStoreDquYmm {
                dst: mem(rng),
                src: xmm(rng),
            },
            2 => Inst::VexLoadDqaYmm {
                dst: xmm(rng),
                src: mem(rng),
            },
            3 => Inst::VexStoreDqaYmm {
                dst: mem(rng),
                src: xmm(rng),
            },
            4 => Inst::VexMovYmm {
                dst: xmm(rng),
                src: xmm(rng),
            },
            _ => Inst::Vzeroupper,
        },
        62 => match rng.below(6) {
            0 => Inst::VexBroadcast {
                op: rng.pick(&VEX_BROADCAST_OPS),
                wide: rng.chance(1, 2),
                dst: xmm(rng),
                src: xmm(rng),
            },
            1 => Inst::VexBroadcastI128 {
                dst: xmm(rng),
                src: mem(rng),
            },
            2 => Inst::VexInsertI128 {
                dst: xmm(rng),
                src1: xmm(rng),
                src2: xmm(rng),
                imm: rng.below(2) as u8,
            },
            3 => Inst::VexExtractI128 {
                dst: xmm(rng),
                src: xmm(rng),
                imm: rng.below(2) as u8,
            },
            4 => Inst::VexMovToXmm {
                width: rng.pick(&[Width::W32, Width::W64]),
                dst: xmm(rng),
                src: gpr(rng),
            },
            _ => Inst::VexMovFromXmm {
                width: rng.pick(&[Width::W32, Width::W64]),
                dst: gpr(rng),
                src: xmm(rng),
            },
        },
        63 => match rng.below(6) {
            0 => Inst::VexPackedRR {
                op: rng.pick(&VEX_PACKED_OPS),
                wide: rng.chance(1, 2),
                dst: xmm(rng),
                src1: xmm(rng),
                src2: xmm(rng),
            },
            1 => Inst::VexPackedRM {
                op: rng.pick(&VEX_PACKED_OPS),
                wide: rng.chance(1, 2),
                dst: xmm(rng),
                src1: xmm(rng),
                src2: mem(rng),
            },
            2 => Inst::VexPackedImmRR {
                op: rng.pick(&VEX_PACKED_IMM_OPS),
                wide: rng.chance(1, 2),
                dst: xmm(rng),
                src1: xmm(rng),
                src2: xmm(rng),
                imm: rng.below(256) as u8,
            },
            3 => Inst::VexPackedImmRM {
                op: rng.pick(&VEX_PACKED_IMM_OPS),
                wide: rng.chance(1, 2),
                dst: xmm(rng),
                src1: xmm(rng),
                src2: mem(rng),
                imm: rng.below(256) as u8,
            },
            4 => Inst::VexShuffleImm {
                op: rng.pick(&VEX_SHUFFLE_IMM_OPS),
                wide: rng.chance(1, 2),
                dst: xmm(rng),
                src: xmm(rng),
                imm: rng.below(256) as u8,
            },
            _ => Inst::VexShuffleImmRM {
                op: rng.pick(&VEX_SHUFFLE_IMM_OPS),
                wide: rng.chance(1, 2),
                dst: xmm(rng),
                src: mem(rng),
                imm: rng.below(256) as u8,
            },
        },
        64 => match rng.below(8) {
            0 => Inst::VexShiftImm {
                op: rng.pick(&VEX_SHIFT_IMM_OPS),
                wide: rng.chance(1, 2),
                dst: xmm(rng),
                src: xmm(rng),
                imm: rng.below(64) as u8,
            },
            1 => Inst::VexPblendvb {
                wide: rng.chance(1, 2),
                dst: xmm(rng),
                src1: xmm(rng),
                src2: xmm(rng),
                mask: xmm(rng),
            },
            2 => Inst::VexMovmsk {
                op: rng.pick(&[
                    crate::packed::MovmskOp::Pmovmskb,
                    crate::packed::MovmskOp::Movmskps,
                    crate::packed::MovmskOp::Movmskpd,
                ]),
                wide: rng.chance(1, 2),
                dst: gpr(rng),
                src: xmm(rng),
            },
            3 => Inst::VexPtest {
                wide: rng.chance(1, 2),
                a: xmm(rng),
                b: xmm(rng),
            },
            4 => Inst::VexLoadXmm {
                dst: xmm(rng),
                src: mem(rng),
            },
            5 => Inst::VexFma {
                kind: rng.pick(&[
                    crate::inst::VexFmaKind::Fmadd213,
                    crate::inst::VexFmaKind::Fmsub213,
                    crate::inst::VexFmaKind::Fnmadd213,
                    crate::inst::VexFmaKind::Fnmsub213,
                    crate::inst::VexFmaKind::Fmadd231,
                    crate::inst::VexFmaKind::Fmsub231,
                    crate::inst::VexFmaKind::Fnmadd231,
                    crate::inst::VexFmaKind::Fnmsub231,
                ]),
                wide: rng.chance(1, 2),
                precision,
                scalar: rng.chance(1, 2),
                dst: xmm(rng),
                src1: xmm(rng),
                src2: xmm(rng),
            },
            6 => Inst::VexFmaMem {
                kind: rng.pick(&[
                    crate::inst::VexFmaKind::Fmadd213,
                    crate::inst::VexFmaKind::Fmsub213,
                    crate::inst::VexFmaKind::Fnmadd213,
                    crate::inst::VexFmaKind::Fnmsub213,
                    crate::inst::VexFmaKind::Fmadd231,
                    crate::inst::VexFmaKind::Fmsub231,
                    crate::inst::VexFmaKind::Fnmadd231,
                    crate::inst::VexFmaKind::Fnmsub231,
                ]),
                wide: rng.chance(1, 2),
                precision,
                scalar: rng.chance(1, 2),
                dst: xmm(rng),
                src1: xmm(rng),
                src2: mem(rng),
            },
            _ => Inst::VexStoreXmm {
                dst: mem(rng),
                src: xmm(rng),
            },
        },
        65 => match rng.below(17) {
            0 => Inst::EvexLoadZmm {
                dst: Xmm::new(rng.below(32) as u8),
                src: mem(rng),
                fp: rng.chance(1, 2),
            },
            1 => Inst::EvexStoreZmm {
                dst: mem(rng),
                src: Xmm::new(rng.below(32) as u8),
                fp: rng.chance(1, 2),
            },
            2 => Inst::EvexMovZmm {
                dst: Xmm::new(rng.below(32) as u8),
                src: Xmm::new(rng.below(32) as u8),
            },
            10 => Inst::EvexMovXmm {
                dst: Xmm::new(rng.below(32) as u8),
                src: Xmm::new(rng.below(32) as u8),
            },
            11 => Inst::EvexLoadXmm {
                dst: Xmm::new(rng.below(32) as u8),
                src: mem(rng),
            },
            12 => Inst::EvexStoreXmm {
                dst: mem(rng),
                src: Xmm::new(rng.below(32) as u8),
            },
            13 => Inst::EvexMovqLoad {
                dst: Xmm::new(rng.below(32) as u8),
                src: mem(rng),
            },
            14 => Inst::EvexMovqStore {
                dst: mem(rng),
                src: Xmm::new(rng.below(32) as u8),
            },
            15 => Inst::EvexMovqToXmm {
                dst: Xmm::new(rng.below(32) as u8),
                src: gpr(rng),
            },
            16 => Inst::EvexMovqFromXmm {
                dst: gpr(rng),
                src: Xmm::new(rng.below(32) as u8),
            },
            3 => Inst::EvexBroadcastI32x4 {
                dst: Xmm::new(rng.below(32) as u8),
                src: mem(rng),
            },
            4 => Inst::EvexExtractI64x4 {
                dst: Xmm::new(rng.below(32) as u8),
                src: Xmm::new(rng.below(32) as u8),
                imm: rng.below(2) as u8,
            },
            5 => Inst::EvexInsertI64x4 {
                dst: Xmm::new(rng.below(32) as u8),
                src1: Xmm::new(rng.below(32) as u8),
                src2: Xmm::new(rng.below(32) as u8),
                imm: rng.below(2) as u8,
            },
            6 => Inst::EvexPackedRR {
                op: rng.pick(&EVEX_PACKED_OPS),
                width: EvexWidth::W512,
                dst: Xmm::new(rng.below(32) as u8),
                src1: Xmm::new(rng.below(32) as u8),
                src2: Xmm::new(rng.below(32) as u8),
            },
            7 => Inst::EvexPackedRM {
                op: rng.pick(&EVEX_PACKED_OPS),
                width: EvexWidth::W512,
                dst: Xmm::new(rng.below(32) as u8),
                src1: Xmm::new(rng.below(32) as u8),
                src2: mem(rng),
            },
            8 => Inst::EvexBroadcastQFromGpr {
                dst: Xmm::new(rng.below(32) as u8),
                src: gpr(rng),
            },
            _ => Inst::EvexRotateImm {
                right: rng.chance(1, 2),
                qword: rng.chance(1, 2),
                width: rng.pick(&EVEX_WIDTHS),
                dst: Xmm::new(rng.below(32) as u8),
                src: Xmm::new(rng.below(32) as u8),
                imm: rng.below(64) as u8,
            },
        },
        66 => match rng.below(9) {
            0 => Inst::EvexShiftImm {
                op: rng.pick(&VEX_SHIFT_IMM_OPS),
                width: EvexWidth::W512,
                dst: xmm(rng),
                src: xmm(rng),
                imm: rng.below(64) as u8,
            },
            1 => Inst::EvexShuffleImm {
                op: rng.pick(&VEX_SHUFFLE_IMM_OPS),
                width: EvexWidth::W512,
                dst: xmm(rng),
                src: xmm(rng),
                imm: rng.below(256) as u8,
            },
            2 => Inst::EvexAlignD {
                width: rng.pick(&EVEX_WIDTHS),
                dst: xmm(rng),
                src1: xmm(rng),
                src2: xmm(rng),
                imm: rng.below(16) as u8,
            },
            8 => Inst::EvexShufpd {
                width: rng.pick(&EVEX_WIDTHS),
                dst: Xmm::new(rng.below(32) as u8),
                src1: Xmm::new(rng.below(32) as u8),
                src2: Xmm::new(rng.below(32) as u8),
                imm: rng.below(256) as u8,
            },
            3 => Inst::EvexFma {
                kind: rng.pick(&[
                    crate::inst::VexFmaKind::Fmadd213,
                    crate::inst::VexFmaKind::Fmsub213,
                    crate::inst::VexFmaKind::Fnmadd213,
                    crate::inst::VexFmaKind::Fnmsub213,
                    crate::inst::VexFmaKind::Fmadd231,
                    crate::inst::VexFmaKind::Fmsub231,
                    crate::inst::VexFmaKind::Fnmadd231,
                    crate::inst::VexFmaKind::Fnmsub231,
                ]),
                width: EvexWidth::W512,
                precision,
                dst: xmm(rng),
                src1: xmm(rng),
                src2: xmm(rng),
            },
            4 => Inst::EvexFmaMem {
                kind: rng.pick(&[
                    crate::inst::VexFmaKind::Fmadd213,
                    crate::inst::VexFmaKind::Fmsub213,
                    crate::inst::VexFmaKind::Fnmadd213,
                    crate::inst::VexFmaKind::Fnmsub213,
                    crate::inst::VexFmaKind::Fmadd231,
                    crate::inst::VexFmaKind::Fmsub231,
                    crate::inst::VexFmaKind::Fnmadd231,
                    crate::inst::VexFmaKind::Fnmsub231,
                ]),
                width: EvexWidth::W512,
                precision,
                dst: xmm(rng),
                src1: xmm(rng),
                src2: mem(rng),
            },
            5 => match rng.below(5) {
                0 => Inst::EvexCmpMaskRR {
                    op: rng.pick(&EVEX_CMP_MASK_OPS),
                    width: EvexWidth::W512,
                    dst_k: 1 + rng.below(7) as u8,
                    src1: xmm(rng),
                    src2: xmm(rng),
                },
                1 => Inst::EvexCmpMaskRM {
                    op: rng.pick(&EVEX_CMP_MASK_OPS),
                    width: EvexWidth::W512,
                    dst_k: 1 + rng.below(7) as u8,
                    src1: xmm(rng),
                    src2: mem(rng),
                },
                2 => Inst::EvexCmpImmRR {
                    unsigned: rng.chance(1, 2),
                    width: EvexWidth::W512,
                    dst_k: 1 + rng.below(7) as u8,
                    src1: xmm(rng),
                    src2: xmm(rng),
                    imm: rng.below(8) as u8,
                },
                3 => Inst::EvexCmpImmRM {
                    unsigned: rng.chance(1, 2),
                    width: EvexWidth::W512,
                    dst_k: 1 + rng.below(7) as u8,
                    src1: xmm(rng),
                    src2: mem(rng),
                    imm: rng.below(8) as u8,
                },
                _ => Inst::EvexIfmaRR {
                    op: rng.pick(&crate::inst::EVEX_IFMA_OPS),
                    width: rng.pick(&EVEX_WIDTHS),
                    dst: xmm(rng),
                    src1: xmm(rng),
                    src2: xmm(rng),
                },
            },
            6 => {
                if rng.chance(1, 2) {
                    Inst::KmovQFromK {
                        dst: gpr(rng),
                        src_k: 1 + rng.below(7) as u8,
                    }
                } else {
                    Inst::EvexIfmaRM {
                        op: rng.pick(&crate::inst::EVEX_IFMA_OPS),
                        width: rng.pick(&EVEX_WIDTHS),
                        dst: xmm(rng),
                        src1: xmm(rng),
                        src2: mem(rng),
                    }
                }
            }
            _ => Inst::KortestQ {
                a_k: 1 + rng.below(7) as u8,
                b_k: 1 + rng.below(7) as u8,
            },
        },
        67 => {
            let w = if rng.below(2) == 0 { Width::W64 } else { Width::W32 };
            match rng.below(12) {
                0 => Inst::AndnRR {
                    width: w,
                    dst: gpr(rng),
                    src1: gpr(rng),
                    src2: gpr(rng),
                },
                1 => Inst::AndnRM {
                    width: w,
                    dst: gpr(rng),
                    src1: gpr(rng),
                    src2: mem(rng),
                },
                2 => Inst::RorxRI {
                    width: w,
                    dst: gpr(rng),
                    src: gpr(rng),
                    amount: rng.below(if w == Width::W64 { 64 } else { 32 }) as u8,
                },
                3 => Inst::RorxMI {
                    width: w,
                    dst: gpr(rng),
                    src: mem(rng),
                    amount: rng.below(if w == Width::W64 { 64 } else { 32 }) as u8,
                },
                4 => Inst::MulxRR {
                    width: w,
                    dst_hi: gpr(rng),
                    dst_lo: gpr(rng),
                    src: gpr(rng),
                },
                5 => Inst::MulxRM {
                    width: w,
                    dst_hi: gpr(rng),
                    dst_lo: gpr(rng),
                    src: mem(rng),
                },
                6 => Inst::AdcxRR {
                    width: w,
                    dst: gpr(rng),
                    src: gpr(rng),
                },
                7 => Inst::AdcxRM {
                    width: w,
                    dst: gpr(rng),
                    src: mem(rng),
                },
                8 => Inst::AdoxRR {
                    width: w,
                    dst: gpr(rng),
                    src: gpr(rng),
                },
                9 => Inst::AdoxRM {
                    width: w,
                    dst: gpr(rng),
                    src: mem(rng),
                },
                10 => Inst::EvexTernlogRR {
                    qword: rng.chance(1, 2),
                    width: rng.pick(&EVEX_WIDTHS),
                    dst: xmm(rng),
                    src1: xmm(rng),
                    src2: xmm(rng),
                    imm: rng.below(256) as u8,
                },
                _ => Inst::EvexTernlogRM {
                    qword: rng.chance(1, 2),
                    width: rng.pick(&EVEX_WIDTHS),
                    dst: xmm(rng),
                    src1: xmm(rng),
                    src2: mem(rng),
                    imm: rng.below(256) as u8,
                },
            }
        }
        _ => match rng.below(2) {
            0 => Inst::Logic {
                op: rng.pick(&LOGIC_OPS),
                precision,
                dst: xmm(rng),
                src: xmm(rng),
            },
            _ => Inst::Pxor {
                dst: xmm(rng),
                src: xmm(rng),
            },
        },
    }
}

pub fn encode_sample(seed: u64, instruction_count: u32) -> EncodedSample {
    assert!(instruction_count > 0);
    assert!(instruction_count <= SAMPLE_INSTRUCTIONS_MAX);
    let mut rng = Rng::new(seed);
    let mut encoder = Encoder::new();
    let labels: Vec<Label> = (0..=instruction_count).map(|_| encoder.label()).collect();
    let mut instructions = Vec::with_capacity(instruction_count as usize);
    let mut starts = Vec::with_capacity(instruction_count as usize + 1);
    for index in 0..instruction_count as usize {
        encoder.bind(labels[index]);
        let inst = sample_instruction(&mut rng, &labels);
        starts.push(encoder.offset());
        encoder.emit(&inst);
        instructions.push(inst);
    }
    encoder.bind(labels[instruction_count as usize]);
    starts.push(encoder.offset());
    let finished = encoder.finish();
    assert!(finished.is_ok());
    let mut expected = Vec::with_capacity(instructions.len());
    for (index, inst) in instructions.iter().enumerate() {
        let end = encoder.final_offset(starts[index + 1]) as i64;
        let text = match *inst {
            Inst::Jmp { target } => format!("jmp {}", encoder.label_offset(target) as i64 - end),
            Inst::Jcc { cond, target } => format!("j{} {}", cond.suffix(), encoder.label_offset(target) as i64 - end),
            _ => inst.to_string(),
        };
        expected.push(text);
    }
    EncodedSample {
        instructions,
        bytes: std::mem::take(&mut encoder.bytes),
        expected,
    }
}

pub fn llvm_mc_input(bytes: &[u8]) -> String {
    let mut text = String::with_capacity(bytes.len() * 5);
    for byte in bytes {
        text.push_str(&format!("0x{byte:02x} "));
    }
    text.push('\n');
    text
}
