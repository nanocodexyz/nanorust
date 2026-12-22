use crate::encode::Sym;
use crate::encode::{EncodeError, Encoder, Label, encode_mem, encode_pair, gs, gz, logical_immediate, range, shift_amount, vr};
use crate::inst::{
    AddOp, Addr, BitfieldOp, CcmpOperand, CselOp, Extend, FpMulAddOp, FpUnOp, IndexExtend, Inst, LogicImmOp, LogicOp, MemOp, MemSize,
    MovOp, MulOp, Op1, Op2, PairClass, PairMode, PairOp, Shift,
};
use crate::minst::{CallTarget, MInst, PAIR_LOOP_REGS, PairLoopOp, RmwKind};
use crate::regmap::map_regs;
use crate::regs::{Cond, Reg as Hw, Size};
use nanorust_abi::STACK_ALIGN_BYTES;
use nanorust_codegen::{Allocation, Edit, Location, MachFunction, PReg, PRegSet, RegClass};
use nanorust_index::DenseBitSet;
use nanorust_ir::CallConv;
use nanorust_object::RelocKind;
use nanorust_object::unwind::Cfi;

pub const SPILL_SLOT_BYTES: u32 = 8;
pub const VECTOR_SPILL_SLOT_BYTES: u32 = 16;
pub const FRAME_BYTES_MAX: u32 = 1 << 24;
pub const SPILL_AREA_MAX_BYTES: u32 = 32760;
pub const EMIT_SCRATCH: u8 = 16;
const STACK_PROBE_PAGE_BYTES: u64 = 4096;
const STACK_PROBE_TARGET: u8 = 17;
pub const WIDE_SCRATCH: u8 = 15;
pub const INT_PAIRS: [(u8, u8); 5] = [(19, 20), (21, 22), (23, 24), (25, 26), (27, 28)];
pub const PRESERVE_MOST_INT_PAIRS: [(u8, u8); 4] = [(9, 10), (11, 12), (13, 14), (14, 15)];
pub const FLOAT_PAIRS: [(u8, u8); 4] = [(8, 9), (10, 11), (12, 13), (14, 15)];
pub const DWARF_FP: u16 = 29;
pub const DWARF_LR: u16 = 30;
pub const DWARF_V0: u16 = 64;

#[derive(Clone, Debug, Default)]
pub struct Frame {
    pub int_pairs: Vec<(u8, u8)>,
    pub float_pairs: Vec<(u8, u8)>,
    pub spill_base: u32,
    pub slot_base: u32,
    pub slot_offsets: Vec<u32>,
    pub body_bytes: u32,
    pub realign_bytes: u32,
    pub frameless: bool,
    pub leaf_frameless: bool,
    pub preindex_frame: bool,
    pub preindex_total: u32,
    pub wide: bool,
    pub vector: bool,
}

impl Frame {
    #[allow(clippy::too_many_arguments)]
    pub fn layout(
        &mut self,
        slots: &[(u32, u32)],
        spill_slots: u32,
        outgoing_bytes: u32,
        outgoing_align: u32,
        used: PRegSet,
        has_calls: bool,
        wide: bool,
        vector: bool,
        call_conv: CallConv,
    ) -> bool {
        self.int_pairs.clear();
        self.float_pairs.clear();
        if call_conv != CallConv::PreserveNone || nanorust_sim_core::armed(nanorust_sim_core::Canary::Aarch64PreserveNoneSaves) {
            for &(lo, hi) in &INT_PAIRS {
                if used.contains(PReg::new(RegClass::Int, lo)) || used.contains(PReg::new(RegClass::Int, hi)) {
                    self.int_pairs.push((lo, hi));
                }
            }
            if call_conv == CallConv::PreserveMost && !nanorust_sim_core::armed(nanorust_sim_core::Canary::PreserveMostSaves) {
                let mut clobbered = used;
                if wide {
                    clobbered.insert(PReg::new(RegClass::Int, WIDE_SCRATCH));
                }
                for &(lo, hi) in &PRESERVE_MOST_INT_PAIRS {
                    if clobbered.contains(PReg::new(RegClass::Int, lo)) || clobbered.contains(PReg::new(RegClass::Int, hi)) {
                        self.int_pairs.push((lo, hi));
                    }
                }
            }
            for &(lo, hi) in &FLOAT_PAIRS {
                if used.contains(PReg::new(RegClass::Float, lo)) || used.contains(PReg::new(RegClass::Float, hi)) {
                    self.float_pairs.push((lo, hi));
                }
            }
        }
        let spill_base = u64::from(outgoing_bytes).next_multiple_of(u64::from(STACK_ALIGN_BYTES));
        let slot_bytes = if vector { VECTOR_SPILL_SLOT_BYTES } else { SPILL_SLOT_BYTES };
        let spill_end = spill_base + u64::from(spill_slots) * u64::from(slot_bytes);
        if spill_end > u64::from(SPILL_AREA_MAX_BYTES) && !wide {
            return false;
        }
        let max_align = slots
            .iter()
            .map(|&(_, align)| align)
            .max()
            .unwrap_or(1)
            .max(outgoing_align)
            .max(STACK_ALIGN_BYTES);
        let slot_base = spill_end.next_multiple_of(u64::from(max_align));
        let mut cursor = 0u64;
        self.slot_offsets.clear();
        for &(size, align) in slots {
            assert!(align.is_power_of_two() && align <= max_align);
            cursor = cursor.next_multiple_of(u64::from(align.max(1)));
            self.slot_offsets.push(cursor as u32);
            cursor += u64::from(size);
        }
        let body = (slot_base + cursor).next_multiple_of(u64::from(STACK_ALIGN_BYTES));
        if body > u64::from(SPILL_AREA_MAX_BYTES) && !wide {
            return false;
        }
        if body > u64::from(FRAME_BYTES_MAX) {
            return false;
        }
        let realign_bytes = if max_align > STACK_ALIGN_BYTES { max_align } else { 0 };
        self.leaf_frameless = !has_calls && realign_bytes == 0;
        self.frameless = !has_calls && body == 0 && realign_bytes == 0 && self.int_pairs.is_empty() && self.float_pairs.is_empty();
        self.preindex_frame = false;
        self.preindex_total = 0;
        self.spill_base = spill_base as u32;
        self.slot_base = slot_base as u32;
        self.body_bytes = body as u32;
        self.realign_bytes = realign_bytes;
        self.wide = wide;
        self.vector = vector;
        if body == 0 && outgoing_bytes == 0 && realign_bytes == 0 && !self.frameless {
            let total = if self.leaf_frameless {
                16 * self.pair_count()
            } else {
                16 + 16 * self.pair_count()
            };
            if total > 0 && total <= 504 {
                self.preindex_frame = true;
                self.preindex_total = total;
            }
        }
        true
    }

    fn pair_count(&self) -> u32 {
        (self.int_pairs.len() + self.float_pairs.len()) as u32
    }

    fn leaf_frame_bytes(&self) -> u32 {
        self.body_bytes + 16 * self.pair_count()
    }

    fn incoming_arg_base(&self) -> (Hw, i64) {
        if self.frameless {
            (Hw::SP, 0)
        } else if self.leaf_frameless {
            (Hw::SP, i64::from(self.leaf_frame_bytes()))
        } else {
            (Hw::FP, 16)
        }
    }

    fn compact_frame_bytes(&self) -> Option<u32> {
        if self.realign_bytes != 0 {
            return None;
        }
        let total = 16 + 16 * self.pair_count() + self.body_bytes;
        (total <= 504).then_some(total)
    }

    fn spill_offset(&self, slot: u32) -> u64 {
        let slot_bytes = if self.vector { VECTOR_SPILL_SLOT_BYTES } else { SPILL_SLOT_BYTES };
        u64::from(self.spill_base) + u64::from(slot) * u64::from(slot_bytes)
    }
}

#[inline(always)]
fn hw(preg: PReg) -> Hw {
    match preg.class() {
        RegClass::Int => Hw::x(preg.hardware()),
        RegClass::Float => Hw::v(preg.hardware()),
    }
}

#[inline(always)]
fn map_hw(reg: Hw, pregs: &[PReg]) -> Hw {
    if reg.is_sp() || reg.is_zr() {
        reg
    } else {
        hw(pregs[reg.number() as usize])
    }
}

pub struct Emitter<'a> {
    pub encoder: &'a mut Encoder,
    pub frame: &'a Frame,
    pub cfi: Vec<(u32, Cfi)>,
    pub calls: Vec<(u32, u32, u32)>,
    zext32: u32,
    zext16: u32,
    zext8: u32,
    zext1: u32,
}

impl Emitter<'_> {
    #[inline]
    fn gpr_bit(reg: Hw) -> u32 {
        if reg.is_vector() || reg == Hw::SP || reg == Hw::ZR {
            0
        } else {
            1u32 << reg.number()
        }
    }

    #[inline]
    fn reset_zext(&mut self) {
        self.zext32 = 0;
        self.zext16 = 0;
        self.zext8 = 0;
        self.zext1 = 0;
    }

    #[inline]
    fn clear_zext(&mut self, reg: Hw) {
        let mask = !Self::gpr_bit(reg);
        self.zext32 &= mask;
        self.zext16 &= mask;
        self.zext8 &= mask;
        self.zext1 &= mask;
    }

    #[inline]
    fn set_zext(&mut self, reg: Hw, z32: bool, z16: bool, z8: bool, z1: bool) {
        let bit = Self::gpr_bit(reg);
        if bit == 0 {
            return;
        }
        let clear = !bit;
        self.zext32 = (self.zext32 & clear) | if z32 { bit } else { 0 };
        self.zext16 = (self.zext16 & clear) | if z16 { bit } else { 0 };
        self.zext8 = (self.zext8 & clear) | if z8 { bit } else { 0 };
        self.zext1 = (self.zext1 & clear) | if z1 { bit } else { 0 };
    }

    #[inline]
    fn copy_zext(&mut self, dst: Hw, src: Hw, w32: bool) {
        let dbit = Self::gpr_bit(dst);
        if dbit == 0 {
            return;
        }
        let sbit = Self::gpr_bit(src);
        let z32 = w32 || (sbit != 0 && (self.zext32 & sbit) != 0);
        let z16 = sbit != 0 && (self.zext16 & sbit) != 0;
        let z8 = sbit != 0 && (self.zext8 & sbit) != 0;
        let z1 = sbit != 0 && (self.zext1 & sbit) != 0;
        self.set_zext(dst, z32, z16, z8, z1);
    }

    #[inline]
    fn update_mem_zext(&mut self, op: MemOp, rt: Hw) {
        match op {
            MemOp::Ldrb => self.set_zext(rt, true, true, true, false),
            MemOp::Ldrh => self.set_zext(rt, true, true, false, false),
            MemOp::LdrW | MemOp::LdrsbW | MemOp::LdrshW => self.set_zext(rt, true, false, false, false),
            MemOp::LdrX | MemOp::LdrsbX | MemOp::LdrshX | MemOp::Ldrsw => self.clear_zext(rt),
            MemOp::Strb
            | MemOp::Strh
            | MemOp::StrW
            | MemOp::StrX
            | MemOp::StrB
            | MemOp::StrH
            | MemOp::StrS
            | MemOp::StrD
            | MemOp::StrQ
            | MemOp::LdrB
            | MemOp::LdrH
            | MemOp::LdrS
            | MemOp::LdrD
            | MemOp::LdrQ => {}
        }
    }

    fn update_zext(&mut self, inst: Inst) {
        match inst {
            Inst::AddImm { size, rd, .. }
            | Inst::AddShifted { size, rd, .. }
            | Inst::AddExtended { size, rd, .. }
            | Inst::AddCarry { size, rd, .. }
            | Inst::Extr { size, rd, .. }
            | Inst::DataProc2 { size, rd, .. }
            | Inst::DataProc1 { size, rd, .. }
            | Inst::FpToInt { size, rd, .. }
            | Inst::FmovToGpr { size, rd, .. } => {
                self.set_zext(rd, size == Size::W, false, false, false);
            }
            Inst::MulAdd { op, size, rd, .. } => {
                let z32 = size == Size::W && matches!(op, crate::inst::MulOp::Madd | crate::inst::MulOp::Msub);
                self.set_zext(rd, z32, false, false, false);
            }
            Inst::Logical {
                op,
                size,
                rd,
                rn,
                rm,
                shift,
                amount,
            } => {
                if op == LogicOp::Orr && rn == Hw::ZR && shift == Shift::Lsl && amount == 0 {
                    if rm == Hw::ZR {
                        self.set_zext(rd, true, true, true, true);
                    } else {
                        self.copy_zext(rd, rm, size == Size::W);
                    }
                } else {
                    self.set_zext(rd, size == Size::W, false, false, false);
                }
            }
            Inst::LogicalImm { op, size, rd, imm, .. } => {
                if matches!(op, LogicImmOp::And | LogicImmOp::Ands) {
                    let eff = if size == Size::W { imm & 0xffff_ffff } else { imm };
                    self.set_zext(
                        rd,
                        size == Size::W || eff <= u64::from(u32::MAX),
                        eff <= u64::from(u16::MAX),
                        eff <= u64::from(u8::MAX),
                        eff <= 1,
                    );
                } else {
                    self.set_zext(rd, size == Size::W, false, false, false);
                }
            }
            Inst::MovWide {
                op,
                size,
                rd,
                imm16,
                shift,
            } => match op {
                MovOp::Movz => {
                    let val = u64::from(imm16) << u32::from(shift);
                    self.set_zext(
                        rd,
                        size == Size::W || val <= u64::from(u32::MAX),
                        val <= u64::from(u16::MAX),
                        val <= u64::from(u8::MAX),
                        val <= 1,
                    );
                }
                MovOp::Movk => {
                    if size == Size::W {
                        self.set_zext(rd, true, false, false, false);
                    } else {
                        self.clear_zext(rd);
                    }
                }
                MovOp::Movn => {
                    self.set_zext(rd, size == Size::W, false, false, false);
                }
            },
            Inst::Bitfield {
                op, size, rd, immr, imms, ..
            } => {
                if op == BitfieldOp::Ubfm && immr == 0 {
                    self.set_zext(rd, size == Size::W || imms <= 31, imms <= 15, imms <= 7, imms == 0);
                } else {
                    self.set_zext(rd, size == Size::W, false, false, false);
                }
            }
            Inst::CondSel { op, size, rd, rn, rm, .. } => {
                if op == CselOp::Csinc && rn == Hw::ZR && rm == Hw::ZR {
                    self.set_zext(rd, true, true, true, true);
                } else {
                    self.set_zext(rd, size == Size::W, false, false, false);
                }
            }
            Inst::Mem { op, rt, addr } => {
                if let Addr::PreIndex { base, .. } | Addr::PostIndex { base, .. } = addr {
                    self.clear_zext(base);
                }
                self.update_mem_zext(op, rt);
            }
            Inst::Pair {
                op,
                class,
                rt,
                rt2,
                base,
                mode,
                ..
            } => {
                if mode != PairMode::Offset {
                    self.clear_zext(base);
                }
                match (op, class) {
                    (PairOp::Ldp, PairClass::W) => {
                        self.set_zext(rt, true, false, false, false);
                        self.set_zext(rt2, true, false, false, false);
                    }
                    (PairOp::Ldp, PairClass::X) | (PairOp::Ldpsw, _) => {
                        self.clear_zext(rt);
                        self.clear_zext(rt2);
                    }
                    _ => {}
                }
            }
            Inst::Adr { rd, .. } | Inst::Adrp { rd, .. } | Inst::Mrs { rt: rd, .. } => {
                self.clear_zext(rd);
            }
            Inst::LoadExclusive { size, rt, .. } | Inst::LoadAcquire { size, rt, .. } => match size {
                MemSize::B => self.set_zext(rt, true, true, true, false),
                MemSize::H => self.set_zext(rt, true, true, false, false),
                MemSize::W => self.set_zext(rt, true, false, false, false),
                MemSize::X => self.clear_zext(rt),
            },
            Inst::StoreExclusive { rs, .. } | Inst::StoreExclusivePair { rs, .. } => {
                self.clear_zext(rs);
            }
            Inst::LoadExclusivePair { rt, rt2, .. } => {
                self.clear_zext(rt);
                self.clear_zext(rt2);
            }
            Inst::AtomicRmw { rt, .. } => self.clear_zext(rt),
            Inst::Cas { rs, .. } => self.clear_zext(rs),
            Inst::Bl { .. } | Inst::Blr { .. } | Inst::Neon(_) => self.reset_zext(),
            Inst::CondCmp { .. }
            | Inst::B { .. }
            | Inst::BCond { .. }
            | Inst::Cbz { .. }
            | Inst::Tbz { .. }
            | Inst::Br { .. }
            | Inst::Ret { .. }
            | Inst::StoreRelease { .. }
            | Inst::Barrier { .. }
            | Inst::Nop
            | Inst::Brk { .. }
            | Inst::Udf { .. }
            | Inst::Svc { .. }
            | Inst::Msr { .. }
            | Inst::FpBinary { .. }
            | Inst::FpUnary { .. }
            | Inst::FpConvert { .. }
            | Inst::FpCompare { .. }
            | Inst::FpCondSel { .. }
            | Inst::FpMulAdd { .. }
            | Inst::IntToFp { .. }
            | Inst::FmovFromGpr { .. }
            | Inst::FmovImm { .. }
            | Inst::VecMov { .. }
            | Inst::Cnt8 { .. }
            | Inst::Uaddlv8 { .. } => {}
        }
    }

    fn is_redundant_op(&self, inst: &Inst) -> bool {
        match *inst {
            Inst::Logical {
                op: LogicOp::Orr,
                size,
                rd,
                rn,
                rm,
                shift: Shift::Lsl,
                amount: 0,
            } if rn == Hw::ZR && rd == rm && !rd.is_vector() && rd != Hw::SP && rd != Hw::ZR => match size {
                Size::X => true,
                Size::W => (self.zext32 & Self::gpr_bit(rd)) != 0,
            },
            Inst::Bitfield {
                op: BitfieldOp::Ubfm,
                size: Size::W,
                rd,
                rn,
                immr: 0,
                imms,
            } if rd == rn && !rd.is_vector() && rd != Hw::SP && rd != Hw::ZR => match imms {
                7 => (self.zext8 & Self::gpr_bit(rd)) != 0,
                15 => (self.zext16 & Self::gpr_bit(rd)) != 0,
                _ => false,
            },
            Inst::LogicalImm {
                op: LogicImmOp::And,
                size: Size::W | Size::X,
                rd,
                rn,
                imm: 1,
            } if rd == rn && !rd.is_vector() && rd != Hw::SP && rd != Hw::ZR => (self.zext1 & Self::gpr_bit(rd)) != 0,
            _ => false,
        }
    }

    fn put(&mut self, inst: Inst) -> Result<(), EncodeError> {
        self.update_zext(inst);
        self.encoder.emit(&inst)
    }

    #[inline]
    fn emit_mapped_op(&mut self, inst: &Inst, pregs: &[PReg]) -> Result<(), EncodeError> {
        match *inst {
            Inst::AddImm {
                op,
                flags,
                size,
                rd,
                rn,
                imm12,
                shift12,
            } => {
                let rd = map_hw(rd, pregs);
                let rn = map_hw(rn, pregs);
                let d = if flags { gz(rd, "destination")? } else { gs(rd, "destination")? };
                let n = gs(rn, "source")?;
                range("add immediate", i64::from(imm12), 0, 4095)?;
                self.set_zext(rd, size == Size::W, false, false, false);
                self.encoder.word(
                    0x1100_0000
                        | (size.sf() << 31)
                        | ((op as u32) << 30)
                        | (u32::from(flags) << 29)
                        | (u32::from(shift12) << 22)
                        | (u32::from(imm12) << 10)
                        | (n << 5)
                        | d,
                );
                Ok(())
            }
            Inst::AddShifted {
                op,
                flags,
                size,
                rd,
                rn,
                rm,
                shift,
                amount,
            } => {
                if shift == Shift::Ror {
                    return Err(EncodeError::BadOperands {
                        what: "ror shift on add/sub",
                    });
                }
                let rd = map_hw(rd, pregs);
                let rn = map_hw(rn, pregs);
                let rm = map_hw(rm, pregs);
                let amount = shift_amount(size, amount)?;
                let d = gz(rd, "destination")?;
                let n = gz(rn, "source")?;
                let m = gz(rm, "source")?;
                self.set_zext(rd, size == Size::W, false, false, false);
                self.encoder.word(
                    0x0b00_0000
                        | (size.sf() << 31)
                        | ((op as u32) << 30)
                        | (u32::from(flags) << 29)
                        | ((shift as u32) << 22)
                        | (m << 16)
                        | (amount << 10)
                        | (n << 5)
                        | d,
                );
                Ok(())
            }
            Inst::AddExtended {
                op,
                flags,
                size,
                rd,
                rn,
                rm,
                extend,
                amount,
            } => {
                let rd = map_hw(rd, pregs);
                let rn = map_hw(rn, pregs);
                let rm = map_hw(rm, pregs);
                let d = if flags { gz(rd, "destination")? } else { gs(rd, "destination")? };
                range("extend amount", i64::from(amount), 0, 4)?;
                let n = gs(rn, "source")?;
                let m = gz(rm, "source")?;
                self.set_zext(rd, size == Size::W, false, false, false);
                self.encoder.word(
                    0x0b20_0000
                        | (size.sf() << 31)
                        | ((op as u32) << 30)
                        | (u32::from(flags) << 29)
                        | (m << 16)
                        | ((extend as u32) << 13)
                        | (u32::from(amount) << 10)
                        | (n << 5)
                        | d,
                );
                Ok(())
            }
            Inst::AddCarry {
                op,
                flags,
                size,
                rd,
                rn,
                rm,
            } => {
                let rd = map_hw(rd, pregs);
                let rn = map_hw(rn, pregs);
                let rm = map_hw(rm, pregs);
                let d = gz(rd, "destination")?;
                let n = gz(rn, "source")?;
                let m = gz(rm, "source")?;
                self.set_zext(rd, size == Size::W, false, false, false);
                self.encoder
                    .word(0x1a00_0000 | (size.sf() << 31) | ((op as u32) << 30) | (u32::from(flags) << 29) | (m << 16) | (n << 5) | d);
                Ok(())
            }
            Inst::Logical {
                op,
                size,
                rd,
                rn,
                rm,
                shift,
                amount,
            } => {
                let rd = map_hw(rd, pregs);
                let rn = map_hw(rn, pregs);
                let rm = map_hw(rm, pregs);
                let is_mov = op == LogicOp::Orr && rn == Hw::ZR && shift == Shift::Lsl && amount == 0;
                if is_mov
                    && rd == rm
                    && !rd.is_vector()
                    && rd != Hw::SP
                    && rd != Hw::ZR
                    && (size == Size::X || (self.zext32 & Self::gpr_bit(rd)) != 0)
                {
                    return Ok(());
                }
                let (opc, n_bit) = match op {
                    LogicOp::And => (0u32, 0u32),
                    LogicOp::Bic => (0, 1),
                    LogicOp::Orr => (1, 0),
                    LogicOp::Orn => (1, 1),
                    LogicOp::Eor => (2, 0),
                    LogicOp::Eon => (2, 1),
                    LogicOp::Ands => (3, 0),
                    LogicOp::Bics => (3, 1),
                };
                let amt = shift_amount(size, amount)?;
                let d = gz(rd, "destination")?;
                let n = gz(rn, "source")?;
                let m = gz(rm, "source")?;
                if is_mov {
                    if rm == Hw::ZR {
                        self.set_zext(rd, true, true, true, true);
                    } else {
                        self.copy_zext(rd, rm, size == Size::W);
                    }
                } else {
                    self.set_zext(rd, size == Size::W, false, false, false);
                }
                self.encoder.word(
                    0x0a00_0000
                        | (size.sf() << 31)
                        | (opc << 29)
                        | ((shift as u32) << 22)
                        | (n_bit << 21)
                        | (m << 16)
                        | (amt << 10)
                        | (n << 5)
                        | d,
                );
                Ok(())
            }
            Inst::LogicalImm { op, size, rd, rn, imm } => {
                let rd = map_hw(rd, pregs);
                let rn = map_hw(rn, pregs);
                if op == LogicImmOp::And
                    && imm == 1
                    && rd == rn
                    && !rd.is_vector()
                    && rd != Hw::SP
                    && rd != Hw::ZR
                    && (self.zext1 & Self::gpr_bit(rd)) != 0
                {
                    return Ok(());
                }
                let d = if op == LogicImmOp::Ands {
                    gz(rd, "destination")?
                } else {
                    gs(rd, "destination")?
                };
                let n_reg = gz(rn, "source")?;
                let Some((n, immr, imms)) = logical_immediate(imm, size) else {
                    return Err(EncodeError::ImmediateOutOfRange {
                        what: "logical immediate",
                        value: imm as i64,
                    });
                };
                if matches!(op, LogicImmOp::And | LogicImmOp::Ands) {
                    let eff = if size == Size::W { imm & 0xffff_ffff } else { imm };
                    self.set_zext(
                        rd,
                        size == Size::W || eff <= u64::from(u32::MAX),
                        eff <= u64::from(u16::MAX),
                        eff <= u64::from(u8::MAX),
                        eff <= 1,
                    );
                } else {
                    self.set_zext(rd, size == Size::W, false, false, false);
                }
                self.encoder.word(
                    0x1200_0000 | (size.sf() << 31) | ((op as u32) << 29) | (n << 22) | (immr << 16) | (imms << 10) | (n_reg << 5) | d,
                );
                Ok(())
            }
            Inst::MovWide {
                op,
                size,
                rd,
                imm16,
                shift,
            } => {
                let rd = map_hw(rd, pregs);
                if shift % 16 != 0 || u32::from(shift) >= size.bits() {
                    return Err(EncodeError::ImmediateOutOfRange {
                        what: "move wide shift",
                        value: i64::from(shift),
                    });
                }
                let opc = match op {
                    MovOp::Movn => 0u32,
                    MovOp::Movz => 2,
                    MovOp::Movk => 3,
                };
                let d = gz(rd, "destination")?;
                match op {
                    MovOp::Movz => {
                        let val = u64::from(imm16) << u32::from(shift);
                        self.set_zext(
                            rd,
                            size == Size::W || val <= u64::from(u32::MAX),
                            val <= u64::from(u16::MAX),
                            val <= u64::from(u8::MAX),
                            val <= 1,
                        );
                    }
                    MovOp::Movk => {
                        if size == Size::W {
                            self.set_zext(rd, true, false, false, false);
                        } else {
                            self.clear_zext(rd);
                        }
                    }
                    MovOp::Movn => {
                        self.set_zext(rd, size == Size::W, false, false, false);
                    }
                }
                self.encoder
                    .word(0x1280_0000 | (size.sf() << 31) | (opc << 29) | ((u32::from(shift) / 16) << 21) | (u32::from(imm16) << 5) | d);
                Ok(())
            }
            Inst::Bitfield {
                op,
                size,
                rd,
                rn,
                immr,
                imms,
            } => {
                let rd = map_hw(rd, pregs);
                let rn = map_hw(rn, pregs);
                if op == BitfieldOp::Ubfm
                    && size == Size::W
                    && immr == 0
                    && rd == rn
                    && !rd.is_vector()
                    && rd != Hw::SP
                    && rd != Hw::ZR
                    && ((imms == 7 && (self.zext8 & Self::gpr_bit(rd)) != 0) || (imms == 15 && (self.zext16 & Self::gpr_bit(rd)) != 0))
                {
                    return Ok(());
                }
                let immr_u = shift_amount(size, immr)?;
                let imms_u = shift_amount(size, imms)?;
                let opc = match op {
                    BitfieldOp::Sbfm => 0u32,
                    BitfieldOp::Bfm => 1,
                    BitfieldOp::Ubfm => 2,
                };
                let d = gz(rd, "destination")?;
                let n = gz(rn, "source")?;
                if op == BitfieldOp::Ubfm && immr == 0 {
                    self.set_zext(rd, size == Size::W || imms <= 31, imms <= 15, imms <= 7, imms == 0);
                } else {
                    self.set_zext(rd, size == Size::W, false, false, false);
                }
                self.encoder.word(
                    0x1300_0000 | (size.sf() << 31) | (opc << 29) | (size.sf() << 22) | (immr_u << 16) | (imms_u << 10) | (n << 5) | d,
                );
                Ok(())
            }
            Inst::Extr { size, rd, rn, rm, lsb } => {
                let rd = map_hw(rd, pregs);
                let rn = map_hw(rn, pregs);
                let rm = map_hw(rm, pregs);
                let lsb = shift_amount(size, lsb)?;
                let d = gz(rd, "destination")?;
                let n = gz(rn, "source")?;
                let m = gz(rm, "source")?;
                self.set_zext(rd, size == Size::W, false, false, false);
                self.encoder
                    .word(0x1380_0000 | (size.sf() << 31) | (size.sf() << 22) | (m << 16) | (lsb << 10) | (n << 5) | d);
                Ok(())
            }
            Inst::DataProc2 { op, size, rd, rn, rm } => {
                let rd = map_hw(rd, pregs);
                let rn = map_hw(rn, pregs);
                let rm = map_hw(rm, pregs);
                let opcode = match op {
                    Op2::Udiv => 2u32,
                    Op2::Sdiv => 3,
                    Op2::Lslv => 8,
                    Op2::Lsrv => 9,
                    Op2::Asrv => 10,
                    Op2::Rorv => 11,
                };
                let d = gz(rd, "destination")?;
                let n = gz(rn, "source")?;
                let m = gz(rm, "source")?;
                self.set_zext(rd, size == Size::W, false, false, false);
                self.encoder
                    .word(0x1ac0_0000 | (size.sf() << 31) | (m << 16) | (opcode << 10) | (n << 5) | d);
                Ok(())
            }
            Inst::DataProc1 { op, size, rd, rn } => {
                let rd = map_hw(rd, pregs);
                let rn = map_hw(rn, pregs);
                let opcode = match (op, size) {
                    (Op1::Rbit, _) => 0u32,
                    (Op1::Rev16, _) => 1,
                    (Op1::Rev32, Size::X) => 2,
                    (Op1::Rev32, Size::W) => {
                        return Err(EncodeError::BadOperands {
                            what: "rev32 needs X registers",
                        });
                    }
                    (Op1::Rev, Size::W) => 2,
                    (Op1::Rev, Size::X) => 3,
                    (Op1::Clz, _) => 4,
                    (Op1::Cls, _) => 5,
                };
                let d = gz(rd, "destination")?;
                let n = gz(rn, "source")?;
                self.set_zext(rd, size == Size::W, false, false, false);
                self.encoder.word(0x5ac0_0000 | (size.sf() << 31) | (opcode << 10) | (n << 5) | d);
                Ok(())
            }
            Inst::MulAdd { op, size, rd, rn, rm, ra } => {
                let rd = map_hw(rd, pregs);
                let rn = map_hw(rn, pregs);
                let rm = map_hw(rm, pregs);
                let ra = map_hw(ra, pregs);
                let (op31, o0) = match op {
                    MulOp::Madd => (0u32, 0u32),
                    MulOp::Msub => (0, 1),
                    MulOp::Smaddl => (1, 0),
                    MulOp::Smsubl => (1, 1),
                    MulOp::Smulh => (2, 0),
                    MulOp::Umaddl => (5, 0),
                    MulOp::Umsubl => (5, 1),
                    MulOp::Umulh => (6, 0),
                };
                if op31 != 0 && size != Size::X {
                    return Err(EncodeError::BadOperands {
                        what: "long or high multiply needs X size",
                    });
                }
                if matches!(op, MulOp::Smulh | MulOp::Umulh) && !ra.is_zr() {
                    return Err(EncodeError::BadRegister {
                        what: "high multiply accumulator",
                        reg: ra,
                    });
                }
                let d = gz(rd, "destination")?;
                let n = gz(rn, "source")?;
                let m = gz(rm, "source")?;
                let a = gz(ra, "accumulator")?;
                let z32 = size == Size::W && matches!(op, MulOp::Madd | MulOp::Msub);
                self.set_zext(rd, z32, false, false, false);
                self.encoder
                    .word(0x1b00_0000 | (size.sf() << 31) | (op31 << 21) | (m << 16) | (o0 << 15) | (a << 10) | (n << 5) | d);
                Ok(())
            }
            Inst::CondSel {
                op,
                size,
                rd,
                rn,
                rm,
                cond,
            } => {
                let rd = map_hw(rd, pregs);
                let rn = map_hw(rn, pregs);
                let rm = map_hw(rm, pregs);
                let (op_bit, op2) = match op {
                    CselOp::Csel => (0u32, 0u32),
                    CselOp::Csinc => (0, 1),
                    CselOp::Csinv => (1, 0),
                    CselOp::Csneg => (1, 1),
                };
                let d = gz(rd, "destination")?;
                let n = gz(rn, "source")?;
                let m = gz(rm, "source")?;
                if op == CselOp::Csinc && rn == Hw::ZR && rm == Hw::ZR {
                    self.set_zext(rd, true, true, true, true);
                } else {
                    self.set_zext(rd, size == Size::W, false, false, false);
                }
                self.encoder
                    .word(0x1a80_0000 | (size.sf() << 31) | (op_bit << 30) | (m << 16) | (cond.bits() << 12) | (op2 << 10) | (n << 5) | d);
                Ok(())
            }
            Inst::CondCmp {
                negate,
                size,
                rn,
                operand,
                nzcv,
                cond,
            } => {
                let rn = map_hw(rn, pregs);
                range("nzcv", i64::from(nzcv), 0, 15)?;
                let n = gz(rn, "source")?;
                let (field, immediate) = match operand {
                    CcmpOperand::Reg(rm) => (gz(map_hw(rm, pregs), "source")?, 0u32),
                    CcmpOperand::Imm(imm) => {
                        range("conditional compare immediate", i64::from(imm), 0, 31)?;
                        (u32::from(imm), 1)
                    }
                };
                self.encoder.word(
                    0x3a40_0000
                        | (size.sf() << 31)
                        | (u32::from(!negate) << 30)
                        | (field << 16)
                        | (cond.bits() << 12)
                        | (immediate << 11)
                        | (n << 5)
                        | u32::from(nzcv),
                );
                Ok(())
            }
            Inst::Mem { op, rt, addr } => {
                let rt = map_hw(rt, pregs);
                let addr = match addr {
                    Addr::Scaled { base, offset } => Addr::Scaled {
                        base: map_hw(base, pregs),
                        offset,
                    },
                    Addr::Unscaled { base, offset } => Addr::Unscaled {
                        base: map_hw(base, pregs),
                        offset,
                    },
                    Addr::PreIndex { base, offset } => {
                        let base = map_hw(base, pregs);
                        self.clear_zext(base);
                        Addr::PreIndex { base, offset }
                    }
                    Addr::PostIndex { base, offset } => {
                        let base = map_hw(base, pregs);
                        self.clear_zext(base);
                        Addr::PostIndex { base, offset }
                    }
                    Addr::Register {
                        base,
                        index,
                        extend,
                        shift,
                    } => Addr::Register {
                        base: map_hw(base, pregs),
                        index: map_hw(index, pregs),
                        extend,
                        shift,
                    },
                    Addr::Literal { offset } => Addr::Literal { offset },
                };
                let word = encode_mem(op, rt, addr)?;
                self.update_mem_zext(op, rt);
                self.encoder.word(word);
                Ok(())
            }
            Inst::Pair {
                op,
                class,
                rt,
                rt2,
                base,
                offset,
                mode,
            } => {
                let rt = map_hw(rt, pregs);
                let rt2 = map_hw(rt2, pregs);
                let base = map_hw(base, pregs);
                let word = encode_pair(op, class, rt, rt2, base, offset, mode)?;
                if mode != PairMode::Offset {
                    self.clear_zext(base);
                }
                match (op, class) {
                    (PairOp::Ldp, PairClass::W) => {
                        self.set_zext(rt, true, false, false, false);
                        self.set_zext(rt2, true, false, false, false);
                    }
                    (PairOp::Ldp, PairClass::X) | (PairOp::Ldpsw, _) => {
                        self.clear_zext(rt);
                        self.clear_zext(rt2);
                    }
                    _ => {}
                }
                self.encoder.word(word);
                Ok(())
            }
            Inst::FpBinary { op, ty, rd, rn, rm } => {
                let d = vr(map_hw(rd, pregs), "destination")?;
                let n = vr(map_hw(rn, pregs), "source")?;
                let m = vr(map_hw(rm, pregs), "source")?;
                self.encoder
                    .word(0x1e20_0800 | (ty.ftype() << 22) | (m << 16) | ((op as u32) << 12) | (n << 5) | d);
                Ok(())
            }
            Inst::FpUnary { op, ty, rd, rn } => {
                let d = vr(map_hw(rd, pregs), "destination")?;
                let n = vr(map_hw(rn, pregs), "source")?;
                let opcode = match op {
                    FpUnOp::Fmov => 0u32,
                    FpUnOp::Fabs => 1,
                    FpUnOp::Fneg => 2,
                    FpUnOp::Fsqrt => 3,
                    FpUnOp::Frintn => 8,
                    FpUnOp::Frintp => 9,
                    FpUnOp::Frintm => 10,
                    FpUnOp::Frintz => 11,
                    FpUnOp::Frinta => 12,
                    FpUnOp::Frintx => 14,
                    FpUnOp::Frinti => 15,
                };
                self.encoder.word(0x1e20_4000 | (ty.ftype() << 22) | (opcode << 15) | (n << 5) | d);
                Ok(())
            }
            Inst::FpCompare { ty, rn, rm, signaling } => {
                let n = vr(map_hw(rn, pregs), "source")?;
                let (m, zero) = match rm {
                    Some(rm) => (vr(map_hw(rm, pregs), "source")?, 0u32),
                    None => (0, 1),
                };
                self.encoder
                    .word(0x1e20_2000 | (ty.ftype() << 22) | (m << 16) | (u32::from(signaling) << 4) | (zero << 3) | (n << 5));
                Ok(())
            }
            Inst::FpCondSel { ty, rd, rn, rm, cond } => {
                let d = vr(map_hw(rd, pregs), "destination")?;
                let n = vr(map_hw(rn, pregs), "source")?;
                let m = vr(map_hw(rm, pregs), "source")?;
                self.encoder
                    .word(0x1e20_0c00 | (ty.ftype() << 22) | (m << 16) | (cond.bits() << 12) | (n << 5) | d);
                Ok(())
            }
            Inst::FpMulAdd { op, ty, rd, rn, rm, ra } => {
                let d = vr(map_hw(rd, pregs), "destination")?;
                let n = vr(map_hw(rn, pregs), "source")?;
                let m = vr(map_hw(rm, pregs), "source")?;
                let a = vr(map_hw(ra, pregs), "accumulator")?;
                let (o1, o0) = match op {
                    FpMulAddOp::Fmadd => (0u32, 0u32),
                    FpMulAddOp::Fmsub => (0, 1),
                    FpMulAddOp::Fnmadd => (1, 0),
                    FpMulAddOp::Fnmsub => (1, 1),
                };
                self.encoder
                    .word(0x1f00_0000 | (ty.ftype() << 22) | (o1 << 21) | (m << 16) | (o0 << 15) | (a << 10) | (n << 5) | d);
                Ok(())
            }
            _ => {
                let mapped = map_regs(inst, &mut |placeholder| {
                    let preg = pregs[placeholder.number() as usize];
                    debug_assert!(placeholder.is_vector() == (preg.class() == RegClass::Float));
                    hw(preg)
                });
                if self.is_redundant_op(&mapped) { Ok(()) } else { self.put(mapped) }
            }
        }
    }

    fn mov_imm(&mut self, rd: Hw, value: u64) -> Result<(), EncodeError> {
        let mut pos_chunks = 0u8;
        let mut neg_chunks = 0u8;
        for index in 0..4u8 {
            let half = (value >> (16 * u32::from(index))) as u16;
            if half != 0 {
                pos_chunks += 1;
            }
            if half != 0xffff {
                neg_chunks += 1;
            }
        }
        if pos_chunks > 1 && neg_chunks > 1 && rd != Hw::SP && rd != Hw::ZR {
            if logical_immediate(value, Size::X).is_some() {
                return self.put(Inst::LogicalImm {
                    op: LogicImmOp::Orr,
                    size: Size::X,
                    rd,
                    rn: Hw::ZR,
                    imm: value,
                });
            }
            if value <= u64::from(u32::MAX) {
                let lo = value as u16;
                let hi = (value >> 16) as u16;
                if hi == 0xffff {
                    return self.put(Inst::MovWide {
                        op: MovOp::Movn,
                        size: Size::W,
                        rd,
                        imm16: !lo,
                        shift: 0,
                    });
                }
                if lo == 0xffff {
                    return self.put(Inst::MovWide {
                        op: MovOp::Movn,
                        size: Size::W,
                        rd,
                        imm16: !hi,
                        shift: 16,
                    });
                }
                if logical_immediate(value, Size::W).is_some() {
                    return self.put(Inst::LogicalImm {
                        op: LogicImmOp::Orr,
                        size: Size::W,
                        rd,
                        rn: Hw::ZR,
                        imm: value,
                    });
                }
            }
        }
        if neg_chunks < pos_chunks {
            let mut first = true;
            for index in 0..4u8 {
                let half = (value >> (16 * u32::from(index))) as u16;
                if half == 0xffff && !(first && index == 3) {
                    continue;
                }
                let (op, imm16) = if first { (MovOp::Movn, !half) } else { (MovOp::Movk, half) };
                self.put(Inst::MovWide {
                    op,
                    size: Size::X,
                    rd,
                    imm16,
                    shift: 16 * index,
                })?;
                first = false;
            }
            return Ok(());
        }
        let mut first = true;
        for index in 0..4u8 {
            let half = (value >> (16 * u32::from(index))) as u16;
            if half == 0 && !(first && index == 3) {
                continue;
            }
            let op = if first { MovOp::Movz } else { MovOp::Movk };
            self.put(Inst::MovWide {
                op,
                size: Size::X,
                rd,
                imm16: half,
                shift: 16 * index,
            })?;
            first = false;
        }
        Ok(())
    }

    fn base_mem(&mut self, op: MemOp, rt: Hw, base: Hw, offset: i64) -> Result<(), EncodeError> {
        let scale = i64::from(op.info().access_bytes);
        let addr = if offset >= 0 && offset % scale == 0 && offset / scale < 4096 {
            Addr::Scaled {
                base,
                offset: offset as u32,
            }
        } else if (-256..256).contains(&offset) {
            Addr::Unscaled {
                base,
                offset: offset as i16,
            }
        } else {
            let first = Hw::x(EMIT_SCRATCH);
            let scratch = if rt == first || base == first {
                assert!(self.frame.wide, "a second scratch register exists for wide frames");
                Hw::x(WIDE_SCRATCH)
            } else {
                first
            };
            assert!(rt != scratch && base != scratch);
            self.mov_imm(scratch, offset as u64)?;
            Addr::Register {
                base,
                index: scratch,
                extend: IndexExtend::Lsl,
                shift: false,
            }
        };
        let word = encode_mem(op, rt, addr)?;
        self.update_mem_zext(op, rt);
        self.encoder.word(word);
        Ok(())
    }

    fn sub_sp_probed(&mut self, bytes: u64) -> Result<(), EncodeError> {
        if bytes < STACK_PROBE_PAGE_BYTES {
            return self.add_sp(Hw::SP, Hw::SP, bytes, true);
        }
        let pages = bytes / STACK_PROBE_PAGE_BYTES;
        let rem = bytes % STACK_PROBE_PAGE_BYTES;
        if pages == 1 {
            self.put(Inst::AddImm {
                op: AddOp::Sub,
                flags: false,
                size: Size::X,
                rd: Hw::SP,
                rn: Hw::SP,
                imm12: 1,
                shift12: true,
            })?;
            self.put(Inst::Mem {
                op: MemOp::LdrX,
                rt: Hw::ZR,
                addr: Addr::Scaled { base: Hw::SP, offset: 0 },
            })?;
        } else {
            let target = Hw::x(STACK_PROBE_TARGET);
            self.add_sp(target, Hw::SP, pages * STACK_PROBE_PAGE_BYTES, true)?;
            self.put(Inst::AddImm {
                op: AddOp::Sub,
                flags: false,
                size: Size::X,
                rd: Hw::SP,
                rn: Hw::SP,
                imm12: 1,
                shift12: true,
            })?;
            self.put(Inst::Mem {
                op: MemOp::LdrX,
                rt: Hw::ZR,
                addr: Addr::Scaled { base: Hw::SP, offset: 0 },
            })?;
            self.put(Inst::AddExtended {
                op: AddOp::Sub,
                flags: true,
                size: Size::X,
                rd: Hw::ZR,
                rn: Hw::SP,
                rm: target,
                extend: Extend::Uxtx,
                amount: 0,
            })?;
            self.put(Inst::BCond {
                cond: Cond::Ne,
                offset: -12,
            })?;
        }
        if rem > 0 {
            self.add_sp(Hw::SP, Hw::SP, rem, true)?;
            self.put(Inst::Mem {
                op: MemOp::LdrX,
                rt: Hw::ZR,
                addr: Addr::Scaled { base: Hw::SP, offset: 0 },
            })?;
        }
        Ok(())
    }

    fn add_sp(&mut self, rd: Hw, base: Hw, offset: u64, subtract: bool) -> Result<(), EncodeError> {
        let op = if subtract { AddOp::Sub } else { AddOp::Add };
        if offset < 4096 {
            return self.put(Inst::AddImm {
                op,
                flags: false,
                size: Size::X,
                rd,
                rn: base,
                imm12: offset as u16,
                shift12: false,
            });
        }
        if offset < (1 << 24) {
            self.put(Inst::AddImm {
                op,
                flags: false,
                size: Size::X,
                rd,
                rn: base,
                imm12: (offset >> 12) as u16,
                shift12: true,
            })?;
            if offset & 0xfff != 0 {
                self.put(Inst::AddImm {
                    op,
                    flags: false,
                    size: Size::X,
                    rd,
                    rn: rd,
                    imm12: (offset & 0xfff) as u16,
                    shift12: false,
                })?;
            }
            return Ok(());
        }
        let scratch = Hw::x(EMIT_SCRATCH);
        self.mov_imm(scratch, offset)?;
        self.put(Inst::AddExtended {
            op,
            flags: false,
            size: Size::X,
            rd,
            rn: base,
            rm: scratch,
            extend: Extend::Uxtx,
            amount: 0,
        })
    }

    fn mark(&mut self, cfi: Cfi) {
        let offset = self.encoder.offset();
        self.cfi.push((offset, cfi));
    }

    pub fn prologue(&mut self) -> Result<(), EncodeError> {
        if self.frame.frameless {
            return Ok(());
        }
        let frame = self.frame;
        if frame.preindex_frame {
            let total = frame.preindex_total;
            let mut offset = 0i16;
            for &(first, second) in frame.float_pairs.iter().rev() {
                let first_store = offset == 0;
                self.put(Inst::Pair {
                    op: PairOp::Stp,
                    class: PairClass::D,
                    rt: Hw::v(second),
                    rt2: Hw::v(first),
                    base: Hw::SP,
                    offset: if first_store { -(total as i16) } else { offset },
                    mode: if first_store { PairMode::PreIndex } else { PairMode::Offset },
                })?;
                if first_store {
                    self.mark(Cfi::DefCfaOffset(i64::from(total)));
                }
                self.mark(Cfi::Offset {
                    register: dwarf_float(second),
                    cfa_offset: -i64::from(total) + i64::from(offset),
                });
                self.mark(Cfi::Offset {
                    register: dwarf_float(first),
                    cfa_offset: -i64::from(total) + i64::from(offset) + 8,
                });
                offset += 16;
            }
            for &(first, second) in frame.int_pairs.iter().rev() {
                let first_store = offset == 0;
                self.put(Inst::Pair {
                    op: PairOp::Stp,
                    class: PairClass::X,
                    rt: Hw::x(second),
                    rt2: Hw::x(first),
                    base: Hw::SP,
                    offset: if first_store { -(total as i16) } else { offset },
                    mode: if first_store { PairMode::PreIndex } else { PairMode::Offset },
                })?;
                if first_store {
                    self.mark(Cfi::DefCfaOffset(i64::from(total)));
                }
                self.mark(Cfi::Offset {
                    register: dwarf_int(second),
                    cfa_offset: -i64::from(total) + i64::from(offset),
                });
                self.mark(Cfi::Offset {
                    register: dwarf_int(first),
                    cfa_offset: -i64::from(total) + i64::from(offset) + 8,
                });
                offset += 16;
            }
            if !frame.leaf_frameless {
                let first_store = offset == 0;
                let fp_off = (total - 16) as i16;
                self.put(Inst::Pair {
                    op: PairOp::Stp,
                    class: PairClass::X,
                    rt: Hw::FP,
                    rt2: Hw::LR,
                    base: Hw::SP,
                    offset: if first_store { -(total as i16) } else { fp_off },
                    mode: if first_store { PairMode::PreIndex } else { PairMode::Offset },
                })?;
                if first_store {
                    self.mark(Cfi::DefCfaOffset(i64::from(total)));
                }
                self.mark(Cfi::Offset {
                    register: DWARF_FP,
                    cfa_offset: -16,
                });
                self.mark(Cfi::Offset {
                    register: DWARF_LR,
                    cfa_offset: -8,
                });
                self.put(Inst::AddImm {
                    op: AddOp::Add,
                    flags: false,
                    size: Size::X,
                    rd: Hw::FP,
                    rn: Hw::SP,
                    imm12: fp_off as u16,
                    shift12: false,
                })?;
                self.mark(Cfi::DefCfa {
                    register: DWARF_FP,
                    offset: 16,
                });
            }
            return Ok(());
        }
        if frame.leaf_frameless {
            let total = frame.leaf_frame_bytes();
            if total <= 504 && frame.body_bytes > 0 {
                self.add_sp(Hw::SP, Hw::SP, u64::from(total), true)?;
                self.mark(Cfi::DefCfaOffset(i64::from(total)));
                let mut depth: u32 = 0;
                for &(first, second) in &frame.int_pairs {
                    let off = (total - 16 * (depth + 1)) as i16;
                    self.put(Inst::Pair {
                        op: PairOp::Stp,
                        class: PairClass::X,
                        rt: Hw::x(second),
                        rt2: Hw::x(first),
                        base: Hw::SP,
                        offset: off,
                        mode: PairMode::Offset,
                    })?;
                    self.mark(Cfi::Offset {
                        register: u16::from(first),
                        cfa_offset: -8 - 16 * i64::from(depth),
                    });
                    self.mark(Cfi::Offset {
                        register: u16::from(second),
                        cfa_offset: -16 - 16 * i64::from(depth),
                    });
                    depth += 1;
                }
                for &(first, second) in &frame.float_pairs {
                    let off = (total - 16 * (depth + 1)) as i16;
                    self.put(Inst::Pair {
                        op: PairOp::Stp,
                        class: PairClass::D,
                        rt: Hw::v(second),
                        rt2: Hw::v(first),
                        base: Hw::SP,
                        offset: off,
                        mode: PairMode::Offset,
                    })?;
                    self.mark(Cfi::Offset {
                        register: DWARF_V0 + u16::from(first),
                        cfa_offset: -8 - 16 * i64::from(depth),
                    });
                    self.mark(Cfi::Offset {
                        register: DWARF_V0 + u16::from(second),
                        cfa_offset: -16 - 16 * i64::from(depth),
                    });
                    depth += 1;
                }
            } else {
                let mut depth: u32 = 0;
                for &(first, second) in &frame.int_pairs {
                    self.put(Inst::Pair {
                        op: PairOp::Stp,
                        class: PairClass::X,
                        rt: Hw::x(second),
                        rt2: Hw::x(first),
                        base: Hw::SP,
                        offset: -16,
                        mode: PairMode::PreIndex,
                    })?;
                    depth += 1;
                    self.mark(Cfi::DefCfaOffset(16 * i64::from(depth)));
                    self.mark(Cfi::Offset {
                        register: u16::from(first),
                        cfa_offset: -8 - 16 * i64::from(depth - 1),
                    });
                    self.mark(Cfi::Offset {
                        register: u16::from(second),
                        cfa_offset: -16 - 16 * i64::from(depth - 1),
                    });
                }
                for &(first, second) in &frame.float_pairs {
                    self.put(Inst::Pair {
                        op: PairOp::Stp,
                        class: PairClass::D,
                        rt: Hw::v(second),
                        rt2: Hw::v(first),
                        base: Hw::SP,
                        offset: -16,
                        mode: PairMode::PreIndex,
                    })?;
                    depth += 1;
                    self.mark(Cfi::DefCfaOffset(16 * i64::from(depth)));
                    self.mark(Cfi::Offset {
                        register: DWARF_V0 + u16::from(first),
                        cfa_offset: -8 - 16 * i64::from(depth - 1),
                    });
                    self.mark(Cfi::Offset {
                        register: DWARF_V0 + u16::from(second),
                        cfa_offset: -16 - 16 * i64::from(depth - 1),
                    });
                }
                if frame.body_bytes > 0 {
                    self.sub_sp_probed(u64::from(frame.body_bytes))?;
                    self.mark(Cfi::DefCfaOffset(i64::from(total)));
                }
            }
            return Ok(());
        }
        if let Some(total) = frame.compact_frame_bytes()
            && total > 16
        {
            self.add_sp(Hw::SP, Hw::SP, u64::from(total), true)?;
            self.mark(Cfi::DefCfaOffset(i64::from(total)));
            let fp_off = (total - 16) as i16;
            self.put(Inst::Pair {
                op: PairOp::Stp,
                class: PairClass::X,
                rt: Hw::FP,
                rt2: Hw::LR,
                base: Hw::SP,
                offset: fp_off,
                mode: PairMode::Offset,
            })?;
            self.mark(Cfi::Offset {
                register: DWARF_FP,
                cfa_offset: -16,
            });
            self.mark(Cfi::Offset {
                register: DWARF_LR,
                cfa_offset: -8,
            });
            self.put(Inst::AddImm {
                op: AddOp::Add,
                flags: false,
                size: Size::X,
                rd: Hw::FP,
                rn: Hw::SP,
                imm12: (total - 16) as u16,
                shift12: false,
            })?;
            self.mark(Cfi::DefCfa {
                register: DWARF_FP,
                offset: 16,
            });
            let mut depth: u32 = 0;
            for &(first, second) in &frame.int_pairs {
                let off = (total - 32 - 16 * depth) as i16;
                self.put(Inst::Pair {
                    op: PairOp::Stp,
                    class: PairClass::X,
                    rt: Hw::x(second),
                    rt2: Hw::x(first),
                    base: Hw::SP,
                    offset: off,
                    mode: PairMode::Offset,
                })?;
                self.mark(Cfi::Offset {
                    register: u16::from(first),
                    cfa_offset: -24 - 16 * i64::from(depth),
                });
                self.mark(Cfi::Offset {
                    register: u16::from(second),
                    cfa_offset: -32 - 16 * i64::from(depth),
                });
                depth += 1;
            }
            for &(first, second) in &frame.float_pairs {
                let off = (total - 32 - 16 * depth) as i16;
                self.put(Inst::Pair {
                    op: PairOp::Stp,
                    class: PairClass::D,
                    rt: Hw::v(second),
                    rt2: Hw::v(first),
                    base: Hw::SP,
                    offset: off,
                    mode: PairMode::Offset,
                })?;
                self.mark(Cfi::Offset {
                    register: DWARF_V0 + u16::from(first),
                    cfa_offset: -24 - 16 * i64::from(depth),
                });
                self.mark(Cfi::Offset {
                    register: DWARF_V0 + u16::from(second),
                    cfa_offset: -32 - 16 * i64::from(depth),
                });
                depth += 1;
            }
            return Ok(());
        }
        let pair = Inst::Pair {
            op: PairOp::Stp,
            class: PairClass::X,
            rt: Hw::FP,
            rt2: Hw::LR,
            base: Hw::SP,
            offset: -16,
            mode: PairMode::PreIndex,
        };
        self.put(pair)?;
        self.mark(Cfi::DefCfaOffset(16));
        self.mark(Cfi::Offset {
            register: DWARF_FP,
            cfa_offset: -16,
        });
        self.mark(Cfi::Offset {
            register: DWARF_LR,
            cfa_offset: -8,
        });
        self.put(Inst::AddImm {
            op: AddOp::Add,
            flags: false,
            size: Size::X,
            rd: Hw::FP,
            rn: Hw::SP,
            imm12: 0,
            shift12: false,
        })?;
        self.mark(Cfi::DefCfa {
            register: DWARF_FP,
            offset: 16,
        });
        let mut depth: i64 = 0;
        let frame = self.frame;
        for &(first, second) in &frame.int_pairs {
            let inst = Inst::Pair {
                op: PairOp::Stp,
                class: PairClass::X,
                rt: Hw::x(second),
                rt2: Hw::x(first),
                base: Hw::SP,
                offset: -16,
                mode: PairMode::PreIndex,
            };
            self.put(inst)?;
            self.mark(Cfi::Offset {
                register: u16::from(first),
                cfa_offset: -24 - 16 * depth,
            });
            self.mark(Cfi::Offset {
                register: u16::from(second),
                cfa_offset: -32 - 16 * depth,
            });
            depth += 1;
        }
        for &(first, second) in &frame.float_pairs {
            let inst = Inst::Pair {
                op: PairOp::Stp,
                class: PairClass::D,
                rt: Hw::v(second),
                rt2: Hw::v(first),
                base: Hw::SP,
                offset: -16,
                mode: PairMode::PreIndex,
            };
            self.put(inst)?;
            self.mark(Cfi::Offset {
                register: DWARF_V0 + u16::from(first),
                cfa_offset: -24 - 16 * depth,
            });
            self.mark(Cfi::Offset {
                register: DWARF_V0 + u16::from(second),
                cfa_offset: -32 - 16 * depth,
            });
            depth += 1;
        }
        if self.frame.body_bytes > 0 {
            self.sub_sp_probed(u64::from(self.frame.body_bytes))?;
        }
        if self.frame.realign_bytes > 0 {
            let scratch = Hw::x(EMIT_SCRATCH);
            self.put(Inst::AddImm {
                op: AddOp::Add,
                flags: false,
                size: Size::X,
                rd: scratch,
                rn: Hw::SP,
                imm12: 0,
                shift12: false,
            })?;
            let mask = !(u64::from(self.frame.realign_bytes) - 1);
            if u64::from(self.frame.realign_bytes) <= STACK_PROBE_PAGE_BYTES {
                self.put(Inst::LogicalImm {
                    op: crate::inst::LogicImmOp::And,
                    size: Size::X,
                    rd: Hw::SP,
                    rn: scratch,
                    imm: mask,
                })?;
            } else {
                let target = Hw::x(STACK_PROBE_TARGET);
                self.put(Inst::LogicalImm {
                    op: crate::inst::LogicImmOp::And,
                    size: Size::X,
                    rd: target,
                    rn: scratch,
                    imm: mask,
                })?;
                self.put(Inst::AddImm {
                    op: AddOp::Sub,
                    flags: false,
                    size: Size::X,
                    rd: scratch,
                    rn: Hw::SP,
                    imm12: 1,
                    shift12: true,
                })?;
                self.put(Inst::AddShifted {
                    op: AddOp::Sub,
                    flags: true,
                    size: Size::X,
                    rd: Hw::ZR,
                    rn: scratch,
                    rm: target,
                    shift: Shift::Lsl,
                    amount: 0,
                })?;
                self.put(Inst::BCond {
                    cond: Cond::Ls,
                    offset: 16,
                })?;
                self.put(Inst::AddImm {
                    op: AddOp::Add,
                    flags: false,
                    size: Size::X,
                    rd: Hw::SP,
                    rn: scratch,
                    imm12: 0,
                    shift12: false,
                })?;
                self.put(Inst::Mem {
                    op: MemOp::LdrX,
                    rt: Hw::ZR,
                    addr: Addr::Scaled { base: Hw::SP, offset: 0 },
                })?;
                self.put(Inst::B { offset: -20 })?;
                self.put(Inst::AddImm {
                    op: AddOp::Add,
                    flags: false,
                    size: Size::X,
                    rd: Hw::SP,
                    rn: target,
                    imm12: 0,
                    shift12: false,
                })?;
                self.put(Inst::Mem {
                    op: MemOp::LdrX,
                    rt: Hw::ZR,
                    addr: Addr::Scaled { base: Hw::SP, offset: 0 },
                })?;
            }
        }
        Ok(())
    }

    fn epilogue_unwind(&mut self) -> Result<(), EncodeError> {
        if self.frame.frameless {
            return Ok(());
        }
        let frame = self.frame;
        if frame.preindex_frame {
            let total = frame.preindex_total;
            let mut offset = total as i16;
            if !frame.leaf_frameless {
                offset -= 16;
                let last_load = offset == 0;
                self.put(Inst::Pair {
                    op: PairOp::Ldp,
                    class: PairClass::X,
                    rt: Hw::FP,
                    rt2: Hw::LR,
                    base: Hw::SP,
                    offset: if last_load { total as i16 } else { offset },
                    mode: if last_load { PairMode::PostIndex } else { PairMode::Offset },
                })?;
                if last_load {
                    return Ok(());
                }
            }
            for &(first, second) in &frame.int_pairs {
                offset -= 16;
                let last_load = offset == 0;
                self.put(Inst::Pair {
                    op: PairOp::Ldp,
                    class: PairClass::X,
                    rt: Hw::x(second),
                    rt2: Hw::x(first),
                    base: Hw::SP,
                    offset: if last_load { total as i16 } else { offset },
                    mode: if last_load { PairMode::PostIndex } else { PairMode::Offset },
                })?;
                if last_load {
                    return Ok(());
                }
            }
            for &(first, second) in &frame.float_pairs {
                offset -= 16;
                let last_load = offset == 0;
                self.put(Inst::Pair {
                    op: PairOp::Ldp,
                    class: PairClass::D,
                    rt: Hw::v(second),
                    rt2: Hw::v(first),
                    base: Hw::SP,
                    offset: if last_load { total as i16 } else { offset },
                    mode: if last_load { PairMode::PostIndex } else { PairMode::Offset },
                })?;
                if last_load {
                    return Ok(());
                }
            }
            return Ok(());
        }
        if frame.leaf_frameless {
            let total = frame.leaf_frame_bytes();
            if total <= 504 && frame.body_bytes > 0 {
                let int_count = frame.int_pairs.len() as u32;
                for (idx, &(first, second)) in frame.float_pairs.iter().enumerate().rev() {
                    let depth = int_count + idx as u32;
                    let off = (total - 16 * (depth + 1)) as i16;
                    self.put(Inst::Pair {
                        op: PairOp::Ldp,
                        class: PairClass::D,
                        rt: Hw::v(second),
                        rt2: Hw::v(first),
                        base: Hw::SP,
                        offset: off,
                        mode: PairMode::Offset,
                    })?;
                }
                for (idx, &(first, second)) in frame.int_pairs.iter().enumerate().rev() {
                    let depth = idx as u32;
                    let off = (total - 16 * (depth + 1)) as i16;
                    self.put(Inst::Pair {
                        op: PairOp::Ldp,
                        class: PairClass::X,
                        rt: Hw::x(second),
                        rt2: Hw::x(first),
                        base: Hw::SP,
                        offset: off,
                        mode: PairMode::Offset,
                    })?;
                }
                return self.add_sp(Hw::SP, Hw::SP, u64::from(total), false);
            }
            if frame.body_bytes > 0 {
                self.add_sp(Hw::SP, Hw::SP, u64::from(frame.body_bytes), false)?;
            }
            for &(first, second) in frame.float_pairs.iter().rev() {
                self.put(Inst::Pair {
                    op: PairOp::Ldp,
                    class: PairClass::D,
                    rt: Hw::v(second),
                    rt2: Hw::v(first),
                    base: Hw::SP,
                    offset: 16,
                    mode: PairMode::PostIndex,
                })?;
            }
            for &(first, second) in frame.int_pairs.iter().rev() {
                self.put(Inst::Pair {
                    op: PairOp::Ldp,
                    class: PairClass::X,
                    rt: Hw::x(second),
                    rt2: Hw::x(first),
                    base: Hw::SP,
                    offset: 16,
                    mode: PairMode::PostIndex,
                })?;
            }
            return Ok(());
        }
        if let Some(total) = frame.compact_frame_bytes() {
            if total == 16 {
                return self.put(Inst::Pair {
                    op: PairOp::Ldp,
                    class: PairClass::X,
                    rt: Hw::FP,
                    rt2: Hw::LR,
                    base: Hw::SP,
                    offset: 16,
                    mode: PairMode::PostIndex,
                });
            }
            let int_count = frame.int_pairs.len() as u32;
            for (idx, &(first, second)) in frame.float_pairs.iter().enumerate().rev() {
                let depth = int_count + idx as u32;
                let off = (total - 32 - 16 * depth) as i16;
                self.put(Inst::Pair {
                    op: PairOp::Ldp,
                    class: PairClass::D,
                    rt: Hw::v(second),
                    rt2: Hw::v(first),
                    base: Hw::SP,
                    offset: off,
                    mode: PairMode::Offset,
                })?;
            }
            for (idx, &(first, second)) in frame.int_pairs.iter().enumerate().rev() {
                let depth = idx as u32;
                let off = (total - 32 - 16 * depth) as i16;
                self.put(Inst::Pair {
                    op: PairOp::Ldp,
                    class: PairClass::X,
                    rt: Hw::x(second),
                    rt2: Hw::x(first),
                    base: Hw::SP,
                    offset: off,
                    mode: PairMode::Offset,
                })?;
            }
            self.put(Inst::Pair {
                op: PairOp::Ldp,
                class: PairClass::X,
                rt: Hw::FP,
                rt2: Hw::LR,
                base: Hw::SP,
                offset: (total - 16) as i16,
                mode: PairMode::Offset,
            })?;
            return self.add_sp(Hw::SP, Hw::SP, u64::from(total), false);
        }
        let pairs = self.frame.pair_count();
        self.put(Inst::AddImm {
            op: AddOp::Sub,
            flags: false,
            size: Size::X,
            rd: Hw::SP,
            rn: Hw::FP,
            imm12: (16 * pairs) as u16,
            shift12: false,
        })?;
        for (first, second) in frame.float_pairs.iter().rev() {
            let inst = Inst::Pair {
                op: PairOp::Ldp,
                class: PairClass::D,
                rt: Hw::v(*second),
                rt2: Hw::v(*first),
                base: Hw::SP,
                offset: 16,
                mode: PairMode::PostIndex,
            };
            self.put(inst)?;
        }
        for (first, second) in frame.int_pairs.iter().rev() {
            let inst = Inst::Pair {
                op: PairOp::Ldp,
                class: PairClass::X,
                rt: Hw::x(*second),
                rt2: Hw::x(*first),
                base: Hw::SP,
                offset: 16,
                mode: PairMode::PostIndex,
            };
            self.put(inst)?;
        }
        let pair = Inst::Pair {
            op: PairOp::Ldp,
            class: PairClass::X,
            rt: Hw::FP,
            rt2: Hw::LR,
            base: Hw::SP,
            offset: 16,
            mode: PairMode::PostIndex,
        };
        self.put(pair)
    }

    pub fn epilogue(&mut self) -> Result<(), EncodeError> {
        self.epilogue_unwind()?;
        self.put(Inst::Ret { rn: Hw::LR })
    }

    #[inline]
    fn copy(&mut self, class: RegClass, dst: Hw, src: Hw) -> Result<(), EncodeError> {
        if dst == src {
            return Ok(());
        }
        match class {
            RegClass::Int => {
                let d = gz(dst, "destination")?;
                let m = gz(src, "source")?;
                if src == Hw::ZR {
                    self.set_zext(dst, true, true, true, true);
                } else {
                    self.copy_zext(dst, src, false);
                }
                self.encoder.word(0xaa00_03e0 | (m << 16) | d);
                Ok(())
            }
            RegClass::Float if self.frame.vector => {
                let n = vr(src, "source")?;
                let d = vr(dst, "destination")?;
                self.encoder.word(0x4ea0_1c00 | (n << 16) | (n << 5) | d);
                Ok(())
            }
            RegClass::Float => {
                let n = vr(src, "source")?;
                let d = vr(dst, "destination")?;
                self.encoder.word(0x1e60_4000 | (n << 5) | d);
                Ok(())
            }
        }
    }

    fn spill_op(&self, class: RegClass, load: bool) -> MemOp {
        match (class, load) {
            (RegClass::Float, true) if self.frame.vector => MemOp::LdrQ,
            (RegClass::Float, false) if self.frame.vector => MemOp::StrQ,
            (RegClass::Int, true) => MemOp::LdrX,
            (RegClass::Int, false) => MemOp::StrX,
            (RegClass::Float, true) => MemOp::LdrD,
            (RegClass::Float, false) => MemOp::StrD,
        }
    }

    pub fn location_move(&mut self, class: RegClass, from: Location, to: Location) -> Result<(), EncodeError> {
        match (from, to) {
            (Location::Reg(from), Location::Reg(to)) => self.copy(class, hw(to), hw(from)),
            (Location::Slot(slot), Location::Reg(to)) => {
                let offset = self.frame.spill_offset(slot) as i64;
                self.base_mem(self.spill_op(class, true), hw(to), Hw::SP, offset)
            }
            (Location::Reg(from), Location::Slot(slot)) => {
                let offset = self.frame.spill_offset(slot) as i64;
                self.base_mem(self.spill_op(class, false), hw(from), Hw::SP, offset)
            }
            (Location::Slot(from), Location::Slot(to)) => {
                let source = self.frame.spill_offset(from) as i64;
                let target = self.frame.spill_offset(to) as i64;
                let scratch = Hw::x(EMIT_SCRATCH);
                if class == RegClass::Float && self.frame.vector {
                    self.base_mem(MemOp::LdrX, scratch, Hw::SP, source)?;
                    self.base_mem(MemOp::StrX, scratch, Hw::SP, target)?;
                    self.base_mem(MemOp::LdrX, scratch, Hw::SP, source + 8)?;
                    self.base_mem(MemOp::StrX, scratch, Hw::SP, target + 8)
                } else {
                    self.base_mem(MemOp::LdrX, scratch, Hw::SP, source)?;
                    self.base_mem(MemOp::StrX, scratch, Hw::SP, target)
                }
            }
        }
    }

    fn slot_offset(&self, slot: u32, offset: i64) -> i64 {
        i64::from(self.frame.slot_base) + i64::from(self.frame.slot_offsets[slot as usize]) + offset
    }

    fn rmw_loop(&mut self, op: RmwKind, size: MemSize, acquire: bool, release: bool, regs: [Hw; 5]) -> Result<(), EncodeError> {
        let [old, temp, status, addr, value] = regs;
        let width = size.reg_size();
        let retry = self.encoder.label();
        self.encoder.bind(retry);
        self.put(Inst::LoadExclusive {
            acquire,
            size,
            rt: old,
            rn: addr,
        })?;
        let logical = |op: LogicOp| Inst::Logical {
            op,
            size: width,
            rd: temp,
            rn: old,
            rm: value,
            shift: Shift::Lsl,
            amount: 0,
        };
        match op {
            RmwKind::Xchg => self.put(Inst::Logical {
                op: LogicOp::Orr,
                size: width,
                rd: temp,
                rn: Hw::ZR,
                rm: value,
                shift: Shift::Lsl,
                amount: 0,
            })?,
            RmwKind::Add | RmwKind::Sub => {
                let add = if op == RmwKind::Add { AddOp::Add } else { AddOp::Sub };
                self.put(Inst::AddShifted {
                    op: add,
                    flags: false,
                    size: width,
                    rd: temp,
                    rn: old,
                    rm: value,
                    shift: Shift::Lsl,
                    amount: 0,
                })?;
            }
            RmwKind::And => self.put(logical(LogicOp::And))?,
            RmwKind::Or => self.put(logical(LogicOp::Orr))?,
            RmwKind::Xor => self.put(logical(LogicOp::Eor))?,
            RmwKind::Nand => {
                self.put(logical(LogicOp::And))?;
                self.put(Inst::Logical {
                    op: LogicOp::Orn,
                    size: width,
                    rd: temp,
                    rn: Hw::ZR,
                    rm: temp,
                    shift: Shift::Lsl,
                    amount: 0,
                })?;
            }
            RmwKind::Smax | RmwKind::Smin | RmwKind::Umax | RmwKind::Umin => {
                let signed = matches!(op, RmwKind::Smax | RmwKind::Smin);
                let cond = match op {
                    RmwKind::Smax => Cond::Gt,
                    RmwKind::Smin => Cond::Lt,
                    RmwKind::Umax => Cond::Hi,
                    _ => Cond::Lo,
                };
                match size {
                    MemSize::B | MemSize::H => {
                        let imms = if size == MemSize::B { 7 } else { 15 };
                        let (left, extend) = if signed {
                            self.put(Inst::Bitfield {
                                op: BitfieldOp::Sbfm,
                                size: Size::W,
                                rd: temp,
                                rn: old,
                                immr: 0,
                                imms,
                            })?;
                            (temp, if size == MemSize::B { Extend::Sxtb } else { Extend::Sxth })
                        } else {
                            (old, if size == MemSize::B { Extend::Uxtb } else { Extend::Uxth })
                        };
                        self.put(Inst::AddExtended {
                            op: AddOp::Sub,
                            flags: true,
                            size: Size::W,
                            rd: Hw::ZR,
                            rn: left,
                            rm: value,
                            extend,
                            amount: 0,
                        })?;
                    }
                    _ => self.put(Inst::AddShifted {
                        op: AddOp::Sub,
                        flags: true,
                        size: width,
                        rd: Hw::ZR,
                        rn: old,
                        rm: value,
                        shift: Shift::Lsl,
                        amount: 0,
                    })?,
                }
                self.put(Inst::CondSel {
                    op: CselOp::Csel,
                    size: width,
                    rd: temp,
                    rn: old,
                    rm: value,
                    cond,
                })?;
            }
        }
        self.put(Inst::StoreExclusive {
            release,
            size,
            rs: status,
            rt: temp,
            rn: addr,
        })?;
        self.encoder.emit_to_label(
            &Inst::Cbz {
                nonzero: true,
                size: Size::W,
                rt: status,
                offset: 0,
            },
            retry,
        )
    }

    fn cas_loop(&mut self, size: MemSize, acquire: bool, release: bool, regs: [Hw; 5]) -> Result<(), EncodeError> {
        let [old, status, addr, expected, new] = regs;
        let retry = self.encoder.label();
        let done = self.encoder.label();
        self.encoder.bind(retry);
        self.put(Inst::LoadExclusive {
            acquire,
            size,
            rt: old,
            rn: addr,
        })?;
        match size {
            MemSize::B | MemSize::H => {
                let extend = if size == MemSize::B { Extend::Uxtb } else { Extend::Uxth };
                self.put(Inst::AddExtended {
                    op: AddOp::Sub,
                    flags: true,
                    size: Size::W,
                    rd: Hw::ZR,
                    rn: old,
                    rm: expected,
                    extend,
                    amount: 0,
                })?;
            }
            _ => self.put(Inst::AddShifted {
                op: AddOp::Sub,
                flags: true,
                size: size.reg_size(),
                rd: Hw::ZR,
                rn: old,
                rm: expected,
                shift: Shift::Lsl,
                amount: 0,
            })?,
        }
        self.encoder.emit_to_label(&Inst::BCond { cond: Cond::Ne, offset: 0 }, done)?;
        self.put(Inst::StoreExclusive {
            release,
            size,
            rs: status,
            rt: new,
            rn: addr,
        })?;
        self.encoder.emit_to_label(
            &Inst::Cbz {
                nonzero: true,
                size: Size::W,
                rt: status,
                offset: 0,
            },
            retry,
        )?;
        self.encoder.bind(done);
        Ok(())
    }

    fn pair_loop(&mut self, op: PairLoopOp, acquire: bool, release: bool, regs: [Hw; PAIR_LOOP_REGS]) -> Result<(), EncodeError> {
        let [old_lo, old_hi, new_lo, new_hi, status, addr, a_lo, a_hi, b_lo, b_hi] = regs;
        let retry = self.encoder.label();
        let fail = self.encoder.label();
        let done = self.encoder.label();
        self.encoder.bind(retry);
        self.put(Inst::LoadExclusivePair {
            acquire,
            rt: old_lo,
            rt2: old_hi,
            rn: addr,
        })?;
        let compare = |rn: Hw, rm: Hw, carry: bool| {
            if carry {
                Inst::AddCarry {
                    op: AddOp::Sub,
                    flags: true,
                    size: Size::X,
                    rd: Hw::ZR,
                    rn,
                    rm,
                }
            } else {
                Inst::AddShifted {
                    op: AddOp::Sub,
                    flags: true,
                    size: Size::X,
                    rd: Hw::ZR,
                    rn,
                    rm,
                    shift: Shift::Lsl,
                    amount: 0,
                }
            }
        };
        let logical = |op: LogicOp, rd: Hw, rn: Hw, rm: Hw| Inst::Logical {
            op,
            size: Size::X,
            rd,
            rn,
            rm,
            shift: Shift::Lsl,
            amount: 0,
        };
        let (store_lo, store_hi) = match op {
            PairLoopOp::Load => (old_lo, old_hi),
            PairLoopOp::Store | PairLoopOp::Rmw(RmwKind::Xchg) => (a_lo, a_hi),
            PairLoopOp::Cas => {
                self.put(compare(old_lo, a_lo, false))?;
                self.put(Inst::CondCmp {
                    negate: false,
                    size: Size::X,
                    rn: old_hi,
                    operand: CcmpOperand::Reg(a_hi),
                    nzcv: 0,
                    cond: Cond::Eq,
                })?;
                self.encoder.emit_to_label(&Inst::BCond { cond: Cond::Ne, offset: 0 }, fail)?;
                (b_lo, b_hi)
            }
            PairLoopOp::Rmw(kind) => {
                match kind {
                    RmwKind::Add | RmwKind::Sub => {
                        let add = if kind == RmwKind::Add { AddOp::Add } else { AddOp::Sub };
                        self.put(Inst::AddShifted {
                            op: add,
                            flags: true,
                            size: Size::X,
                            rd: new_lo,
                            rn: old_lo,
                            rm: a_lo,
                            shift: Shift::Lsl,
                            amount: 0,
                        })?;
                        self.put(Inst::AddCarry {
                            op: add,
                            flags: false,
                            size: Size::X,
                            rd: new_hi,
                            rn: old_hi,
                            rm: a_hi,
                        })?;
                    }
                    RmwKind::And | RmwKind::Or | RmwKind::Xor | RmwKind::Nand => {
                        let op = match kind {
                            RmwKind::Or => LogicOp::Orr,
                            RmwKind::Xor => LogicOp::Eor,
                            _ => LogicOp::And,
                        };
                        self.put(logical(op, new_lo, old_lo, a_lo))?;
                        self.put(logical(op, new_hi, old_hi, a_hi))?;
                        if kind == RmwKind::Nand {
                            self.put(logical(LogicOp::Orn, new_lo, Hw::ZR, new_lo))?;
                            self.put(logical(LogicOp::Orn, new_hi, Hw::ZR, new_hi))?;
                        }
                    }
                    RmwKind::Smax | RmwKind::Smin | RmwKind::Umax | RmwKind::Umin => {
                        let keep = match kind {
                            RmwKind::Smax => Cond::Ge,
                            RmwKind::Smin => Cond::Lt,
                            RmwKind::Umax => Cond::Hs,
                            _ => Cond::Lo,
                        };
                        self.put(compare(old_lo, a_lo, false))?;
                        self.put(compare(old_hi, a_hi, true))?;
                        for (rd, rn, rm) in [(new_lo, old_lo, a_lo), (new_hi, old_hi, a_hi)] {
                            self.put(Inst::CondSel {
                                op: CselOp::Csel,
                                size: Size::X,
                                rd,
                                rn,
                                rm,
                                cond: keep,
                            })?;
                        }
                    }
                    RmwKind::Xchg => unreachable!("exchange stores its operand"),
                }
                (new_lo, new_hi)
            }
        };
        let store = |rt: Hw, rt2: Hw| Inst::StoreExclusivePair {
            release,
            rs: status,
            rt,
            rt2,
            rn: addr,
        };
        let again = Inst::Cbz {
            nonzero: true,
            size: Size::W,
            rt: status,
            offset: 0,
        };
        self.put(store(store_lo, store_hi))?;
        self.encoder.emit_to_label(&again, retry)?;
        if op == PairLoopOp::Cas {
            self.encoder.emit_to_label(&Inst::B { offset: 0 }, done)?;
            self.encoder.bind(fail);
            self.put(store(old_lo, old_hi))?;
            self.encoder.emit_to_label(&again, retry)?;
        }
        self.encoder.bind(done);
        Ok(())
    }

    fn tls_address(&mut self, symbol: Sym, darwin: bool) -> Result<(), EncodeError> {
        let x0 = Hw::x(0);
        let x1 = Hw::x(1);
        if darwin {
            self.encoder
                .emit_reloc(&Inst::Adrp { rd: x0, pages: 0 }, RelocKind::A64TlvPage21, symbol, 0)?;
            let load = Inst::Mem {
                op: MemOp::LdrX,
                rt: x0,
                addr: Addr::Scaled { base: x0, offset: 0 },
            };
            self.encoder.emit_reloc(&load, RelocKind::A64TlvLo12, symbol, 0)?;
            self.put(Inst::Mem {
                op: MemOp::LdrX,
                rt: x1,
                addr: Addr::Scaled { base: x0, offset: 0 },
            })?;
            return self.put(Inst::Blr { rn: x1 });
        }
        self.encoder
            .emit_reloc(&Inst::Adrp { rd: x0, pages: 0 }, RelocKind::A64TlsDescPage21, symbol, 0)?;
        let load = Inst::Mem {
            op: MemOp::LdrX,
            rt: x1,
            addr: Addr::Scaled { base: x0, offset: 0 },
        };
        self.encoder.emit_reloc(&load, RelocKind::A64TlsDescLo12, symbol, 0)?;
        let add = Inst::AddImm {
            op: AddOp::Add,
            flags: false,
            size: Size::X,
            rd: x0,
            rn: x0,
            imm12: 0,
            shift12: false,
        };
        self.encoder.emit_reloc(&add, RelocKind::A64TlsDescAddLo12, symbol, 0)?;
        self.encoder.emit_reloc(&Inst::Blr { rn: x1 }, RelocKind::A64TlsDescCall, symbol, 0)
    }

    pub fn inst(&mut self, inst: &MInst, pregs: &[PReg], labels: &[Label], next_block: Option<u32>) -> Result<(), EncodeError> {
        self.emit_inst(inst, pregs, labels, &[], &DenseBitSet::new_empty(0), next_block)
    }

    fn rotates_loop_exit(
        &self,
        taken: u32,
        not_taken: u32,
        labels: &[Label],
        bare_ret: &DenseBitSet<usize>,
        next_block: Option<u32>,
    ) -> bool {
        next_block != Some(taken)
            && next_block != Some(not_taken)
            && !is_bare_ret(taken, bare_ret)
            && !is_bare_ret(not_taken, bare_ret)
            && self.encoder.is_bound(labels[not_taken as usize])
            && !self.encoder.is_bound(labels[taken as usize])
    }

    fn emit_inst(
        &mut self,
        inst: &MInst,
        pregs: &[PReg],
        labels: &[Label],
        redirect: &[u32],
        bare_ret: &DenseBitSet<usize>,
        next_block: Option<u32>,
    ) -> Result<(), EncodeError> {
        match *inst {
            MInst::Op { inst, ops } => {
                debug_assert!(pregs.len() == ops.len as usize);
                self.emit_mapped_op(&inst, pregs)
            }
            MInst::Copy { class, .. } => self.copy(class, hw(pregs[0]), hw(pregs[1])),
            MInst::SymAddr { symbol, addend, got, .. } => {
                let dst = hw(pregs[0]);
                self.clear_zext(dst);
                if got {
                    self.encoder
                        .emit_reloc(&Inst::Adrp { rd: dst, pages: 0 }, RelocKind::A64GotPage21, symbol, 0)?;
                    let load = Inst::Mem {
                        op: MemOp::LdrX,
                        rt: dst,
                        addr: Addr::Scaled { base: dst, offset: 0 },
                    };
                    self.encoder.emit_reloc(&load, RelocKind::A64GotLo12, symbol, 0)
                } else {
                    self.encoder
                        .emit_reloc(&Inst::Adrp { rd: dst, pages: 0 }, RelocKind::A64AdrPage21, symbol, addend)?;
                    let add = Inst::AddImm {
                        op: AddOp::Add,
                        flags: false,
                        size: Size::X,
                        rd: dst,
                        rn: dst,
                        imm12: 0,
                        shift12: false,
                    };
                    self.encoder.emit_reloc(&add, RelocKind::A64AddLo12, symbol, addend)
                }
            }
            MInst::SlotAddr { slot, offset, .. } => {
                let dst = hw(pregs[0]);
                let total = self.slot_offset(slot, offset);
                if total >= 0 {
                    self.add_sp(dst, Hw::SP, total as u64, false)
                } else {
                    self.add_sp(dst, Hw::SP, total.unsigned_abs(), true)
                }
            }
            MInst::SlotMem { op, slot, offset, .. } => {
                let total = self.slot_offset(slot, offset);
                self.base_mem(op, hw(pregs[0]), Hw::SP, total)
            }
            MInst::SlotZero { op, slot, offset } => {
                let total = self.slot_offset(slot, offset);
                self.base_mem(op, Hw::ZR, Hw::SP, total)
            }
            MInst::SymMem { op, symbol, addend, .. } => {
                let scratch = Hw::x(EMIT_SCRATCH);
                let rt = hw(pregs[0]);
                self.clear_zext(scratch);
                self.update_mem_zext(op, rt);
                self.encoder.emit_reloc(
                    &Inst::Adrp { rd: scratch, pages: 0 },
                    RelocKind::A64AdrPage21,
                    symbol,
                    i64::from(addend),
                )?;
                let mem = Inst::Mem {
                    op,
                    rt,
                    addr: Addr::Scaled { base: scratch, offset: 0 },
                };
                self.encoder
                    .emit_reloc(&mem, ldst_lo12_reloc(op.info().access_bytes), symbol, i64::from(addend))
            }
            MInst::SymZero { op, symbol, addend } => {
                let scratch = Hw::x(EMIT_SCRATCH);
                self.clear_zext(scratch);
                self.encoder.emit_reloc(
                    &Inst::Adrp { rd: scratch, pages: 0 },
                    RelocKind::A64AdrPage21,
                    symbol,
                    i64::from(addend),
                )?;
                let mem = Inst::Mem {
                    op,
                    rt: Hw::ZR,
                    addr: Addr::Scaled { base: scratch, offset: 0 },
                };
                self.encoder
                    .emit_reloc(&mem, ldst_lo12_reloc(op.info().access_bytes), symbol, i64::from(addend))
            }
            MInst::ArgMem { op, offset, incoming, .. } => {
                let (base, total) = if incoming {
                    let (arg_reg, arg_base) = self.frame.incoming_arg_base();
                    (arg_reg, arg_base + i64::from(offset))
                } else {
                    (Hw::SP, i64::from(offset))
                };
                self.base_mem(op, hw(pregs[0]), base, total)
            }
            MInst::ArgAddr { offset, incoming, .. } => {
                let (base, total) = if incoming {
                    let (arg_reg, arg_base) = self.frame.incoming_arg_base();
                    (arg_reg, (arg_base + i64::from(offset)) as u64)
                } else {
                    (Hw::SP, u64::from(offset))
                };
                self.add_sp(hw(pregs[0]), base, total, false)
            }
            MInst::RmwLoop {
                op,
                size,
                acquire,
                release,
                ..
            } => self.rmw_loop(
                op,
                size,
                acquire,
                release,
                [hw(pregs[0]), hw(pregs[1]), hw(pregs[2]), hw(pregs[3]), hw(pregs[4])],
            ),
            MInst::CasLoop {
                size, acquire, release, ..
            } => self.cas_loop(
                size,
                acquire,
                release,
                [hw(pregs[0]), hw(pregs[1]), hw(pregs[2]), hw(pregs[3]), hw(pregs[4])],
            ),
            MInst::PairLoop { op, acquire, release, .. } => self.pair_loop(op, acquire, release, std::array::from_fn(|i| hw(pregs[i]))),
            MInst::Call { target, landing_pad, .. } => {
                let start = self.encoder.offset();
                self.reset_zext();
                match target {
                    CallTarget::Symbol(symbol) => self.encoder.emit_reloc(&Inst::Bl { offset: 0 }, RelocKind::A64Call26, symbol, 0)?,
                    CallTarget::Reg(_) => self.put(Inst::Blr { rn: hw(pregs[0]) })?,
                }
                self.calls.push((start, self.encoder.offset(), landing_pad));
                Ok(())
            }
            MInst::TlsAddr { symbol, darwin, .. } => {
                self.reset_zext();
                self.tls_address(symbol, darwin)
            }
            MInst::Jump { target } => {
                let target = resolve_target(target, redirect);
                if next_block == Some(target) || nanorust_sim_core::armed(nanorust_sim_core::Canary::Aarch64ColdBlockFallthrough) {
                    return Ok(());
                }
                if is_bare_ret(target, bare_ret) {
                    return self.epilogue();
                }
                self.encoder.emit_to_label(&Inst::B { offset: 0 }, labels[target as usize])
            }
            MInst::CondJump { cond, taken, not_taken } => {
                let taken = resolve_target(taken, redirect);
                let not_taken = resolve_target(not_taken, redirect);
                if taken == not_taken {
                    if next_block == Some(taken) {
                        return Ok(());
                    }
                    if is_bare_ret(taken, bare_ret) {
                        return self.epilogue();
                    }
                    return self.encoder.emit_to_label(&Inst::B { offset: 0 }, labels[taken as usize]);
                }
                if next_block == Some(taken) {
                    return self.encoder.emit_to_label(
                        &Inst::BCond {
                            cond: cond.invert(),
                            offset: 0,
                        },
                        labels[not_taken as usize],
                    );
                }
                if self.rotates_loop_exit(taken, not_taken, labels, bare_ret, next_block) {
                    self.encoder.emit_to_label(
                        &Inst::BCond {
                            cond: cond.invert(),
                            offset: 0,
                        },
                        labels[not_taken as usize],
                    )?;
                    return self.encoder.emit_to_label(&Inst::B { offset: 0 }, labels[taken as usize]);
                }
                self.encoder
                    .emit_to_label(&Inst::BCond { cond, offset: 0 }, labels[taken as usize])?;
                if next_block != Some(not_taken) {
                    if is_bare_ret(not_taken, bare_ret) {
                        return self.epilogue();
                    }
                    self.encoder.emit_to_label(&Inst::B { offset: 0 }, labels[not_taken as usize])?;
                }
                Ok(())
            }
            MInst::CbzJump {
                nonzero,
                size,
                taken,
                not_taken,
                ..
            } => {
                let taken = resolve_target(taken, redirect);
                let not_taken = resolve_target(not_taken, redirect);
                if taken == not_taken {
                    if next_block == Some(taken) {
                        return Ok(());
                    }
                    if is_bare_ret(taken, bare_ret) {
                        return self.epilogue();
                    }
                    return self.encoder.emit_to_label(&Inst::B { offset: 0 }, labels[taken as usize]);
                }
                let rt = hw(pregs[0]);
                if next_block == Some(taken) {
                    return self.encoder.emit_to_label(
                        &Inst::Cbz {
                            nonzero: !nonzero,
                            size,
                            rt,
                            offset: 0,
                        },
                        labels[not_taken as usize],
                    );
                }
                if self.rotates_loop_exit(taken, not_taken, labels, bare_ret, next_block) {
                    self.encoder.emit_to_label(
                        &Inst::Cbz {
                            nonzero: !nonzero,
                            size,
                            rt,
                            offset: 0,
                        },
                        labels[not_taken as usize],
                    )?;
                    return self.encoder.emit_to_label(&Inst::B { offset: 0 }, labels[taken as usize]);
                }
                self.encoder.emit_to_label(
                    &Inst::Cbz {
                        nonzero,
                        size,
                        rt,
                        offset: 0,
                    },
                    labels[taken as usize],
                )?;
                if next_block != Some(not_taken) {
                    if is_bare_ret(not_taken, bare_ret) {
                        return self.epilogue();
                    }
                    self.encoder.emit_to_label(&Inst::B { offset: 0 }, labels[not_taken as usize])?;
                }
                Ok(())
            }
            MInst::TbzJump {
                nonzero,
                bit,
                taken,
                not_taken,
                ..
            } => {
                let taken = resolve_target(taken, redirect);
                let not_taken = resolve_target(not_taken, redirect);
                if taken == not_taken {
                    if next_block == Some(taken) {
                        return Ok(());
                    }
                    if is_bare_ret(taken, bare_ret) {
                        return self.epilogue();
                    }
                    return self.encoder.emit_to_label(&Inst::B { offset: 0 }, labels[taken as usize]);
                }
                let rt = hw(pregs[0]);
                if next_block == Some(taken) {
                    return self.encoder.emit_to_label(
                        &Inst::Tbz {
                            nonzero: !nonzero,
                            rt,
                            bit,
                            offset: 0,
                        },
                        labels[not_taken as usize],
                    );
                }
                if self.rotates_loop_exit(taken, not_taken, labels, bare_ret, next_block) {
                    self.encoder.emit_to_label(
                        &Inst::Tbz {
                            nonzero: !nonzero,
                            rt,
                            bit,
                            offset: 0,
                        },
                        labels[not_taken as usize],
                    )?;
                    return self.encoder.emit_to_label(&Inst::B { offset: 0 }, labels[taken as usize]);
                }
                self.encoder.emit_to_label(
                    &Inst::Tbz {
                        nonzero,
                        rt,
                        bit,
                        offset: 0,
                    },
                    labels[taken as usize],
                )?;
                if next_block != Some(not_taken) {
                    if is_bare_ret(not_taken, bare_ret) {
                        return self.epilogue();
                    }
                    self.encoder.emit_to_label(&Inst::B { offset: 0 }, labels[not_taken as usize])?;
                }
                Ok(())
            }
            MInst::TailCall { target, .. } => match target {
                CallTarget::Symbol(symbol) => {
                    self.epilogue_unwind()?;
                    self.encoder.emit_reloc(&Inst::B { offset: 0 }, RelocKind::A64Jump26, symbol, 0)
                }
                CallTarget::Reg(_) => {
                    let scratch = Hw::x(17);
                    self.copy(RegClass::Int, scratch, hw(pregs[0]))?;
                    self.epilogue_unwind()?;
                    self.put(Inst::Br { rn: scratch })
                }
            },
            MInst::Ret { .. } => self.epilogue(),
            MInst::Table {
                len, tbx, arr, table_base, ..
            } => self.put(Inst::Neon(crate::neon::Neon::Table {
                len,
                tbx,
                arr,
                rd: hw(pregs[0]),
                rn: Hw::v(table_base),
                rm: hw(pregs[1]),
            })),
            MInst::Trap => self.put(Inst::Brk { imm: 1 }),
        }
    }
}

#[inline(always)]
fn resolve_target(target: u32, redirect: &[u32]) -> u32 {
    redirect.get(target as usize).copied().unwrap_or(target)
}

#[inline(always)]
fn is_bare_ret(target: u32, bare_ret: &DenseBitSet<usize>) -> bool {
    (target as usize) < bare_ret.domain_size() && bare_ret.contains(target as usize)
}

fn branch_targets(inst: &MInst) -> [Option<u32>; 2] {
    match *inst {
        MInst::Jump { target } => [Some(target), None],
        MInst::CondJump { taken, not_taken, .. } | MInst::CbzJump { taken, not_taken, .. } | MInst::TbzJump { taken, not_taken, .. } => {
            [Some(taken), Some(not_taken)]
        }
        _ => [None, None],
    }
}

#[derive(Default)]
pub struct Emitted {
    pub labels: Vec<Label>,
    pub cfi: Vec<(u32, Cfi)>,
    pub calls: Vec<(u32, u32, u32)>,
    cold: DenseBitSet<usize>,
    landing_pad: DenseBitSet<usize>,
    raw_jump: Vec<Option<u32>>,
    redirect: Vec<u32>,
    skip: DenseBitSet<usize>,
    bare_ret: DenseBitSet<usize>,
    placed: DenseBitSet<usize>,
    order: Vec<u32>,
}

fn fill_block_order(func: &MachFunction<MInst>, allocation: &Allocation, frameless: bool, has_landing_pads: bool, out: &mut Emitted) {
    let all_edits = allocation.edits.as_slice();
    let count = func.blocks.len();
    out.cold.clear_to(count);
    out.landing_pad.clear_to(count);
    out.raw_jump.clear();
    out.redirect.clear();
    out.skip.clear_to(count);
    out.bare_ret.clear_to(count);
    out.placed.clear_to(count);
    out.order.clear();
    if count == 0 {
        return;
    }
    out.raw_jump.resize(count, None);
    out.redirect.resize(count, 0);
    let mut any_cold = false;
    for index in func.cold.iter() {
        if index < count {
            out.cold.insert(index);
            any_cold = true;
        }
    }
    if has_landing_pads {
        for block in &func.blocks {
            for inst in block.insts_start..block.insts_end {
                if let MInst::Call { landing_pad, .. } = func.insts[inst as usize]
                    && landing_pad != crate::minst::LANDING_PAD_NONE
                    && (landing_pad as usize) < count
                {
                    out.cold.insert(landing_pad as usize);
                    out.landing_pad.insert(landing_pad as usize);
                    any_cold = true;
                }
            }
        }
    }
    for (index, block) in func.blocks.iter().enumerate() {
        if block.insts_start < block.insts_end {
            let last = block.insts_end - 1;
            let candidate = match func.insts[last as usize] {
                MInst::Jump { target } if (target as usize) < count => Some(Some(target)),
                MInst::Ret { .. } if frameless => Some(None),
                _ => None,
            };
            if let Some(kind) = candidate {
                let mut trivial = true;
                for inst_idx in block.insts_start..last {
                    if !matches!(func.insts[inst_idx as usize], MInst::Copy { .. }) {
                        trivial = false;
                        break;
                    }
                    let pregs = allocation.inst_pregs(inst_idx);
                    if pregs[0] != pregs[1] {
                        trivial = false;
                        break;
                    }
                }
                if trivial {
                    let mut edit_idx = all_edits.partition_point(|e| e.inst < block.insts_start);
                    while edit_idx < all_edits.len() && all_edits[edit_idx].inst < block.insts_end {
                        if all_edits[edit_idx].from != all_edits[edit_idx].to {
                            trivial = false;
                            break;
                        }
                        edit_idx += 1;
                    }
                }
                if trivial {
                    match kind {
                        Some(target) => out.raw_jump[index] = Some(target),
                        None => {
                            out.bare_ret.insert(index);
                        }
                    }
                }
            }
        }
        if block.insts_start < block.insts_end && matches!(func.insts[(block.insts_end - 1) as usize], MInst::Trap) {
            out.cold.insert(index);
            any_cold = true;
        }
    }
    for index in 0..count {
        let mut cur = index as u32;
        let mut steps = 0usize;
        while steps < count {
            let Some(next) = out.raw_jump[cur as usize] else {
                break;
            };
            if next == cur {
                break;
            }
            cur = next;
            steps += 1;
        }
        if steps == count {
            let start = cur;
            let mut rep = start;
            let mut walk = out.raw_jump[start as usize].unwrap_or(start);
            while walk != start {
                if walk < rep {
                    rep = walk;
                }
                walk = out.raw_jump[walk as usize].unwrap_or(start);
            }
            cur = rep;
        }
        out.redirect[index] = cur;
        out.skip
            .set(index, index != 0 && !out.landing_pad.contains(index) && cur != index as u32);
    }
    if any_cold {
        for _ in 0..count {
            let mut changed = false;
            for index in (1..count).rev() {
                if out.cold.contains(index) || out.skip.contains(index) {
                    continue;
                }
                let block = func.blocks[index];
                if block.insts_start >= block.insts_end {
                    continue;
                }
                let all_cold = match func.insts[(block.insts_end - 1) as usize] {
                    MInst::Jump { target } => out.cold.contains(out.redirect[target as usize] as usize),
                    MInst::CondJump { taken, not_taken, .. }
                    | MInst::CbzJump { taken, not_taken, .. }
                    | MInst::TbzJump { taken, not_taken, .. } => {
                        out.cold.contains(out.redirect[taken as usize] as usize)
                            && out.cold.contains(out.redirect[not_taken as usize] as usize)
                    }
                    _ => false,
                };
                if all_cold {
                    out.cold.insert(index);
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }
    }
    out.cold.remove(0);
    out.placed.union(&out.skip);
    if out.order.capacity() < count {
        out.order.reserve(count - out.order.len());
    }
    let passes: &[bool] = if any_cold { &[false, true] } else { &[false] };
    for &cold_pass in passes {
        for seed in 0..count {
            if out.placed.contains(seed) || out.cold.contains(seed) != cold_pass {
                continue;
            }
            let mut current = seed as u32;
            while !out.placed.contains(current as usize) && out.cold.contains(current as usize) == cold_pass {
                out.placed.insert(current as usize);
                out.order.push(current);
                let block = func.blocks[current as usize];
                if block.insts_start >= block.insts_end {
                    break;
                }
                let next = match func.insts[(block.insts_end - 1) as usize] {
                    MInst::Jump { target } => Some(out.redirect[target as usize]),
                    MInst::CondJump { taken, not_taken, .. }
                    | MInst::CbzJump { taken, not_taken, .. }
                    | MInst::TbzJump { taken, not_taken, .. } => {
                        let taken = out.redirect[taken as usize];
                        let not_taken = out.redirect[not_taken as usize];
                        let ok = |t: u32| !out.placed.contains(t as usize) && out.cold.contains(t as usize) == cold_pass;
                        if ok(not_taken) {
                            Some(not_taken)
                        } else if ok(taken) {
                            Some(taken)
                        } else {
                            None
                        }
                    }
                    _ => None,
                };
                match next {
                    Some(t) if !out.placed.contains(t as usize) && out.cold.contains(t as usize) == cold_pass => current = t,
                    _ => break,
                }
            }
        }
    }
}

pub fn emit_function(
    func: &MachFunction<MInst>,
    allocation: &Allocation,
    frame: &Frame,
    has_landing_pads: bool,
    encoder: &mut Encoder,
    out: &mut Emitted,
) -> Result<(), EncodeError> {
    let est_bytes = func.insts.len() * 6 + 64;
    encoder.reserve(est_bytes, func.blocks.len());
    out.labels.clear();
    out.labels.reserve(func.blocks.len());
    for _ in 0..func.blocks.len() {
        out.labels.push(encoder.label());
    }
    let all_edits = allocation.edits.as_slice();
    fill_block_order(func, allocation, frame.frameless, has_landing_pads, out);
    let mut cfi = std::mem::take(&mut out.cfi);
    cfi.clear();
    let mut calls = std::mem::take(&mut out.calls);
    calls.clear();
    let labels = &out.labels;
    let order = &out.order;
    let redirect = &out.redirect;
    let bare_ret = &out.bare_ret;
    let mut emitter = Emitter {
        encoder,
        frame,
        cfi,
        calls,
        zext32: 0,
        zext16: 0,
        zext8: 0,
        zext1: 0,
    };
    let pair_alias_canary = nanorust_sim_core::armed(nanorust_sim_core::Canary::Aarch64PairWindowAlias);
    emitter.prologue()?;
    for (pos, &block_id) in order.iter().enumerate() {
        let block_index = block_id as usize;
        let block = func.blocks[block_index];
        emitter.encoder.bind(labels[block_index]);
        emitter.reset_zext();
        let next_block = order.get(pos + 1).copied();
        let mut edit_cursor = if all_edits.is_empty() {
            0
        } else {
            all_edits.partition_point(|e| e.inst < block.insts_start)
        };
        let mut inst = block.insts_start;
        let mut skip_mask = 0u16;
        while inst < block.insts_end {
            if skip_mask & 1 != 0 {
                skip_mask >>= 1;
                inst += 1;
                continue;
            }
            let (inst_edits, after_cursor) = edits_at_cursor(all_edits, &mut edit_cursor, inst);
            let has_after_edit = if !inst_edits.is_empty() {
                emit_edits(&mut emitter, inst_edits, false)?;
                inst_edits.iter().any(|e| e.after)
            } else {
                false
            };
            let raw_inst = &func.insts[inst as usize];
            let pregs = allocation.inst_pregs(inst);
            let mut paired = false;
            let mut advance = 1u32;
            let first_step_or_mem = !has_after_edit && may_step_or_mem(raw_inst);
            let first_pair = if first_step_or_mem && may_pair_mem(raw_inst) {
                pair_mem_of_raw(raw_inst, pregs, frame)
            } else {
                None
            };
            if first_step_or_mem
                && inst + 1 < block.insts_end
                && (skip_mask & 2) == 0
                && may_step_or_mem(&func.insts[(inst + 1) as usize])
                && !peek_edits(all_edits, after_cursor, inst + 1).iter().any(|e| !e.after)
            {
                let next_raw = &func.insts[(inst + 1) as usize];
                let next_pregs = allocation.inst_pregs(inst + 1);
                if let Some(first) = first_pair
                    && let Some(second) = pair_mem_of_raw(next_raw, next_pregs, frame)
                    && let Some(pair_inst) = combine_pair(first, second)
                {
                    let mut final_inst = pair_inst;
                    if inst + 2 < block.insts_end
                        && (skip_mask & 4) == 0
                        && may_base_step(&func.insts[(inst + 2) as usize])
                        && !peek_edits(all_edits, after_cursor, inst + 1).iter().any(|e| e.after)
                        && !peek_edits(all_edits, after_cursor, inst + 2).iter().any(|e| !e.after)
                    {
                        let third_raw = &func.insts[(inst + 2) as usize];
                        let third_pregs = allocation.inst_pregs(inst + 2);
                        if let Some(post_pair) = combine_pair_post_index(pair_inst, third_raw, third_pregs) {
                            final_inst = post_pair;
                            advance = 3;
                        } else {
                            advance = 2;
                        }
                    } else {
                        advance = 2;
                    }
                    emitter.put(final_inst)?;
                    paired = true;
                } else if let Some(fused_mem) = combine_post_index(raw_inst, pregs, next_raw, next_pregs)
                    .or_else(|| combine_pre_index(raw_inst, pregs, next_raw, next_pregs))
                {
                    emitter.put(fused_mem)?;
                    advance = 2;
                    paired = true;
                }
            }
            if !paired && let Some(first) = first_pair {
                let max_delta = (block.insts_end - inst - 1).min(8);
                for delta in 2..=max_delta {
                    if !pair_alias_canary {
                        let prev_delta = delta - 1;
                        if (skip_mask & (1u16 << prev_delta)) == 0 {
                            let mid = inst + prev_delta;
                            if !peek_edits(all_edits, after_cursor, mid).is_empty() {
                                break;
                            }
                            let mid_raw = &func.insts[mid as usize];
                            let mid_pregs = allocation.inst_pregs(mid);
                            if !is_pure_reg_inst(mid_raw) && mem_access_of_raw(mid_raw, mid_pregs, frame).is_none() {
                                break;
                            }
                        }
                    }
                    if (skip_mask & (1u16 << delta)) != 0 {
                        continue;
                    }
                    let cand = inst + delta;
                    let cand_raw = &func.insts[cand as usize];
                    if !may_pair_mem(cand_raw) {
                        continue;
                    }
                    if !peek_edits(all_edits, after_cursor, cand).is_empty() {
                        continue;
                    }
                    let cand_pregs = allocation.inst_pregs(cand);
                    let Some(second) = pair_mem_of_raw(cand_raw, cand_pregs, frame) else {
                        continue;
                    };
                    let Some(pair_inst) = combine_pair(first, second) else {
                        continue;
                    };
                    if can_hoist_pair_partner(
                        func,
                        allocation,
                        all_edits,
                        after_cursor,
                        frame,
                        inst,
                        cand,
                        skip_mask,
                        cand_raw,
                        second,
                        pair_alias_canary,
                    ) {
                        emitter.put(pair_inst)?;
                        skip_mask |= 1u16 << delta;
                        paired = true;
                        break;
                    }
                    if !first.load
                        && can_sink_pair_first(
                            func,
                            allocation,
                            all_edits,
                            after_cursor,
                            frame,
                            inst,
                            cand,
                            skip_mask,
                            raw_inst,
                            first,
                            pair_alias_canary,
                        )
                    {
                        for mid_idx in (inst + 1)..cand {
                            let bit = mid_idx - inst;
                            if (skip_mask & (1u16 << bit)) != 0 {
                                continue;
                            }
                            let mid_raw = &func.insts[mid_idx as usize];
                            let mid_pregs = allocation.inst_pregs(mid_idx);
                            emitter.emit_inst(mid_raw, mid_pregs, labels, redirect, bare_ret, next_block)?;
                        }
                        emitter.put(pair_inst)?;
                        advance = delta + 1;
                        paired = true;
                        break;
                    }
                }
            }
            if !paired {
                emitter.emit_inst(raw_inst, pregs, labels, redirect, bare_ret, next_block)?;
            }
            if advance == 1 {
                if has_after_edit {
                    emit_edits(&mut emitter, inst_edits, true)?;
                }
            } else {
                let after_edits = peek_edits(all_edits, after_cursor, inst + advance - 1);
                if !after_edits.is_empty() {
                    emit_edits(&mut emitter, after_edits, true)?;
                }
            }
            edit_cursor = after_cursor;
            skip_mask >>= advance;
            inst += advance;
        }
        if block.insts_start < block.insts_end && !out.cold.contains(block_index) {
            for target in branch_targets(&func.insts[(block.insts_end - 1) as usize]).into_iter().flatten() {
                let target = resolve_target(target, redirect);
                if target <= block_id
                    && !is_bare_ret(target, bare_ret)
                    && !out.cold.contains(target as usize)
                    && emitter.encoder.label_offset(labels[target as usize]).is_some()
                {
                    emitter.encoder.mark_loop(labels[target as usize]);
                }
            }
        }
    }
    out.cfi = emitter.cfi;
    out.calls = emitter.calls;
    Ok(())
}

#[derive(Clone, Copy)]
struct PairMem {
    load: bool,
    class: PairClass,
    rt: Hw,
    base: Hw,
    offset: i64,
}

fn pair_class_of(op: MemOp) -> Option<(bool, PairClass)> {
    Some(match op {
        MemOp::LdrW => (true, PairClass::W),
        MemOp::LdrX => (true, PairClass::X),
        MemOp::LdrS => (true, PairClass::S),
        MemOp::LdrD => (true, PairClass::D),
        MemOp::LdrQ => (true, PairClass::Q),
        MemOp::StrW => (false, PairClass::W),
        MemOp::StrX => (false, PairClass::X),
        MemOp::StrS => (false, PairClass::S),
        MemOp::StrD => (false, PairClass::D),
        MemOp::StrQ => (false, PairClass::Q),
        _ => return None,
    })
}

#[inline(always)]
fn may_pair_mem(inst: &MInst) -> bool {
    matches!(
        inst,
        MInst::SlotMem { .. }
            | MInst::SlotZero { .. }
            | MInst::ArgMem { .. }
            | MInst::Op {
                inst: Inst::Mem {
                    addr: Addr::Scaled { .. } | Addr::Unscaled { .. },
                    ..
                },
                ..
            }
    )
}

#[inline(always)]
fn may_base_step(inst: &MInst) -> bool {
    matches!(
        inst,
        MInst::Op {
            inst: Inst::AddImm {
                flags: false,
                size: Size::X,
                shift12: false,
                ..
            },
            ..
        }
    )
}

#[inline(always)]
fn may_step_or_mem(inst: &MInst) -> bool {
    may_pair_mem(inst) || may_base_step(inst)
}

#[inline(always)]
fn map_one_reg(reg: Hw, pregs: &[PReg]) -> Hw {
    if reg.is_sp() || reg.is_zr() {
        reg
    } else {
        hw(pregs[reg.number() as usize])
    }
}

#[inline(always)]
fn pair_mem_of_raw(inst: &MInst, pregs: &[PReg], frame: &Frame) -> Option<PairMem> {
    match *inst {
        MInst::SlotMem { op, slot, offset, .. } => {
            let (load, class) = pair_class_of(op)?;
            let total = i64::from(frame.slot_base) + i64::from(frame.slot_offsets[slot as usize]) + offset;
            Some(PairMem {
                load,
                class,
                rt: hw(pregs[0]),
                base: Hw::SP,
                offset: total,
            })
        }
        MInst::SlotZero { op, slot, offset } => {
            let (load, class) = pair_class_of(op)?;
            if load {
                return None;
            }
            let total = i64::from(frame.slot_base) + i64::from(frame.slot_offsets[slot as usize]) + offset;
            Some(PairMem {
                load: false,
                class,
                rt: Hw::ZR,
                base: Hw::SP,
                offset: total,
            })
        }
        MInst::ArgMem { op, offset, incoming, .. } => {
            let (load, class) = pair_class_of(op)?;
            let (base, total) = if incoming {
                let (arg_reg, arg_base) = frame.incoming_arg_base();
                (arg_reg, arg_base + i64::from(offset))
            } else {
                (Hw::SP, i64::from(offset))
            };
            Some(PairMem {
                load,
                class,
                rt: hw(pregs[0]),
                base,
                offset: total,
            })
        }
        MInst::Op {
            inst: Inst::Mem { op, rt, addr },
            ..
        } => {
            let (load, class) = pair_class_of(op)?;
            let (base, offset) = match addr {
                Addr::Scaled { base, offset } => (map_one_reg(base, pregs), i64::from(offset)),
                Addr::Unscaled { base, offset } => (map_one_reg(base, pregs), i64::from(offset)),
                _ => return None,
            };
            Some(PairMem {
                load,
                class,
                rt: map_one_reg(rt, pregs),
                base,
                offset,
            })
        }
        _ => None,
    }
}

fn combine_pair(a: PairMem, b: PairMem) -> Option<Inst> {
    if a.load != b.load || a.class != b.class || a.base != b.base || a.base.is_vector() || a.base.is_zr() {
        return None;
    }
    let step = match a.class {
        PairClass::W | PairClass::S => 4i64,
        PairClass::X | PairClass::D => 8i64,
        PairClass::Q => 16i64,
    };
    let (rt1, rt2, base_off) = if b.offset == a.offset + step {
        (a.rt, b.rt, a.offset)
    } else if a.offset == b.offset + step {
        (b.rt, a.rt, b.offset)
    } else {
        return None;
    };
    if base_off % step != 0 {
        return None;
    }
    let scaled = base_off / step;
    if !(-64..=63).contains(&scaled) {
        return None;
    }
    if a.load && (rt1 == rt2 || a.rt == a.base || rt1.is_zr() || rt2.is_zr()) {
        return None;
    }
    Some(Inst::Pair {
        op: if a.load { PairOp::Ldp } else { PairOp::Stp },
        class: a.class,
        rt: rt1,
        rt2,
        base: a.base,
        offset: base_off as i16,
        mode: PairMode::Offset,
    })
}

#[inline(always)]
fn zero_offset_mem(inst: &MInst, pregs: &[PReg]) -> Option<(MemOp, Hw, Hw)> {
    let MInst::Op {
        inst: Inst::Mem { op, rt, addr },
        ..
    } = *inst
    else {
        return None;
    };
    let raw_base = match addr {
        Addr::Scaled { base, offset: 0 } | Addr::Unscaled { base, offset: 0 } => base,
        _ => return None,
    };
    let base = map_one_reg(raw_base, pregs);
    if base.is_sp() || base.is_zr() || base.is_vector() {
        return None;
    }
    Some((op, map_one_reg(rt, pregs), base))
}

#[inline(always)]
fn base_step_imm(inst: &MInst, pregs: &[PReg]) -> Option<(Hw, i64)> {
    let MInst::Op {
        inst:
            Inst::AddImm {
                op,
                flags: false,
                size: Size::X,
                rd,
                rn,
                imm12,
                shift12: false,
            },
        ..
    } = *inst
    else {
        return None;
    };
    if imm12 == 0 {
        return None;
    }
    let rd = map_one_reg(rd, pregs);
    let rn = map_one_reg(rn, pregs);
    if rd != rn || rd.is_sp() || rd.is_zr() || rd.is_vector() {
        return None;
    }
    let delta = match op {
        AddOp::Add => i64::from(imm12),
        AddOp::Sub => -i64::from(imm12),
    };
    Some((rd, delta))
}

fn combine_post_index(first: &MInst, first_pregs: &[PReg], second: &MInst, second_pregs: &[PReg]) -> Option<Inst> {
    let (op, rt, base) = zero_offset_mem(first, first_pregs)?;
    let (step_reg, delta) = base_step_imm(second, second_pregs)?;
    if step_reg != base || !(-256..=255).contains(&delta) {
        return None;
    }
    if !op.info().vector && rt == base {
        return None;
    }
    Some(Inst::Mem {
        op,
        rt,
        addr: Addr::PostIndex {
            base,
            offset: delta as i16,
        },
    })
}

fn combine_pre_index(first: &MInst, first_pregs: &[PReg], second: &MInst, second_pregs: &[PReg]) -> Option<Inst> {
    let (step_reg, delta) = base_step_imm(first, first_pregs)?;
    let (op, rt, base) = zero_offset_mem(second, second_pregs)?;
    if step_reg != base || !(-256..=255).contains(&delta) {
        return None;
    }
    if !op.info().vector && rt == base {
        return None;
    }
    Some(Inst::Mem {
        op,
        rt,
        addr: Addr::PreIndex {
            base,
            offset: delta as i16,
        },
    })
}

fn combine_pair_post_index(pair: Inst, next: &MInst, next_pregs: &[PReg]) -> Option<Inst> {
    let Inst::Pair {
        op,
        class,
        rt,
        rt2,
        base,
        offset: 0,
        mode: PairMode::Offset,
    } = pair
    else {
        return None;
    };
    if base.is_sp() || base.is_zr() || base.is_vector() {
        return None;
    }
    let (step_reg, delta) = base_step_imm(next, next_pregs)?;
    let step = match class {
        PairClass::W | PairClass::S => 4i64,
        PairClass::X | PairClass::D => 8i64,
        PairClass::Q => 16i64,
    };
    if step_reg != base || delta % step != 0 || !(-64..=63).contains(&(delta / step)) {
        return None;
    }
    let vector = matches!(class, PairClass::S | PairClass::D | PairClass::Q);
    if !vector && (rt == base || rt2 == base) {
        return None;
    }
    Some(Inst::Pair {
        op,
        class,
        rt,
        rt2,
        base,
        offset: delta as i16,
        mode: PairMode::PostIndex,
    })
}

fn edit_pair_mem(edit: &nanorust_codegen::Edit, frame: &Frame) -> Option<PairMem> {
    let class = match edit.class {
        RegClass::Int => PairClass::X,
        RegClass::Float if frame.vector => PairClass::Q,
        RegClass::Float => PairClass::D,
    };
    match (edit.from, edit.to) {
        (Location::Slot(slot), Location::Reg(reg)) => Some(PairMem {
            load: true,
            class,
            rt: hw(reg),
            base: Hw::SP,
            offset: frame.spill_offset(slot) as i64,
        }),
        (Location::Reg(reg), Location::Slot(slot)) => Some(PairMem {
            load: false,
            class,
            rt: hw(reg),
            base: Hw::SP,
            offset: frame.spill_offset(slot) as i64,
        }),
        _ => None,
    }
}

fn emit_edits(emitter: &mut Emitter<'_>, edits: &[nanorust_codegen::Edit], after: bool) -> Result<(), EncodeError> {
    if edits.len() == 1 {
        let edit = &edits[0];
        if edit.after == after {
            emitter.location_move(edit.class, edit.from, edit.to)?;
        }
        return Ok(());
    }
    let mut done_mask = 0u64;
    let mut index = 0usize;
    while index < edits.len() {
        if index < 64 && (done_mask & (1u64 << index)) != 0 {
            index += 1;
            continue;
        }
        let first = &edits[index];
        if first.after != after {
            index += 1;
            continue;
        }
        let mut paired = false;
        if let Some(m1) = edit_pair_mem(first, emitter.frame) {
            let limit = edits.len().min(index + 8).min(64);
            for cand in (index + 1)..limit {
                if (done_mask & (1u64 << cand)) != 0 {
                    continue;
                }
                let second = &edits[cand];
                if second.after != after || first.class != second.class {
                    continue;
                }
                let Some(m2) = edit_pair_mem(second, emitter.frame) else {
                    continue;
                };
                let Some(pair) = combine_pair(m1, m2) else {
                    continue;
                };
                let mut blocked = false;
                for (mid_idx, mid) in edits.iter().enumerate().take(cand).skip(index + 1) {
                    if (done_mask & (1u64 << mid_idx)) != 0 {
                        continue;
                    }
                    if mid.after != after {
                        continue;
                    }
                    if mid.from == second.from || mid.to == second.from || mid.from == second.to || mid.to == second.to {
                        blocked = true;
                        break;
                    }
                }
                if !blocked {
                    emitter.put(pair)?;
                    done_mask |= 1u64 << cand;
                    paired = true;
                    break;
                }
            }
        }
        if !paired {
            emitter.location_move(first.class, first.from, first.to)?;
        }
        index += 1;
    }
    Ok(())
}

fn dwarf_int(number: u8) -> u16 {
    u16::from(number)
}

fn dwarf_float(number: u8) -> u16 {
    DWARF_V0 + u16::from(number)
}

fn ldst_lo12_reloc(access_bytes: u32) -> RelocKind {
    match access_bytes {
        1 => RelocKind::A64Ldst8Lo12,
        2 => RelocKind::A64Ldst16Lo12,
        4 => RelocKind::A64Ldst32Lo12,
        8 => RelocKind::A64Ldst64Lo12,
        16 => RelocKind::A64Ldst128Lo12,
        _ => unreachable!("invalid AArch64 access size"),
    }
}

fn mem_access_of_raw(inst: &MInst, pregs: &[PReg], frame: &Frame) -> Option<(bool, Hw, i64, i64)> {
    match *inst {
        MInst::SlotMem { op, slot, offset, .. } => {
            let start = i64::from(frame.slot_base) + i64::from(frame.slot_offsets[slot as usize]) + offset;
            Some((op.info().load, Hw::SP, start, start + i64::from(op.info().access_bytes)))
        }
        MInst::SlotZero { op, slot, offset } => {
            let start = i64::from(frame.slot_base) + i64::from(frame.slot_offsets[slot as usize]) + offset;
            Some((false, Hw::SP, start, start + i64::from(op.info().access_bytes)))
        }
        MInst::ArgMem { op, offset, incoming, .. } => {
            let (base, start) = if incoming {
                let (arg_reg, arg_base) = frame.incoming_arg_base();
                (arg_reg, arg_base + i64::from(offset))
            } else {
                (Hw::SP, i64::from(offset))
            };
            Some((op.info().load, base, start, start + i64::from(op.info().access_bytes)))
        }
        MInst::Op {
            inst: Inst::Mem { op, addr, .. },
            ..
        } => {
            let (base, start) = match addr {
                Addr::Scaled { base, offset } => (map_one_reg(base, pregs), i64::from(offset)),
                Addr::Unscaled { base, offset } => (map_one_reg(base, pregs), i64::from(offset)),
                _ => return None,
            };
            Some((op.info().load, base, start, start + i64::from(op.info().access_bytes)))
        }
        _ => None,
    }
}

fn mem_access_disjoint(a: (bool, Hw, i64, i64), b: (bool, Hw, i64, i64)) -> bool {
    if a.0 && b.0 {
        return true;
    }
    a.1 == b.1 && (a.3 <= b.2 || b.3 <= a.2)
}

fn is_pure_reg_inst(inst: &MInst) -> bool {
    match *inst {
        MInst::Copy { .. } | MInst::SlotAddr { .. } | MInst::ArgAddr { .. } | MInst::SymAddr { .. } => true,
        MInst::Op { inst, .. } => {
            matches!(
                inst,
                Inst::AddImm { .. }
                    | Inst::AddShifted { .. }
                    | Inst::AddExtended { .. }
                    | Inst::AddCarry { .. }
                    | Inst::LogicalImm { .. }
                    | Inst::Logical { .. }
                    | Inst::MovWide { .. }
                    | Inst::Bitfield { .. }
                    | Inst::Extr { .. }
                    | Inst::DataProc2 { .. }
                    | Inst::DataProc1 { .. }
                    | Inst::MulAdd { .. }
                    | Inst::CondSel { .. }
                    | Inst::CondCmp { .. }
                    | Inst::FpBinary { .. }
                    | Inst::FpUnary { .. }
                    | Inst::FpConvert { .. }
                    | Inst::FpCompare { .. }
                    | Inst::FpCondSel { .. }
                    | Inst::FpMulAdd { .. }
                    | Inst::FpToInt { .. }
                    | Inst::IntToFp { .. }
                    | Inst::FmovToGpr { .. }
                    | Inst::FmovFromGpr { .. }
                    | Inst::FmovImm { .. }
                    | Inst::VecMov { .. }
                    | Inst::Cnt8 { .. }
                    | Inst::Uaddlv8 { .. }
            ) || matches!(inst, Inst::Neon(neon) if !matches!(neon, crate::neon::Neon::Ld1r { .. }))
        }
        _ => false,
    }
}

#[inline(always)]
fn inst_conflicts_regs(inst: &MInst, pregs: &[PReg], base: Hw, rt: Hw, check_rt_reads: bool) -> bool {
    let check_rt = rt != Hw::ZR;
    let check_one = |r: Hw, writes: bool| -> bool {
        if writes && r == base {
            return true;
        }
        if check_rt {
            if check_rt_reads {
                if r == rt {
                    return true;
                }
            } else if writes && r == rt {
                return true;
            }
        }
        false
    };
    match *inst {
        MInst::Op { ops, .. } => {
            let len = ops.len as usize;
            for (i, &kind) in ops.kinds[..len].iter().enumerate() {
                if check_one(hw(pregs[i]), kind != nanorust_codegen::OperandKind::Use) {
                    return true;
                }
            }
            false
        }
        MInst::Copy { .. } => check_one(hw(pregs[0]), true) || check_one(hw(pregs[1]), false),
        MInst::SymAddr { .. } | MInst::SlotAddr { .. } | MInst::ArgAddr { .. } => check_one(hw(pregs[0]), true),
        MInst::SlotMem { op, .. } | MInst::ArgMem { op, .. } | MInst::SymMem { op, .. } => check_one(hw(pregs[0]), op.info().load),
        MInst::SlotZero { .. } | MInst::SymZero { .. } => false,
        _ => true,
    }
}

#[allow(clippy::too_many_arguments)]
#[inline(always)]
fn edits_at_cursor<'a>(edits: &'a [Edit], cursor: &mut usize, inst: u32) -> (&'a [Edit], usize) {
    let len = edits.len();
    let mut i = *cursor;
    while i < len && edits[i].inst < inst {
        i += 1;
    }
    let mut end = i;
    while end < len && edits[end].inst == inst {
        end += 1;
    }
    *cursor = i;
    (&edits[i..end], end)
}

#[inline(always)]
fn peek_edits(edits: &[Edit], from: usize, inst: u32) -> &[Edit] {
    let len = edits.len();
    let mut i = from;
    while i < len && edits[i].inst < inst {
        i += 1;
    }
    let mut end = i;
    while end < len && edits[end].inst == inst {
        end += 1;
    }
    &edits[i..end]
}

#[allow(clippy::too_many_arguments)]
fn can_hoist_pair_partner(
    func: &MachFunction<MInst>,
    allocation: &Allocation,
    all_edits: &[Edit],
    edit_from: usize,
    frame: &Frame,
    first_idx: u32,
    cand_idx: u32,
    skip_mask: u16,
    cand_phys: &MInst,
    second: PairMem,
    pair_alias_canary: bool,
) -> bool {
    if pair_alias_canary {
        return true;
    }
    let cand_pregs = allocation.inst_pregs(cand_idx);
    let cand_acc = mem_access_of_raw(cand_phys, cand_pregs, frame);
    for mid_idx in (first_idx + 1)..cand_idx {
        let bit = mid_idx - first_idx;
        if (skip_mask & (1u16 << bit)) != 0 {
            continue;
        }
        if !peek_edits(all_edits, edit_from, mid_idx).is_empty() {
            return false;
        }
        let mid_raw = &func.insts[mid_idx as usize];
        let mid_pregs = allocation.inst_pregs(mid_idx);
        if let Some(mid_acc) = mem_access_of_raw(mid_raw, mid_pregs, frame) {
            let Some(cand_acc) = cand_acc else {
                return false;
            };
            if !mem_access_disjoint(mid_acc, cand_acc) {
                return false;
            }
        } else if !is_pure_reg_inst(mid_raw) {
            return false;
        }
        if inst_conflicts_regs(mid_raw, mid_pregs, second.base, second.rt, second.load) {
            return false;
        }
    }
    true
}

#[allow(clippy::too_many_arguments)]
fn can_sink_pair_first(
    func: &MachFunction<MInst>,
    allocation: &Allocation,
    all_edits: &[Edit],
    edit_from: usize,
    frame: &Frame,
    first_idx: u32,
    cand_idx: u32,
    skip_mask: u16,
    first_phys: &MInst,
    first: PairMem,
    pair_alias_canary: bool,
) -> bool {
    if pair_alias_canary {
        return true;
    }
    let first_pregs = allocation.inst_pregs(first_idx);
    let first_acc = mem_access_of_raw(first_phys, first_pregs, frame);
    for mid_idx in (first_idx + 1)..cand_idx {
        let bit = mid_idx - first_idx;
        if (skip_mask & (1u16 << bit)) != 0 {
            continue;
        }
        if !peek_edits(all_edits, edit_from, mid_idx).is_empty() {
            return false;
        }
        let mid_raw = &func.insts[mid_idx as usize];
        let mid_pregs = allocation.inst_pregs(mid_idx);
        if let Some(mid_acc) = mem_access_of_raw(mid_raw, mid_pregs, frame) {
            let Some(first_acc) = first_acc else {
                return false;
            };
            if !mem_access_disjoint(mid_acc, first_acc) {
                return false;
            }
        } else if !is_pure_reg_inst(mid_raw) {
            return false;
        }
        if inst_conflicts_regs(mid_raw, mid_pregs, first.base, first.rt, false) {
            return false;
        }
    }
    true
}
