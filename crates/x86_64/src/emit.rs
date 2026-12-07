use crate::encode::Encoder;
use crate::inst::{AluOp, ExtendFrom, Inst, Label, LogicOp, Mem, Scale, ShiftOp, UnaryOp};
use crate::minst::{Amode, CallTarget, Extend, LANDING_PAD_NONE, MInst};
use crate::regs::{Cond, Gpr, Precision, Width, Xmm};
use nanorust_codegen::reg::PREG_COUNT;
use nanorust_codegen::regalloc::EDIT_STAGE_OPERAND;
use nanorust_codegen::{Allocation, Location, MachFunction, MachInst, OperandKind, PReg, PRegSet, Reg, RegClass};
use nanorust_object::unwind::{Cfi, X86_64_RBP};
use nanorust_sim_core::{Canary, armed};

pub const CALLEE_SAVED: [Gpr; 6] = [Gpr::Rbx, Gpr::Rbp, Gpr::R12, Gpr::R13, Gpr::R14, Gpr::R15];
pub const SPILL_SLOT_BYTES: u32 = 16;
pub const STACK_ALIGN_BYTES: u32 = 16;
pub const FRAME_BYTES_MAX: u32 = 1 << 30;
pub const JUMP_TABLE_ALIGN_BYTES: u32 = 4;
pub const VECTOR_CONSTANT_ALIGN_BYTES: u32 = 16;
pub const TAIL_DUPLICATE_INSTS_MAX: u32 = 4;
pub const FORWARDING_STEPS_MAX: u32 = 64;
pub const RETURN_ADDRESS_BYTES: u64 = 8;
pub const MIRROR_SLOT_NONE: u32 = u32::MAX;
pub const MIRROR_ALIAS_NONE: u8 = u8::MAX;

#[derive(Clone, Copy, PartialEq, Eq)]
enum StoreKind {
    Gpr(Width),
    Float(Precision),
    Vec128,
}

#[derive(Clone, Copy)]
pub struct Mirrors {
    slots: [u32; PREG_COUNT],
    held: PRegSet,
    alias: [u8; PREG_COUNT],
    aliased: PRegSet,
    zeroed: PRegSet,
    zext8: PRegSet,
    zext16: PRegSet,
    zext32: PRegSet,
    flags: Option<(PReg, Width, bool)>,
    setcc_flags: Option<(PReg, Cond)>,
    last_store: Option<(u32, i32, PReg, StoreKind)>,
}

impl Mirrors {
    fn new() -> Mirrors {
        Mirrors {
            slots: [MIRROR_SLOT_NONE; PREG_COUNT],
            held: PRegSet::EMPTY,
            alias: [MIRROR_ALIAS_NONE; PREG_COUNT],
            aliased: PRegSet::EMPTY,
            zeroed: PRegSet::EMPTY,
            zext8: PRegSet::EMPTY,
            zext16: PRegSet::EMPTY,
            zext32: PRegSet::EMPTY,
            flags: None,
            setcc_flags: None,
            last_store: None,
        }
    }

    fn clear(&mut self) {
        for preg in self.held.iter() {
            self.slots[preg.index()] = MIRROR_SLOT_NONE;
        }
        self.held = PRegSet::EMPTY;
        for preg in self.aliased.iter() {
            self.alias[preg.index()] = MIRROR_ALIAS_NONE;
        }
        self.aliased = PRegSet::EMPTY;
        self.zeroed = PRegSet::EMPTY;
        self.zext8 = PRegSet::EMPTY;
        self.zext16 = PRegSet::EMPTY;
        self.zext32 = PRegSet::EMPTY;
        self.flags = None;
        self.setcc_flags = None;
        self.last_store = None;
    }

    fn slot_of(&self, preg: PReg) -> u32 {
        self.slots[preg.index()]
    }

    fn set(&mut self, preg: PReg, slot: u32) {
        if slot == MIRROR_SLOT_NONE {
            self.forget(preg);
        } else {
            self.slots[preg.index()] = slot;
            self.held.insert(preg);
        }
    }

    fn is_alias(&self, dst: PReg, src: PReg) -> bool {
        self.aliased.contains(dst) && self.alias[dst.index()] == src.index() as u8
    }

    fn set_alias(&mut self, dst: PReg, src: PReg) {
        if dst == src {
            return;
        }
        self.alias[dst.index()] = src.index() as u8;
        self.aliased.insert(dst);
        if !self.aliased.contains(src) {
            self.alias[src.index()] = dst.index() as u8;
            self.aliased.insert(src);
        }
    }

    fn record_copy(&mut self, dst: PReg, src: PReg) {
        let slot = self.slot_of(src);
        let was_zero = self.zeroed.contains(src);
        let was_z8 = self.zext8.contains(src);
        let was_z16 = self.zext16.contains(src);
        let was_z32 = self.zext32.contains(src);
        self.forget(dst);
        if slot != MIRROR_SLOT_NONE {
            self.slots[dst.index()] = slot;
            self.held.insert(dst);
        }
        self.set_alias(dst, src);
        if was_zero {
            self.zeroed.insert(dst);
        }
        if was_z8 {
            self.zext8.insert(dst);
        }
        if was_z16 {
            self.zext16.insert(dst);
        }
        if was_z32 {
            self.zext32.insert(dst);
        }
    }

    fn forget(&mut self, preg: PReg) {
        let bit = 1u64 << preg.index();
        let tracked = self.held.0 | self.aliased.0 | self.zeroed.0 | self.zext8.0 | self.zext16.0 | self.zext32.0;
        if tracked & bit != 0 {
            if self.held.0 & bit != 0 {
                self.slots[preg.index()] = MIRROR_SLOT_NONE;
                self.held.0 &= !bit;
            }
            self.zeroed.0 &= !bit;
            self.zext8.0 &= !bit;
            self.zext16.0 &= !bit;
            self.zext32.0 &= !bit;
            if self.aliased.0 & bit != 0 {
                self.alias[preg.index()] = MIRROR_ALIAS_NONE;
                self.aliased.0 &= !bit;
            }
        }
        if let Some((freg, _, _)) = self.flags
            && freg == preg
        {
            self.flags = None;
        }
        if let Some((sreg, _)) = self.setcc_flags
            && sreg == preg
        {
            self.setcc_flags = None;
        }
        if let Some((_, _, held, _)) = self.last_store
            && held == preg
        {
            self.last_store = None;
        }
        if !self.aliased.is_empty() {
            let idx = preg.index() as u8;
            let mut clear_mask = 0u64;
            for other in self.aliased.iter() {
                if self.alias[other.index()] == idx {
                    self.alias[other.index()] = MIRROR_ALIAS_NONE;
                    clear_mask |= 1u64 << other.index();
                }
            }
            self.aliased.0 &= !clear_mask;
        }
    }

    fn forget_mask(&mut self, mask: u64) {
        let clear_held = self.held.0 & mask;
        if clear_held != 0 {
            for preg in PRegSet(clear_held).iter() {
                self.slots[preg.index()] = MIRROR_SLOT_NONE;
            }
            self.held.0 &= !mask;
        }
        self.zeroed.0 &= !mask;
        self.zext8.0 &= !mask;
        self.zext16.0 &= !mask;
        self.zext32.0 &= !mask;
        if let Some((freg, _, _)) = self.flags
            && (mask & (1u64 << freg.index())) != 0
        {
            self.flags = None;
        }
        if let Some((sreg, _)) = self.setcc_flags
            && (mask & (1u64 << sreg.index())) != 0
        {
            self.setcc_flags = None;
        }
        if let Some((_, _, held, _)) = self.last_store
            && (mask & (1u64 << held.index())) != 0
        {
            self.last_store = None;
        }
        if !self.aliased.is_empty() {
            let mut clear = self.aliased.0 & mask;
            for preg in PRegSet(clear).iter() {
                self.alias[preg.index()] = MIRROR_ALIAS_NONE;
            }
            for other in PRegSet(self.aliased.0 & !clear).iter() {
                let target = self.alias[other.index()];
                if target != MIRROR_ALIAS_NONE && (mask & (1u64 << target)) != 0 {
                    self.alias[other.index()] = MIRROR_ALIAS_NONE;
                    clear |= 1u64 << other.index();
                }
            }
            self.aliased.0 &= !clear;
        }
    }

    fn forget_slot(&mut self, slot: u32) {
        for preg in self.held.iter() {
            if self.slots[preg.index()] == slot {
                self.slots[preg.index()] = MIRROR_SLOT_NONE;
                self.held = PRegSet(self.held.0 & !(1u64 << preg.index()));
            }
        }
    }

    fn holder(&self, slot: u32, class: RegClass) -> Option<PReg> {
        self.held
            .iter()
            .find(|preg| self.slots[preg.index()] == slot && preg.class() == class)
    }

    fn after_inst(&mut self, inst: &MInst, keeps_defs: bool) {
        if keeps_defs {
            return;
        }
        match *inst {
            MInst::Jmp { .. } | MInst::Jcc { .. } | MInst::JumpTable { .. } | MInst::TailCall { .. } | MInst::Ret { .. } | MInst::Trap => {}
            MInst::Store {
                width,
                src: Reg::Physical(s),
                dst: Amode::Slot { slot, offset },
            } => {
                self.last_store = Some((slot, offset, s, StoreKind::Gpr(width)));
            }
            MInst::FloatStore {
                precision,
                src: Reg::Physical(s),
                dst: Amode::Slot { slot, offset },
            } => {
                self.last_store = Some((slot, offset, s, StoreKind::Float(precision)));
            }
            MInst::VectorStore {
                src: Reg::Physical(s),
                dst: Amode::Slot { slot, offset },
            } => {
                self.last_store = Some((slot, offset, s, StoreKind::Vec128));
            }
            MInst::Store { .. } | MInst::StoreImm { .. } | MInst::FloatStore { .. } | MInst::VectorStore { .. } | MInst::Mfence => {
                self.last_store = None;
            }
            MInst::MovImm {
                width,
                dst: Reg::Physical(d),
                imm,
            } => {
                self.forget(d);
                if imm == 0 {
                    self.zeroed.insert(d);
                    self.zext8.insert(d);
                    self.zext16.insert(d);
                    self.zext32.insert(d);
                    self.flags = None;
                    self.setcc_flags = None;
                } else {
                    let effective = if width == Width::W64 { imm } else { imm as u32 as i64 };
                    if (0..=u32::MAX as i64).contains(&effective) {
                        self.zext32.insert(d);
                        if effective <= 0xffff {
                            self.zext16.insert(d);
                            if effective <= 0xff {
                                self.zext8.insert(d);
                            }
                        }
                    }
                }
            }
            MInst::Load {
                width,
                extend,
                dst: Reg::Physical(d),
                ..
            } => {
                self.forget(d);
                if extend != Extend::Sign {
                    match width {
                        Width::W8 => {
                            self.zext8.insert(d);
                            self.zext16.insert(d);
                            self.zext32.insert(d);
                        }
                        Width::W16 => {
                            self.zext16.insert(d);
                            self.zext32.insert(d);
                        }
                        Width::W32 => {
                            self.zext32.insert(d);
                        }
                        Width::W64 => {}
                    }
                }
            }
            MInst::Extend {
                signed,
                from,
                dst: Reg::Physical(d),
                ..
            } => {
                self.forget(d);
                if !signed {
                    match from {
                        Width::W8 => {
                            self.zext8.insert(d);
                            self.zext16.insert(d);
                            self.zext32.insert(d);
                        }
                        Width::W16 => {
                            self.zext16.insert(d);
                            self.zext32.insert(d);
                        }
                        Width::W32 => {
                            self.zext32.insert(d);
                        }
                        Width::W64 => {}
                    }
                }
            }
            MInst::Setcc {
                cond,
                dst: Reg::Physical(d),
            } => {
                self.forget(d);
                self.setcc_flags = Some((d, cond));
            }
            MInst::Lea { dst: Reg::Physical(d), .. }
            | MInst::FloatLoad { dst: Reg::Physical(d), .. }
            | MInst::VectorLoad { dst: Reg::Physical(d), .. }
            | MInst::CvtIntToFloat { dst: Reg::Physical(d), .. }
            | MInst::CvtFloatToFloat { dst: Reg::Physical(d), .. }
            | MInst::MovToXmm { dst: Reg::Physical(d), .. }
            | MInst::Sse { dst: Reg::Physical(d), .. }
            | MInst::Logic { dst: Reg::Physical(d), .. }
            | MInst::CmpScalar { dst: Reg::Physical(d), .. }
            | MInst::Packed { dst: Reg::Physical(d), .. }
            | MInst::PackedImm { dst: Reg::Physical(d), .. }
            | MInst::PackedShiftImm { dst: Reg::Physical(d), .. }
            | MInst::Pinsrw { dst: Reg::Physical(d), .. }
            | MInst::Punpcklqdq { dst: Reg::Physical(d), .. }
            | MInst::Movhlps { dst: Reg::Physical(d), .. } => {
                self.forget(d);
            }
            MInst::Cmov {
                width,
                dst: Reg::Physical(d),
                src: Reg::Physical(s),
                ..
            } => {
                let both_z8 = self.zext8.contains(d) && self.zext8.contains(s);
                let both_z16 = self.zext16.contains(d) && self.zext16.contains(s);
                let both_z32 = width == Width::W32 || (self.zext32.contains(d) && self.zext32.contains(s));
                self.forget(d);
                if both_z8 {
                    self.zext8.insert(d);
                }
                if both_z16 {
                    self.zext16.insert(d);
                }
                if both_z32 {
                    self.zext32.insert(d);
                }
            }
            MInst::Bswap {
                width,
                dst: Reg::Physical(d),
            }
            | MInst::MovFromXmm {
                width,
                dst: Reg::Physical(d),
                ..
            }
            | MInst::CvtFloatToInt {
                width,
                dst: Reg::Physical(d),
                ..
            } => {
                self.forget(d);
                if width == Width::W32 {
                    self.zext32.insert(d);
                }
            }
            MInst::Pextrw { dst: Reg::Physical(d), .. } | MInst::Movmsk { dst: Reg::Physical(d), .. } => {
                self.forget(d);
                self.zext16.insert(d);
                self.zext32.insert(d);
            }
            MInst::Alu {
                op,
                width,
                dst: Reg::Physical(d),
                src: Reg::Physical(s),
            } => {
                self.setcc_flags = None;
                if op == AluOp::Cmp {
                    self.flags = None;
                } else {
                    let keep_z8 =
                        op == AluOp::And && matches!(width, Width::W32 | Width::W64) && (self.zext8.contains(d) || self.zext8.contains(s));
                    let keep_z16 = op == AluOp::And
                        && matches!(width, Width::W32 | Width::W64)
                        && (self.zext16.contains(d) || self.zext16.contains(s));
                    let keep_z32 = width == Width::W32
                        || (op == AluOp::And && width == Width::W64 && (self.zext32.contains(d) || self.zext32.contains(s)));
                    self.forget(d);
                    if keep_z8 {
                        self.zext8.insert(d);
                    }
                    if keep_z16 {
                        self.zext16.insert(d);
                    }
                    if keep_z32 {
                        self.zext32.insert(d);
                    }
                    self.flags = match op {
                        AluOp::And | AluOp::Or | AluOp::Xor => Some((d, width, true)),
                        AluOp::Add | AluOp::Sub => Some((d, width, false)),
                        _ => None,
                    };
                }
            }
            MInst::AluMem {
                op,
                width,
                dst: Reg::Physical(d),
                ..
            } => {
                self.setcc_flags = None;
                if op == AluOp::Cmp {
                    self.flags = None;
                } else {
                    let keep_z8 = op == AluOp::And && matches!(width, Width::W32 | Width::W64) && self.zext8.contains(d);
                    let keep_z16 = op == AluOp::And && matches!(width, Width::W32 | Width::W64) && self.zext16.contains(d);
                    let keep_z32 = width == Width::W32 || (op == AluOp::And && width == Width::W64 && self.zext32.contains(d));
                    self.forget(d);
                    if keep_z8 {
                        self.zext8.insert(d);
                    }
                    if keep_z16 {
                        self.zext16.insert(d);
                    }
                    if keep_z32 {
                        self.zext32.insert(d);
                    }
                    self.flags = match op {
                        AluOp::And | AluOp::Or | AluOp::Xor => Some((d, width, true)),
                        AluOp::Add | AluOp::Sub => Some((d, width, false)),
                        _ => None,
                    };
                }
            }
            MInst::AluImm {
                op,
                width,
                dst: Reg::Physical(d),
                imm,
            } => {
                self.setcc_flags = None;
                if op == AluOp::Cmp {
                    self.flags = if imm == 0 { Some((d, width, true)) } else { None };
                } else {
                    let prev_z8 = op == AluOp::And && matches!(width, Width::W32 | Width::W64) && self.zext8.contains(d);
                    let prev_z16 = op == AluOp::And && matches!(width, Width::W32 | Width::W64) && self.zext16.contains(d);
                    let prev_z32 = op == AluOp::And && width == Width::W64 && self.zext32.contains(d);
                    self.forget(d);
                    if prev_z8 {
                        self.zext8.insert(d);
                    }
                    if prev_z16 {
                        self.zext16.insert(d);
                    }
                    if prev_z32 {
                        self.zext32.insert(d);
                    }
                    if op == AluOp::And && matches!(width, Width::W32 | Width::W64) && imm >= 0 {
                        self.zext32.insert(d);
                        if imm <= 0xffff {
                            self.zext16.insert(d);
                            if imm <= 0xff {
                                self.zext8.insert(d);
                            }
                        }
                    } else if width == Width::W32 {
                        self.zext32.insert(d);
                    }
                    self.flags = match op {
                        AluOp::And | AluOp::Or | AluOp::Xor => Some((d, width, true)),
                        AluOp::Add | AluOp::Sub => Some((d, width, false)),
                        _ => None,
                    };
                }
            }
            MInst::Test {
                width,
                left: Reg::Physical(l),
                right: Reg::Physical(r),
            } => {
                self.setcc_flags = None;
                self.flags = if l == r { Some((l, width, true)) } else { None };
            }
            MInst::TestImm { .. } | MInst::CmpMemImm { .. } | MInst::Ucomi { .. } | MInst::Std | MInst::Cld => {
                self.flags = None;
                self.setcc_flags = None;
            }
            MInst::Shift {
                op,
                width,
                dst: Reg::Physical(d),
                amount,
            } => {
                let shr_wide = op == ShiftOp::Shr && matches!(width, Width::W32 | Width::W64);
                let prev_z8 = shr_wide && self.zext8.contains(d);
                let prev_z16 = shr_wide && self.zext16.contains(d);
                let prev_z32 = shr_wide && self.zext32.contains(d);
                self.forget(d);
                if prev_z8 {
                    self.zext8.insert(d);
                }
                if prev_z16 {
                    self.zext16.insert(d);
                }
                if prev_z32 {
                    self.zext32.insert(d);
                }
                if width == Width::W32 {
                    self.zext32.insert(d);
                    if op == ShiftOp::Shr && amount >= 16 {
                        self.zext16.insert(d);
                        if amount >= 24 {
                            self.zext8.insert(d);
                        }
                    }
                } else if width == Width::W64 && op == ShiftOp::Shr && amount >= 32 {
                    self.zext32.insert(d);
                    if amount >= 48 {
                        self.zext16.insert(d);
                        if amount >= 56 {
                            self.zext8.insert(d);
                        }
                    }
                }
                self.flags = if amount != 0 && matches!(op, ShiftOp::Shl | ShiftOp::Shr | ShiftOp::Sar) {
                    Some((d, width, false))
                } else {
                    None
                };
                if amount != 0 {
                    self.setcc_flags = None;
                }
            }
            MInst::Unary {
                op,
                width,
                dst: Reg::Physical(d),
            } => {
                self.forget(d);
                if width == Width::W32 {
                    self.zext32.insert(d);
                }
                if op == UnaryOp::Neg {
                    self.flags = Some((d, width, false));
                    self.setcc_flags = None;
                } else {
                    self.flags = None;
                }
            }
            MInst::ShiftCl {
                width,
                dst: Reg::Physical(d),
                ..
            }
            | MInst::DoubleShift {
                width,
                dst: Reg::Physical(d),
                ..
            }
            | MInst::DoubleShiftCl {
                width,
                dst: Reg::Physical(d),
                ..
            }
            | MInst::Imul {
                width,
                dst: Reg::Physical(d),
                ..
            }
            | MInst::ImulImm {
                width,
                dst: Reg::Physical(d),
                ..
            }
            | MInst::BitScan {
                width,
                dst: Reg::Physical(d),
                ..
            }
            | MInst::Crc32 {
                width,
                dst: Reg::Physical(d),
                ..
            } => {
                self.forget(d);
                if width == Width::W32 {
                    self.zext32.insert(d);
                }
                self.flags = None;
                self.setcc_flags = None;
            }
            MInst::Call { clobbers, defs, .. } => {
                self.last_store = None;
                self.flags = None;
                self.setcc_flags = None;
                self.forget_mask(clobbers.0 | defs.0);
            }
            MInst::TlsGetAddr { clobbers, .. } => {
                self.last_store = None;
                self.flags = None;
                self.setcc_flags = None;
                self.forget_mask(clobbers.0 | (1u64 << crate::minst::gpr_preg(Gpr::Rax).index()));
            }
            _ => {
                self.flags = None;
                self.setcc_flags = None;
                self.last_store = None;
                let mut copy = *inst;
                let mut mask = inst.clobbers().0;
                copy.visit(&mut |reg, kind| {
                    if kind != OperandKind::Use
                        && let Reg::Physical(preg) = *reg
                    {
                        mask |= 1u64 << preg.index();
                    }
                });
                if mask != 0 {
                    self.forget_mask(mask);
                }
            }
        }
    }

    fn is_zext(&self, preg: PReg, from: Width) -> bool {
        match from {
            Width::W8 => self.zext8.contains(preg),
            Width::W16 => self.zext16.contains(preg),
            Width::W32 => self.zext32.contains(preg),
            Width::W64 => true,
        }
    }
}

#[derive(Default)]
pub struct EmitScratch {
    direct: Vec<u32>,
    forward: Vec<u32>,
    order: Vec<u32>,
    position: Vec<u32>,
    inherit: Vec<u32>,
    heirs: Vec<u32>,
    many: Vec<bool>,
    referenced: Vec<bool>,
    plain: Vec<bool>,
    cold: Vec<bool>,
    placed: Vec<bool>,
    targets: Vec<u32>,
    edges: Vec<u32>,
    saved: Vec<(u32, Mirrors)>,
    duplicate: Vec<u32>,
    loop_heads: Vec<bool>,
    loop_depth: Vec<u16>,
    loop_header: Vec<u32>,
    loop_succs: Vec<[u32; 2]>,
    loop_succ_len: Vec<u8>,
    loop_preds_start: Vec<u32>,
    loop_preds: Vec<u32>,
    loop_state: Vec<u8>,
    loop_stack: Vec<(u32, u8)>,
    loop_backedges: Vec<(u32, u32)>,
    loop_best_size: Vec<usize>,
    loop_seen: Vec<u32>,
    loop_bfs: Vec<u32>,
    hdr_blocks_start: Vec<u32>,
    hdr_blocks: Vec<u32>,
    hdr_cursor: Vec<u32>,
    wide_slot: Vec<bool>,
    pub calls: Vec<(u32, u32, u32)>,
    pub stencil: bool,
    pub fold_spills: bool,
    elide_forwarded: bool,
}

impl EmitScratch {
    pub fn forward_of(&self, block: u32) -> u32 {
        if self.elide_forwarded {
            self.forward[block as usize]
        } else {
            block
        }
    }
}

fn refill<T: Clone>(vector: &mut Vec<T>, len: usize, value: T) {
    vector.clear();
    vector.resize(len, value);
}

fn same_u32_multiset(a: &mut Vec<u32>, b: &mut Vec<u32>) -> bool {
    if a.len() != b.len() {
        return false;
    }
    match a.len() {
        0 => true,
        1 => a[0] == b[0],
        2 => (a[0] == b[0] && a[1] == b[1]) || (a[0] == b[1] && a[1] == b[0]),
        _ => {
            a.sort_unstable();
            b.sort_unstable();
            a == b
        }
    }
}

fn inherited_states(func: &MachFunction<MInst>, tables: &[Vec<u32>], has_landing_pads: bool, s: &mut EmitScratch) {
    let count = func.blocks.len();
    let position = std::mem::take(&mut s.position);
    let forward = std::mem::take(&mut s.forward);
    let mut preds = std::mem::take(&mut s.inherit);
    refill(&mut preds, count, BLOCK_NONE);
    let mut many = std::mem::take(&mut s.many);
    refill(&mut many, count, false);
    let mut referenced = std::mem::take(&mut s.referenced);
    refill(&mut referenced, count, false);
    let mut plain = std::mem::take(&mut s.plain);
    refill(&mut plain, count, false);
    let mut targets = std::mem::take(&mut s.targets);
    let mut edges = std::mem::take(&mut s.edges);
    referenced[0] = true;
    for table in tables {
        for target in table {
            referenced[*target as usize] = true;
        }
    }
    for (index, block) in func.blocks.iter().enumerate() {
        if has_landing_pads {
            for inst in block.insts_start..block.insts_end {
                if let MInst::Call { landing_pad, .. } = func.insts[inst as usize]
                    && landing_pad != LANDING_PAD_NONE
                {
                    referenced[landing_pad as usize] = true;
                    referenced[forward[landing_pad as usize] as usize] = true;
                }
            }
        }
        let terminator = &func.insts[block.insts_end as usize - 1];
        targets.clear();
        terminator.branch_targets(&mut targets);
        edges.clear();
        edges.extend(func.block_edges(index as u32).iter().map(|edge| edge.block));
        plain[index] = !terminator.has_table_targets() && same_u32_multiset(&mut edges, &mut targets);
        if !plain[index] {
            for &successor in &edges {
                referenced[successor as usize] = true;
                many[successor as usize] = true;
                many[forward[successor as usize] as usize] = true;
            }
        }
    }
    for index in 0..count {
        if !plain[index] || (forward[index] as usize != index && !referenced[index]) {
            continue;
        }
        for edge in func.block_edges(index as u32) {
            let slot = forward[edge.block as usize] as usize;
            if preds[slot] != BLOCK_NONE || position[slot] <= position[index] {
                many[slot] = true;
            }
            preds[slot] = index as u32;
        }
    }
    let mut heirs = std::mem::take(&mut s.heirs);
    refill(&mut heirs, count, 0);
    for index in 0..count {
        if many[index] || referenced[index] {
            preds[index] = BLOCK_NONE;
        } else if preds[index] != BLOCK_NONE {
            heirs[preds[index] as usize] += 1;
        }
    }
    s.position = position;
    s.forward = forward;
    s.inherit = preds;
    s.heirs = heirs;
    s.many = many;
    s.referenced = referenced;
    s.plain = plain;
    s.targets = targets;
    s.edges = edges;
}

fn duplicable(func: &MachFunction<MInst>, allocation: &Allocation, block: u32) -> bool {
    let block = func.blocks[block as usize];
    if block.insts_end - block.insts_start > TAIL_DUPLICATE_INSTS_MAX {
        return false;
    }
    let last = block.insts_end - 1;
    if !matches!(func.insts[last as usize], MInst::Jcc { .. }) {
        return false;
    }
    let simple = func.insts[block.insts_start as usize..last as usize].iter().all(|inst| {
        matches!(
            inst,
            MInst::Alu { .. }
                | MInst::AluImm { .. }
                | MInst::AluMem { .. }
                | MInst::CmpMemImm { .. }
                | MInst::Test { .. }
                | MInst::TestImm { .. }
                | MInst::Copy { .. }
                | MInst::MovImm { .. }
                | MInst::Load { .. }
                | MInst::Extend { .. }
                | MInst::Lea { .. }
                | MInst::Shift { .. }
                | MInst::Setcc { .. }
                | MInst::Cmov { .. }
        )
    });
    if !simple {
        return false;
    }
    if allocation.edits.is_empty() {
        return true;
    }
    let first_edit = allocation.edits.partition_point(|edit| edit.inst < last);
    !allocation.edits[first_edit..]
        .iter()
        .take_while(|edit| edit.inst == last)
        .any(|edit| edit.after)
}

fn tail_duplicates(func: &MachFunction<MInst>, allocation: &Allocation, s: &mut EmitScratch) {
    let mut duplicate = std::mem::take(&mut s.duplicate);
    refill(&mut duplicate, func.blocks.len(), BLOCK_NONE);
    if !s.stencil {
        for (at, &block) in s.order.iter().enumerate() {
            let end = func.blocks[block as usize].insts_end;
            let MInst::Jmp { target } = func.insts[end as usize - 1] else {
                continue;
            };
            if s.cold[block as usize] {
                continue;
            }
            let target = s.forward[target as usize];
            if target != block
                && s.order.get(at + 1) != Some(&target)
                && s.loop_heads[target as usize]
                && duplicable(func, allocation, target)
            {
                duplicate[block as usize] = target;
            }
        }
    }
    s.duplicate = duplicate;
}

struct Code<'a> {
    func: &'a MachFunction<MInst>,
    allocation: &'a Allocation,
    forward: &'a [u32],
    order: &'a [u32],
    position: &'a [u32],
    cold: &'a [bool],
    fold_spills: bool,
}

fn flags_dead_after(insts: &[MInst], allocation: &Allocation, start: u32, end: u32, def_reg: PReg) -> bool {
    let mut i = start;
    while i < end {
        match insts[i as usize] {
            MInst::Jcc { .. }
            | MInst::Setcc { .. }
            | MInst::Cmov { .. }
            | MInst::Alu {
                op: AluOp::Adc | AluOp::Sbb,
                ..
            }
            | MInst::AluImm {
                op: AluOp::Adc | AluOp::Sbb,
                ..
            }
            | MInst::AluMem {
                op: AluOp::Adc | AluOp::Sbb,
                ..
            } => return false,
            MInst::Test { .. } => {
                if i == start && allocation.inst_pregs(i) == [def_reg, def_reg] {
                    return false;
                }
                return true;
            }
            MInst::Alu { .. }
            | MInst::AluImm { .. }
            | MInst::AluMem { .. }
            | MInst::CmpMemImm { .. }
            | MInst::TestImm { .. }
            | MInst::Shift { .. }
            | MInst::ShiftCl { .. }
            | MInst::DoubleShift { .. }
            | MInst::DoubleShiftCl { .. }
            | MInst::Unary { .. }
            | MInst::MulDiv { .. }
            | MInst::Imul { .. }
            | MInst::ImulImm { .. }
            | MInst::BitScan { .. }
            | MInst::LockXadd { .. }
            | MInst::LockCmpxchg { .. }
            | MInst::LockAlu { .. }
            | MInst::LockCmpxchg16b { .. }
            | MInst::Ucomi { .. }
            | MInst::Call { .. }
            | MInst::TailCall { .. }
            | MInst::Ret { .. }
            | MInst::Jmp { .. }
            | MInst::Trap
            | MInst::JumpTable { .. }
            | MInst::TlsGetAddr { .. } => return true,
            _ => i += 1,
        }
    }
    false
}

fn emit_insts(
    emitter: &mut Emitter,
    code: &Code,
    cur_pos: u32,
    copied: u32,
    insts: (u32, u32),
    next_block: Option<u32>,
    mirrors: &mut Mirrors,
) {
    let keeps_defs = armed(Canary::X86MirrorKeepsDefs);
    let dup_fallthrough = armed(Canary::X86TailDuplicateFallthrough);
    let allocation = code.allocation;
    let mut edit_cursor = allocation.edits.partition_point(|edit| edit.inst < insts.0);
    let mut override_jcc: Option<Cond> = None;
    let mut inst = insts.0;
    while inst < insts.1 {
        let edit_first = edit_cursor;
        while edit_cursor < allocation.edits.len() && allocation.edits[edit_cursor].inst == inst {
            edit_cursor += 1;
        }
        let inst_edits = &allocation.edits[edit_first..edit_cursor];
        if code.fold_spills && !(inst + 1 == insts.1 && copied != BLOCK_NONE) && !inst_edits.is_empty() {
            let mut before_count = 0usize;
            let mut after_count = 0usize;
            let mut single_before = None;
            let mut single_after = None;
            for edit in inst_edits {
                if edit.after {
                    after_count += 1;
                    single_after = Some(*edit);
                } else {
                    before_count += 1;
                    single_before = Some(*edit);
                }
            }
            match code.func.insts[inst as usize] {
                MInst::Copy { class, dst, src } => {
                    let pregs = allocation.inst_pregs(inst);
                    let src_p = pregs[0];
                    let dst_p = pregs[1];
                    if before_count == 0
                        && after_count == 1
                        && matches!(dst, Reg::Virtual(_))
                        && let Some(edit) = single_after
                        && edit.stage == EDIT_STAGE_OPERAND
                        && edit.class == class
                        && edit.from == Location::Reg(dst_p)
                        && let Location::Slot(slot) = edit.to
                    {
                        emitter.edit_move(class, Location::Reg(src_p), Location::Slot(slot), mirrors);
                        inst += 1;
                        continue;
                    }
                    if before_count == 1
                        && after_count == 0
                        && matches!(src, Reg::Virtual(_))
                        && let Some(edit) = single_before
                        && edit.stage == EDIT_STAGE_OPERAND
                        && edit.class == class
                        && edit.to == Location::Reg(src_p)
                        && let Location::Slot(slot) = edit.from
                    {
                        emitter.edit_move(class, Location::Slot(slot), Location::Reg(dst_p), mirrors);
                        inst += 1;
                        continue;
                    }
                    if before_count == 1
                        && after_count == 1
                        && matches!(src, Reg::Virtual(_))
                        && matches!(dst, Reg::Virtual(_))
                        && let Some(be) = single_before
                        && let Some(ae) = single_after
                        && be.stage == EDIT_STAGE_OPERAND
                        && ae.stage == EDIT_STAGE_OPERAND
                        && be.class == class
                        && ae.class == class
                        && be.to == Location::Reg(src_p)
                        && ae.from == Location::Reg(dst_p)
                        && let Location::Slot(s1) = be.from
                        && let Location::Slot(s2) = ae.to
                    {
                        emitter.edit_move(class, Location::Slot(s1), Location::Reg(src_p), mirrors);
                        emitter.edit_move(class, Location::Reg(src_p), Location::Slot(s2), mirrors);
                        inst += 1;
                        continue;
                    }
                }
                MInst::MovImm {
                    dst: Reg::Virtual(_), imm, ..
                } => {
                    let dst_p = allocation.inst_pregs(inst)[0];
                    if before_count == 0
                        && after_count == 1
                        && let Some(edit) = single_after
                        && edit.stage == EDIT_STAGE_OPERAND
                        && edit.class == RegClass::Int
                        && edit.from == Location::Reg(dst_p)
                        && let Location::Slot(slot) = edit.to
                    {
                        if imm == 0
                            && let Some(z) = mirrors.zeroed.iter().find(|p| p.class() == RegClass::Int)
                        {
                            emitter.edit_move(RegClass::Int, Location::Reg(z), Location::Slot(slot), mirrors);
                            inst += 1;
                            continue;
                        }
                        if imm != 0
                            && let Ok(imm32) = i32::try_from(imm)
                        {
                            emitter.put(Inst::StoreI {
                                width: Width::W64,
                                dst: emitter.frame.spill_mem(slot),
                                imm: imm32,
                            });
                            mirrors.forget_slot(slot);
                            inst += 1;
                            continue;
                        }
                    }
                }
                _ => {}
            }
        }
        for edit in inst_edits.iter().filter(|edit| !edit.after) {
            emitter.edit_move(edit.class, edit.from, edit.to, mirrors);
        }
        if inst + 1 == insts.1 && copied != BLOCK_NONE {
            let block = code.func.blocks[copied as usize];
            let next_block = if dup_fallthrough {
                code.order.get(code.position[copied as usize] as usize + 1).copied()
            } else {
                next_block
            };
            emit_insts(
                emitter,
                code,
                cur_pos,
                BLOCK_NONE,
                (block.insts_start, block.insts_end),
                next_block,
                mirrors,
            );
            return;
        }
        let mut physical = code.func.insts[inst as usize];
        let pregs = allocation.inst_pregs(inst);
        let mut cursor = 0usize;
        physical.visit(&mut |reg, _| {
            *reg = Reg::Physical(pregs[cursor]);
            cursor += 1;
        });
        assert!(cursor == pregs.len(), "operand order is stable");
        let jcc_cond_override = override_jcc.take();
        match &mut physical {
            MInst::Jmp { target } => *target = code.forward[*target as usize],
            MInst::Jcc { cond, taken, not_taken } => {
                if let Some(new_cond) = jcc_cond_override {
                    *cond = new_cond;
                }
                *taken = code.forward[*taken as usize];
                *not_taken = code.forward[*not_taken as usize];
                if next_block != Some(*taken) && next_block != Some(*not_taken) {
                    let taken_back = code.position[*taken as usize] <= cur_pos;
                    let fall_back = code.position[*not_taken as usize] <= cur_pos;
                    let taken_cold = code.cold[*taken as usize];
                    let fall_cold = code.cold[*not_taken as usize];
                    if (fall_back && !taken_back) || (taken_cold && !fall_cold) {
                        *cond = cond.invert();
                        std::mem::swap(taken, not_taken);
                    }
                }
            }
            _ => {}
        }
        match physical {
            MInst::Copy {
                class,
                dst: Reg::Physical(dst_p),
                src: Reg::Physical(src_p),
            } => {
                if dst_p != src_p && !mirrors.is_alias(dst_p, src_p) && !(mirrors.zeroed.contains(dst_p) && mirrors.zeroed.contains(src_p))
                {
                    let mut fused = false;
                    if class == RegClass::Int
                        && !keeps_defs
                        && !inst_edits.iter().any(|edit| edit.after)
                        && inst + 1 < insts.1
                        && copied == BLOCK_NONE
                        && flags_dead_after(&code.func.insts, allocation, inst + 2, insts.1, dst_p)
                    {
                        let next_inst = inst + 1;
                        let mut next_edit_end = edit_cursor;
                        let mut next_has_before = false;
                        while next_edit_end < allocation.edits.len() && allocation.edits[next_edit_end].inst == next_inst {
                            if !allocation.edits[next_edit_end].after {
                                next_has_before = true;
                            }
                            next_edit_end += 1;
                        }
                        if !next_has_before {
                            match code.func.insts[next_inst as usize] {
                                MInst::Alu {
                                    op: AluOp::Add,
                                    width: w @ (Width::W32 | Width::W64),
                                    ..
                                } => {
                                    let next_pregs = allocation.inst_pregs(next_inst);
                                    if next_pregs[0] == dst_p {
                                        let rhs_p = if next_pregs[1] == dst_p { src_p } else { next_pregs[1] };
                                        let idx_gpr = preg_gpr(rhs_p);
                                        if idx_gpr != Gpr::Rsp {
                                            emitter.put(Inst::Lea {
                                                width: w,
                                                dst: preg_gpr(dst_p),
                                                src: Mem::Base {
                                                    base: preg_gpr(src_p),
                                                    index: Some((idx_gpr, Scale::S1)),
                                                    disp: 0,
                                                },
                                            });
                                            mirrors.forget(dst_p);
                                            if w == Width::W32 {
                                                mirrors.zext32.insert(dst_p);
                                            }
                                            let next_edits = &allocation.edits[edit_cursor..next_edit_end];
                                            edit_cursor = next_edit_end;
                                            for edit in next_edits.iter().filter(|edit| edit.after) {
                                                emitter.edit_move(edit.class, edit.from, edit.to, mirrors);
                                            }
                                            inst += 2;
                                            fused = true;
                                        }
                                    }
                                }
                                MInst::AluImm {
                                    op: op @ (AluOp::Add | AluOp::Sub),
                                    width: w @ (Width::W32 | Width::W64),
                                    imm,
                                    ..
                                } => {
                                    let next_pregs = allocation.inst_pregs(next_inst);
                                    let disp = if op == AluOp::Add { Some(imm) } else { imm.checked_neg() };
                                    if next_pregs[0] == dst_p
                                        && let Some(disp) = disp
                                    {
                                        emitter.put(Inst::Lea {
                                            width: w,
                                            dst: preg_gpr(dst_p),
                                            src: Mem::base(preg_gpr(src_p), disp),
                                        });
                                        mirrors.forget(dst_p);
                                        if w == Width::W32 {
                                            mirrors.zext32.insert(dst_p);
                                        }
                                        let next_edits = &allocation.edits[edit_cursor..next_edit_end];
                                        edit_cursor = next_edit_end;
                                        for edit in next_edits.iter().filter(|edit| edit.after) {
                                            emitter.edit_move(edit.class, edit.from, edit.to, mirrors);
                                        }
                                        inst += 2;
                                        fused = true;
                                    }
                                }
                                _ => {}
                            }
                        }
                    }
                    if fused {
                        continue;
                    }
                    if class == RegClass::Int && !keeps_defs && mirrors.zext32.contains(src_p) {
                        emitter.put(Inst::MovRR {
                            width: Width::W32,
                            dst: preg_gpr(dst_p),
                            src: preg_gpr(src_p),
                        });
                    } else {
                        emitter.inst(&physical, next_block);
                    }
                    if !keeps_defs {
                        mirrors.record_copy(dst_p, src_p);
                    }
                }
            }
            MInst::Lea {
                dst: Reg::Physical(d),
                src:
                    Amode::Base {
                        base: Reg::Physical(b),
                        index: None,
                        disp,
                    },
            } if d == b
                && disp != 0
                && !keeps_defs
                && !inst_edits.iter().any(|edit| edit.after)
                && inst + 2 < insts.1
                && copied == BLOCK_NONE
                && matches!(code.func.insts[inst as usize + 1], MInst::Test { width: Width::W64, .. })
                && matches!(
                    code.func.insts[inst as usize + 2],
                    MInst::Jcc {
                        cond: Cond::E | Cond::Ne,
                        ..
                    }
                )
                && allocation.inst_pregs(inst + 1) == [d, d]
                && !(edit_cursor < allocation.edits.len()
                    && (allocation.edits[edit_cursor].inst == inst + 1
                        || (allocation.edits[edit_cursor].inst == inst + 2 && !allocation.edits[edit_cursor].after))) =>
            {
                emitter.put(Inst::AluRI {
                    op: AluOp::Add,
                    width: Width::W64,
                    dst: preg_gpr(d),
                    imm: disp,
                });
                mirrors.forget(d);
                mirrors.flags = Some((d, Width::W64, false));
                mirrors.setcc_flags = None;
            }
            MInst::FloatZero { dst: Reg::Physical(dst_p) } => {
                if !mirrors.zeroed.contains(dst_p) {
                    emitter.inst(&physical, next_block);
                    if !keeps_defs {
                        mirrors.forget(dst_p);
                        mirrors.zeroed.insert(dst_p);
                    }
                }
            }
            MInst::MovImm {
                dst: Reg::Physical(dst_p),
                imm: 0,
                ..
            } => {
                if !mirrors.zeroed.contains(dst_p) {
                    emitter.inst(&physical, next_block);
                    mirrors.after_inst(&physical, keeps_defs);
                }
            }
            MInst::Extend {
                signed: false,
                from,
                dst: Reg::Physical(dst_p),
                src: Reg::Physical(src_p),
                ..
            } if mirrors.is_zext(src_p, from) => {
                if dst_p != src_p && !mirrors.is_alias(dst_p, src_p) {
                    emitter.put(Inst::MovRR {
                        width: Width::W32,
                        dst: preg_gpr(dst_p),
                        src: preg_gpr(src_p),
                    });
                    if !keeps_defs {
                        mirrors.record_copy(dst_p, src_p);
                    }
                }
            }
            MInst::Test {
                width,
                left: Reg::Physical(l),
                right: Reg::Physical(r),
            } if l == r => {
                let next_jcc = if inst + 1 < insts.1 && copied == BLOCK_NONE {
                    match code.func.insts[inst as usize + 1] {
                        MInst::Jcc {
                            cond: c @ (Cond::E | Cond::Ne),
                            ..
                        } => Some(c),
                        _ => None,
                    }
                } else {
                    None
                };
                let redundant = match mirrors.flags {
                    Some((freg, fw, true)) if freg == l && fw == width => true,
                    Some((freg, fw, false)) if freg == l && fw == width => next_jcc.is_some(),
                    Some((freg, fw, _)) if freg == l && fw > width && mirrors.is_zext(l, width) => next_jcc.is_some(),
                    _ => false,
                };
                if redundant {
                } else if width == Width::W8
                    && let Some(jcc_cond) = next_jcc
                    && let Some((sreg, cc)) = mirrors.setcc_flags
                    && sreg == l
                    && !inst_edits.iter().any(|edit| edit.after)
                {
                    override_jcc = Some(if jcc_cond == Cond::Ne { cc } else { cc.invert() });
                } else if width == Width::W64 && !keeps_defs && mirrors.zext32.contains(l) && next_jcc.is_some() {
                    emitter.put(Inst::TestRR {
                        width: Width::W32,
                        dst: preg_gpr(l),
                        src: preg_gpr(l),
                    });
                    mirrors.flags = Some((l, Width::W32, true));
                    mirrors.setcc_flags = None;
                } else {
                    emitter.inst(&physical, next_block);
                    mirrors.after_inst(&physical, keeps_defs);
                }
            }
            MInst::AluImm {
                op: AluOp::Cmp,
                width: Width::W64,
                dst: Reg::Physical(d),
                imm,
            } if imm > 0
                && !keeps_defs
                && mirrors.zext32.contains(d)
                && inst + 1 < insts.1
                && copied == BLOCK_NONE
                && matches!(
                    code.func.insts[inst as usize + 1],
                    MInst::Jcc {
                        cond: Cond::E | Cond::Ne | Cond::B | Cond::Be | Cond::A | Cond::Ae,
                        ..
                    }
                ) =>
            {
                emitter.put(Inst::AluRI {
                    op: AluOp::Cmp,
                    width: Width::W32,
                    dst: preg_gpr(d),
                    imm,
                });
                mirrors.flags = None;
                mirrors.setcc_flags = None;
            }
            MInst::AluImm {
                op: AluOp::Cmp,
                width,
                dst: Reg::Physical(d),
                imm: 0,
            } => {
                let redundant = match mirrors.flags {
                    Some((freg, fw, true)) if freg == d && fw == width => true,
                    Some((freg, fw, false)) if freg == d && fw == width => {
                        inst + 1 < insts.1
                            && copied == BLOCK_NONE
                            && matches!(
                                code.func.insts[inst as usize + 1],
                                MInst::Jcc {
                                    cond: Cond::E | Cond::Ne,
                                    ..
                                }
                            )
                    }
                    _ => false,
                };
                if !redundant {
                    emitter.put(Inst::TestRR {
                        width,
                        dst: preg_gpr(d),
                        src: preg_gpr(d),
                    });
                    mirrors.after_inst(&physical, keeps_defs);
                }
            }
            MInst::VectorLoad {
                dst: Reg::Physical(dst_p),
                src: Amode::Slot { slot, offset },
            } if matches!(mirrors.last_store, Some((s, o, _, StoreKind::Vec128)) if s == slot && o == offset) => {
                let held = mirrors.last_store.expect("matched").2;
                if dst_p != held && !mirrors.is_alias(dst_p, held) {
                    emitter.put(Inst::MovapsRR {
                        dst: preg_xmm(dst_p),
                        src: preg_xmm(held),
                    });
                    if !keeps_defs {
                        mirrors.record_copy(dst_p, held);
                    }
                }
            }
            MInst::FloatLoad {
                precision,
                dst: Reg::Physical(dst_p),
                src: Amode::Slot { slot, offset },
            } if matches!(mirrors.last_store, Some((s, o, _, StoreKind::Float(p))) if s == slot && o == offset && p == precision) => {
                let held = mirrors.last_store.expect("matched").2;
                if dst_p != held && !mirrors.is_alias(dst_p, held) {
                    emitter.put(Inst::MovapsRR {
                        dst: preg_xmm(dst_p),
                        src: preg_xmm(held),
                    });
                    if !keeps_defs {
                        mirrors.record_copy(dst_p, held);
                    }
                }
            }
            MInst::Load {
                width,
                extend,
                dst: Reg::Physical(dst_p),
                src: Amode::Slot { slot, offset },
            } if matches!(mirrors.last_store, Some((s, o, _, StoreKind::Gpr(sw))) if s == slot && o == offset && sw == width) => {
                let held = mirrors.last_store.expect("matched").2;
                match (width, extend) {
                    (Width::W64, _) => {
                        if dst_p != held && !mirrors.is_alias(dst_p, held) {
                            emitter.put(Inst::MovRR {
                                width: Width::W64,
                                dst: preg_gpr(dst_p),
                                src: preg_gpr(held),
                            });
                            if !keeps_defs {
                                mirrors.record_copy(dst_p, held);
                            }
                        }
                    }
                    (Width::W32, Extend::None | Extend::Zero) => {
                        if (dst_p != held && !mirrors.is_alias(dst_p, held)) || !mirrors.zext32.contains(held) {
                            emitter.put(Inst::MovRR {
                                width: Width::W32,
                                dst: preg_gpr(dst_p),
                                src: preg_gpr(held),
                            });
                            mirrors.after_inst(&physical, keeps_defs);
                        }
                    }
                    (Width::W16, Extend::None | Extend::Zero) => {
                        if (dst_p != held && !mirrors.is_alias(dst_p, held)) || !mirrors.zext16.contains(held) {
                            emitter.put(Inst::MovzxRR {
                                from: ExtendFrom::W16,
                                to: Width::W32,
                                dst: preg_gpr(dst_p),
                                src: preg_gpr(held),
                            });
                            mirrors.after_inst(&physical, keeps_defs);
                        }
                    }
                    (Width::W8, Extend::None | Extend::Zero) => {
                        if (dst_p != held && !mirrors.is_alias(dst_p, held)) || !mirrors.zext8.contains(held) {
                            emitter.put(Inst::MovzxRR {
                                from: ExtendFrom::W8,
                                to: Width::W32,
                                dst: preg_gpr(dst_p),
                                src: preg_gpr(held),
                            });
                            mirrors.after_inst(&physical, keeps_defs);
                        }
                    }
                    (from, Extend::Sign) => {
                        let ext_from = match from {
                            Width::W8 => ExtendFrom::W8,
                            Width::W16 => ExtendFrom::W16,
                            Width::W32 => ExtendFrom::W32,
                            Width::W64 => unreachable!(),
                        };
                        emitter.put(Inst::MovsxRR {
                            from: ext_from,
                            to: Width::W64,
                            dst: preg_gpr(dst_p),
                            src: preg_gpr(held),
                        });
                        mirrors.after_inst(&physical, keeps_defs);
                    }
                }
            }
            _ => {
                emitter.inst(&physical, next_block);
                mirrors.after_inst(&physical, keeps_defs);
            }
        }
        let next_inst = inst + 1;
        let next_is_simple = next_inst < insts.1
            && copied == BLOCK_NONE
            && !matches!(
                code.func.insts[next_inst as usize],
                MInst::Call { .. }
                    | MInst::Jmp { .. }
                    | MInst::Jcc { .. }
                    | MInst::TailCall { .. }
                    | MInst::Ret { .. }
                    | MInst::Trap
                    | MInst::JumpTable { .. }
                    | MInst::TlsGetAddr { .. }
            );
        let next_edits = if next_is_simple && edit_cursor < allocation.edits.len() {
            let mut next_end = edit_cursor;
            while next_end < allocation.edits.len() && allocation.edits[next_end].inst == next_inst {
                next_end += 1;
            }
            &allocation.edits[edit_cursor..next_end]
        } else {
            &[]
        };
        for edit in inst_edits.iter().filter(|edit| edit.after) {
            if next_is_simple
                && let (Location::Reg(from_reg), Location::Slot(slot)) = (edit.from, edit.to)
                && !inst_edits.iter().any(|other| other.after && other.from == Location::Slot(slot))
                && next_edits.iter().any(|other| other.after && other.to == Location::Slot(slot))
                && !next_edits.iter().any(|other| {
                    !other.after
                        && (other.from == Location::Slot(slot) && matches!(other.to, Location::Slot(_))
                            || (other.to == Location::Reg(from_reg) && other.from != Location::Slot(slot)))
                })
            {
                mirrors.forget_slot(slot);
                mirrors.set(from_reg, slot);
                continue;
            }
            emitter.edit_move(edit.class, edit.from, edit.to, mirrors);
        }
        inst += 1;
    }
}

const BLOCK_NONE: u32 = u32::MAX;
const LOOP_ALIGN_BYTES: u32 = 16;

fn compute_machine_loops(func: &MachFunction<MInst>, forward: &[u32], s: &mut EmitScratch) -> bool {
    let count = func.blocks.len();
    refill(&mut s.loop_depth, count, 0);
    refill(&mut s.loop_header, count, u32::MAX);
    if count <= 1 {
        return false;
    }
    refill(&mut s.loop_succs, count, [u32::MAX; 2]);
    refill(&mut s.loop_succ_len, count, 0);
    let mut has_backward = false;
    for (index, block) in func.blocks.iter().enumerate() {
        match func.insts[block.insts_end as usize - 1] {
            MInst::Jmp { target } => {
                let t = forward[target as usize];
                if t as usize <= index {
                    has_backward = true;
                }
                s.loop_succs[index][0] = t;
                s.loop_succ_len[index] = 1;
            }
            MInst::Jcc { taken, not_taken, .. } => {
                let a = forward[not_taken as usize];
                let b = forward[taken as usize];
                if a as usize <= index || b as usize <= index {
                    has_backward = true;
                }
                s.loop_succs[index][0] = a;
                s.loop_succs[index][1] = b;
                s.loop_succ_len[index] = 2;
            }
            _ => {}
        }
    }
    if !has_backward {
        return false;
    }
    refill(&mut s.loop_state, count, 0);
    s.loop_stack.clear();
    s.loop_backedges.clear();
    s.loop_state[0] = 1;
    s.loop_stack.push((0, 0));
    while let Some((b, idx)) = s.loop_stack.last_mut() {
        let bi = *b as usize;
        if *idx < s.loop_succ_len[bi] {
            let next = s.loop_succs[bi][*idx as usize];
            *idx += 1;
            match s.loop_state[next as usize] {
                0 => {
                    s.loop_state[next as usize] = 1;
                    s.loop_stack.push((next, 0));
                }
                1 => s.loop_backedges.push((*b, next)),
                _ => {}
            }
        } else {
            s.loop_state[bi] = 2;
            s.loop_stack.pop();
        }
    }
    if s.loop_backedges.is_empty() {
        return false;
    }
    refill(&mut s.loop_preds_start, count + 1, 0);
    for index in 0..count {
        let len = s.loop_succ_len[index] as usize;
        if len >= 1 {
            let a = s.loop_succs[index][0] as usize;
            s.loop_preds_start[a + 1] += 1;
            if len == 2 {
                let b = s.loop_succs[index][1] as usize;
                if b != a {
                    s.loop_preds_start[b + 1] += 1;
                }
            }
        }
    }
    for i in 0..count {
        s.loop_preds_start[i + 1] += s.loop_preds_start[i];
    }
    let edge_count = s.loop_preds_start[count] as usize;
    refill(&mut s.loop_preds, edge_count, 0);
    for index in 0..count {
        let len = s.loop_succ_len[index] as usize;
        if len >= 1 {
            let a = s.loop_succs[index][0] as usize;
            let slot = &mut s.loop_preds_start[a];
            s.loop_preds[*slot as usize] = index as u32;
            *slot += 1;
            if len == 2 {
                let b = s.loop_succs[index][1] as usize;
                if b != a {
                    let slot = &mut s.loop_preds_start[b];
                    s.loop_preds[*slot as usize] = index as u32;
                    *slot += 1;
                }
            }
        }
    }
    for i in (1..=count).rev() {
        s.loop_preds_start[i] = s.loop_preds_start[i - 1];
    }
    s.loop_preds_start[0] = 0;
    refill(&mut s.loop_best_size, count, usize::MAX);
    refill(&mut s.loop_seen, count, 0);
    let mut gen_id = 0u32;
    for idx in 0..s.loop_backedges.len() {
        let (latch, header) = s.loop_backedges[idx];
        gen_id += 1;
        s.loop_bfs.clear();
        s.loop_seen[header as usize] = gen_id;
        if latch != header {
            s.loop_seen[latch as usize] = gen_id;
            s.loop_bfs.push(latch);
        }
        let mut cursor = 0;
        while cursor < s.loop_bfs.len() {
            let cur = s.loop_bfs[cursor];
            cursor += 1;
            let p_start = s.loop_preds_start[cur as usize] as usize;
            let p_end = s.loop_preds_start[cur as usize + 1] as usize;
            for p in p_start..p_end {
                let pred = s.loop_preds[p];
                if s.loop_state[pred as usize] == 2 && s.loop_seen[pred as usize] != gen_id {
                    s.loop_seen[pred as usize] = gen_id;
                    s.loop_bfs.push(pred);
                }
            }
        }
        let size = s.loop_bfs.len() + 1;
        s.loop_depth[header as usize] = s.loop_depth[header as usize].saturating_add(1);
        if size < s.loop_best_size[header as usize] {
            s.loop_best_size[header as usize] = size;
            s.loop_header[header as usize] = header;
        }
        for &b in &s.loop_bfs {
            s.loop_depth[b as usize] = s.loop_depth[b as usize].saturating_add(1);
            if size < s.loop_best_size[b as usize] {
                s.loop_best_size[b as usize] = size;
                s.loop_header[b as usize] = header;
            }
        }
    }
    true
}

fn block_order(func: &MachFunction<MInst>, cold_blocks: &[bool], has_landing_pads: bool, s: &mut EmitScratch) {
    let count = func.blocks.len();
    let forward = std::mem::take(&mut s.forward);
    let mut cold = std::mem::take(&mut s.cold);
    refill(&mut cold, count, false);
    let mut any_cold = false;
    for (index, flag) in cold_blocks.iter().enumerate() {
        if index < count && *flag {
            cold[index] = true;
            any_cold = true;
        }
    }
    if has_landing_pads {
        for block in &func.blocks {
            for inst in block.insts_start..block.insts_end {
                if let MInst::Call { landing_pad, .. } = func.insts[inst as usize]
                    && landing_pad != LANDING_PAD_NONE
                {
                    cold[landing_pad as usize] = true;
                    cold[forward[landing_pad as usize] as usize] = true;
                    any_cold = true;
                }
            }
        }
    }
    for (index, block) in func.blocks.iter().enumerate() {
        if matches!(func.insts[block.insts_end as usize - 1], MInst::Trap) {
            cold[index] = true;
            any_cold = true;
        }
    }
    if any_cold {
        for _ in 0..8 {
            let mut changed = false;
            for index in (1..count).rev() {
                if cold[index] {
                    continue;
                }
                let block = func.blocks[index];
                let all_cold = match func.insts[block.insts_end as usize - 1] {
                    MInst::Jmp { target } => cold[forward[target as usize] as usize],
                    MInst::Jcc { taken, not_taken, .. } => {
                        cold[forward[taken as usize] as usize] && cold[forward[not_taken as usize] as usize]
                    }
                    _ => false,
                };
                if all_cold {
                    cold[index] = true;
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }
    }
    for index in 1..count {
        if forward[index] != index as u32 {
            cold[index] = true;
        }
    }
    cold[0] = false;
    let has_loops = compute_machine_loops(func, &forward, s);
    let mut loop_heads = std::mem::take(&mut s.loop_heads);
    refill(&mut loop_heads, count, false);
    if has_loops {
        refill(&mut s.hdr_blocks_start, count + 1, 0);
        for (block, &header) in s.loop_header.iter().enumerate() {
            if header != u32::MAX && !cold[block] {
                if !cold[header as usize] {
                    loop_heads[header as usize] = true;
                }
                s.hdr_blocks_start[header as usize + 1] += 1;
            }
        }
        for i in 0..count {
            s.hdr_blocks_start[i + 1] += s.hdr_blocks_start[i];
        }
        let total_hdr_blocks = s.hdr_blocks_start[count] as usize;
        refill(&mut s.hdr_blocks, total_hdr_blocks, 0);
        s.hdr_cursor.clear();
        s.hdr_cursor.extend_from_slice(&s.hdr_blocks_start[..count]);
        for (block, &header) in s.loop_header.iter().enumerate() {
            if header != u32::MAX && !cold[block] {
                let pos = &mut s.hdr_cursor[header as usize];
                s.hdr_blocks[*pos as usize] = block as u32;
                *pos += 1;
            }
        }
        s.hdr_cursor.clear();
        s.hdr_cursor.extend_from_slice(&s.hdr_blocks_start[..count]);
    }
    s.loop_heads = loop_heads;
    let loop_depth = &s.loop_depth;
    let loop_header = &s.loop_header;
    let mut placed = std::mem::take(&mut s.placed);
    refill(&mut placed, count, false);
    let mut order = std::mem::take(&mut s.order);
    order.clear();
    let mut seed = 0usize;
    let mut cold_pass = false;
    let mut last_header = u32::MAX;
    while order.len() < count {
        let mut chosen: Option<u32> = None;
        if has_loops && !cold_pass && last_header != u32::MAX {
            let h = last_header as usize;
            let end = s.hdr_blocks_start[h + 1];
            let cur = &mut s.hdr_cursor[h];
            while *cur < end {
                let candidate = s.hdr_blocks[*cur as usize];
                *cur += 1;
                if !placed[candidate as usize] {
                    chosen = Some(candidate);
                    break;
                }
            }
        }
        let mut current = match chosen {
            Some(block) => block,
            None => {
                while seed < count && (placed[seed] || cold[seed] != cold_pass) {
                    seed += 1;
                }
                if seed == count {
                    assert!(!cold_pass, "every block is placed");
                    cold_pass = true;
                    last_header = u32::MAX;
                    seed = 0;
                    continue;
                }
                seed as u32
            }
        };
        loop {
            placed[current as usize] = true;
            order.push(current);
            if has_loops {
                last_header = loop_header[current as usize];
            }
            let block = func.blocks[current as usize];
            let next = match func.insts[block.insts_end as usize - 1] {
                MInst::Jmp { target } => {
                    let t = forward[target as usize];
                    if !placed[t as usize] && cold[t as usize] == cold_pass {
                        Some(t)
                    } else {
                        None
                    }
                }
                MInst::Jcc { taken, not_taken, .. } => {
                    let a = forward[not_taken as usize];
                    let b = forward[taken as usize];
                    let (first, second) = if has_loops {
                        let cur_hdr = loop_header[current as usize];
                        let score_a = (loop_depth[a as usize], loop_header[a as usize] == cur_hdr);
                        let score_b = (loop_depth[b as usize], loop_header[b as usize] == cur_hdr);
                        if score_b > score_a { (b, a) } else { (a, b) }
                    } else {
                        (a, b)
                    };
                    if !placed[first as usize] && cold[first as usize] == cold_pass {
                        Some(first)
                    } else if !placed[second as usize] && cold[second as usize] == cold_pass {
                        Some(second)
                    } else {
                        None
                    }
                }
                _ => None,
            };
            let Some(next) = next else {
                break;
            };
            current = next;
        }
    }
    s.forward = forward;
    s.cold = cold;
    s.placed = placed;
    s.order = order;
}

#[derive(Clone, Debug, Default)]
pub struct Frame {
    pub saved: Vec<Gpr>,
    pub slot_offsets: Vec<u32>,
    pub spill_slots: u32,
    pub spill_offsets: Vec<u32>,
    pub align_max: u32,
    pub frame_bytes: u32,
    pub frame_pointer: bool,
}

impl Frame {
    #[allow(clippy::too_many_arguments)]
    pub fn layout(
        slots: &[(u32, u32)],
        spill_slots: u32,
        edits: &[nanorust_codegen::Edit],
        outgoing_bytes: u32,
        outgoing_align: u32,
        used: PRegSet,
        leaf: bool,
        callee_saved: &[Gpr],
    ) -> Option<Frame> {
        let mut frame = Frame::default();
        let mut wide_slot = Vec::new();
        if frame.layout_into(
            slots,
            spill_slots,
            edits,
            outgoing_bytes,
            outgoing_align,
            used,
            leaf,
            callee_saved,
            &mut wide_slot,
        ) {
            Some(frame)
        } else {
            None
        }
    }

    #[allow(clippy::too_many_arguments)]
    pub fn layout_with_scratch(
        &mut self,
        slots: &[(u32, u32)],
        spill_slots: u32,
        edits: &[nanorust_codegen::Edit],
        outgoing_bytes: u32,
        outgoing_align: u32,
        used: PRegSet,
        leaf: bool,
        callee_saved: &[Gpr],
        scratch: &mut EmitScratch,
    ) -> bool {
        let mut wide_slot = std::mem::take(&mut scratch.wide_slot);
        let ok = self.layout_into(
            slots,
            spill_slots,
            edits,
            outgoing_bytes,
            outgoing_align,
            used,
            leaf,
            callee_saved,
            &mut wide_slot,
        );
        scratch.wide_slot = wide_slot;
        ok
    }

    #[allow(clippy::too_many_arguments)]
    fn layout_into(
        &mut self,
        slots: &[(u32, u32)],
        spill_slots: u32,
        edits: &[nanorust_codegen::Edit],
        outgoing_bytes: u32,
        outgoing_align: u32,
        used: PRegSet,
        leaf: bool,
        callee_saved: &[Gpr],
        wide_slot: &mut Vec<bool>,
    ) -> bool {
        self.saved.clear();
        for &gpr in callee_saved {
            if used.contains(crate::minst::gpr_preg(gpr)) {
                self.saved.push(gpr);
            }
        }
        let saved_bytes = 8 * self.saved.len() as u64;
        refill(wide_slot, spill_slots as usize, false);
        for edit in edits {
            if edit.class == RegClass::Float {
                if let Location::Slot(slot) = edit.from
                    && (slot as usize) < wide_slot.len()
                {
                    wide_slot[slot as usize] = true;
                }
                if let Location::Slot(slot) = edit.to
                    && (slot as usize) < wide_slot.len()
                {
                    wide_slot[slot as usize] = true;
                }
            }
        }
        let mut cursor = u64::from(outgoing_bytes);
        refill(&mut self.spill_offsets, spill_slots as usize, 0);
        for (slot, &wide) in wide_slot.iter().enumerate() {
            if wide {
                cursor = cursor.next_multiple_of(u64::from(SPILL_SLOT_BYTES));
                self.spill_offsets[slot] = cursor as u32;
                cursor += u64::from(SPILL_SLOT_BYTES);
            }
        }
        for (slot, &wide) in wide_slot.iter().enumerate() {
            if !wide {
                cursor = cursor.next_multiple_of(8);
                self.spill_offsets[slot] = cursor as u32;
                cursor += 8;
            }
        }
        if cursor > u64::from(FRAME_BYTES_MAX) {
            return false;
        }
        let mut align_max = STACK_ALIGN_BYTES.max(outgoing_align);
        self.slot_offsets.clear();
        for &(size, align) in slots {
            assert!(align.is_power_of_two());
            align_max = align_max.max(align);
            cursor = cursor.next_multiple_of(u64::from(align.max(1)));
            self.slot_offsets.push(cursor as u32);
            cursor += u64::from(size);
            if cursor > u64::from(FRAME_BYTES_MAX) {
                return false;
            }
        }
        let frame_pointer = align_max > STACK_ALIGN_BYTES;
        assert!(
            !frame_pointer || !self.saved.contains(&Gpr::Rbp) || nanorust_sim_core::armed(Canary::X86RbpUnderFramePointer),
            "rbp is allocated only without a frame pointer"
        );
        let frame_bytes = if frame_pointer {
            (cursor + saved_bytes).next_multiple_of(u64::from(STACK_ALIGN_BYTES)) - saved_bytes
        } else if leaf && cursor == 0 {
            0
        } else {
            (cursor + saved_bytes + RETURN_ADDRESS_BYTES).next_multiple_of(u64::from(STACK_ALIGN_BYTES))
                - saved_bytes
                - RETURN_ADDRESS_BYTES
        };
        if frame_bytes + saved_bytes > u64::from(FRAME_BYTES_MAX) {
            return false;
        }
        self.spill_slots = spill_slots;
        self.align_max = align_max;
        self.frame_bytes = frame_bytes as u32;
        self.frame_pointer = frame_pointer;
        true
    }

    fn saved_bytes(&self) -> u32 {
        8 * self.saved.len() as u32
    }

    pub fn spill_mem(&self, slot: u32) -> Mem {
        self.spill_mem_at(slot, 0)
    }

    pub fn spill_mem_at(&self, slot: u32, offset: u32) -> Mem {
        assert!(slot < self.spill_slots);
        assert!(offset < SPILL_SLOT_BYTES);
        Mem::base(Gpr::Rsp, (self.spill_offsets[slot as usize] + offset) as i32)
    }

    pub fn slot_mem(&self, slot: u32, offset: i32) -> Mem {
        let base = self.slot_offsets[slot as usize] as i32;
        Mem::base(Gpr::Rsp, base + offset)
    }
}

fn gpr(reg: Reg) -> Gpr {
    let preg = reg.as_physical().expect("allocated register");
    assert!(preg.class() == RegClass::Int);
    Gpr::from_number(preg.hardware())
}

fn xmm(reg: Reg) -> Xmm {
    let preg = reg.as_physical().expect("allocated register");
    assert!(preg.class() == RegClass::Float);
    Xmm::new(preg.hardware())
}

fn preg_gpr(preg: PReg) -> Gpr {
    assert!(preg.class() == RegClass::Int);
    Gpr::from_number(preg.hardware())
}

fn preg_xmm(preg: PReg) -> Xmm {
    assert!(preg.class() == RegClass::Float);
    Xmm::new(preg.hardware())
}

pub struct Emitter<'a> {
    pub blocks: u32,
    pub tables: u32,
    pub encoder: &'a mut Encoder,
    pub frame: &'a Frame,
    pub calls: &'a mut Vec<(u32, u32, u32)>,
    pub stencil: bool,
    pub epilogue_label: Option<Label>,
    pub epilogue_bound: bool,
}

impl Emitter<'_> {
    fn mem(&self, amode: &Amode) -> Mem {
        match *amode {
            Amode::Base { base, index, disp } => Mem::Base {
                base: gpr(base),
                index: index.map(|(index, scale)| (gpr(index), scale)),
                disp,
            },
            Amode::Slot { slot, offset } => self.frame.slot_mem(slot, offset),
            Amode::SlotIndexed {
                slot,
                offset,
                index,
                scale,
            } => {
                let Mem::Base { base, disp, .. } = self.frame.slot_mem(slot, offset) else {
                    unreachable!("slots are rsp-relative");
                };
                Mem::Base {
                    base,
                    index: Some((gpr(index), scale)),
                    disp,
                }
            }
            Amode::Incoming { offset } => {
                if self.frame.frame_pointer {
                    Mem::base(Gpr::Rbp, 16 + offset)
                } else {
                    let saved = if armed(Canary::X86FramelessIncoming) {
                        0
                    } else {
                        self.frame.saved_bytes()
                    };
                    let above = self.frame.frame_bytes + saved + RETURN_ADDRESS_BYTES as u32;
                    Mem::base(Gpr::Rsp, above as i32 + offset)
                }
            }
            Amode::Outgoing { offset } => Mem::base(Gpr::Rsp, offset),
            Amode::Symbol { symbol, addend, access } => Mem::Symbol { symbol, addend, access },
            Amode::Label { label, addend } if label.0 >= crate::lower_inst::VECTOR_CONSTANT_LABEL_BASE => Mem::Label {
                label: Label(self.blocks + self.tables + label.0 - crate::lower_inst::VECTOR_CONSTANT_LABEL_BASE),
                addend,
            },
            Amode::Label { label, addend } => {
                assert!(
                    label.0 >= crate::lower_inst::BLOCK_LABEL_TABLE_BASE,
                    "only jump tables and vector constants are addressed by label"
                );
                Mem::Label {
                    label: Label(self.blocks + label.0 - crate::lower_inst::BLOCK_LABEL_TABLE_BASE),
                    addend,
                }
            }
        }
    }

    fn put(&mut self, inst: Inst) {
        self.encoder.emit(&inst);
    }

    pub fn prologue(&mut self, cfi: &mut Vec<(u32, Cfi)>) {
        if !self.frame.frame_pointer {
            for index in 0..self.frame.saved.len() {
                let src = self.frame.saved[index];
                self.put(Inst::Push { src });
                let pushed = 8 * (index as i64 + 1);
                cfi.push((self.encoder.offset(), Cfi::DefCfaOffset(8 + pushed)));
                cfi.push((
                    self.encoder.offset(),
                    Cfi::Offset {
                        register: dwarf_register(src),
                        cfa_offset: -8 - pushed,
                    },
                ));
            }
            if self.frame.frame_bytes > 0 {
                self.put(Inst::AluRI {
                    op: AluOp::Sub,
                    width: Width::W64,
                    dst: Gpr::Rsp,
                    imm: self.frame.frame_bytes as i32,
                });
                let total = 8 + i64::from(self.frame.saved_bytes()) + i64::from(self.frame.frame_bytes);
                cfi.push((self.encoder.offset(), Cfi::DefCfaOffset(total)));
            }
            return;
        }
        self.put(Inst::Push { src: Gpr::Rbp });
        cfi.push((self.encoder.offset(), Cfi::DefCfaOffset(16)));
        cfi.push((
            self.encoder.offset(),
            Cfi::Offset {
                register: X86_64_RBP,
                cfa_offset: -16,
            },
        ));
        self.put(Inst::MovRR {
            width: Width::W64,
            dst: Gpr::Rbp,
            src: Gpr::Rsp,
        });
        cfi.push((self.encoder.offset(), Cfi::DefCfaRegister(X86_64_RBP)));
        for index in 0..self.frame.saved.len() {
            let src = self.frame.saved[index];
            self.put(Inst::Push { src });
            let cfa_offset = -16 - 8 * (index as i64 + 1);
            cfi.push((
                self.encoder.offset(),
                Cfi::Offset {
                    register: dwarf_register(src),
                    cfa_offset,
                },
            ));
        }
        if self.frame.frame_bytes > 0 {
            self.put(Inst::AluRI {
                op: AluOp::Sub,
                width: Width::W64,
                dst: Gpr::Rsp,
                imm: self.frame.frame_bytes as i32,
            });
        }
        if self.frame.align_max > STACK_ALIGN_BYTES && !nanorust_sim_core::armed(nanorust_sim_core::Canary::X86FrameRealign) {
            self.put(Inst::AluRI {
                op: AluOp::And,
                width: Width::W64,
                dst: Gpr::Rsp,
                imm: -(self.frame.align_max as i32),
            });
        }
    }

    pub fn epilogue_body(&mut self) {
        if !self.frame.frame_pointer {
            if self.frame.frame_bytes > 0 {
                self.put(Inst::AluRI {
                    op: AluOp::Add,
                    width: Width::W64,
                    dst: Gpr::Rsp,
                    imm: self.frame.frame_bytes as i32,
                });
            }
            for index in (0..self.frame.saved.len()).rev() {
                let dst = self.frame.saved[index];
                self.put(Inst::Pop { dst });
            }
            return;
        }
        if self.frame.saved.is_empty() {
            self.put(Inst::MovRR {
                width: Width::W64,
                dst: Gpr::Rsp,
                src: Gpr::Rbp,
            });
        } else {
            let disp = -(self.frame.saved_bytes() as i32);
            self.put(Inst::Lea {
                width: Width::W64,
                dst: Gpr::Rsp,
                src: Mem::base(Gpr::Rbp, disp),
            });
            for index in (0..self.frame.saved.len()).rev() {
                let dst = self.frame.saved[index];
                self.put(Inst::Pop { dst });
            }
        }
        self.put(Inst::Pop { dst: Gpr::Rbp });
    }

    pub fn epilogue(&mut self) {
        self.epilogue_body();
        self.put(Inst::Ret);
    }

    pub fn edit_move(&mut self, class: RegClass, from: Location, to: Location, mirrors: &mut Mirrors) {
        match (from, to) {
            (Location::Slot(slot), Location::Reg(to_reg)) => {
                if mirrors.slot_of(to_reg) == slot {
                    return;
                }
                let holder = mirrors.holder(slot, class);
                match holder {
                    Some(held) => self.location_move(class, Location::Reg(held), to),
                    None => self.location_move(class, from, to),
                }
                mirrors.forget(to_reg);
                mirrors.set(to_reg, slot);
                if let Some(held) = holder {
                    mirrors.set_alias(to_reg, held);
                }
            }
            (Location::Reg(from_reg), Location::Slot(slot)) => {
                if mirrors.slot_of(from_reg) == slot {
                    return;
                }
                self.location_move(class, from, to);
                mirrors.forget_slot(slot);
                mirrors.set(from_reg, slot);
            }
            (Location::Reg(from_reg), Location::Reg(to_reg)) => {
                if from_reg == to_reg
                    || mirrors.is_alias(to_reg, from_reg)
                    || (mirrors.zeroed.contains(from_reg) && mirrors.zeroed.contains(to_reg))
                {
                    return;
                }
                if class == RegClass::Int && mirrors.zext32.contains(from_reg) {
                    self.put(Inst::MovRR {
                        width: Width::W32,
                        dst: preg_gpr(to_reg),
                        src: preg_gpr(from_reg),
                    });
                } else {
                    self.location_move(class, from, to);
                }
                mirrors.record_copy(to_reg, from_reg);
            }
            (Location::Slot(from_slot), Location::Slot(slot)) => {
                if from_slot == slot {
                    return;
                }
                if let Some(held) = mirrors.holder(from_slot, class) {
                    self.location_move(class, Location::Reg(held), to);
                } else {
                    self.location_move(class, from, to);
                }
                mirrors.forget_slot(slot);
            }
        }
    }

    pub fn location_move(&mut self, class: RegClass, from: Location, to: Location) {
        match (from, to) {
            (Location::Reg(from), Location::Reg(to)) => match class {
                RegClass::Int => self.put(Inst::MovRR {
                    width: Width::W64,
                    dst: preg_gpr(to),
                    src: preg_gpr(from),
                }),
                RegClass::Float => self.put(Inst::MovapsRR {
                    dst: preg_xmm(to),
                    src: preg_xmm(from),
                }),
            },
            (Location::Slot(slot), Location::Reg(to)) => {
                let src = self.frame.spill_mem(slot);
                match class {
                    RegClass::Int => self.put(Inst::Load {
                        width: Width::W64,
                        dst: preg_gpr(to),
                        src,
                    }),
                    RegClass::Float => self.put(Inst::LoadVector { dst: preg_xmm(to), src }),
                }
            }
            (Location::Reg(from), Location::Slot(slot)) => {
                let dst = self.frame.spill_mem(slot);
                match class {
                    RegClass::Int => self.put(Inst::Store {
                        width: Width::W64,
                        dst,
                        src: preg_gpr(from),
                    }),
                    RegClass::Float => self.put(Inst::StoreVector { dst, src: preg_xmm(from) }),
                }
            }
            (Location::Slot(from), Location::Slot(to)) => {
                let words = if class == RegClass::Float { 2 } else { 1 };
                for word in 0..words {
                    let src = self.frame.spill_mem_at(from, 8 * word);
                    let dst = self.frame.spill_mem_at(to, 8 * word);
                    self.put(Inst::PushM { src });
                    self.put(Inst::PopM { dst });
                }
            }
        }
    }

    pub fn inst(&mut self, inst: &MInst, next_block: Option<u32>) {
        match *inst {
            MInst::Alu { op, width, dst, src } => self.put(Inst::AluRR {
                op,
                width,
                dst: gpr(dst),
                src: gpr(src),
            }),
            MInst::AluImm {
                op: AluOp::Cmp,
                width,
                dst,
                imm: 0,
            } => {
                let reg = gpr(dst);
                self.put(Inst::TestRR { width, dst: reg, src: reg });
            }
            MInst::AluImm { op, width, dst, imm } => {
                let width = if op == AluOp::And && width == Width::W64 && imm >= 0 {
                    Width::W32
                } else {
                    width
                };
                self.put(Inst::AluRI {
                    op,
                    width,
                    dst: gpr(dst),
                    imm,
                });
            }
            MInst::AluMem { op, width, dst, src } => {
                let src = self.mem(&src);
                self.put(Inst::AluRM {
                    op,
                    width,
                    dst: gpr(dst),
                    src,
                });
            }
            MInst::CmpMemImm { width, dst, imm } => {
                let dst = self.mem(&dst);
                self.put(Inst::AluMI {
                    op: AluOp::Cmp,
                    width,
                    dst,
                    imm,
                });
            }
            MInst::Test { width, left, right } => self.put(Inst::TestRR {
                width,
                dst: gpr(left),
                src: gpr(right),
            }),
            MInst::TestImm { width, left, imm } => {
                let width = if width != Width::W8 && (0..=0x7f).contains(&imm) {
                    Width::W8
                } else if width == Width::W64 && imm >= 0 {
                    Width::W32
                } else {
                    width
                };
                self.put(Inst::TestRI {
                    width,
                    dst: gpr(left),
                    imm,
                });
            }
            MInst::Copy { class, dst, src } => {
                if dst != src {
                    match class {
                        RegClass::Int => self.put(Inst::MovRR {
                            width: Width::W64,
                            dst: gpr(dst),
                            src: gpr(src),
                        }),
                        RegClass::Float => self.put(Inst::MovapsRR {
                            dst: xmm(dst),
                            src: xmm(src),
                        }),
                    }
                }
            }
            MInst::MovImm { width, dst, imm } => {
                if imm == 0 {
                    self.put(Inst::AluRR {
                        op: AluOp::Xor,
                        width: Width::W32,
                        dst: gpr(dst),
                        src: gpr(dst),
                    });
                } else {
                    let width = if width == Width::W64 { Width::W64 } else { Width::W32 };
                    let imm = if width == Width::W32 { imm as u32 as i64 } else { imm };
                    self.put(Inst::MovRI { width, dst: gpr(dst), imm });
                }
            }
            MInst::Load { width, extend, dst, src } => {
                let src = self.mem(&src);
                let dst = gpr(dst);
                let inst = match (width, extend) {
                    (Width::W64, _) => Inst::Load { width, dst, src },
                    (Width::W32, Extend::Sign) => Inst::MovsxRM {
                        from: ExtendFrom::W32,
                        to: Width::W64,
                        dst,
                        src,
                    },
                    (Width::W32, _) => Inst::Load { width, dst, src },
                    (Width::W16, Extend::Sign) => Inst::MovsxRM {
                        from: ExtendFrom::W16,
                        to: Width::W64,
                        dst,
                        src,
                    },
                    (Width::W16, _) => Inst::MovzxRM {
                        from: ExtendFrom::W16,
                        to: Width::W32,
                        dst,
                        src,
                    },
                    (Width::W8, Extend::Sign) => Inst::MovsxRM {
                        from: ExtendFrom::W8,
                        to: Width::W64,
                        dst,
                        src,
                    },
                    (Width::W8, _) => Inst::MovzxRM {
                        from: ExtendFrom::W8,
                        to: Width::W32,
                        dst,
                        src,
                    },
                };
                self.put(inst);
            }
            MInst::Store { width, src, dst } => {
                let dst = self.mem(&dst);
                self.put(Inst::Store { width, dst, src: gpr(src) });
            }
            MInst::StoreImm { width, imm, dst } => {
                let dst = self.mem(&dst);
                self.put(Inst::StoreI { width, dst, imm });
            }
            MInst::Extend {
                signed,
                from,
                to,
                dst,
                src,
            } => self.extend(signed, from, to, gpr(dst), gpr(src)),
            MInst::Lea { dst, src } => {
                let src = self.mem(&src);
                self.put(Inst::Lea {
                    width: Width::W64,
                    dst: gpr(dst),
                    src,
                });
            }
            MInst::Shift { op, width, dst, amount } => self.put(Inst::ShiftRI {
                op,
                width,
                dst: gpr(dst),
                amount,
            }),
            MInst::ShiftCl { op, width, dst } => self.put(Inst::ShiftRCl { op, width, dst: gpr(dst) }),
            MInst::DoubleShift {
                op,
                width,
                dst,
                src,
                amount,
            } => self.put(Inst::DoubleShiftRI {
                op,
                width,
                dst: gpr(dst),
                src: gpr(src),
                amount,
            }),
            MInst::DoubleShiftCl { op, width, dst, src } => self.put(Inst::DoubleShiftRCl {
                op,
                width,
                dst: gpr(dst),
                src: gpr(src),
            }),
            MInst::Unary { op, width, dst } | MInst::MulDiv { op, width, src: dst } => self.put(Inst::Unary { op, width, dst: gpr(dst) }),
            MInst::Imul { width, dst, src } => self.put(Inst::ImulRR {
                width,
                dst: gpr(dst),
                src: gpr(src),
            }),
            MInst::ImulImm { width, dst, src, imm } => self.put(Inst::ImulRRI {
                width,
                dst: gpr(dst),
                src: gpr(src),
                imm,
            }),
            MInst::SignExtendAccumulator { width } => self.put(Inst::SignExtendAccumulator { width }),
            MInst::Setcc { cond, dst } => self.put(Inst::Setcc { cond, dst: gpr(dst) }),
            MInst::Cmov { cond, width, dst, src } => self.put(Inst::CmovRR {
                cond,
                width,
                dst: gpr(dst),
                src: gpr(src),
            }),
            MInst::BitScan { op, width, dst, src } => self.put(Inst::BitCount {
                op,
                width,
                dst: gpr(dst),
                src: gpr(src),
            }),
            MInst::Bswap { width, dst } => self.put(Inst::Bswap { width, dst: gpr(dst) }),
            MInst::Xchg { width, src, dst } => {
                let dst = self.mem(&dst);
                self.put(Inst::XchgMR { width, dst, src: gpr(src) });
            }
            MInst::LockXadd { width, src, dst } => {
                let dst = self.mem(&dst);
                self.put(Inst::LockXadd { width, dst, src: gpr(src) });
            }
            MInst::LockCmpxchg { width, src, dst } => {
                let dst = self.mem(&dst);
                self.put(Inst::LockCmpxchg { width, dst, src: gpr(src) });
            }
            MInst::LockAlu { op, width, src, dst } => {
                let dst = self.mem(&dst);
                self.put(Inst::LockAluMR {
                    op,
                    width,
                    dst,
                    src: gpr(src),
                });
            }
            MInst::Mfence => self.put(Inst::Mfence),
            MInst::Jmp { target } => {
                if next_block != Some(target) {
                    self.put(Inst::Jmp { target: Label(target) });
                }
            }
            MInst::Jcc { cond, taken, not_taken } => {
                if next_block == Some(taken) {
                    self.put(Inst::Jcc {
                        cond: cond.invert(),
                        target: Label(not_taken),
                    });
                } else {
                    self.put(Inst::Jcc {
                        cond,
                        target: Label(taken),
                    });
                    if next_block != Some(not_taken) {
                        self.put(Inst::Jmp { target: Label(not_taken) });
                    }
                }
            }
            MInst::Call { target, landing_pad, .. } => {
                let start = self.encoder.offset();
                match target {
                    CallTarget::Symbol(symbol) => self.put(Inst::Call { target: symbol }),
                    CallTarget::Reg(reg) => self.put(Inst::CallR { target: gpr(reg) }),
                }
                let end = self.encoder.offset();
                self.calls.push((start, end, landing_pad));
            }
            MInst::TailCall { target, .. } => {
                if !self.stencil {
                    self.epilogue_body();
                    self.put(Inst::JmpSym { target });
                }
            }
            MInst::Ret { .. } => {
                if !self.stencil {
                    if let Some(label) = self.epilogue_label {
                        if !self.epilogue_bound {
                            self.encoder.bind(label);
                            self.epilogue_bound = true;
                            self.epilogue();
                        } else {
                            self.put(Inst::Jmp { target: label });
                        }
                    } else {
                        self.epilogue();
                    }
                }
            }
            MInst::Trap => self.put(Inst::Ud2),
            _ => self.float_inst(inst),
        }
    }

    fn float_inst(&mut self, inst: &MInst) {
        match *inst {
            MInst::Sse { op, precision, dst, src } => self.put(Inst::SseRR {
                op,
                precision,
                dst: xmm(dst),
                src: xmm(src),
            }),
            MInst::FloatLoad { precision, dst, src } => {
                let src = self.mem(&src);
                self.put(Inst::LoadScalar {
                    precision,
                    dst: xmm(dst),
                    src,
                });
            }
            MInst::FloatStore { precision, src, dst } => {
                let dst = self.mem(&dst);
                self.put(Inst::StoreScalar {
                    precision,
                    dst,
                    src: xmm(src),
                });
            }
            MInst::MovToXmm { width, dst, src } => self.put(Inst::MovToXmm {
                width,
                dst: xmm(dst),
                src: gpr(src),
            }),
            MInst::MovFromXmm { width, dst, src } => self.put(Inst::MovFromXmm {
                width,
                dst: gpr(dst),
                src: xmm(src),
            }),
            MInst::Ucomi { precision, left, right } => self.put(Inst::Ucomi {
                precision,
                left: xmm(left),
                right: xmm(right),
            }),
            MInst::CvtIntToFloat {
                width,
                precision,
                dst,
                src,
            } => {
                self.put(Inst::Logic {
                    op: LogicOp::Xor,
                    precision: Precision::F32,
                    dst: xmm(dst),
                    src: xmm(dst),
                });
                self.put(Inst::CvtIntToFloat {
                    width,
                    precision,
                    dst: xmm(dst),
                    src: gpr(src),
                });
            }
            MInst::CvtFloatToInt {
                width,
                precision,
                dst,
                src,
            } => self.put(Inst::CvtFloatToInt {
                width,
                precision,
                dst: gpr(dst),
                src: xmm(src),
            }),
            MInst::CvtFloatToFloat { from, dst, src } => self.put(Inst::CvtFloatToFloat {
                from,
                dst: xmm(dst),
                src: xmm(src),
            }),
            MInst::Logic { op, precision, dst, src } => self.put(Inst::Logic {
                op,
                precision,
                dst: xmm(dst),
                src: xmm(src),
            }),
            MInst::CmpScalar {
                predicate,
                precision,
                dst,
                src,
            } => self.put(Inst::CmpScalar {
                predicate,
                precision,
                dst: xmm(dst),
                src: xmm(src),
            }),
            MInst::RepMovsb => self.put(Inst::RepMovsb),
            MInst::RepStosb => self.put(Inst::RepStosb),
            MInst::Std => self.put(Inst::Std),
            MInst::Packed { op, dst, src } => self.put(Inst::Packed {
                op,
                dst: xmm(dst),
                src: xmm(src),
            }),
            MInst::PackedImm { op, dst, src, imm } => self.put(Inst::PackedImm {
                op,
                dst: xmm(dst),
                src: xmm(src),
                imm,
            }),
            MInst::PackedShiftImm { op, dst, imm } => self.put(Inst::PackedShiftImm { op, dst: xmm(dst), imm }),
            MInst::Pextrw { dst, src, imm } => self.put(Inst::Pextrw {
                dst: gpr(dst),
                src: xmm(src),
                imm,
            }),
            MInst::Pinsrw { dst, src, imm } => self.put(Inst::Pinsrw {
                dst: xmm(dst),
                src: gpr(src),
                imm,
            }),
            MInst::Movmsk { op, dst, src } => self.put(Inst::Movmsk {
                op,
                dst: gpr(dst),
                src: xmm(src),
            }),
            MInst::Crc32 { width, dst, src } => self.put(Inst::Crc32 {
                width,
                dst: gpr(dst),
                src: gpr(src),
            }),
            MInst::VectorLoad { dst, src } => {
                let src = self.mem(&src);
                self.put(Inst::LoadVector { dst: xmm(dst), src });
            }
            MInst::VectorStore { src, dst } => {
                let dst = self.mem(&dst);
                self.put(Inst::StoreVector { dst, src: xmm(src) });
            }
            MInst::LockCmpxchg16b { dst } => {
                let dst = self.mem(&dst);
                self.put(Inst::LockCmpxchg16b { dst });
            }
            MInst::JumpTable { target, .. } => self.put(Inst::JmpR { target: gpr(target) }),
            MInst::Punpcklqdq { dst, src } => self.put(Inst::Punpcklqdq {
                dst: xmm(dst),
                src: xmm(src),
            }),
            MInst::Movhlps { dst, src } => self.put(Inst::Movhlps {
                dst: xmm(dst),
                src: xmm(src),
            }),
            MInst::TlsGetAddr { symbol, get_addr, .. } => self.put(Inst::TlsGd { symbol, get_addr }),
            MInst::FloatZero { dst } => self.put(Inst::Logic {
                op: LogicOp::Xor,
                precision: Precision::F32,
                dst: xmm(dst),
                src: xmm(dst),
            }),
            MInst::Cld => self.put(Inst::Cld),
            _ => unreachable!("integer instructions are emitted by inst"),
        }
    }

    fn extend(&mut self, signed: bool, from: Width, to: Width, dst: Gpr, src: Gpr) {
        assert!(from < to);
        let inst = match (signed, from) {
            (false, Width::W32) => Inst::MovRR {
                width: Width::W32,
                dst,
                src,
            },
            (false, Width::W8) => Inst::MovzxRR {
                from: ExtendFrom::W8,
                to: Width::W32,
                dst,
                src,
            },
            (false, Width::W16) => Inst::MovzxRR {
                from: ExtendFrom::W16,
                to: Width::W32,
                dst,
                src,
            },
            (true, Width::W8) => Inst::MovsxRR {
                from: ExtendFrom::W8,
                to: to.max(Width::W32),
                dst,
                src,
            },
            (true, Width::W16) => Inst::MovsxRR {
                from: ExtendFrom::W16,
                to: to.max(Width::W32),
                dst,
                src,
            },
            (true, Width::W32) => Inst::MovsxRR {
                from: ExtendFrom::W32,
                to: Width::W64,
                dst,
                src,
            },
            (_, Width::W64) => unreachable!("nothing extends from 64 bits"),
        };
        self.put(inst);
    }
}

pub fn dwarf_register(gpr: Gpr) -> u16 {
    const NUMBERS: [u16; 16] = [0, 2, 1, 3, 7, 6, 4, 5, 8, 9, 10, 11, 12, 13, 14, 15];
    NUMBERS[gpr.number() as usize]
}

fn forwarding_targets(func: &MachFunction<MInst>, allocation: &Allocation, s: &mut EmitScratch) {
    let count = func.blocks.len();
    let mut direct = std::mem::take(&mut s.direct);
    direct.clear();
    direct.extend(0..count as u32);
    let edits = allocation.edits.as_slice();
    let mut edit_cursor = 0usize;
    for (index, block) in func.blocks.iter().enumerate() {
        if block.insts_end <= block.insts_start {
            continue;
        }
        let last = block.insts_end - 1;
        let MInst::Jmp { target } = func.insts[last as usize] else {
            continue;
        };
        if target as usize == index {
            continue;
        }
        let mut empty = true;
        if !edits.is_empty() {
            while edit_cursor < edits.len() && edits[edit_cursor].inst < block.insts_start {
                edit_cursor += 1;
            }
            let mut scan = edit_cursor;
            while scan < edits.len() && edits[scan].inst <= last {
                if edits[scan].from != edits[scan].to {
                    empty = false;
                    break;
                }
                scan += 1;
            }
        }
        if empty {
            for inst in block.insts_start..last {
                match func.insts[inst as usize] {
                    MInst::Copy { .. } => {
                        let pregs = allocation.inst_pregs(inst);
                        if pregs[0] != pregs[1] {
                            empty = false;
                            break;
                        }
                    }
                    _ => {
                        empty = false;
                        break;
                    }
                }
            }
        }
        if empty {
            direct[index] = target;
        }
    }
    let mut resolved = std::mem::take(&mut s.forward);
    resolved.clear();
    resolved.extend_from_slice(&direct);
    for (index, slot) in resolved.iter_mut().enumerate() {
        let mut target = index as u32;
        for _ in 0..FORWARDING_STEPS_MAX {
            let next = direct[target as usize];
            if next == target {
                break;
            }
            target = next;
        }
        *slot = target;
    }
    s.direct = direct;
    s.forward = resolved;
}

pub fn emit_function(
    lowered: &crate::lower::LoweredFunction,
    allocation: &Allocation,
    frame: &Frame,
    encoder: &mut Encoder,
    cfi: &mut Vec<(u32, Cfi)>,
    scratch: &mut EmitScratch,
) {
    let func = &lowered.func;
    let tables = &lowered.tables;
    let constants = &lowered.constants;
    let epilogue_est = if frame.frame_pointer {
        3 + frame.saved.len() * 2 + 2
    } else {
        (if frame.frame_bytes > 0 { 4 } else { 0 }) + frame.saved.len() * 2 + 1
    };
    let epilogue_label = if !scratch.stencil && epilogue_est >= 5 {
        Some(Label(func.blocks.len() as u32 + tables.len() as u32 + constants.len() as u32))
    } else {
        None
    };
    encoder.labels_reserve(func.blocks.len() as u32 + tables.len() as u32 + constants.len() as u32 + u32::from(epilogue_label.is_some()));
    let mut calls = std::mem::take(&mut scratch.calls);
    calls.clear();
    let mut emitter = Emitter {
        stencil: scratch.stencil,
        blocks: func.blocks.len() as u32,
        tables: tables.len() as u32,
        encoder,
        frame,
        calls: &mut calls,
        epilogue_label,
        epilogue_bound: false,
    };
    if !scratch.stencil {
        emitter.prologue(cfi);
    }
    if func.blocks.len() == 1 {
        refill(&mut scratch.forward, 1, 0);
        refill(&mut scratch.order, 1, 0);
        refill(&mut scratch.position, 1, 0);
        refill(&mut scratch.cold, 1, false);
        refill(&mut scratch.loop_heads, 1, false);
        refill(&mut scratch.duplicate, 1, BLOCK_NONE);
        refill(&mut scratch.inherit, 1, BLOCK_NONE);
        refill(&mut scratch.heirs, 1, 0);
    } else {
        forwarding_targets(func, allocation, scratch);
        block_order(func, &lowered.cold_blocks, lowered.has_landing_pads, scratch);
        refill(&mut scratch.position, func.blocks.len(), 0);
        for at in 0..scratch.order.len() {
            let block = scratch.order[at];
            scratch.position[block as usize] = at as u32;
        }
        tail_duplicates(func, allocation, scratch);
        inherited_states(func, tables, lowered.has_landing_pads, scratch);
    }
    let forward = std::mem::take(&mut scratch.forward);
    let order = std::mem::take(&mut scratch.order);
    let inherit = std::mem::take(&mut scratch.inherit);
    let mut heirs = std::mem::take(&mut scratch.heirs);
    let mut saved = std::mem::take(&mut scratch.saved);
    saved.clear();
    let duplicate = std::mem::take(&mut scratch.duplicate);
    let position = std::mem::take(&mut scratch.position);
    let code = Code {
        func,
        allocation,
        forward: &forward,
        order: &order,
        position: &position,
        cold: &scratch.cold,
        fold_spills: scratch.fold_spills,
    };
    let mut mirrors = Mirrors::new();
    let layout_fallthrough = armed(Canary::X86LayoutFallthrough);
    let elide_forwarded = !layout_fallthrough;
    scratch.elide_forwarded = elide_forwarded;
    for (at, &block_index) in order.iter().enumerate() {
        let block_index = block_index as usize;
        if elide_forwarded && block_index > 0 && forward[block_index] != block_index as u32 && heirs[block_index] == 0 {
            continue;
        }
        let block = &func.blocks[block_index];
        if at > 0 && !scratch.stencil && scratch.loop_heads[block_index] {
            emitter.encoder.align_code(LOOP_ALIGN_BYTES);
        }
        emitter.encoder.bind(Label(block_index as u32));
        mirrors.clear();
        let pred = inherit[block_index];
        if pred != BLOCK_NONE {
            let position = saved
                .iter()
                .position(|(owner, _)| *owner == pred)
                .expect("a single predecessor is emitted first");
            mirrors = saved[position].1;
            heirs[pred as usize] -= 1;
            if heirs[pred as usize] == 0 {
                saved.swap_remove(position);
            }
        }
        let next_block = if layout_fallthrough {
            Some(block_index as u32 + 1).filter(|next| (*next as usize) < func.blocks.len())
        } else if elide_forwarded {
            order[at + 1..]
                .iter()
                .copied()
                .find(|&b| b == 0 || forward[b as usize] == b || heirs[b as usize] > 0)
        } else {
            order.get(at + 1).copied()
        };
        emit_insts(
            &mut emitter,
            &code,
            at as u32,
            duplicate[block_index],
            (block.insts_start, block.insts_end),
            next_block,
            &mut mirrors,
        );
        if heirs[block_index] > 0 {
            saved.push((block_index as u32, mirrors));
        }
    }
    assert!(order.len() == func.blocks.len(), "every block is emitted");
    for (index, table) in tables.iter().enumerate() {
        emitter.encoder.pad_to(JUMP_TABLE_ALIGN_BYTES);
        let base = emitter.encoder.offset();
        emitter.encoder.bind(Label(func.blocks.len() as u32 + index as u32));
        for target in table {
            let resolved = if elide_forwarded { forward[*target as usize] } else { *target };
            emitter.encoder.put_label_delta(Label(resolved), base);
        }
    }
    if !constants.is_empty() {
        emitter.encoder.pad_to(VECTOR_CONSTANT_ALIGN_BYTES);
    }
    for (index, constant) in constants.iter().enumerate() {
        emitter
            .encoder
            .bind(Label(func.blocks.len() as u32 + tables.len() as u32 + index as u32));
        let constant = if armed(Canary::X86VectorConstantHalves) {
            constant & u128::from(u64::MAX)
        } else {
            *constant
        };
        emitter.encoder.put_data(&constant.to_le_bytes());
    }
    scratch.forward = forward;
    scratch.order = order;
    scratch.inherit = inherit;
    scratch.heirs = heirs;
    scratch.saved = saved;
    scratch.duplicate = duplicate;
    scratch.position = position;
    scratch.calls = calls;
}
