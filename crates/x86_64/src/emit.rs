use crate::encode::Encoder;
use crate::inst::{AluOp, ExtendFrom, Inst, Label, LogicOp, Mem, Scale, ShiftOp, UnaryOp};
use crate::minst::{Amode, CallTarget, Extend, LANDING_PAD_NONE, MInst};
use crate::regs::{Cond, Gpr, Precision, Width, Xmm};
use nanorust_codegen::reg::PREG_COUNT;
use nanorust_codegen::regalloc::{EDIT_STAGE_EDGE, EDIT_STAGE_OPERAND};
use nanorust_codegen::{Allocation, Location, MachFunction, MachInst, OperandKind, PReg, PRegSet, Reg, RegClass, is_remat_slot};
use nanorust_index::DenseBitSet;
use nanorust_object::unwind::{Cfi, X86_64_RBP, X86_64_RSP};
use nanorust_sim_core::{Canary, armed};

pub const SPILL_SLOT_BYTES: u32 = 16;
pub const YMM_SPILL_SLOT_BYTES: u32 = 32;
pub const ZMM_SPILL_SLOT_BYTES: u32 = 64;
pub const STACK_ALIGN_BYTES: u32 = 16;
pub const FRAME_BYTES_MAX: u32 = 1 << 30;
pub const STACK_PROBE_PAGE_BYTES: u32 = 4096;
pub const JUMP_TABLE_ALIGN_BYTES: u32 = 4;
pub const LOOP_ALIGN_MAX_PAD: u32 = 15;
const LOOP_ALIGN_SPEED_BYTES: u32 = 32;
const LOOP_ALIGN_SPEED_MAX_PAD: u32 = 31;
pub const VECTOR_CONSTANT_ALIGN_BYTES: u32 = 16;
pub const TAIL_DUPLICATE_INSTS_MAX: u32 = 4;
pub const THREADED_DUPLICATE_BLOCKS_MAX: usize = 4;
pub const THREADED_DUPLICATE_INSTS_MAX: u32 = 20;
pub const THREADED_DUPLICATE_ARMS_MAX: u32 = 40;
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

impl StoreKind {
    fn bytes(self) -> i32 {
        match self {
            StoreKind::Gpr(Width::W8) => 1,
            StoreKind::Gpr(Width::W16) => 2,
            StoreKind::Gpr(Width::W32) | StoreKind::Float(Precision::F32) => 4,
            StoreKind::Gpr(Width::W64) | StoreKind::Float(Precision::F64) => 8,
            StoreKind::Vec128 => 16,
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum CmpFlags {
    Imm(PReg, Width, i32),
    RR(PReg, PReg, Width),
}

#[derive(Clone, Copy)]
pub struct Mirrors {
    slots: [u32; PREG_COUNT],
    held: PRegSet,
    slots2: [u32; PREG_COUNT],
    held2: PRegSet,
    alias: [u8; PREG_COUNT],
    aliased: PRegSet,
    zeroed: PRegSet,
    zext8: PRegSet,
    zext16: PRegSet,
    zext32: PRegSet,
    has_stack_addr: u16,
    has_imm: u16,
    sym_mask: u16,
    known_val: [i64; 16],
    sym_len: u8,
    sym_cache: [(u8, u32, i32, u8); 2],
    flags: Option<(PReg, Width, bool)>,
    cmp_flags: Option<CmpFlags>,
    setcc_flags: Option<(PReg, Cond)>,
    known_cond: Option<(Cond, bool)>,
    last_jcc: Option<(Cond, u32, u32)>,
    slot_stores_len: u8,
    slot_stores: [(u32, i32, PReg, StoreKind); 4],
}

impl Default for Mirrors {
    fn default() -> Self {
        Self::new()
    }
}

impl Mirrors {
    fn new() -> Mirrors {
        Mirrors {
            slots: [MIRROR_SLOT_NONE; PREG_COUNT],
            held: PRegSet::EMPTY,
            slots2: [MIRROR_SLOT_NONE; PREG_COUNT],
            held2: PRegSet::EMPTY,
            alias: [MIRROR_ALIAS_NONE; PREG_COUNT],
            aliased: PRegSet::EMPTY,
            zeroed: PRegSet::EMPTY,
            zext8: PRegSet::EMPTY,
            zext16: PRegSet::EMPTY,
            zext32: PRegSet::EMPTY,
            has_stack_addr: 0,
            has_imm: 0,
            sym_mask: 0,
            known_val: [0; 16],
            sym_len: 0,
            sym_cache: [(0, 0, 0, 0); 2],
            flags: None,
            cmp_flags: None,
            setcc_flags: None,
            known_cond: None,
            last_jcc: None,
            slot_stores_len: 0,
            slot_stores: [(0, 0, PReg::from_index(0), StoreKind::Vec128); 4],
        }
    }

    fn clear_slot_stores(&mut self) {
        self.slot_stores_len = 0;
    }

    fn evict_slot_store_range(&mut self, slot: u32, offset: i32, bytes: i32) {
        let end = offset.saturating_add(bytes);
        let mut i = 0usize;
        while i < self.slot_stores_len as usize {
            let (s, o, _, k) = self.slot_stores[i];
            if s == slot && o < end && o.saturating_add(k.bytes()) > offset {
                self.slot_stores_len -= 1;
                self.slot_stores[i] = self.slot_stores[self.slot_stores_len as usize];
            } else {
                i += 1;
            }
        }
    }

    fn record_slot_store(&mut self, slot: u32, offset: i32, held: PReg, kind: StoreKind) {
        self.evict_slot_store_range(slot, offset, kind.bytes());
        let len = self.slot_stores_len as usize;
        if len < self.slot_stores.len() {
            self.slot_stores[len] = (slot, offset, held, kind);
            self.slot_stores_len += 1;
        } else {
            self.slot_stores[0] = self.slot_stores[1];
            self.slot_stores[1] = self.slot_stores[2];
            self.slot_stores[2] = self.slot_stores[3];
            self.slot_stores[3] = (slot, offset, held, kind);
        }
    }

    fn find_slot_store(&self, slot: u32, offset: i32, kind: StoreKind) -> Option<PReg> {
        for i in (0..self.slot_stores_len as usize).rev() {
            let (s, o, held, k) = self.slot_stores[i];
            if s == slot && o == offset && k == kind {
                return Some(held);
            }
        }
        None
    }

    fn clear(&mut self) {
        for preg in self.held.iter() {
            self.slots[preg.index()] = MIRROR_SLOT_NONE;
        }
        self.held = PRegSet::EMPTY;
        for preg in self.held2.iter() {
            self.slots2[preg.index()] = MIRROR_SLOT_NONE;
        }
        self.held2 = PRegSet::EMPTY;
        for preg in self.aliased.iter() {
            self.alias[preg.index()] = MIRROR_ALIAS_NONE;
        }
        self.aliased = PRegSet::EMPTY;
        self.zeroed = PRegSet::EMPTY;
        self.zext8 = PRegSet::EMPTY;
        self.zext16 = PRegSet::EMPTY;
        self.zext32 = PRegSet::EMPTY;
        self.has_stack_addr = 0;
        self.has_imm = 0;
        self.sym_mask = 0;
        self.sym_len = 0;
        self.flags = None;
        self.cmp_flags = None;
        self.setcc_flags = None;
        self.known_cond = None;
        self.last_jcc = None;
        self.slot_stores_len = 0;
    }

    fn set_stack_addr(&mut self, preg: PReg, offset: i32) {
        if preg.class() == RegClass::Int {
            let idx = preg.index();
            self.known_val[idx] = i64::from(offset);
            let bit = 1u16 << idx;
            self.has_imm &= !bit;
            self.has_stack_addr |= bit;
        }
    }

    fn set_imm(&mut self, preg: PReg, value: i64) {
        if preg.class() == RegClass::Int {
            let idx = preg.index();
            self.known_val[idx] = value;
            let bit = 1u16 << idx;
            self.has_stack_addr &= !bit;
            self.has_imm |= bit;
        }
    }

    fn set_sym(&mut self, preg: PReg, sym: u32, addend: i32, access: u8) {
        if preg.class() != RegClass::Int {
            return;
        }
        let reg_idx = preg.index() as u8;
        let len = self.sym_len as usize;
        for entry in self.sym_cache.iter_mut().take(len) {
            if entry.0 == reg_idx {
                *entry = (reg_idx, sym, addend, access);
                return;
            }
        }
        if len < 2 {
            self.sym_cache[len] = (reg_idx, sym, addend, access);
            self.sym_len += 1;
            self.sym_mask |= 1u16 << reg_idx;
        } else {
            let evicted = self.sym_cache[0].0;
            self.sym_mask &= !(1u16 << evicted);
            self.sym_cache[0] = self.sym_cache[1];
            self.sym_cache[1] = (reg_idx, sym, addend, access);
            self.sym_mask |= 1u16 << reg_idx;
        }
    }

    fn find_sym(&self, sym: u32, addend: i32, access: u8) -> Option<PReg> {
        if self.sym_mask == 0 {
            return None;
        }
        for &(r, s, a, acc) in self.sym_cache.iter().take(self.sym_len as usize) {
            if s == sym && a == addend && acc == access {
                return Some(PReg::from_index(r as usize));
            }
        }
        None
    }

    fn find_exact_stack_addr(&self, offset: i32) -> Option<PReg> {
        let mut mask = self.has_stack_addr;
        while mask != 0 {
            let idx = mask.trailing_zeros() as usize;
            mask &= mask - 1;
            if self.known_val[idx] == i64::from(offset) {
                return Some(PReg::from_index(idx));
            }
        }
        None
    }

    fn find_near_stack_addr(&self, offset: i32, allow_sib: bool) -> Option<(Gpr, i32)> {
        let mut mask = self.has_stack_addr;
        let mut fallback: Option<(Gpr, i32)> = None;
        while mask != 0 {
            let idx = mask.trailing_zeros() as usize;
            mask &= mask - 1;
            if let Some(delta) = offset.checked_sub(self.known_val[idx] as i32)
                && (-128..=127).contains(&delta)
            {
                let gpr = preg_gpr(PReg::from_index(idx));
                if gpr != Gpr::Rsp && gpr != Gpr::R12 {
                    return Some((gpr, delta));
                }
                if allow_sib && gpr == Gpr::R12 {
                    fallback = Some((gpr, delta));
                }
            }
        }
        fallback
    }

    fn find_imm(&self, width: Width, value: i64) -> Option<PReg> {
        let mut mask = self.has_imm;
        while mask != 0 {
            let idx = mask.trailing_zeros() as usize;
            mask &= mask - 1;
            let held = self.known_val[idx];
            let matched = match width {
                Width::W64 => held == value,
                Width::W32 => (held as u32) == (value as u32),
                Width::W16 => (held as u16) == (value as u16),
                Width::W8 => (held as u8) == (value as u8),
            };
            if matched {
                return Some(PReg::from_index(idx));
            }
        }
        None
    }

    #[inline]
    fn known_imm(&self, preg: PReg) -> Option<i64> {
        if preg.class() != RegClass::Int {
            return None;
        }
        let idx = preg.index();
        if (self.has_imm & (1u16 << idx)) != 0 {
            Some(self.known_val[idx])
        } else {
            None
        }
    }

    #[inline]
    fn has_exact_imm(&self, width: Width, preg: PReg, value: i64) -> bool {
        if preg.class() != RegClass::Int {
            return false;
        }
        let idx = preg.index();
        if (self.has_imm & (1u16 << idx)) == 0 {
            return false;
        }
        let held = self.known_val[idx];
        if width == Width::W32 {
            (held as u32) == (value as u32) && self.zext32.contains(preg)
        } else {
            held == value
        }
    }

    fn find_near_imm(&self, width: Width, value: i64) -> Option<(Gpr, i32, Width)> {
        let want_u32 = width != Width::W64 || (0..=i64::from(u32::MAX)).contains(&value);
        if want_u32 {
            return None;
        }
        let mut mask = self.has_imm;
        while mask != 0 {
            let idx = mask.trailing_zeros() as usize;
            mask &= mask - 1;
            let gpr = preg_gpr(PReg::from_index(idx));
            if gpr == Gpr::Rsp || gpr == Gpr::R12 {
                continue;
            }
            let held = self.known_val[idx];
            if held == 0 {
                continue;
            }
            if let Some(delta) = value.checked_sub(held)
                && (-128..=127).contains(&delta)
                && delta != 0
            {
                return Some((gpr, delta as i32, Width::W64));
            }
        }
        None
    }

    fn any_zero_gpr(&self, low_byte_only: bool) -> Option<Gpr> {
        let int_zeros = self.zeroed.0 & 0xffff;
        if int_zeros == 0 {
            return None;
        }
        for preg in PRegSet(int_zeros).iter() {
            let g = preg_gpr(preg);
            if !low_byte_only || g.number() < 4 {
                return Some(g);
            }
        }
        None
    }

    fn any_zero_xmm(&self) -> Option<Xmm> {
        let fp_zeros = self.zeroed.0 & !0xffff;
        if fp_zeros == 0 {
            return None;
        }
        for preg in PRegSet(fp_zeros).iter() {
            if preg.class() == RegClass::Float {
                return Some(preg_xmm(preg));
            }
        }
        None
    }

    fn has_slot(&self, preg: PReg, slot: u32) -> bool {
        slot != MIRROR_SLOT_NONE && (self.slots[preg.index()] == slot || self.slots2[preg.index()] == slot)
    }

    fn set(&mut self, preg: PReg, slot: u32) {
        if slot == MIRROR_SLOT_NONE {
            self.forget(preg);
        } else {
            self.slots[preg.index()] = slot;
            self.held.insert(preg);
            if self.slots2[preg.index()] == slot {
                self.slots2[preg.index()] = MIRROR_SLOT_NONE;
                self.held2 = PRegSet(self.held2.0 & !(1u64 << preg.index()));
            }
        }
    }

    fn add_slot(&mut self, preg: PReg, slot: u32) {
        if slot == MIRROR_SLOT_NONE {
            self.forget(preg);
        } else if self.slots[preg.index()] == slot || self.slots2[preg.index()] == slot {
        } else if self.slots[preg.index()] == MIRROR_SLOT_NONE {
            self.slots[preg.index()] = slot;
            self.held.insert(preg);
        } else {
            self.slots2[preg.index()] = slot;
            self.held2.insert(preg);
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
        let slot = self.slots[src.index()];
        let slot2 = self.slots2[src.index()];
        let was_zero = self.zeroed.contains(src);
        let was_z8 = self.zext8.contains(src);
        let was_z16 = self.zext16.contains(src);
        let was_z32 = self.zext32.contains(src);
        let src_stack = if src.class() == RegClass::Int && (self.has_stack_addr & (1u16 << src.index())) != 0 {
            Some(self.known_val[src.index()] as i32)
        } else {
            None
        };
        let src_imm = if src.class() == RegClass::Int && (self.has_imm & (1u16 << src.index())) != 0 {
            Some(self.known_val[src.index()])
        } else {
            None
        };
        let src_sym = if src.class() == RegClass::Int {
            let s_idx = src.index() as u8;
            (0..self.sym_len as usize)
                .find(|&i| self.sym_cache[i].0 == s_idx)
                .map(|i| self.sym_cache[i])
        } else {
            None
        };
        self.forget(dst);
        if slot != MIRROR_SLOT_NONE {
            self.slots[dst.index()] = slot;
            self.held.insert(dst);
        }
        if slot2 != MIRROR_SLOT_NONE {
            self.slots2[dst.index()] = slot2;
            self.held2.insert(dst);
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
        if let Some(off) = src_stack {
            self.set_stack_addr(dst, off);
        }
        if let Some(val) = src_imm {
            self.set_imm(dst, val);
        }
        if let Some((_, s, a, acc)) = src_sym {
            self.set_sym(dst, s, a, acc);
        }
    }

    fn forget(&mut self, preg: PReg) {
        let bit = 1u64 << preg.index();
        if preg.class() == RegClass::Int {
            let bit16 = 1u16 << preg.index();
            self.has_stack_addr &= !bit16;
            self.has_imm &= !bit16;
            if (self.sym_mask & bit16) != 0 {
                self.sym_mask &= !bit16;
                let idx = preg.index() as u8;
                let mut i = 0usize;
                while i < self.sym_len as usize {
                    if self.sym_cache[i].0 == idx {
                        self.sym_len -= 1;
                        self.sym_cache[i] = self.sym_cache[self.sym_len as usize];
                    } else {
                        i += 1;
                    }
                }
            }
        }
        let tracked = self.held.0 | self.held2.0 | self.aliased.0 | self.zeroed.0 | self.zext8.0 | self.zext16.0 | self.zext32.0;
        if tracked & bit != 0 {
            if self.held.0 & bit != 0 {
                self.slots[preg.index()] = MIRROR_SLOT_NONE;
                self.held.0 &= !bit;
            }
            if self.held2.0 & bit != 0 {
                self.slots2[preg.index()] = MIRROR_SLOT_NONE;
                self.held2.0 &= !bit;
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
        if let Some(cf) = self.cmp_flags {
            let hit = match cf {
                CmpFlags::Imm(r, _, _) => r == preg,
                CmpFlags::RR(a, b, _) => a == preg || b == preg,
            };
            if hit {
                self.cmp_flags = None;
            }
        }
        if let Some((sreg, _)) = self.setcc_flags
            && sreg == preg
        {
            self.setcc_flags = None;
        }
        let mut i = 0usize;
        while i < self.slot_stores_len as usize {
            if self.slot_stores[i].2 == preg {
                self.slot_stores_len -= 1;
                self.slot_stores[i] = self.slot_stores[self.slot_stores_len as usize];
            } else {
                i += 1;
            }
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
        let mask16 = mask as u16;
        self.has_stack_addr &= !mask16;
        self.has_imm &= !mask16;
        if (self.sym_mask & mask16) != 0 {
            self.sym_mask &= !mask16;
            let mut i = 0usize;
            while i < self.sym_len as usize {
                if (mask16 & (1u16 << self.sym_cache[i].0)) != 0 {
                    self.sym_len -= 1;
                    self.sym_cache[i] = self.sym_cache[self.sym_len as usize];
                } else {
                    i += 1;
                }
            }
        }
        let clear_held = self.held.0 & mask;
        if clear_held != 0 {
            for preg in PRegSet(clear_held).iter() {
                self.slots[preg.index()] = MIRROR_SLOT_NONE;
            }
            self.held.0 &= !mask;
        }
        let clear_held2 = self.held2.0 & mask;
        if clear_held2 != 0 {
            for preg in PRegSet(clear_held2).iter() {
                self.slots2[preg.index()] = MIRROR_SLOT_NONE;
            }
            self.held2.0 &= !mask;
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
        if let Some(cf) = self.cmp_flags {
            let hit = match cf {
                CmpFlags::Imm(r, _, _) => (mask & (1u64 << r.index())) != 0,
                CmpFlags::RR(a, b, _) => (mask & ((1u64 << a.index()) | (1u64 << b.index()))) != 0,
            };
            if hit {
                self.cmp_flags = None;
            }
        }
        if let Some((sreg, _)) = self.setcc_flags
            && (mask & (1u64 << sreg.index())) != 0
        {
            self.setcc_flags = None;
        }
        let mut i = 0usize;
        while i < self.slot_stores_len as usize {
            if (mask & (1u64 << self.slot_stores[i].2.index())) != 0 {
                self.slot_stores_len -= 1;
                self.slot_stores[i] = self.slot_stores[self.slot_stores_len as usize];
            } else {
                i += 1;
            }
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
        for preg in self.held2.iter() {
            if self.slots2[preg.index()] == slot {
                self.slots2[preg.index()] = MIRROR_SLOT_NONE;
                self.held2 = PRegSet(self.held2.0 & !(1u64 << preg.index()));
            }
        }
    }

    fn holder(&self, slot: u32, class: RegClass) -> Option<PReg> {
        self.held
            .iter()
            .find(|preg| self.slots[preg.index()] == slot && preg.class() == class)
            .or_else(|| {
                self.held2
                    .iter()
                    .find(|preg| self.slots2[preg.index()] == slot && preg.class() == class)
            })
    }

    fn after_inst(&mut self, inst: &MInst, keeps_defs: bool) {
        if keeps_defs {
            return;
        }
        match *inst {
            MInst::Jmp { .. }
            | MInst::Jcc { .. }
            | MInst::JumpTable { .. }
            | MInst::TailCall { .. }
            | MInst::Ret { .. }
            | MInst::Trap
            | MInst::Unreachable => {}
            MInst::Store {
                width,
                src: Reg::Physical(s),
                dst: Amode::Slot { slot, offset },
            } => {
                self.record_slot_store(slot, offset, s, StoreKind::Gpr(width));
            }
            MInst::FloatStore {
                precision,
                src: Reg::Physical(s),
                dst: Amode::Slot { slot, offset },
            } => {
                self.record_slot_store(slot, offset, s, StoreKind::Float(precision));
            }
            MInst::VectorStore {
                src: Reg::Physical(s),
                dst: Amode::Slot { slot, offset },
            } => {
                self.record_slot_store(slot, offset, s, StoreKind::Vec128);
            }
            MInst::StoreImm {
                width,
                dst: Amode::Slot { slot, offset },
                ..
            } => {
                self.evict_slot_store_range(slot, offset, StoreKind::Gpr(width).bytes());
            }
            MInst::Store { .. } | MInst::StoreImm { .. } | MInst::FloatStore { .. } | MInst::VectorStore { .. } | MInst::Mfence => {
                self.clear_slot_stores();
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
                    self.cmp_flags = None;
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
                let was_zero = self.zeroed.contains(d);
                self.forget(d);
                if was_zero {
                    self.zext8.insert(d);
                    self.zext16.insert(d);
                    self.zext32.insert(d);
                }
                self.setcc_flags = Some((d, cond));
            }
            MInst::Lea32 { dst: Reg::Physical(d), .. } => {
                self.forget(d);
                self.zext32.insert(d);
            }
            MInst::Rorx {
                width,
                dst: Reg::Physical(d),
                ..
            }
            | MInst::RorxMem {
                width,
                dst: Reg::Physical(d),
                ..
            } => {
                self.forget(d);
                if width == Width::W32 {
                    self.zext32.insert(d);
                }
            }
            MInst::Mulx {
                width,
                dst_hi: Reg::Physical(dh),
                dst_lo: Reg::Physical(dl),
                ..
            }
            | MInst::MulxMem {
                width,
                dst_hi: Reg::Physical(dh),
                dst_lo: Reg::Physical(dl),
                ..
            } => {
                self.forget(dh);
                self.forget(dl);
                if width == Width::W32 {
                    self.zext32.insert(dh);
                    self.zext32.insert(dl);
                }
            }
            MInst::Adcx {
                width,
                dst: Reg::Physical(d),
                ..
            }
            | MInst::AdcxMem {
                width,
                dst: Reg::Physical(d),
                ..
            }
            | MInst::Adox {
                width,
                dst: Reg::Physical(d),
                ..
            }
            | MInst::AdoxMem {
                width,
                dst: Reg::Physical(d),
                ..
            } => {
                self.forget(d);
                if width == Width::W32 {
                    self.zext32.insert(d);
                }
                self.flags = None;
                self.cmp_flags = None;
                self.setcc_flags = None;
            }
            MInst::ImulMem {
                width,
                dst: Reg::Physical(d),
                ..
            }
            | MInst::ImulMemImm {
                width,
                dst: Reg::Physical(d),
                ..
            } => {
                self.forget(d);
                if width == Width::W32 {
                    self.zext32.insert(d);
                }
                self.flags = None;
                self.cmp_flags = None;
                self.setcc_flags = None;
            }
            MInst::AluMemImm { .. } | MInst::AluMemReg { .. } => {
                self.clear_slot_stores();
                self.flags = None;
                self.cmp_flags = None;
                self.setcc_flags = None;
            }
            MInst::Lea {
                dst: Reg::Physical(d),
                src: Amode::Label { label, addend },
            } => {
                self.forget(d);
                self.set_sym(d, label.0, addend, 2);
            }
            MInst::Lea { dst: Reg::Physical(d), .. }
            | MInst::FloatLoad { dst: Reg::Physical(d), .. }
            | MInst::VectorLoad { dst: Reg::Physical(d), .. }
            | MInst::CvtIntToFloat { dst: Reg::Physical(d), .. }
            | MInst::CvtFloatToFloat { dst: Reg::Physical(d), .. }
            | MInst::FloatRound { dst: Reg::Physical(d), .. }
            | MInst::RoundScalarVec { dst: Reg::Physical(d), .. }
            | MInst::RoundPacked { dst: Reg::Physical(d), .. }
            | MInst::CvtPackedFloatToInt { dst: Reg::Physical(d), .. }
            | MInst::VexVarShift { dst: Reg::Physical(d), .. }
            | MInst::VexFma { dst: Reg::Physical(d), .. }
            | MInst::VexFmaMem { dst: Reg::Physical(d), .. }
            | MInst::VexLoadDquYmm { dst: Reg::Physical(d), .. }
            | MInst::VexMovYmm { dst: Reg::Physical(d), .. }
            | MInst::VexMovToXmm { dst: Reg::Physical(d), .. }
            | MInst::VexBroadcast { dst: Reg::Physical(d), .. }
            | MInst::VexBroadcastI128 { dst: Reg::Physical(d), .. }
            | MInst::VexInsertI128 { dst: Reg::Physical(d), .. }
            | MInst::VexExtractI128 { dst: Reg::Physical(d), .. }
            | MInst::VexPackedRR { dst: Reg::Physical(d), .. }
            | MInst::VexPackedRM { dst: Reg::Physical(d), .. }
            | MInst::VexPackedImmRR { dst: Reg::Physical(d), .. }
            | MInst::VexPackedImmRM { dst: Reg::Physical(d), .. }
            | MInst::VexShuffleImm { dst: Reg::Physical(d), .. }
            | MInst::VexShuffleImmRM { dst: Reg::Physical(d), .. }
            | MInst::VexShiftImm { dst: Reg::Physical(d), .. }
            | MInst::VexPblendvb { dst: Reg::Physical(d), .. }
            | MInst::VexOnesYmm { dst: Reg::Physical(d) }
            | MInst::EvexLoadZmm { dst: Reg::Physical(d), .. }
            | MInst::EvexMovZmm { dst: Reg::Physical(d), .. }
            | MInst::EvexMovXmm { dst: Reg::Physical(d), .. }
            | MInst::EvexMovqLoad { dst: Reg::Physical(d), .. }
            | MInst::EvexMovqToXmm { dst: Reg::Physical(d), .. }
            | MInst::EvexBroadcastI32x4 { dst: Reg::Physical(d), .. }
            | MInst::EvexBroadcastQFromGpr { dst: Reg::Physical(d), .. }
            | MInst::EvexExtractI64x4 { dst: Reg::Physical(d), .. }
            | MInst::EvexInsertI64x4 { dst: Reg::Physical(d), .. }
            | MInst::EvexPackedRR { dst: Reg::Physical(d), .. }
            | MInst::EvexPackedRM { dst: Reg::Physical(d), .. }
            | MInst::EvexRotateImm { dst: Reg::Physical(d), .. }
            | MInst::EvexShiftImm { dst: Reg::Physical(d), .. }
            | MInst::EvexShuffleImm { dst: Reg::Physical(d), .. }
            | MInst::EvexAlignD { dst: Reg::Physical(d), .. }
            | MInst::EvexShufpd { dst: Reg::Physical(d), .. }
            | MInst::EvexFma { dst: Reg::Physical(d), .. }
            | MInst::EvexFmaMem { dst: Reg::Physical(d), .. }
            | MInst::EvexTernlog { dst: Reg::Physical(d), .. }
            | MInst::EvexTernlogMem { dst: Reg::Physical(d), .. }
            | MInst::EvexCmpMaskToGpr { dst: Reg::Physical(d), .. }
            | MInst::EvexCmpMaskMemToGpr { dst: Reg::Physical(d), .. }
            | MInst::EvexCmpImmToGpr { dst: Reg::Physical(d), .. }
            | MInst::EvexCmpImmMemToGpr { dst: Reg::Physical(d), .. }
            | MInst::EvexIfma { dst: Reg::Physical(d), .. }
            | MInst::EvexIfmaMem { dst: Reg::Physical(d), .. }
            | MInst::MovToXmm { dst: Reg::Physical(d), .. }
            | MInst::Sse { dst: Reg::Physical(d), .. }
            | MInst::SseMem { dst: Reg::Physical(d), .. }
            | MInst::Logic { dst: Reg::Physical(d), .. }
            | MInst::CmpScalar { dst: Reg::Physical(d), .. }
            | MInst::Packed { dst: Reg::Physical(d), .. }
            | MInst::PackedImm { dst: Reg::Physical(d), .. }
            | MInst::PackedShiftImm { dst: Reg::Physical(d), .. }
            | MInst::Pinsrw { dst: Reg::Physical(d), .. }
            | MInst::Pinsr { dst: Reg::Physical(d), .. }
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
            MInst::CmovMem {
                width,
                dst: Reg::Physical(d),
                ..
            } => {
                self.forget(d);
                if width == Width::W32 {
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
            | MInst::VexMovFromXmm {
                width,
                dst: Reg::Physical(d),
                ..
            }
            | MInst::CvtFloatToInt {
                width,
                dst: Reg::Physical(d),
                ..
            }
            | MInst::CvtFloatToIntRound {
                width,
                dst: Reg::Physical(d),
                ..
            } => {
                self.forget(d);
                if width == Width::W32 {
                    self.zext32.insert(d);
                }
            }
            MInst::EvexMovqFromXmm { dst: Reg::Physical(d), .. } => {
                self.forget(d);
            }
            MInst::Pextrw { dst: Reg::Physical(d), .. } | MInst::Movmsk { dst: Reg::Physical(d), .. } => {
                self.forget(d);
                self.zext16.insert(d);
                self.zext32.insert(d);
            }
            MInst::VexMovmsk {
                wide,
                dst: Reg::Physical(d),
                ..
            } => {
                self.forget(d);
                if !wide {
                    self.zext16.insert(d);
                }
                self.zext32.insert(d);
            }
            MInst::VexPtest { .. } => {
                self.flags = None;
                self.cmp_flags = None;
                self.setcc_flags = None;
            }
            MInst::Pextr {
                width,
                dst: Reg::Physical(d),
                ..
            } => {
                self.forget(d);
                match width {
                    Width::W8 => {
                        self.zext8.insert(d);
                        self.zext16.insert(d);
                        self.zext32.insert(d);
                    }
                    Width::W32 => {
                        self.zext32.insert(d);
                    }
                    _ => {}
                }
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
                    self.cmp_flags = Some(CmpFlags::RR(d, s, width));
                } else {
                    let sub_alias = if op == AluOp::Sub && d != s && self.aliased.contains(d) {
                        let a = self.alias[d.index()];
                        if a != MIRROR_ALIAS_NONE {
                            Some(PReg::from_index(a as usize))
                        } else {
                            None
                        }
                    } else {
                        None
                    };
                    self.cmp_flags = None;
                    let wide = matches!(width, Width::W32 | Width::W64);
                    let keep_z8 = wide
                        && ((op == AluOp::And && (self.zext8.contains(d) || self.zext8.contains(s)))
                            || (matches!(op, AluOp::Or | AluOp::Xor) && self.zext8.contains(d) && self.zext8.contains(s)));
                    let keep_z16 = wide
                        && ((op == AluOp::And && (self.zext16.contains(d) || self.zext16.contains(s)))
                            || (matches!(op, AluOp::Or | AluOp::Xor) && self.zext16.contains(d) && self.zext16.contains(s)));
                    let keep_z32 = width == Width::W32
                        || (width == Width::W64
                            && ((op == AluOp::And && (self.zext32.contains(d) || self.zext32.contains(s)))
                                || (matches!(op, AluOp::Or | AluOp::Xor) && self.zext32.contains(d) && self.zext32.contains(s))));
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
                    self.cmp_flags = sub_alias.and_then(|orig| (orig != d).then_some(CmpFlags::RR(orig, s, width)));
                }
            }
            MInst::AluMem {
                op,
                width,
                dst: Reg::Physical(d),
                ..
            } => {
                self.setcc_flags = None;
                self.cmp_flags = None;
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
                    if imm == 0 {
                        self.flags = Some((d, width, true));
                        self.cmp_flags = None;
                    } else {
                        self.flags = None;
                        self.cmp_flags = Some(CmpFlags::Imm(d, width, imm));
                    }
                } else {
                    self.cmp_flags = None;
                    let wide = matches!(width, Width::W32 | Width::W64);
                    let prev_z8 = wide
                        && self.zext8.contains(d)
                        && (op == AluOp::And || (matches!(op, AluOp::Or | AluOp::Xor) && (0..=0xff).contains(&imm)));
                    let prev_z16 = wide
                        && self.zext16.contains(d)
                        && (op == AluOp::And || (matches!(op, AluOp::Or | AluOp::Xor) && (0..=0xffff).contains(&imm)));
                    let prev_z32 = width == Width::W64
                        && self.zext32.contains(d)
                        && (op == AluOp::And || (matches!(op, AluOp::Or | AluOp::Xor) && imm >= 0));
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
                self.cmp_flags = None;
                self.flags = if l == r { Some((l, width, true)) } else { None };
            }
            MInst::BitImm {
                width,
                dst: Reg::Physical(d),
                ..
            } => {
                self.forget(d);
                if width == Width::W32 {
                    self.zext32.insert(d);
                }
                self.flags = None;
                self.cmp_flags = None;
                self.setcc_flags = None;
            }
            MInst::TestImm { .. }
            | MInst::TestMemImm { .. }
            | MInst::BtImm { .. }
            | MInst::Bt { .. }
            | MInst::CmpMemImm { .. }
            | MInst::Ucomi { .. }
            | MInst::UcomiMem { .. }
            | MInst::Std
            | MInst::Cld => {
                self.flags = None;
                self.cmp_flags = None;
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
                    self.cmp_flags = None;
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
                    self.cmp_flags = None;
                    self.setcc_flags = None;
                } else {
                    self.flags = None;
                    self.cmp_flags = None;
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
            | MInst::Andn {
                width,
                dst: Reg::Physical(d),
                ..
            }
            | MInst::AndnMem {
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
                self.cmp_flags = None;
                self.setcc_flags = None;
            }
            MInst::Call { clobbers, defs, .. } => {
                self.clear_slot_stores();
                self.flags = None;
                self.cmp_flags = None;
                self.setcc_flags = None;
                self.forget_mask(clobbers.0 | defs.0);
            }
            MInst::TlsGetAddr { clobbers, .. } => {
                self.clear_slot_stores();
                self.flags = None;
                self.cmp_flags = None;
                self.setcc_flags = None;
                self.forget_mask(clobbers.0 | (1u64 << crate::minst::gpr_preg(Gpr::Rax).index()));
            }
            MInst::PrefetchT0 { .. } => {}
            _ => {
                self.flags = None;
                self.cmp_flags = None;
                self.setcc_flags = None;
                self.clear_slot_stores();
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
    dup_chain: Vec<([u32; 4], u8)>,
    loop_heads: Vec<bool>,
    loop_depth: Vec<u16>,
    loop_header: Vec<u32>,
    loop_succs: Vec<[u32; 2]>,
    loop_succ_len: Vec<u8>,
    loop_preds_start: Vec<u32>,
    loop_preds: Vec<u32>,
    loop_state: Vec<u8>,
    loop_stack: Vec<(u32, u32)>,
    loop_backedges: Vec<(u32, u32)>,
    loop_best_size: Vec<usize>,
    loop_seen: Vec<u32>,
    loop_bfs: Vec<u32>,
    hdr_blocks_start: Vec<u32>,
    hdr_blocks: Vec<u32>,
    hdr_cursor: Vec<u32>,
    wide_slot: Vec<bool>,
    slot_order: Vec<usize>,
    has_call: Vec<bool>,
    reaches_loop: Vec<bool>,
    loop_queue: Vec<u32>,
    ymm_dirty_in: Vec<bool>,
    ymm_dirty_out: Vec<bool>,
    ymm_gen: Vec<bool>,
    ymm_kill: Vec<bool>,
    ymm_hoist_ret: Vec<bool>,
    ymm_succs: Vec<u32>,
    slot_weights: Vec<u32>,
    spill_weights: Vec<u32>,
    frame_items: Vec<(u32, u32, u32, u32, bool)>,
    stack_accesses: Vec<(i32, bool)>,
    slot_accesses: Vec<(u32, i32, bool)>,
    pub calls: Vec<(u32, u32, u32)>,
    pub has_32b_align: bool,
    pinned: Vec<bool>,
    edit_starts: Vec<u32>,
    dedup_hashes: Vec<u64>,
    dedup_merged: Vec<bool>,
    dedup_table: Vec<(u64, u32)>,
    tm_prefilter: Vec<(u64, u32)>,
    rem_preds: Vec<u32>,
    ready_stack: Vec<u32>,
    tm_groups: Vec<(u64, u32)>,
    tm_inst_ranges: Vec<(u32, u32)>,
    tm_insts: Vec<(u64, u32)>,
    tm_tail_jump: Vec<(u32, u32)>,
    tm_labels: Vec<(u32, u32, u32)>,
    tm_label_starts: Vec<u32>,
    pub stencil: bool,
    pub fold_spills: bool,
    pub fast: bool,
    pub xmm_spills: Vec<u8>,
    elide_forwarded: bool,
    mirrors: Mirrors,
    block_liveness: BlockLiveness,
}

#[derive(Default)]
struct BlockLiveness {
    base: u32,
    end: u32,
    computed: bool,
    gprs: Vec<u16>,
    flags: Vec<u8>,
}

const FL_DEAD: u8 = 1;
const FL_NO_CF: u8 = 2;

#[inline(always)]
fn preg_set_gpr_mask(set: nanorust_codegen::PRegSet) -> u16 {
    (set.0 & 0xffff) as u16
}

impl BlockLiveness {
    #[inline]
    fn reset(&mut self, start: u32, end: u32) {
        self.base = start;
        self.end = end;
        self.computed = false;
    }

    #[inline]
    fn ensure_computed(&mut self, insts: &[MInst], allocation: &Allocation) {
        if !self.computed {
            self.compute(insts, allocation, self.base, self.end);
        }
    }

    fn compute(&mut self, insts: &[MInst], allocation: &Allocation, start: u32, end: u32) {
        self.base = start;
        self.end = end;
        self.computed = true;
        let len = end.saturating_sub(start) as usize;
        self.gprs.clear();
        self.flags.clear();
        if len == 0 {
            return;
        }
        self.gprs.resize(len, 0xffff);
        self.flags.resize(len, 0);
        let mut live_gpr = 0xffffu16;
        let mut fl_dead = false;
        let mut fl_no_cf = false;
        let mut edit_end = allocation.edits.partition_point(|e| e.inst < end);
        let mut idx = len;
        while idx > 0 {
            idx -= 1;
            let i = start + idx as u32;
            self.gprs[idx] = live_gpr;
            self.flags[idx] = (u8::from(fl_dead) * FL_DEAD) | (u8::from(fl_no_cf) * FL_NO_CF);
            let mut edit_start = edit_end;
            while edit_start > 0 && allocation.edits[edit_start - 1].inst == i {
                edit_start -= 1;
            }
            let ie = &allocation.edits[edit_start..edit_end];
            for e in ie.iter().rev() {
                if !e.after {
                    continue;
                }
                if let Location::Reg(p) = e.to
                    && p.class() == RegClass::Int
                {
                    live_gpr &= !(1u16 << p.index());
                }
                if let Location::Reg(p) = e.from
                    && p.class() == RegClass::Int
                {
                    live_gpr |= 1u16 << p.index();
                }
            }
            let remat_dead = allocation.is_remat_dead(i);
            if !remat_dead {
                match insts[i as usize] {
                    MInst::Ret { uses } => {
                        live_gpr = preg_set_gpr_mask(uses);
                    }
                    MInst::TailCall { target, uses } => {
                        live_gpr = preg_set_gpr_mask(uses);
                        if let CallTarget::Reg(_) = target {
                            let pregs = allocation.inst_pregs(i);
                            if !pregs.is_empty() && pregs[0].class() == RegClass::Int {
                                live_gpr |= 1u16 << pregs[0].index();
                            }
                        }
                    }
                    MInst::Trap | MInst::Unreachable => {
                        live_gpr = 0;
                    }
                    MInst::Jmp { .. } | MInst::Jcc { .. } | MInst::JumpTable { .. } => {
                        live_gpr = 0xffff;
                    }
                    MInst::Call {
                        target, uses, clobbers, ..
                    } => {
                        live_gpr &= !preg_set_gpr_mask(clobbers);
                        live_gpr |= preg_set_gpr_mask(uses);
                        if let CallTarget::Reg(_) = target {
                            let pregs = allocation.inst_pregs(i);
                            if !pregs.is_empty() && pregs[0].class() == RegClass::Int {
                                live_gpr |= 1u16 << pregs[0].index();
                            }
                        }
                    }
                    _ => {
                        let (used, defined) = insts[i as usize].gpr_use_def(allocation.inst_pregs(i));
                        live_gpr = (live_gpr & !defined) | used;
                    }
                }
            }
            let mut b_to = 0u16;
            let mut b_from = 0u16;
            for e in ie {
                if e.after {
                    continue;
                }
                if let Location::Reg(p) = e.to
                    && p.class() == RegClass::Int
                {
                    b_to |= 1u16 << p.index();
                }
                if let Location::Reg(p) = e.from
                    && p.class() == RegClass::Int
                {
                    b_from |= 1u16 << p.index();
                }
            }
            live_gpr = (live_gpr & !b_to) | b_from;
            if !remat_dead {
                match insts[i as usize] {
                    MInst::Jcc { cond, .. } => {
                        fl_dead = false;
                        fl_no_cf = !cond_reads_cf(cond);
                    }
                    MInst::Setcc { cond, .. } | MInst::Cmov { cond, .. } | MInst::CmovMem { cond, .. } => {
                        fl_dead = false;
                        if cond_reads_cf(cond) {
                            fl_no_cf = false;
                        }
                    }
                    MInst::Adcx { .. }
                    | MInst::AdcxMem { .. }
                    | MInst::Adox { .. }
                    | MInst::AdoxMem { .. }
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
                    } => {
                        fl_dead = false;
                        fl_no_cf = false;
                    }
                    MInst::AluMemImm {
                        op: AluOp::Adc | AluOp::Sbb,
                        ..
                    }
                    | MInst::AluMemReg {
                        op: AluOp::Adc | AluOp::Sbb,
                        ..
                    } => {
                        fl_dead = false;
                        fl_no_cf = false;
                    }
                    MInst::Test { .. }
                    | MInst::Alu { .. }
                    | MInst::AluImm { .. }
                    | MInst::AluMem { .. }
                    | MInst::AluMemImm { .. }
                    | MInst::AluMemReg { .. }
                    | MInst::ImulMem { .. }
                    | MInst::ImulMemImm { .. }
                    | MInst::CmpMemImm { .. }
                    | MInst::TestImm { .. }
                    | MInst::TestMemImm { .. }
                    | MInst::BtImm { .. }
                    | MInst::Bt { .. }
                    | MInst::BitImm { .. }
                    | MInst::Shift { .. }
                    | MInst::ShiftCl { .. }
                    | MInst::DoubleShift { .. }
                    | MInst::DoubleShiftCl { .. }
                    | MInst::Unary { .. }
                    | MInst::MulDiv { .. }
                    | MInst::Imul { .. }
                    | MInst::ImulImm { .. }
                    | MInst::BitScan { .. }
                    | MInst::Andn { .. }
                    | MInst::AndnMem { .. }
                    | MInst::LockXadd { .. }
                    | MInst::LockCmpxchg { .. }
                    | MInst::LockAlu { .. }
                    | MInst::LockCmpxchg16b { .. }
                    | MInst::Ucomi { .. }
                    | MInst::UcomiMem { .. }
                    | MInst::VexPtest { .. }
                    | MInst::Call { .. }
                    | MInst::TailCall { .. }
                    | MInst::Ret { .. }
                    | MInst::Jmp { .. }
                    | MInst::Trap
                    | MInst::Unreachable
                    | MInst::JumpTable { .. }
                    | MInst::TlsGetAddr { .. } => {
                        fl_dead = true;
                        fl_no_cf = true;
                    }
                    _ => {}
                }
            }
            edit_end = edit_start;
        }
    }

    #[inline]
    fn gpr_dead_after(&mut self, inst: u32, insts: &[MInst], allocation: &Allocation, edit_cursor: usize, p: PReg) -> bool {
        if inst < self.base || inst >= self.end {
            return false;
        }
        if self.end - self.base < 12 {
            return reg_dead_after(insts, allocation, inst + 1, self.end, p, edit_cursor);
        }
        self.ensure_computed(insts, allocation);
        (self.gprs[(inst - self.base) as usize] & (1u16 << p.index())) == 0
    }

    #[inline]
    fn flags_dead_after(&mut self, inst: u32, insts: &[MInst], allocation: &Allocation, def_reg: PReg) -> bool {
        if inst < self.base || inst >= self.end {
            return false;
        }
        if self.end - self.base < 12 {
            return flags_dead_after(insts, allocation, inst + 1, self.end, def_reg);
        }
        self.ensure_computed(insts, allocation);
        if (self.flags[(inst - self.base) as usize] & FL_DEAD) == 0 {
            return false;
        }
        let next = inst + 1;
        !(next < self.end
            && !allocation.is_remat_dead(next)
            && matches!(insts[next as usize], MInst::Test { .. })
            && allocation.inst_pregs(next) == [def_reg, def_reg])
    }

    #[inline]
    fn flags_no_cf_after(&mut self, inst: u32, insts: &[MInst], allocation: &Allocation) -> bool {
        if inst < self.base || inst >= self.end {
            return false;
        }
        if self.end - self.base < 12 {
            return flags_no_cf_after(insts, inst + 1, self.end);
        }
        self.ensure_computed(insts, allocation);
        (self.flags[(inst - self.base) as usize] & FL_NO_CF) != 0
    }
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
            referenced[forward[*target as usize] as usize] = true;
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
                referenced[forward[successor as usize] as usize] = true;
                many[successor as usize] = true;
                many[forward[successor as usize] as usize] = true;
            }
        }
    }
    for index in 0..count {
        if !plain[index] || (index > 0 && forward[index] as usize != index) {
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
    for index in 0..count {
        if s.duplicate[index] == BLOCK_NONE {
            continue;
        }
        let (chain, len) = if index < s.dup_chain.len() && s.dup_chain[index].1 > 0 {
            s.dup_chain[index]
        } else {
            ([s.duplicate[index], BLOCK_NONE, BLOCK_NONE, BLOCK_NONE], 1)
        };
        for &db in &chain[..len as usize] {
            for edge in func.block_edges(db) {
                let t = edge.block as usize;
                many[t] = true;
                many[forward[t] as usize] = true;
            }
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

fn duplicable_simple_inst(inst: &MInst) -> bool {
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
}

fn duplicable_block_prefix(func: &MachFunction<MInst>, allocation: &Allocation, block: u32) -> bool {
    let blk = func.blocks[block as usize];
    if blk.insts_end <= blk.insts_start {
        return false;
    }
    let last = blk.insts_end - 1;
    if !func.insts[blk.insts_start as usize..last as usize]
        .iter()
        .all(duplicable_simple_inst)
    {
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

fn duplicable(func: &MachFunction<MInst>, allocation: &Allocation, block: u32) -> bool {
    let blk = func.blocks[block as usize];
    if blk.insts_end <= blk.insts_start || blk.insts_end - blk.insts_start > TAIL_DUPLICATE_INSTS_MAX {
        return false;
    }
    let last = blk.insts_end - 1;
    if !matches!(func.insts[last as usize], MInst::Jcc { .. }) {
        return false;
    }
    duplicable_block_prefix(func, allocation, block)
}

fn find_threaded_dispatch_rec(
    func: &MachFunction<MInst>,
    allocation: &Allocation,
    s: &EmitScratch,
    cur: u32,
    chain: &mut [u32; 4],
    len: usize,
    total_insts: u32,
) -> Option<u8> {
    if len >= THREADED_DUPLICATE_BLOCKS_MAX || chain[..len].contains(&cur) || s.cold[cur as usize] {
        return None;
    }
    let blk = func.blocks[cur as usize];
    if blk.insts_end <= blk.insts_start {
        return None;
    }
    let n = blk.insts_end - blk.insts_start;
    if total_insts + n > THREADED_DUPLICATE_INSTS_MAX || !duplicable_block_prefix(func, allocation, cur) {
        return None;
    }
    chain[len] = cur;
    let next_len = len + 1;
    let next_insts = total_insts + n;
    match func.insts[blk.insts_end as usize - 1] {
        MInst::JumpTable { .. } => Some(next_len as u8),
        MInst::Jmp { target } => {
            let t = s.forward[target as usize];
            find_threaded_dispatch_rec(func, allocation, s, t, chain, next_len, next_insts)
        }
        MInst::Jcc { taken, not_taken, .. } => {
            let t = s.forward[taken as usize];
            let f = s.forward[not_taken as usize];
            if t == f {
                return None;
            }
            let (first, second) = if s.cold[t as usize] && !s.cold[f as usize] {
                (f, t)
            } else {
                (t, f)
            };
            if let Some(res) = find_threaded_dispatch_rec(func, allocation, s, first, chain, next_len, next_insts) {
                return Some(res);
            }
            find_threaded_dispatch_rec(func, allocation, s, second, chain, next_len, next_insts)
        }
        _ => None,
    }
}

fn tail_duplicates(func: &MachFunction<MInst>, allocation: &Allocation, s: &mut EmitScratch) {
    let mut duplicate = std::mem::take(&mut s.duplicate);
    let mut dup_chain = std::mem::take(&mut s.dup_chain);
    refill(&mut duplicate, func.blocks.len(), BLOCK_NONE);
    refill(&mut dup_chain, func.blocks.len(), ([BLOCK_NONE; 4], 0));
    if !s.stencil {
        let mut arm_counts = vec![0u32; func.blocks.len()];
        for (at, &block) in s.order.iter().enumerate() {
            let end = func.blocks[block as usize].insts_end;
            let MInst::Jmp { target } = func.insts[end as usize - 1] else {
                continue;
            };
            if s.cold[block as usize] {
                continue;
            }
            let target = s.forward[target as usize];
            if target == block || s.order.get(at + 1) == Some(&target) {
                continue;
            }
            let target_is_jt = {
                let tb = func.blocks[target as usize];
                tb.insts_end > tb.insts_start && matches!(func.insts[tb.insts_end as usize - 1], MInst::JumpTable { .. })
            };
            if (s.loop_heads[target as usize] || target_is_jt) && arm_counts[target as usize] < THREADED_DUPLICATE_ARMS_MAX {
                let mut chain = [BLOCK_NONE; 4];
                if let Some(len) = find_threaded_dispatch_rec(func, allocation, s, target, &mut chain, 0, 0)
                    && !chain[..len as usize].contains(&block)
                {
                    dup_chain[block as usize] = (chain, len);
                    duplicate[block as usize] = chain[0];
                    arm_counts[target as usize] += 1;
                    continue;
                }
            }
            if s.loop_heads[target as usize] && duplicable(func, allocation, target) {
                duplicate[block as usize] = target;
            }
        }
    }
    s.duplicate = duplicate;
    s.dup_chain = dup_chain;
}

struct Code<'a> {
    func: &'a MachFunction<MInst>,
    allocation: &'a Allocation,
    forward: &'a [u32],
    order: &'a [u32],
    position: &'a [u32],
    cold: &'a [bool],
    dup_chain: &'a [([u32; 4], u8)],
    fold_spills: bool,
}

fn find_jcc_edge_counter_store(code: &Code, cur_pos: u32, jcc_inst: u32, reg: PReg, slot: u32) -> Option<(u32, Cond)> {
    let MInst::Jcc { cond, taken, not_taken } = code.func.insts[jcc_inst as usize] else {
        return None;
    };
    if taken == not_taken {
        return None;
    }
    let edits = &code.allocation.edits;
    let cur_blk = code.order[cur_pos as usize];
    let has_single_pred = |target: u32| -> bool {
        let mut preds = 0u32;
        for blk in &code.func.blocks {
            if blk.insts_end <= blk.insts_start {
                continue;
            }
            match code.func.insts[(blk.insts_end - 1) as usize] {
                MInst::Jmp { target: t } if t == target => preds += 1,
                MInst::Jcc {
                    taken: t, not_taken: f, ..
                } => {
                    if t == target {
                        preds += 1;
                    }
                    if f == target {
                        preds += 1;
                    }
                }
                MInst::JumpTable { .. } => return false,
                _ => {}
            }
            if preds > 1 {
                return false;
            }
        }
        preds == 1
    };
    let check_candidate = |edge_blk: u32, exit_blk: u32| -> Option<u32> {
        let eb = code.func.blocks[edge_blk as usize];
        if eb.insts_end != eb.insts_start + 1 {
            return None;
        }
        if code.forward[edge_blk as usize] != edge_blk || code.position[edge_blk as usize] <= cur_pos {
            return None;
        }
        let edge_inst = eb.insts_start;
        if !matches!(code.func.insts[edge_inst as usize], MInst::Jmp { .. }) {
            return None;
        }
        if !has_single_pred(edge_blk) {
            return None;
        }
        let e_start = edits.partition_point(|e| e.inst < edge_inst);
        let mut e_end = e_start;
        while e_end < edits.len() && edits[e_end].inst == edge_inst {
            e_end += 1;
        }
        let mut store_idx = None;
        for (idx, e) in edits[e_start..e_end].iter().enumerate() {
            if e.after {
                continue;
            }
            if e.class == RegClass::Int && e.from == Location::Reg(reg) && e.to == Location::Slot(slot) {
                store_idx = Some(idx);
                break;
            }
            if e.from == Location::Reg(reg) || e.to == Location::Reg(reg) || e.from == Location::Slot(slot) || e.to == Location::Slot(slot)
            {
                return None;
            }
        }
        let s_idx = store_idx?;
        for e in &edits[(e_start + s_idx + 1)..e_end] {
            if e.from == Location::Reg(reg) {
                return None;
            }
            if e.to == Location::Reg(reg) {
                break;
            }
        }
        let exit_b = code.func.blocks[exit_blk as usize];
        let mut reg_dead_in_exit = false;
        let reg_bit = 1u16 << reg.index();
        'scan_exit: for bi in exit_b.insts_start..exit_b.insts_end {
            let bs = edits.partition_point(|e| e.inst < bi);
            let mut be = bs;
            while be < edits.len() && edits[be].inst == bi {
                be += 1;
            }
            for e in &edits[bs..be] {
                if !e.after {
                    if e.from == Location::Reg(reg) {
                        return None;
                    }
                    if e.to == Location::Reg(reg) {
                        reg_dead_in_exit = true;
                        break 'scan_exit;
                    }
                }
            }
            let raw = code.func.insts[bi as usize];
            match raw {
                MInst::Ret { uses } => {
                    if uses.contains(reg) {
                        return None;
                    }
                    reg_dead_in_exit = true;
                    break 'scan_exit;
                }
                MInst::Jmp { .. } | MInst::Jcc { .. } | MInst::JumpTable { .. } | MInst::Call { .. } | MInst::TailCall { .. } => {
                    break 'scan_exit;
                }
                _ => {
                    let (used, defined) = raw.gpr_use_def(code.allocation.inst_pregs(bi));
                    if (used & reg_bit) != 0 {
                        return None;
                    }
                    if (defined & reg_bit) != 0 {
                        reg_dead_in_exit = true;
                        break 'scan_exit;
                    }
                }
            }
            for e in &edits[bs..be] {
                if e.after {
                    if e.from == Location::Reg(reg) {
                        return None;
                    }
                    if e.to == Location::Reg(reg) {
                        reg_dead_in_exit = true;
                        break 'scan_exit;
                    }
                }
            }
        }
        if !reg_dead_in_exit {
            return None;
        }
        let n_blks = code.func.blocks.len();
        let mut visited = vec![false; n_blks];
        let mut stack = vec![exit_blk];
        visited[exit_blk as usize] = true;
        while let Some(b) = stack.pop() {
            if b == cur_blk || b == edge_blk {
                return None;
            }
            let blk = code.func.blocks[b as usize];
            let bs = edits.partition_point(|e| e.inst < blk.insts_start);
            let mut k = bs;
            while k < edits.len() && edits[k].inst < blk.insts_end {
                if edits[k].from == Location::Slot(slot) {
                    return None;
                }
                k += 1;
            }
            if blk.insts_end > blk.insts_start {
                match code.func.insts[(blk.insts_end - 1) as usize] {
                    MInst::Jmp { target } => {
                        if !visited[target as usize] {
                            visited[target as usize] = true;
                            stack.push(target);
                        }
                    }
                    MInst::Jcc {
                        taken: t, not_taken: f, ..
                    } => {
                        if !visited[t as usize] {
                            visited[t as usize] = true;
                            stack.push(t);
                        }
                        if !visited[f as usize] {
                            visited[f as usize] = true;
                            stack.push(f);
                        }
                    }
                    MInst::JumpTable { .. } => return None,
                    _ => {}
                }
            }
        }
        Some(edge_inst)
    };
    if let Some(ei) = check_candidate(not_taken, taken) {
        return Some((ei, cond));
    }
    if let Some(ei) = check_candidate(taken, not_taken) {
        return Some((ei, cond));
    }
    None
}

fn flags_dead_after(insts: &[MInst], allocation: &Allocation, start: u32, end: u32, def_reg: PReg) -> bool {
    let mut i = start;
    while i < end {
        if allocation.is_remat_dead(i) {
            i += 1;
            continue;
        }
        match insts[i as usize] {
            MInst::Jcc { .. }
            | MInst::Setcc { .. }
            | MInst::Cmov { .. }
            | MInst::CmovMem { .. }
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
            | MInst::AluMemImm { .. }
            | MInst::AluMemReg { .. }
            | MInst::ImulMem { .. }
            | MInst::ImulMemImm { .. }
            | MInst::CmpMemImm { .. }
            | MInst::TestImm { .. }
            | MInst::TestMemImm { .. }
            | MInst::BtImm { .. }
            | MInst::Bt { .. }
            | MInst::BitImm { .. }
            | MInst::Shift { .. }
            | MInst::ShiftCl { .. }
            | MInst::DoubleShift { .. }
            | MInst::DoubleShiftCl { .. }
            | MInst::Unary { .. }
            | MInst::MulDiv { .. }
            | MInst::Imul { .. }
            | MInst::ImulImm { .. }
            | MInst::BitScan { .. }
            | MInst::Andn { .. }
            | MInst::AndnMem { .. }
            | MInst::LockXadd { .. }
            | MInst::LockCmpxchg { .. }
            | MInst::LockAlu { .. }
            | MInst::LockCmpxchg16b { .. }
            | MInst::Ucomi { .. }
            | MInst::UcomiMem { .. }
            | MInst::Call { .. }
            | MInst::TailCall { .. }
            | MInst::Ret { .. }
            | MInst::Jmp { .. }
            | MInst::Trap
            | MInst::Unreachable
            | MInst::JumpTable { .. }
            | MInst::TlsGetAddr { .. } => return true,
            _ => i += 1,
        }
    }
    false
}

fn cond_reads_cf(cond: Cond) -> bool {
    matches!(cond, Cond::B | Cond::Ae | Cond::Be | Cond::A | Cond::P | Cond::Np)
}

fn flags_no_cf_after(insts: &[MInst], start: u32, end: u32) -> bool {
    let mut i = start;
    while i < end {
        match insts[i as usize] {
            MInst::Jcc { cond, .. } => return !cond_reads_cf(cond),
            MInst::Setcc { cond, .. } | MInst::Cmov { cond, .. } | MInst::CmovMem { cond, .. } => {
                if cond_reads_cf(cond) {
                    return false;
                }
                i += 1;
            }
            MInst::Adcx { .. }
            | MInst::AdcxMem { .. }
            | MInst::Adox { .. }
            | MInst::AdoxMem { .. }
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
            }
            | MInst::AluMemImm {
                op: AluOp::Adc | AluOp::Sbb,
                ..
            }
            | MInst::AluMemReg {
                op: AluOp::Adc | AluOp::Sbb,
                ..
            } => return false,
            MInst::Alu { .. }
            | MInst::AluImm { .. }
            | MInst::AluMem { .. }
            | MInst::AluMemImm { .. }
            | MInst::AluMemReg { .. }
            | MInst::CmpMemImm { .. }
            | MInst::TestMemImm { .. }
            | MInst::BtImm { .. }
            | MInst::Bt { .. }
            | MInst::BitImm { .. }
            | MInst::Test { .. }
            | MInst::TestImm { .. }
            | MInst::Shift { .. }
            | MInst::ShiftCl { .. }
            | MInst::DoubleShift { .. }
            | MInst::DoubleShiftCl { .. }
            | MInst::Unary { .. }
            | MInst::MulDiv { .. }
            | MInst::Imul { .. }
            | MInst::ImulImm { .. }
            | MInst::ImulMem { .. }
            | MInst::ImulMemImm { .. }
            | MInst::BitScan { .. }
            | MInst::Andn { .. }
            | MInst::AndnMem { .. }
            | MInst::LockXadd { .. }
            | MInst::LockCmpxchg { .. }
            | MInst::LockAlu { .. }
            | MInst::LockCmpxchg16b { .. }
            | MInst::Ucomi { .. }
            | MInst::UcomiMem { .. }
            | MInst::Call { .. }
            | MInst::TailCall { .. }
            | MInst::Ret { .. }
            | MInst::Jmp { .. }
            | MInst::Trap
            | MInst::Unreachable
            | MInst::JumpTable { .. }
            | MInst::TlsGetAddr { .. } => return true,
            _ => i += 1,
        }
    }
    false
}

fn reg_dead_after(insts: &[MInst], allocation: &Allocation, start: u32, end: u32, preg: PReg, mut edit_idx: usize) -> bool {
    while edit_idx < allocation.edits.len() && allocation.edits[edit_idx].inst < start {
        edit_idx += 1;
    }
    let mut i = start;
    while i < end {
        let mut before_overwrites = false;
        while edit_idx < allocation.edits.len() && allocation.edits[edit_idx].inst == i && !allocation.edits[edit_idx].after {
            let edit = allocation.edits[edit_idx];
            if edit.from == Location::Reg(preg) {
                return false;
            }
            if edit.to == Location::Reg(preg) {
                before_overwrites = true;
            }
            edit_idx += 1;
        }
        if before_overwrites {
            return true;
        }
        if !allocation.is_remat_dead(i) {
            match insts[i as usize] {
                MInst::Ret { uses } => return !uses.contains(preg),
                MInst::TailCall { target, uses } => {
                    if let CallTarget::Reg(_) = target {
                        let pregs = allocation.inst_pregs(i);
                        if !pregs.is_empty() && pregs[0] == preg {
                            return false;
                        }
                    }
                    return !uses.contains(preg);
                }
                MInst::Trap | MInst::Unreachable => return true,
                MInst::Jmp { .. } | MInst::Jcc { .. } | MInst::JumpTable { .. } => return false,
                MInst::Call {
                    target, uses, clobbers, ..
                } => {
                    if let CallTarget::Reg(_) = target {
                        let pregs = allocation.inst_pregs(i);
                        if !pregs.is_empty() && pregs[0] == preg {
                            return false;
                        }
                    }
                    if uses.contains(preg) {
                        return false;
                    }
                    if clobbers.contains(preg) {
                        return true;
                    }
                }
                _ => {
                    let pregs = allocation.inst_pregs(i);
                    let mut cursor = 0usize;
                    let mut used = false;
                    let mut defined = false;
                    let mut copy = insts[i as usize];
                    copy.visit(&mut |_, role| {
                        let p = pregs[cursor];
                        cursor += 1;
                        if p == preg {
                            match role {
                                nanorust_codegen::OperandKind::Use | nanorust_codegen::OperandKind::Mod => used = true,
                                nanorust_codegen::OperandKind::Def => defined = true,
                            }
                        }
                    });
                    if used {
                        return false;
                    }
                    if defined {
                        return true;
                    }
                }
            }
        }
        while edit_idx < allocation.edits.len() && allocation.edits[edit_idx].inst == i {
            let edit = allocation.edits[edit_idx];
            if edit.from == Location::Reg(preg) {
                return false;
            }
            if edit.to == Location::Reg(preg) {
                return true;
            }
            edit_idx += 1;
        }
        i += 1;
    }
    false
}

fn inst_reg_effect(insts: &[MInst], allocation: &Allocation, i: u32, preg: PReg) -> Option<bool> {
    if allocation.is_remat_dead(i) {
        return None;
    }
    match insts[i as usize] {
        MInst::Ret { uses } => Some(!uses.contains(preg)),
        MInst::TailCall { target, uses } => {
            if let CallTarget::Reg(_) = target {
                let pregs = allocation.inst_pregs(i);
                if !pregs.is_empty() && pregs[0] == preg {
                    return Some(false);
                }
            }
            Some(!uses.contains(preg))
        }
        MInst::Trap | MInst::Unreachable => Some(true),
        MInst::Jmp { .. } | MInst::Jcc { .. } | MInst::JumpTable { .. } => Some(false),
        MInst::Call {
            target, uses, clobbers, ..
        } => {
            if let CallTarget::Reg(_) = target {
                let pregs = allocation.inst_pregs(i);
                if !pregs.is_empty() && pregs[0] == preg {
                    return Some(false);
                }
            }
            if uses.contains(preg) {
                return Some(false);
            }
            if clobbers.contains(preg) {
                return Some(true);
            }
            None
        }
        _ => {
            let pregs = allocation.inst_pregs(i);
            let mut cursor = 0usize;
            let mut used = false;
            let mut defined = false;
            let mut copy = insts[i as usize];
            copy.visit(&mut |_, role| {
                let p = pregs[cursor];
                cursor += 1;
                if p == preg {
                    match role {
                        nanorust_codegen::OperandKind::Use | nanorust_codegen::OperandKind::Mod => used = true,
                        nanorust_codegen::OperandKind::Def => defined = true,
                    }
                }
            });
            if used {
                Some(false)
            } else if defined {
                Some(true)
            } else {
                None
            }
        }
    }
}

struct EditScan<'a> {
    insts: &'a [MInst],
    allocation: &'a Allocation,
    inst: u32,
    end: u32,
    inst_edits: &'a [nanorust_codegen::Edit],
    next_edit_cursor: usize,
}

fn reg_dead_at_before_edit(scan: &EditScan<'_>, preg: PReg, after_idx: usize) -> bool {
    for edit in &scan.inst_edits[after_idx..] {
        if edit.after {
            continue;
        }
        if edit.from == Location::Reg(preg) {
            return false;
        }
        if edit.to == Location::Reg(preg) {
            return true;
        }
    }
    if let Some(dead) = inst_reg_effect(scan.insts, scan.allocation, scan.inst, preg) {
        return dead;
    }
    for edit in scan.inst_edits {
        if !edit.after {
            continue;
        }
        if edit.from == Location::Reg(preg) {
            return false;
        }
        if edit.to == Location::Reg(preg) {
            return true;
        }
    }
    reg_dead_after(scan.insts, scan.allocation, scan.inst + 1, scan.end, preg, scan.next_edit_cursor)
}

const SCRATCH_GPRS: [Gpr; 9] = [
    Gpr::Rax,
    Gpr::Rcx,
    Gpr::Rdx,
    Gpr::Rsi,
    Gpr::Rdi,
    Gpr::R8,
    Gpr::R9,
    Gpr::R10,
    Gpr::R11,
];

fn find_dead_scratch_before(class: RegClass, scan: &EditScan<'_>, after_idx: usize, anchor_mask: u16) -> Option<PReg> {
    match class {
        RegClass::Int => {
            for gpr in SCRATCH_GPRS {
                if (anchor_mask & (1u16 << gpr.number())) != 0 {
                    continue;
                }
                let preg = crate::minst::gpr_preg(gpr);
                if reg_dead_at_before_edit(scan, preg, after_idx) {
                    return Some(preg);
                }
            }
            None
        }
        RegClass::Float => {
            for idx in 0..8u8 {
                let preg = PReg::new(RegClass::Float, idx);
                if reg_dead_at_before_edit(scan, preg, after_idx) {
                    return Some(preg);
                }
            }
            None
        }
    }
}

fn pure_def_gpr(inst: &MInst) -> Option<PReg> {
    match *inst {
        MInst::Load { dst: Reg::Physical(p), .. }
        | MInst::MovImm { dst: Reg::Physical(p), .. }
        | MInst::Lea { dst: Reg::Physical(p), .. }
        | MInst::Lea32 { dst: Reg::Physical(p), .. }
        | MInst::Extend { dst: Reg::Physical(p), .. }
        | MInst::Setcc { dst: Reg::Physical(p), .. }
        | MInst::ImulImm { dst: Reg::Physical(p), .. }
        | MInst::BitScan { dst: Reg::Physical(p), .. }
        | MInst::Andn { dst: Reg::Physical(p), .. }
        | MInst::AndnMem { dst: Reg::Physical(p), .. }
        | MInst::Rorx { dst: Reg::Physical(p), .. }
        | MInst::RorxMem { dst: Reg::Physical(p), .. } => Some(p),
        _ => None,
    }
}

fn rewrite_pure_def_gpr(inst: &mut MInst, new_dst: PReg) {
    let reg = Reg::Physical(new_dst);
    match inst {
        MInst::Load { dst, .. }
        | MInst::MovImm { dst, .. }
        | MInst::Lea { dst, .. }
        | MInst::Lea32 { dst, .. }
        | MInst::Extend { dst, .. }
        | MInst::Setcc { dst, .. }
        | MInst::ImulImm { dst, .. }
        | MInst::BitScan { dst, .. }
        | MInst::Andn { dst, .. }
        | MInst::AndnMem { dst, .. }
        | MInst::Rorx { dst, .. }
        | MInst::RorxMem { dst, .. } => *dst = reg,
        _ => unreachable!(),
    }
}

#[allow(clippy::too_many_arguments)]
fn can_elide_copy_store(
    code: &Code,
    allocation: &Allocation,
    inst: u32,
    seg_end: u32,
    copied: u32,
    edit_cursor: usize,
    class: RegClass,
    src_p: PReg,
    slot: u32,
) -> bool {
    if is_remat_slot(slot).is_some() || inst + 1 >= seg_end || copied != BLOCK_NONE || allocation.is_remat_dead(inst + 1) {
        return false;
    }
    let next_ok = match code.func.insts[inst as usize + 1] {
        MInst::Alu { op, .. } | MInst::AluImm { op, .. } => op != AluOp::Cmp,
        MInst::Cmov { .. }
        | MInst::Shift { .. }
        | MInst::ShiftCl { .. }
        | MInst::Unary { .. }
        | MInst::Imul { .. }
        | MInst::BitImm { .. }
        | MInst::Sse { .. }
        | MInst::Packed { .. }
        | MInst::PackedShiftImm { .. }
        | MInst::Pinsrw { .. }
        | MInst::Pinsr { .. } => true,
        _ => false,
    };
    if !next_ok || edit_cursor >= allocation.edits.len() || allocation.edits[edit_cursor].inst != inst + 1 {
        return false;
    }
    let mut next_end = edit_cursor;
    while next_end < allocation.edits.len() && allocation.edits[next_end].inst == inst + 1 {
        next_end += 1;
    }
    let next_edits = &allocation.edits[edit_cursor..next_end];
    let mut use_idx = None;
    for (ni, ne) in next_edits.iter().enumerate() {
        if ne.after {
            continue;
        }
        if ne.from == Location::Slot(slot) {
            if use_idx.is_some() || !matches!(ne.to, Location::Reg(_)) || ne.class != class {
                return false;
            }
            use_idx = Some(ni);
        } else if ne.to == Location::Slot(slot) || (use_idx.is_none() && ne.to == Location::Reg(src_p)) {
            return false;
        }
    }
    use_idx.is_some()
        && next_edits
            .iter()
            .any(|ne| ne.after && ne.class == class && ne.to == Location::Slot(slot))
}

fn upcoming_setcc_dst(
    code: &Code,
    allocation: &Allocation,
    edit_cursor: usize,
    inst: u32,
    seg_end: u32,
    cmp_phys: &MInst,
    mirrors: &Mirrors,
) -> Option<PReg> {
    let mut ec = edit_cursor;
    while ec < allocation.edits.len() && allocation.edits[ec].inst < inst + 1 {
        ec += 1;
    }
    let limit = (inst + 5).min(seg_end);
    let mut k = inst + 1;
    while k < limit {
        if ec < allocation.edits.len() && allocation.edits[ec].inst == k {
            return None;
        }
        let mut pk = code.func.insts[k as usize];
        pk.instantiate(allocation.inst_pregs(k));
        if let MInst::Setcc {
            dst: Reg::Physical(sd), ..
        } = pk
        {
            if mirrors.zeroed.contains(sd) {
                return None;
            }
            let mut touches = false;
            let mut check = *cmp_phys;
            check.visit(&mut |r, _| {
                if *r == Reg::Physical(sd) {
                    touches = true;
                }
            });
            if touches {
                return None;
            }
            for mid in (inst + 1)..k {
                let mut pm = code.func.insts[mid as usize];
                pm.instantiate(allocation.inst_pregs(mid));
                pm.visit(&mut |r, _| {
                    if *r == Reg::Physical(sd) {
                        touches = true;
                    }
                });
                if touches {
                    return None;
                }
            }
            return Some(sd);
        }
        if !pk.preserves_flags() || matches!(pk, MInst::Jcc { .. } | MInst::Cmov { .. } | MInst::CmovMem { .. }) {
            return None;
        }
        k += 1;
    }
    None
}

#[allow(clippy::too_many_arguments)]
fn emit_insts(
    emitter: &mut Emitter,
    code: &Code,
    cur_pos: u32,
    copied: u32,
    insts: (u32, u32),
    next_block: Option<u32>,
    mirrors: &mut Mirrors,
    tail_labels: &[(u32, u32, u32)],
    tail_jump: Option<(u32, u32)>,
    live: &mut BlockLiveness,
) {
    let keeps_defs = armed(Canary::X86MirrorKeepsDefs);
    let dup_fallthrough = armed(Canary::X86TailDuplicateFallthrough);
    let allocation = code.allocation;
    let mut edit_cursor = if allocation.edits.is_empty() {
        0
    } else {
        allocation.edits.partition_point(|edit| edit.inst < insts.0)
    };
    let mut override_jcc: Option<Cond> = None;
    let mut pending_copy_slot: Option<(u32, RegClass, PReg)> = None;
    let mut elided_slot: Option<u32> = None;
    let mut tail_idx = 0usize;
    let loop_end = tail_jump.map_or(insts.1, |(split, _)| split);
    live.reset(insts.0, loop_end);
    let mut next_anchor_scan: u32 = 0;
    let mut inst = insts.0;
    while inst < loop_end {
        while tail_idx < tail_labels.len() && tail_labels[tail_idx].1 == inst {
            mirrors.clear();
            override_jcc = None;
            pending_copy_slot = None;
            elided_slot = None;
            if emitter.tm_ymm_dirty {
                emitter.ymm_dirty = true;
            }
            emitter.encoder.bind(Label(tail_labels[tail_idx].2));
            tail_idx += 1;
        }
        let pending_copy = pending_copy_slot.take();
        let prev_elided = elided_slot.take();
        let eff_from = |from: Location| -> Location {
            match pending_copy {
                Some((ps, _, pr)) if from == Location::Slot(ps) => Location::Reg(pr),
                _ => from,
            }
        };
        let seg_end = if tail_idx < tail_labels.len() {
            tail_labels[tail_idx].1.min(loop_end)
        } else {
            loop_end
        };
        let edit_first = edit_cursor;
        while edit_cursor < allocation.edits.len() && allocation.edits[edit_cursor].inst == inst {
            edit_cursor += 1;
        }
        let inst_edits = &allocation.edits[edit_first..edit_cursor];
        let raw_inst = code.func.insts[inst as usize];
        emitter.flags_live = inst_reads_flags(&raw_inst)
            || (!inst_kills_flags(&raw_inst) && !live.flags_dead_after(inst, &code.func.insts, allocation, PReg::new(RegClass::Int, 0)));
        if allocation.is_remat_dead(inst) {
            for edit in inst_edits.iter().filter(|edit| !edit.after) {
                emitter.edit_move(edit.class, edit.from, edit.to, mirrors);
            }
            emitter.flags_live = !live.flags_dead_after(inst, &code.func.insts, allocation, PReg::new(RegClass::Int, 0));
            for edit in inst_edits.iter().filter(|edit| edit.after) {
                emitter.edit_move(edit.class, edit.from, edit.to, mirrors);
            }
            inst += 1;
            continue;
        }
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
            let same_slot_rmw = if before_count == 1
                && after_count == 1
                && let Some(be) = single_before
                && let Some(ae) = single_after
            {
                matches!(be.from, Location::Slot(s) if is_remat_slot(s).is_none() && emitter.xmm_spill(s).is_none())
                    && be.from == ae.to
                    && be.to == ae.from
                    && matches!(
                        code.func.insts[inst as usize],
                        MInst::Alu {
                            dst: Reg::Virtual(_),
                            src: Reg::Virtual(_),
                            ..
                        } | MInst::AluImm { dst: Reg::Virtual(_), .. }
                    )
            } else {
                false
            };
            let mut fold_before_idx = None;
            if !same_slot_rmw
                && before_count >= 1
                && matches!(
                    code.func.insts[inst as usize],
                    MInst::Alu { src: Reg::Virtual(_), .. }
                        | MInst::AluImm {
                            op: AluOp::Cmp,
                            dst: Reg::Virtual(_),
                            ..
                        }
                        | MInst::Test {
                            left: Reg::Virtual(_),
                            right: Reg::Virtual(_),
                            ..
                        }
                        | MInst::TestImm { left: Reg::Virtual(_), .. }
                        | MInst::Cmov { src: Reg::Virtual(_), .. }
                        | MInst::Imul { src: Reg::Virtual(_), .. }
                        | MInst::ImulImm {
                            dst: Reg::Virtual(_),
                            src: Reg::Virtual(_),
                            ..
                        }
                        | MInst::Andn {
                            dst: Reg::Virtual(_),
                            src1: Reg::Virtual(_),
                            src2: Reg::Virtual(_),
                            ..
                        }
                        | MInst::Rorx {
                            dst: Reg::Virtual(_),
                            src: Reg::Virtual(_),
                            ..
                        }
                        | MInst::Mulx {
                            dst_hi: Reg::Virtual(_),
                            dst_lo: Reg::Virtual(_),
                            src: Reg::Virtual(_),
                            ..
                        }
                        | MInst::Adcx {
                            dst: Reg::Virtual(_),
                            src: Reg::Virtual(_),
                            ..
                        }
                        | MInst::Adox {
                            dst: Reg::Virtual(_),
                            src: Reg::Virtual(_),
                            ..
                        }
                        | MInst::Extend {
                            dst: Reg::Virtual(_),
                            src: Reg::Virtual(_),
                            ..
                        }
                        | MInst::Sse {
                            dst: Reg::Virtual(_),
                            src: Reg::Virtual(_),
                            ..
                        }
                        | MInst::Packed {
                            dst: Reg::Virtual(_),
                            src: Reg::Virtual(_),
                            ..
                        }
                        | MInst::PackedImm {
                            dst: Reg::Virtual(_),
                            src: Reg::Virtual(_),
                            ..
                        }
                        | MInst::Ucomi {
                            left: Reg::Virtual(_),
                            right: Reg::Virtual(_),
                            ..
                        }
                )
            {
                for idx in (0..inst_edits.len()).rev() {
                    let edit = inst_edits[idx];
                    if edit.after {
                        continue;
                    }
                    if let (Location::Slot(slot), Location::Reg(reg)) = (edit.from, edit.to)
                        && is_remat_slot(slot).is_none()
                        && emitter.xmm_spill(slot).is_none()
                        && !matches!(pending_copy, Some((ps, _, _)) if ps == slot)
                    {
                        let clobbered = inst_edits[idx + 1..].iter().any(|later| {
                            !later.after
                                && (later.from == Location::Reg(reg) || later.to == Location::Reg(reg) || later.to == Location::Slot(slot))
                        });
                        let overwritten_by_def = match code.func.insts[inst as usize] {
                            MInst::ImulImm { .. }
                            | MInst::Extend { .. }
                            | MInst::Rorx { .. }
                            | MInst::PackedImm {
                                op:
                                    crate::packed::PackedImmOp::Pshufd
                                    | crate::packed::PackedImmOp::Pshuflw
                                    | crate::packed::PackedImmOp::Pshufhw,
                                ..
                            } => allocation.inst_pregs(inst)[1] == reg,
                            MInst::Andn { .. } => allocation.inst_pregs(inst)[2] == reg,
                            MInst::Mulx { .. } => {
                                let p = allocation.inst_pregs(inst);
                                p[2] == reg || p[3] == reg
                            }
                            _ => false,
                        };
                        let read_by_after = !overwritten_by_def && inst_edits.iter().any(|e| e.after && e.from == Location::Reg(reg));
                        if !clobbered
                            && !read_by_after
                            && (overwritten_by_def
                                || if reg.class() == RegClass::Int {
                                    live.gpr_dead_after(inst, &code.func.insts, allocation, edit_cursor, reg)
                                } else {
                                    reg_dead_after(&code.func.insts, allocation, inst + 1, seg_end, reg, edit_cursor)
                                })
                        {
                            fold_before_idx = Some((idx, edit.class, slot, reg));
                            break;
                        }
                    }
                }
            }
            let emit_other_before = |emitter: &mut Emitter, mirrors: &mut Mirrors, skip_idx: usize| {
                for (idx, edit) in inst_edits.iter().enumerate() {
                    if !edit.after && idx != skip_idx {
                        emitter.edit_move(edit.class, eff_from(edit.from), edit.to, mirrors);
                    }
                }
            };
            let mut folded_done = false;
            if let Some((fidx, fclass, fslot, freg)) = fold_before_idx {
                match code.func.insts[inst as usize] {
                    MInst::Alu {
                        op,
                        width,
                        src: Reg::Virtual(_),
                        ..
                    } if fclass == RegClass::Int => {
                        let pregs = allocation.inst_pregs(inst);
                        if pregs[1] == freg && pregs[0] != freg {
                            emit_other_before(emitter, mirrors, fidx);
                            if let Some(holder) = mirrors.holder(fslot, RegClass::Int) {
                                emitter.put(Inst::AluRR {
                                    op,
                                    width,
                                    dst: preg_gpr(pregs[0]),
                                    src: preg_gpr(holder),
                                });
                            } else {
                                let src = emitter.spill_mem_mirrored(fslot, 0, mirrors);
                                emitter.put(Inst::AluRM {
                                    op,
                                    width,
                                    dst: preg_gpr(pregs[0]),
                                    src,
                                });
                            }
                            if op != AluOp::Cmp {
                                mirrors.forget(pregs[0]);
                                if width == Width::W32 {
                                    mirrors.zext32.insert(pregs[0]);
                                }
                            }
                            mirrors.flags = None;
                            mirrors.cmp_flags = None;
                            mirrors.setcc_flags = None;
                            folded_done = true;
                        } else if op == AluOp::Cmp && pregs[0] == freg && pregs[1] != freg {
                            emit_other_before(emitter, mirrors, fidx);
                            if let Some(holder) = mirrors.holder(fslot, RegClass::Int) {
                                emitter.put(Inst::AluRR {
                                    op: AluOp::Cmp,
                                    width,
                                    dst: preg_gpr(holder),
                                    src: preg_gpr(pregs[1]),
                                });
                            } else {
                                let dst = emitter.spill_mem_mirrored(fslot, 0, mirrors);
                                emitter.put(Inst::AluMR {
                                    op: AluOp::Cmp,
                                    width,
                                    dst,
                                    src: preg_gpr(pregs[1]),
                                });
                            }
                            mirrors.flags = None;
                            mirrors.cmp_flags = None;
                            mirrors.setcc_flags = None;
                            folded_done = true;
                        }
                    }
                    MInst::AluImm {
                        op: AluOp::Cmp,
                        width,
                        dst: Reg::Virtual(_),
                        imm,
                    } if fclass == RegClass::Int => {
                        let pregs = allocation.inst_pregs(inst);
                        if pregs[0] == freg {
                            emit_other_before(emitter, mirrors, fidx);
                            if let Some(holder) = mirrors.holder(fslot, RegClass::Int) {
                                if imm == 0 {
                                    emitter.put(Inst::TestRR {
                                        width,
                                        dst: preg_gpr(holder),
                                        src: preg_gpr(holder),
                                    });
                                } else {
                                    emitter.put(Inst::AluRI {
                                        op: AluOp::Cmp,
                                        width,
                                        dst: preg_gpr(holder),
                                        imm,
                                    });
                                }
                            } else {
                                let dst = emitter.spill_mem_mirrored(fslot, 0, mirrors);
                                emitter.put(Inst::AluMI {
                                    op: AluOp::Cmp,
                                    width,
                                    dst,
                                    imm,
                                });
                            }
                            mirrors.flags = None;
                            mirrors.cmp_flags = None;
                            mirrors.setcc_flags = None;
                            folded_done = true;
                        }
                    }
                    MInst::Test {
                        width,
                        left: Reg::Virtual(_),
                        right: Reg::Virtual(_),
                    } if fclass == RegClass::Int => {
                        let pregs = allocation.inst_pregs(inst);
                        if pregs[0] == freg && pregs[1] == freg {
                            emit_other_before(emitter, mirrors, fidx);
                            if let Some(holder) = mirrors.holder(fslot, RegClass::Int) {
                                emitter.put(Inst::TestRR {
                                    width,
                                    dst: preg_gpr(holder),
                                    src: preg_gpr(holder),
                                });
                            } else {
                                let dst = emitter.spill_mem_mirrored(fslot, 0, mirrors);
                                emitter.put(Inst::AluMI {
                                    op: AluOp::Cmp,
                                    width,
                                    dst,
                                    imm: 0,
                                });
                            }
                            mirrors.flags = None;
                            mirrors.cmp_flags = None;
                            mirrors.setcc_flags = None;
                            folded_done = true;
                        } else if pregs[0] == freg || pregs[1] == freg {
                            let other = if pregs[0] == freg { pregs[1] } else { pregs[0] };
                            emit_other_before(emitter, mirrors, fidx);
                            if let Some(holder) = mirrors.holder(fslot, RegClass::Int) {
                                emitter.put(Inst::TestRR {
                                    width,
                                    dst: preg_gpr(holder),
                                    src: preg_gpr(other),
                                });
                            } else {
                                let dst = emitter.spill_mem_mirrored(fslot, 0, mirrors);
                                emitter.put(Inst::TestMR {
                                    width,
                                    dst,
                                    src: preg_gpr(other),
                                });
                            }
                            mirrors.flags = None;
                            mirrors.cmp_flags = None;
                            mirrors.setcc_flags = None;
                            folded_done = true;
                        }
                    }
                    MInst::TestImm {
                        width,
                        left: Reg::Virtual(_),
                        imm,
                    } if fclass == RegClass::Int => {
                        let pregs = allocation.inst_pregs(inst);
                        if pregs[0] == freg {
                            emit_other_before(emitter, mirrors, fidx);
                            let twidth = if width != Width::W8 && (0..=0x7f).contains(&imm) {
                                Width::W8
                            } else if width == Width::W64 && imm >= 0 {
                                Width::W32
                            } else {
                                width
                            };
                            if let Some(holder) = mirrors.holder(fslot, RegClass::Int) {
                                emitter.put(Inst::TestRI {
                                    width: twidth,
                                    dst: preg_gpr(holder),
                                    imm,
                                });
                            } else {
                                let dst = emitter.spill_mem_mirrored(fslot, 0, mirrors);
                                emitter.put(Inst::TestMI { width: twidth, dst, imm });
                            }
                            mirrors.flags = None;
                            mirrors.cmp_flags = None;
                            mirrors.setcc_flags = None;
                            folded_done = true;
                        }
                    }
                    MInst::Andn {
                        width,
                        dst: Reg::Virtual(_),
                        src1: Reg::Virtual(_),
                        src2: Reg::Virtual(_),
                    } if fclass == RegClass::Int => {
                        let pregs = allocation.inst_pregs(inst);
                        if pregs[1] == freg && pregs[0] != freg {
                            emit_other_before(emitter, mirrors, fidx);
                            if let Some(holder) = mirrors.holder(fslot, RegClass::Int) {
                                emitter.put(Inst::AndnRR {
                                    width,
                                    dst: preg_gpr(pregs[2]),
                                    src1: preg_gpr(pregs[0]),
                                    src2: preg_gpr(holder),
                                });
                            } else {
                                let src2 = emitter.spill_mem_mirrored(fslot, 0, mirrors);
                                emitter.put(Inst::AndnRM {
                                    width,
                                    dst: preg_gpr(pregs[2]),
                                    src1: preg_gpr(pregs[0]),
                                    src2,
                                });
                            }
                            mirrors.forget(pregs[2]);
                            if width == Width::W32 {
                                mirrors.zext32.insert(pregs[2]);
                            }
                            mirrors.flags = None;
                            mirrors.cmp_flags = None;
                            mirrors.setcc_flags = None;
                            folded_done = true;
                        }
                    }
                    MInst::Rorx {
                        width,
                        dst: Reg::Virtual(_),
                        src: Reg::Virtual(_),
                        amount,
                    } if fclass == RegClass::Int => {
                        let pregs = allocation.inst_pregs(inst);
                        if pregs[0] == freg {
                            emit_other_before(emitter, mirrors, fidx);
                            if let Some(holder) = mirrors.holder(fslot, RegClass::Int) {
                                emitter.put(Inst::RorxRI {
                                    width,
                                    dst: preg_gpr(pregs[1]),
                                    src: preg_gpr(holder),
                                    amount,
                                });
                            } else {
                                let src = emitter.spill_mem_mirrored(fslot, 0, mirrors);
                                emitter.put(Inst::RorxMI {
                                    width,
                                    dst: preg_gpr(pregs[1]),
                                    src,
                                    amount,
                                });
                            }
                            mirrors.forget(pregs[1]);
                            if width == Width::W32 {
                                mirrors.zext32.insert(pregs[1]);
                            }
                            folded_done = true;
                        }
                    }
                    MInst::Mulx {
                        width,
                        dst_hi: Reg::Virtual(_),
                        dst_lo: Reg::Virtual(_),
                        src: Reg::Virtual(_),
                    } if fclass == RegClass::Int => {
                        let pregs = allocation.inst_pregs(inst);
                        if pregs[1] == freg && pregs[0] != freg {
                            emit_other_before(emitter, mirrors, fidx);
                            if let Some(holder) = mirrors.holder(fslot, RegClass::Int) {
                                emitter.put(Inst::MulxRR {
                                    width,
                                    dst_hi: preg_gpr(pregs[2]),
                                    dst_lo: preg_gpr(pregs[3]),
                                    src: preg_gpr(holder),
                                });
                            } else {
                                let src = emitter.spill_mem_mirrored(fslot, 0, mirrors);
                                emitter.put(Inst::MulxRM {
                                    width,
                                    dst_hi: preg_gpr(pregs[2]),
                                    dst_lo: preg_gpr(pregs[3]),
                                    src,
                                });
                            }
                            mirrors.forget(pregs[2]);
                            mirrors.forget(pregs[3]);
                            if width == Width::W32 {
                                mirrors.zext32.insert(pregs[2]);
                                mirrors.zext32.insert(pregs[3]);
                            }
                            folded_done = true;
                        }
                    }
                    MInst::Adcx {
                        width,
                        dst: Reg::Virtual(_),
                        src: Reg::Virtual(_),
                    } if fclass == RegClass::Int => {
                        let pregs = allocation.inst_pregs(inst);
                        if pregs[1] == freg && pregs[0] != freg {
                            emit_other_before(emitter, mirrors, fidx);
                            if let Some(holder) = mirrors.holder(fslot, RegClass::Int) {
                                emitter.put(Inst::AdcxRR {
                                    width,
                                    dst: preg_gpr(pregs[0]),
                                    src: preg_gpr(holder),
                                });
                            } else {
                                let src = emitter.spill_mem_mirrored(fslot, 0, mirrors);
                                emitter.put(Inst::AdcxRM {
                                    width,
                                    dst: preg_gpr(pregs[0]),
                                    src,
                                });
                            }
                            mirrors.forget(pregs[0]);
                            if width == Width::W32 {
                                mirrors.zext32.insert(pregs[0]);
                            }
                            mirrors.flags = None;
                            mirrors.cmp_flags = None;
                            mirrors.setcc_flags = None;
                            folded_done = true;
                        }
                    }
                    MInst::Adox {
                        width,
                        dst: Reg::Virtual(_),
                        src: Reg::Virtual(_),
                    } if fclass == RegClass::Int => {
                        let pregs = allocation.inst_pregs(inst);
                        if pregs[1] == freg && pregs[0] != freg {
                            emit_other_before(emitter, mirrors, fidx);
                            if let Some(holder) = mirrors.holder(fslot, RegClass::Int) {
                                emitter.put(Inst::AdoxRR {
                                    width,
                                    dst: preg_gpr(pregs[0]),
                                    src: preg_gpr(holder),
                                });
                            } else {
                                let src = emitter.spill_mem_mirrored(fslot, 0, mirrors);
                                emitter.put(Inst::AdoxRM {
                                    width,
                                    dst: preg_gpr(pregs[0]),
                                    src,
                                });
                            }
                            mirrors.forget(pregs[0]);
                            if width == Width::W32 {
                                mirrors.zext32.insert(pregs[0]);
                            }
                            mirrors.flags = None;
                            mirrors.cmp_flags = None;
                            mirrors.setcc_flags = None;
                            folded_done = true;
                        }
                    }
                    MInst::Cmov {
                        cond,
                        width,
                        dst: Reg::Virtual(_),
                        src: Reg::Virtual(_),
                    } if fclass == RegClass::Int => {
                        let pregs = allocation.inst_pregs(inst);
                        if pregs[1] == freg && pregs[0] != freg {
                            emit_other_before(emitter, mirrors, fidx);
                            if let Some(holder) = mirrors.holder(fslot, RegClass::Int) {
                                emitter.put(Inst::CmovRR {
                                    cond,
                                    width,
                                    dst: preg_gpr(pregs[0]),
                                    src: preg_gpr(holder),
                                });
                            } else {
                                let src = emitter.spill_mem_mirrored(fslot, 0, mirrors);
                                emitter.put(Inst::CmovRM {
                                    cond,
                                    width,
                                    dst: preg_gpr(pregs[0]),
                                    src,
                                });
                            }
                            mirrors.forget(pregs[0]);
                            if width == Width::W32 {
                                mirrors.zext32.insert(pregs[0]);
                            }
                            folded_done = true;
                        }
                    }
                    MInst::Imul {
                        width,
                        src: Reg::Virtual(_),
                        ..
                    } if fclass == RegClass::Int => {
                        let pregs = allocation.inst_pregs(inst);
                        if pregs[1] == freg && pregs[0] != freg {
                            emit_other_before(emitter, mirrors, fidx);
                            if let Some(holder) = mirrors.holder(fslot, RegClass::Int) {
                                emitter.put(Inst::ImulRR {
                                    width,
                                    dst: preg_gpr(pregs[0]),
                                    src: preg_gpr(holder),
                                });
                            } else {
                                let src = emitter.spill_mem_mirrored(fslot, 0, mirrors);
                                emitter.put(Inst::ImulRM {
                                    width,
                                    dst: preg_gpr(pregs[0]),
                                    src,
                                });
                            }
                            mirrors.forget(pregs[0]);
                            if width == Width::W32 {
                                mirrors.zext32.insert(pregs[0]);
                            }
                            mirrors.flags = None;
                            mirrors.cmp_flags = None;
                            mirrors.setcc_flags = None;
                            folded_done = true;
                        }
                    }
                    MInst::ImulImm {
                        width,
                        dst: Reg::Virtual(_),
                        src: Reg::Virtual(_),
                        imm,
                    } if fclass == RegClass::Int => {
                        let pregs = allocation.inst_pregs(inst);
                        if pregs[0] == freg {
                            emit_other_before(emitter, mirrors, fidx);
                            if let Some(holder) = mirrors.holder(fslot, RegClass::Int) {
                                emitter.put(Inst::ImulRRI {
                                    width,
                                    dst: preg_gpr(pregs[1]),
                                    src: preg_gpr(holder),
                                    imm,
                                });
                            } else {
                                let src = emitter.spill_mem_mirrored(fslot, 0, mirrors);
                                emitter.put(Inst::ImulRMI {
                                    width,
                                    dst: preg_gpr(pregs[1]),
                                    src,
                                    imm,
                                });
                            }
                            mirrors.forget(pregs[1]);
                            if width == Width::W32 {
                                mirrors.zext32.insert(pregs[1]);
                            }
                            mirrors.flags = None;
                            mirrors.cmp_flags = None;
                            mirrors.setcc_flags = None;
                            folded_done = true;
                        }
                    }
                    MInst::Extend {
                        signed,
                        from,
                        to,
                        dst: Reg::Virtual(_),
                        src: Reg::Virtual(_),
                    } if fclass == RegClass::Int => {
                        let pregs = allocation.inst_pregs(inst);
                        if pregs[0] == freg {
                            emit_other_before(emitter, mirrors, fidx);
                            let dst_p = pregs[1];
                            let dst_g = preg_gpr(dst_p);
                            if let Some(holder) = mirrors.holder(fslot, RegClass::Int) {
                                let src_g = preg_gpr(holder);
                                match (signed, from) {
                                    (false, Width::W32) => {
                                        if dst_p != holder || !mirrors.zext32.contains(holder) {
                                            emitter.put(Inst::MovRR {
                                                width: Width::W32,
                                                dst: dst_g,
                                                src: src_g,
                                            });
                                        }
                                    }
                                    (false, Width::W8) => emitter.put(Inst::MovzxRR {
                                        from: ExtendFrom::W8,
                                        to: Width::W32,
                                        dst: dst_g,
                                        src: src_g,
                                    }),
                                    (false, Width::W16) => emitter.put(Inst::MovzxRR {
                                        from: ExtendFrom::W16,
                                        to: Width::W32,
                                        dst: dst_g,
                                        src: src_g,
                                    }),
                                    (true, Width::W8) => emitter.put(Inst::MovsxRR {
                                        from: ExtendFrom::W8,
                                        to: to.max(Width::W32),
                                        dst: dst_g,
                                        src: src_g,
                                    }),
                                    (true, Width::W16) => emitter.put(Inst::MovsxRR {
                                        from: ExtendFrom::W16,
                                        to: to.max(Width::W32),
                                        dst: dst_g,
                                        src: src_g,
                                    }),
                                    (true, Width::W32) => emitter.put(Inst::MovsxRR {
                                        from: ExtendFrom::W32,
                                        to: Width::W64,
                                        dst: dst_g,
                                        src: src_g,
                                    }),
                                    (_, Width::W64) => unreachable!("nothing extends from 64 bits"),
                                }
                            } else {
                                let src_mem = emitter.spill_mem_mirrored(fslot, 0, mirrors);
                                let emitted = match (signed, from) {
                                    (false, Width::W32) => Inst::Load {
                                        width: Width::W32,
                                        dst: dst_g,
                                        src: src_mem,
                                    },
                                    (false, Width::W8) => Inst::MovzxRM {
                                        from: ExtendFrom::W8,
                                        to: Width::W32,
                                        dst: dst_g,
                                        src: src_mem,
                                    },
                                    (false, Width::W16) => Inst::MovzxRM {
                                        from: ExtendFrom::W16,
                                        to: Width::W32,
                                        dst: dst_g,
                                        src: src_mem,
                                    },
                                    (true, Width::W8) => Inst::MovsxRM {
                                        from: ExtendFrom::W8,
                                        to: to.max(Width::W32),
                                        dst: dst_g,
                                        src: src_mem,
                                    },
                                    (true, Width::W16) => Inst::MovsxRM {
                                        from: ExtendFrom::W16,
                                        to: to.max(Width::W32),
                                        dst: dst_g,
                                        src: src_mem,
                                    },
                                    (true, Width::W32) => Inst::MovsxRM {
                                        from: ExtendFrom::W32,
                                        to: Width::W64,
                                        dst: dst_g,
                                        src: src_mem,
                                    },
                                    (_, Width::W64) => unreachable!("nothing extends from 64 bits"),
                                };
                                emitter.put(emitted);
                            }
                            mirrors.forget(dst_p);
                            if !signed {
                                match from {
                                    Width::W8 => {
                                        mirrors.zext8.insert(dst_p);
                                        mirrors.zext16.insert(dst_p);
                                        mirrors.zext32.insert(dst_p);
                                    }
                                    Width::W16 => {
                                        mirrors.zext16.insert(dst_p);
                                        mirrors.zext32.insert(dst_p);
                                    }
                                    Width::W32 => {
                                        mirrors.zext32.insert(dst_p);
                                    }
                                    Width::W64 => {}
                                }
                            }
                            folded_done = true;
                        }
                    }
                    MInst::Sse {
                        op,
                        precision,
                        dst: Reg::Virtual(_),
                        src: Reg::Virtual(_),
                    } if fclass == RegClass::Float => {
                        let pregs = allocation.inst_pregs(inst);
                        if pregs[1] == freg && pregs[0] != freg {
                            emit_other_before(emitter, mirrors, fidx);
                            if let Some(holder) = mirrors.holder(fslot, RegClass::Float) {
                                emitter.put(Inst::SseRR {
                                    op,
                                    precision,
                                    dst: preg_xmm(pregs[0]),
                                    src: preg_xmm(holder),
                                });
                            } else {
                                let src = emitter.spill_mem_mirrored(fslot, 0, mirrors);
                                emitter.put(Inst::SseRM {
                                    op,
                                    precision,
                                    dst: preg_xmm(pregs[0]),
                                    src,
                                });
                            }
                            mirrors.forget(pregs[0]);
                            folded_done = true;
                        }
                    }
                    MInst::Packed {
                        op,
                        dst: Reg::Virtual(_),
                        src: Reg::Virtual(_),
                    } if fclass == RegClass::Float => {
                        let pregs = allocation.inst_pregs(inst);
                        if pregs[1] == freg && pregs[0] != freg && (!op.implicit_xmm0() || freg != crate::minst::xmm_preg(0)) {
                            emit_other_before(emitter, mirrors, fidx);
                            if let Some(holder) = mirrors.holder(fslot, RegClass::Float) {
                                emitter.put(Inst::Packed {
                                    op,
                                    dst: preg_xmm(pregs[0]),
                                    src: preg_xmm(holder),
                                });
                            } else {
                                let src = emitter.spill_mem_mirrored(fslot, 0, mirrors);
                                emitter.put(Inst::PackedRM {
                                    op,
                                    dst: preg_xmm(pregs[0]),
                                    src,
                                });
                            }
                            mirrors.forget(pregs[0]);
                            folded_done = true;
                        }
                    }
                    MInst::PackedImm {
                        op,
                        dst: Reg::Virtual(_),
                        src: Reg::Virtual(_),
                        imm,
                    } if fclass == RegClass::Float => {
                        let pregs = allocation.inst_pregs(inst);
                        let is_def = matches!(
                            op,
                            crate::packed::PackedImmOp::Pshufd | crate::packed::PackedImmOp::Pshuflw | crate::packed::PackedImmOp::Pshufhw
                        );
                        if pregs[0] == freg && (is_def || pregs[1] != freg) {
                            emit_other_before(emitter, mirrors, fidx);
                            if let Some(holder) = mirrors.holder(fslot, RegClass::Float) {
                                emitter.put(Inst::PackedImm {
                                    op,
                                    dst: preg_xmm(pregs[1]),
                                    src: preg_xmm(holder),
                                    imm,
                                });
                            } else {
                                let src = emitter.spill_mem_mirrored(fslot, 0, mirrors);
                                emitter.put(Inst::PackedImmRM {
                                    op,
                                    dst: preg_xmm(pregs[1]),
                                    src,
                                    imm,
                                });
                            }
                            mirrors.forget(pregs[1]);
                            folded_done = true;
                        }
                    }
                    MInst::Ucomi {
                        precision,
                        left: Reg::Virtual(_),
                        right: Reg::Virtual(_),
                    } if fclass == RegClass::Float => {
                        let pregs = allocation.inst_pregs(inst);
                        if pregs[1] == freg && pregs[0] != freg {
                            emit_other_before(emitter, mirrors, fidx);
                            if let Some(holder) = mirrors.holder(fslot, RegClass::Float) {
                                emitter.put(Inst::Ucomi {
                                    precision,
                                    left: preg_xmm(pregs[0]),
                                    right: preg_xmm(holder),
                                });
                            } else {
                                let right = emitter.spill_mem_mirrored(fslot, 0, mirrors);
                                emitter.put(Inst::UcomiRM {
                                    precision,
                                    left: preg_xmm(pregs[0]),
                                    right,
                                });
                            }
                            mirrors.flags = None;
                            mirrors.cmp_flags = None;
                            mirrors.setcc_flags = None;
                            folded_done = true;
                        }
                    }
                    _ => {}
                }
            }
            if folded_done {
                for edit in inst_edits.iter().filter(|edit| edit.after) {
                    emitter.edit_move(edit.class, edit.from, edit.to, mirrors);
                }
                inst += 1;
                continue;
            }
            match code.func.insts[inst as usize] {
                MInst::Copy { class, dst, src } => {
                    let pregs = allocation.inst_pregs(inst);
                    let src_p = pregs[0];
                    let dst_p = pregs[1];
                    let dead_after = |live: &mut BlockLiveness, p: PReg| {
                        if p.class() == RegClass::Int {
                            live.gpr_dead_after(inst, &code.func.insts, allocation, edit_cursor, p)
                        } else {
                            reg_dead_after(&code.func.insts, allocation, inst + 1, seg_end, p, edit_cursor)
                        }
                    };
                    if before_count == 0
                        && after_count == 1
                        && matches!(dst, Reg::Virtual(_))
                        && let Some(edit) = single_after
                        && edit.stage == EDIT_STAGE_OPERAND
                        && edit.class == class
                        && edit.from == Location::Reg(dst_p)
                        && let Location::Slot(slot) = edit.to
                        && (dst_p == src_p || dead_after(live, dst_p))
                    {
                        if can_elide_copy_store(code, allocation, inst, seg_end, copied, edit_cursor, class, src_p, slot) {
                            mirrors.forget_slot(slot);
                            pending_copy_slot = Some((slot, class, src_p));
                            inst += 1;
                            continue;
                        }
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
                        && (src_p == dst_p || dead_after(live, src_p))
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
                        && dead_after(live, src_p)
                        && (dst_p == src_p || dead_after(live, dst_p))
                    {
                        if is_remat_slot(s1).is_some() {
                            emitter.edit_move(class, Location::Slot(s1), Location::Slot(s2), mirrors);
                        } else if let Some(held) = mirrors.holder(s1, class)
                            && can_elide_copy_store(code, allocation, inst, seg_end, copied, edit_cursor, class, held, s2)
                        {
                            mirrors.forget_slot(s2);
                            pending_copy_slot = Some((s2, class, held));
                        } else {
                            emitter.edit_move(class, Location::Slot(s1), Location::Reg(src_p), mirrors);
                            if can_elide_copy_store(code, allocation, inst, seg_end, copied, edit_cursor, class, src_p, s2) {
                                mirrors.forget_slot(s2);
                                pending_copy_slot = Some((s2, class, src_p));
                            } else {
                                emitter.edit_move(class, Location::Reg(src_p), Location::Slot(s2), mirrors);
                            }
                        }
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
                        && live.gpr_dead_after(inst, &code.func.insts, allocation, edit_cursor, dst_p)
                    {
                        if imm == 0
                            && let Some(z) = mirrors.zeroed.iter().find(|p| p.class() == RegClass::Int)
                        {
                            emitter.edit_move(RegClass::Int, Location::Reg(z), Location::Slot(slot), mirrors);
                            inst += 1;
                            continue;
                        }
                        if imm != 0
                            && emitter.xmm_spill(slot).is_none()
                            && let Ok(imm32) = i32::try_from(imm)
                        {
                            emitter.put(Inst::StoreI {
                                width: Width::W64,
                                dst: emitter.spill_mem_mirrored(slot, 0, mirrors),
                                imm: imm32,
                            });
                            mirrors.forget_slot(slot);
                            inst += 1;
                            continue;
                        }
                    }
                }
                MInst::Alu {
                    op,
                    width,
                    dst: Reg::Virtual(_),
                    src: Reg::Virtual(_),
                } => {
                    let pregs = allocation.inst_pregs(inst);

                    if op != AluOp::Cmp
                        && width == Width::W64
                        && before_count == 1
                        && after_count == 1
                        && let Some(be) = single_before
                        && let Some(ae) = single_after
                        && be.stage == EDIT_STAGE_OPERAND
                        && ae.stage == EDIT_STAGE_OPERAND
                        && be.class == RegClass::Int
                        && ae.class == RegClass::Int
                        && let (Location::Slot(slot), Location::Reg(reg)) = (be.from, be.to)
                        && emitter.xmm_spill(slot).is_none()
                        && !matches!(pending_copy, Some((ps, _, _)) if ps == slot)
                        && prev_elided != Some(slot)
                        && ae.from == Location::Reg(reg)
                        && ae.to == Location::Slot(slot)
                        && pregs[0] == reg
                        && pregs[1] != reg
                        && live.gpr_dead_after(inst, &code.func.insts, allocation, edit_cursor, reg)
                    {
                        emitter.put(Inst::AluMR {
                            op,
                            width: Width::W64,
                            dst: emitter.spill_mem_mirrored(slot, 0, mirrors),
                            src: preg_gpr(pregs[1]),
                        });
                        mirrors.forget_slot(slot);
                        mirrors.flags = None;
                        mirrors.cmp_flags = None;
                        mirrors.setcc_flags = None;
                        inst += 1;
                        continue;
                    }
                }
                MInst::AluImm {
                    op,
                    width,
                    dst: Reg::Virtual(_),
                    imm,
                } => {
                    let pregs = allocation.inst_pregs(inst);

                    if op != AluOp::Cmp
                        && matches!(width, Width::W32 | Width::W64)
                        && before_count == 1
                        && after_count == 1
                        && let Some(be) = single_before
                        && let Some(ae) = single_after
                        && be.stage == EDIT_STAGE_OPERAND
                        && ae.stage == EDIT_STAGE_OPERAND
                        && be.class == RegClass::Int
                        && ae.class == RegClass::Int
                        && let (Location::Slot(slot), Location::Reg(reg)) = (be.from, be.to)
                        && emitter.xmm_spill(slot).is_none()
                        && !matches!(pending_copy, Some((ps, _, _)) if ps == slot)
                        && prev_elided != Some(slot)
                        && ae.from == Location::Reg(reg)
                        && ae.to == Location::Slot(slot)
                        && pregs[0] == reg
                        && live.gpr_dead_after(inst, &code.func.insts, allocation, edit_cursor, reg)
                    {
                        let mem = emitter.spill_mem_mirrored(slot, 0, mirrors);
                        let inc_dec = match (op, imm) {
                            (AluOp::Add, 1) | (AluOp::Sub, -1) => Some(true),
                            (AluOp::Sub, 1) | (AluOp::Add, -1) => Some(false),
                            _ => None,
                        };
                        if let Some(is_inc) = inc_dec
                            && live.flags_no_cf_after(inst, &code.func.insts, allocation)
                        {
                            if is_inc {
                                emitter.put(Inst::IncM { width, dst: mem });
                            } else {
                                emitter.put(Inst::DecM { width, dst: mem });
                            }
                        } else {
                            emitter.put(Inst::AluMI { op, width, dst: mem, imm });
                        }
                        mirrors.forget_slot(slot);
                        mirrors.flags = None;
                        mirrors.cmp_flags = None;
                        mirrors.setcc_flags = None;
                        inst += 1;
                        continue;
                    }
                    if op != AluOp::Cmp
                        && !emitter.stencil
                        && copied == BLOCK_NONE
                        && matches!(width, Width::W32 | Width::W64)
                        && before_count == 1
                        && after_count == 0
                        && let Some(be) = single_before
                        && be.stage == EDIT_STAGE_OPERAND
                        && be.class == RegClass::Int
                        && let (Location::Slot(slot), Location::Reg(reg)) = (be.from, be.to)
                        && is_remat_slot(slot).is_none()
                        && emitter.xmm_spill(slot).is_none()
                        && !matches!(pending_copy, Some((ps, _, _)) if ps == slot)
                        && prev_elided != Some(slot)
                        && pregs[0] == reg
                    {
                        let skip_test = inst + 3 == seg_end
                            && matches!(
                                code.func.insts[(inst + 1) as usize],
                                MInst::Test {
                                    width: tw,
                                    left: Reg::Virtual(_),
                                    right: Reg::Virtual(_),
                                } if tw == width
                            )
                            && allocation.inst_pregs(inst + 1) == [reg, reg]
                            && (edit_cursor == allocation.edits.len() || allocation.edits[edit_cursor].inst > inst + 2);
                        let direct_jcc =
                            inst + 2 == seg_end && (edit_cursor == allocation.edits.len() || allocation.edits[edit_cursor].inst > inst + 1);
                        let jcc_inst = if skip_test {
                            Some(inst + 2)
                        } else if direct_jcc {
                            Some(inst + 1)
                        } else {
                            None
                        };
                        if let Some(ji) = jcc_inst
                            && let Some((edge_inst, jcc_cond)) = find_jcc_edge_counter_store(code, cur_pos, ji, reg, slot)
                            && (!skip_test || matches!(jcc_cond, Cond::E | Cond::Ne | Cond::S | Cond::Ns))
                        {
                            let mem = emitter.spill_mem_mirrored(slot, 0, mirrors);
                            let inc_dec = match (op, imm) {
                                (AluOp::Add, 1) | (AluOp::Sub, -1) => Some(true),
                                (AluOp::Sub, 1) | (AluOp::Add, -1) => Some(false),
                                _ => None,
                            };
                            let no_cf = matches!(
                                jcc_cond,
                                Cond::E | Cond::Ne | Cond::L | Cond::Ge | Cond::Le | Cond::G | Cond::S | Cond::Ns
                            );
                            if let Some(is_inc) = inc_dec
                                && no_cf
                            {
                                if is_inc {
                                    emitter.put(Inst::IncM { width, dst: mem });
                                } else {
                                    emitter.put(Inst::DecM { width, dst: mem });
                                }
                            } else {
                                emitter.put(Inst::AluMI { op, width, dst: mem, imm });
                            }
                            emitter.skip_edge_store = Some((edge_inst, reg, slot));
                            mirrors.forget_slot(slot);
                            mirrors.flags = None;
                            mirrors.cmp_flags = None;
                            mirrors.setcc_flags = None;
                            inst += if skip_test { 2 } else { 1 };
                            continue;
                        }
                    }
                }
                _ => {}
            }
        }
        let mut fused_before_lea: Option<(usize, Width, PReg, Mem)> = None;
        if !inst_edits.is_empty() && !matches!(code.func.insts[inst as usize], MInst::Trap | MInst::Unreachable) {
            if let Some(last_bi) = inst_edits.iter().rposition(|e| !e.after && e.from != e.to) {
                let last_edit = inst_edits[last_bi];
                if last_edit.class == RegClass::Int
                    && let (Location::Reg(src_p), Location::Reg(dst_p)) = (eff_from(last_edit.from), last_edit.to)
                    && src_p != dst_p
                    && live.flags_dead_after(inst, &code.func.insts, allocation, dst_p)
                {
                    let pregs = allocation.inst_pregs(inst);
                    let cand = match code.func.insts[inst as usize] {
                        MInst::AluImm {
                            op: op @ (AluOp::Add | AluOp::Sub),
                            width: w @ (Width::W32 | Width::W64),
                            imm,
                            ..
                        } if pregs[0] == dst_p && imm != 0 => {
                            let disp = if op == AluOp::Add { Some(imm) } else { imm.checked_neg() };
                            disp.map(|d| (w, Mem::base(preg_gpr(src_p), d)))
                        }
                        MInst::Alu {
                            op: AluOp::Add,
                            width: w @ (Width::W32 | Width::W64),
                            ..
                        } if pregs[0] == dst_p => {
                            let rhs_p = if pregs[1] == dst_p { src_p } else { pregs[1] };
                            let (b_gpr, i_gpr) = if preg_gpr(rhs_p) == Gpr::Rsp {
                                (preg_gpr(rhs_p), preg_gpr(src_p))
                            } else {
                                (preg_gpr(src_p), preg_gpr(rhs_p))
                            };
                            if i_gpr != Gpr::Rsp {
                                Some((
                                    w,
                                    Mem::Base {
                                        base: b_gpr,
                                        index: Some((i_gpr, Scale::S1)),
                                        disp: 0,
                                    },
                                ))
                            } else {
                                None
                            }
                        }
                        MInst::Shift {
                            op: ShiftOp::Shl,
                            width: w @ (Width::W32 | Width::W64),
                            amount: 1,
                            ..
                        } if pregs[0] == dst_p && preg_gpr(src_p) != Gpr::Rsp => Some((
                            w,
                            Mem::Base {
                                base: preg_gpr(src_p),
                                index: Some((preg_gpr(src_p), Scale::S1)),
                                disp: 0,
                            },
                        )),
                        _ => None,
                    };
                    if let Some((w, mem)) = cand {
                        fused_before_lea = Some((last_bi, w, dst_p, mem));
                    }
                }
            }
            let before_limit = fused_before_lea.map_or(inst_edits.len(), |(idx, _, _, _)| idx);
            let mut hoisted_mask = 0u64;
            let mut ei = 0usize;
            while ei < before_limit {
                let cur_idx = ei;
                let mut edit = inst_edits[ei];
                ei += 1;
                if edit.after || (cur_idx < 64 && (hoisted_mask & (1u64 << cur_idx)) != 0) {
                    continue;
                }
                if let Some((se_inst, se_reg, se_slot)) = emitter.skip_edge_store
                    && se_inst == inst
                    && edit.class == RegClass::Int
                    && edit.from == Location::Reg(se_reg)
                    && edit.to == Location::Slot(se_slot)
                {
                    emitter.skip_edge_store = None;
                    continue;
                }
                edit.from = eff_from(edit.from);
                if edit.class == RegClass::Int
                    && let Location::Reg(tmp) = edit.to
                    && edit.from != Location::Reg(tmp)
                    && (emitter.frame.anchor_mask & (1u16 << tmp.index())) == 0
                {
                    let mut scan_k = ei;
                    while scan_k < before_limit && scan_k < 64 {
                        if (hoisted_mask & (1u64 << scan_k)) == 0 && !inst_edits[scan_k].after {
                            let ke = inst_edits[scan_k];
                            if ke.class == RegClass::Int
                                && let (Location::Slot(fs), Location::Slot(ts)) = (ke.from, ke.to)
                                && is_remat_slot(fs).is_none()
                                && is_remat_slot(ts).is_none()
                                && fs != ts
                                && mirrors.holder(fs, RegClass::Int).is_none()
                            {
                                let conflict = (cur_idx..scan_k).any(|m| {
                                    (m >= 64 || (hoisted_mask & (1u64 << m)) == 0)
                                        && !inst_edits[m].after
                                        && (inst_edits[m].from == Location::Slot(fs)
                                            || inst_edits[m].to == Location::Slot(fs)
                                            || inst_edits[m].from == Location::Slot(ts)
                                            || inst_edits[m].to == Location::Slot(ts))
                                });
                                if !conflict {
                                    emitter.location_move_mirrored(RegClass::Int, Location::Slot(fs), Location::Reg(tmp), mirrors);
                                    mirrors.forget(tmp);
                                    emitter.location_move_mirrored(RegClass::Int, Location::Reg(tmp), Location::Slot(ts), mirrors);
                                    mirrors.forget(tmp);
                                    mirrors.forget_slot(ts);
                                    hoisted_mask |= 1u64 << scan_k;
                                    break;
                                }
                            }
                        }
                        scan_k += 1;
                    }
                }
                if edit.class == RegClass::Int
                    && let (Location::Reg(a_p), Location::Reg(tmp_p)) = (edit.from, edit.to)
                    && a_p != tmp_p
                    && let Some(j1) = (ei..before_limit).find(|&j| !inst_edits[j].after)
                    && let Some(j2) = ((j1 + 1)..before_limit).find(|&j| !inst_edits[j].after)
                    && inst_edits[j1].class == RegClass::Int
                    && inst_edits[j2].class == RegClass::Int
                    && let (Location::Reg(b_p), Location::Reg(a2_p)) = (inst_edits[j1].from, inst_edits[j1].to)
                    && let (Location::Reg(tmp2_p), Location::Reg(b2_p)) = (inst_edits[j2].from, inst_edits[j2].to)
                    && a2_p == a_p
                    && tmp2_p == tmp_p
                    && b2_p == b_p
                    && b_p != a_p
                    && b_p != tmp_p
                    && ((edit.stage == EDIT_STAGE_EDGE
                        && inst_edits[j1].stage == EDIT_STAGE_EDGE
                        && inst_edits[j2].stage == EDIT_STAGE_EDGE
                        && matches!(code.func.insts[inst as usize], MInst::Jmp { .. } | MInst::Jcc { .. })
                        && !allocation.inst_pregs(inst).contains(&tmp_p)
                        && !inst_edits[(j2 + 1)..before_limit]
                            .iter()
                            .any(|e| !e.after && e.from == Location::Reg(tmp_p)))
                        || reg_dead_at_before_edit(
                            &EditScan {
                                insts: &code.func.insts,
                                allocation,
                                inst,
                                end: seg_end,
                                inst_edits,
                                next_edit_cursor: edit_cursor,
                            },
                            tmp_p,
                            j2 + 1,
                        ))
                {
                    emitter.put(Inst::XchgRR {
                        width: Width::W64,
                        dst: preg_gpr(a_p),
                        src: preg_gpr(b_p),
                    });
                    mirrors.forget(a_p);
                    mirrors.forget(b_p);
                    ei = j2 + 1;
                    continue;
                }
                if let (Location::Slot(from_slot), Location::Slot(to_slot)) = (edit.from, edit.to)
                    && is_remat_slot(from_slot).is_none()
                    && is_remat_slot(to_slot).is_none()
                    && from_slot != to_slot
                    && mirrors.holder(from_slot, edit.class).is_none()
                {
                    if let Some(next_idx) = (ei..before_limit).find(|&j| !inst_edits[j].after) {
                        let next_e = inst_edits[next_idx];
                        if next_e.class == edit.class
                            && let Location::Reg(dst_r) = next_e.to
                            && (next_e.from == Location::Slot(to_slot) || next_e.from == Location::Slot(from_slot))
                        {
                            emitter.edit_move(edit.class, Location::Slot(from_slot), Location::Reg(dst_r), mirrors);
                            emitter.edit_move(edit.class, Location::Reg(dst_r), Location::Slot(to_slot), mirrors);
                            ei = next_idx + 1;
                            continue;
                        }
                        if edit.class == RegClass::Int
                            && !emitter.has_xmm_spills()
                            && next_e.class == RegClass::Int
                            && let (Location::Slot(from2), Location::Slot(to2)) = (next_e.from, next_e.to)
                            && is_remat_slot(from2).is_none()
                            && is_remat_slot(to2).is_none()
                            && from2 != to_slot
                            && to2 != from_slot
                            && from2 != to2
                            && emitter.frame.spill_offsets[from2 as usize] == emitter.frame.spill_offsets[from_slot as usize] + 8
                            && emitter.frame.spill_offsets[to2 as usize] == emitter.frame.spill_offsets[to_slot as usize] + 8
                            && let Some(xmm) = find_dead_scratch_before(
                                RegClass::Float,
                                &EditScan {
                                    insts: &code.func.insts,
                                    allocation,
                                    inst,
                                    end: seg_end,
                                    inst_edits,
                                    next_edit_cursor: edit_cursor,
                                },
                                next_idx + 1,
                                emitter.frame.anchor_mask,
                            )
                        {
                            let src = emitter.spill_mem_mirrored(from_slot, 0, mirrors);
                            let dst = emitter.spill_mem_mirrored(to_slot, 0, mirrors);
                            if emitter.uses_ymm {
                                emitter.put(Inst::VexLoadDquYmm { dst: preg_xmm(xmm), src });
                                emitter.put(Inst::VexStoreDquYmm { dst, src: preg_xmm(xmm) });
                            } else {
                                emitter.put(Inst::LoadVector { dst: preg_xmm(xmm), src });
                                emitter.put(Inst::StoreVector { dst, src: preg_xmm(xmm) });
                            }
                            mirrors.forget(xmm);
                            mirrors.forget_slot(to_slot);
                            mirrors.forget_slot(to2);
                            ei = next_idx + 1;
                            continue;
                        }
                    }
                    if true
                        && let Some(tmp) = find_dead_scratch_before(
                            edit.class,
                            &EditScan {
                                insts: &code.func.insts,
                                allocation,
                                inst,
                                end: seg_end,
                                inst_edits,
                                next_edit_cursor: edit_cursor,
                            },
                            ei,
                            emitter.frame.anchor_mask,
                        )
                    {
                        emitter.location_move_mirrored(edit.class, Location::Slot(from_slot), Location::Reg(tmp), mirrors);
                        mirrors.forget(tmp);
                        emitter.location_move_mirrored(edit.class, Location::Reg(tmp), Location::Slot(to_slot), mirrors);
                        mirrors.forget(tmp);
                        mirrors.forget_slot(to_slot);
                        mirrors.set(tmp, from_slot);
                        continue;
                    }
                }
                emitter.edit_move(edit.class, edit.from, edit.to, mirrors);
            }
            if let Some((_, w, dst_p, mem)) = fused_before_lea {
                if !keeps_defs
                    && !inst_edits.iter().any(|edit| edit.after)
                    && copied == BLOCK_NONE
                    && inst + 2 < seg_end
                    && let Mem::Base {
                        base: b_gpr,
                        index: None,
                        disp,
                    } = mem
                    && disp != 0
                    && matches!(
                        code.func.insts[inst as usize + 2],
                        MInst::Jcc {
                            cond: Cond::E | Cond::Ne,
                            ..
                        }
                    )
                    && !(edit_cursor < allocation.edits.len()
                        && (allocation.edits[edit_cursor].inst == inst + 1
                            || (allocation.edits[edit_cursor].inst == inst + 2 && !allocation.edits[edit_cursor].after)))
                    && live.gpr_dead_after(inst + 1, &code.func.insts, allocation, edit_cursor, dst_p)
                {
                    let cmp_imm = if matches!(code.func.insts[inst as usize + 1], MInst::Test { width: tw, .. } if tw == w)
                        && allocation.inst_pregs(inst + 1) == [dst_p, dst_p]
                    {
                        disp.checked_neg()
                    } else if let MInst::AluImm {
                        op: AluOp::Cmp,
                        width: cw,
                        imm: c,
                        ..
                    } = code.func.insts[inst as usize + 1]
                        && cw == w
                        && allocation.inst_pregs(inst + 1) == [dst_p]
                    {
                        i64::from(c).checked_sub(i64::from(disp)).and_then(|v| i32::try_from(v).ok())
                    } else {
                        None
                    };
                    if let Some(cmp_imm) = cmp_imm {
                        let b_p = crate::minst::gpr_preg(b_gpr);
                        if cmp_imm == 0 {
                            emitter.put(Inst::TestRR {
                                width: w,
                                dst: b_gpr,
                                src: b_gpr,
                            });
                            mirrors.flags = Some((b_p, w, true));
                            mirrors.cmp_flags = None;
                        } else {
                            emitter.put(Inst::AluRI {
                                op: AluOp::Cmp,
                                width: w,
                                dst: b_gpr,
                                imm: cmp_imm,
                            });
                            mirrors.flags = None;
                            mirrors.cmp_flags = Some(CmpFlags::Imm(b_p, w, cmp_imm));
                        }
                        mirrors.setcc_flags = None;
                        inst += 2;
                        continue;
                    }
                }
                emitter.put(Inst::Lea {
                    width: w,
                    dst: preg_gpr(dst_p),
                    src: mem,
                });
                mirrors.forget(dst_p);
                if w == Width::W32 && !keeps_defs {
                    mirrors.zext32.insert(dst_p);
                }
                for edit in inst_edits.iter().filter(|edit| edit.after) {
                    emitter.edit_move(edit.class, edit.from, edit.to, mirrors);
                }
                inst += 1;
                continue;
            }
        }
        if inst + 1 == insts.1 && copied != BLOCK_NONE {
            let cur_blk = code.order[cur_pos as usize] as usize;
            if cur_blk < code.dup_chain.len() && code.dup_chain[cur_blk].1 > 0 {
                let (chain, len) = code.dup_chain[cur_blk];
                for ci in 0..len as usize {
                    mirrors.known_cond = None;
                    mirrors.last_jcc = None;
                    let cb = chain[ci];
                    let cblk = code.func.blocks[cb as usize];
                    let c_next = if ci + 1 < len as usize { Some(chain[ci + 1]) } else { next_block };
                    emit_insts(
                        emitter,
                        code,
                        cur_pos,
                        BLOCK_NONE,
                        (cblk.insts_start, cblk.insts_end),
                        c_next,
                        mirrors,
                        &[],
                        None,
                        live,
                    );
                }
                return;
            }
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
                &[],
                None,
                live,
            );
            return;
        }
        let mut physical = code.func.insts[inst as usize];
        physical.instantiate(allocation.inst_pregs(inst));
        let jcc_cond_override = override_jcc.take();
        match &mut physical {
            MInst::Jmp { target } => *target = code.forward[*target as usize],
            MInst::Jcc { cond, taken, not_taken } => {
                if let Some(new_cond) = jcc_cond_override {
                    *cond = new_cond;
                }
                *taken = code.forward[*taken as usize];
                *not_taken = code.forward[*not_taken as usize];
                if !emitter.stencil
                    && emitter.jcc_remap.is_none()
                    && !emitter.flags_touched
                    && let Some((kc, known)) = mirrors.known_cond
                {
                    if (kc == *cond && known) || (kc.invert() == *cond && !known) {
                        let target = *taken;
                        physical = MInst::Jmp { target };
                    } else if (kc == *cond && !known) || (kc.invert() == *cond && known) {
                        let target = *not_taken;
                        physical = MInst::Jmp { target };
                    }
                }
                if let MInst::Jcc { cond, taken, not_taken } = &mut physical {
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
                    mirrors.last_jcc = Some((*cond, *taken, *not_taken));
                }
            }
            _ => {}
        }
        let mut fused_copy_next = false;
        if let Some(dst_p) = pure_def_gpr(&physical)
            && !keeps_defs
            && !inst_edits.iter().any(|edit| edit.after)
            && inst + 1 < seg_end
            && copied == BLOCK_NONE
            && (edit_cursor == allocation.edits.len() || allocation.edits[edit_cursor].inst != inst + 1)
            && let MInst::Copy { class: RegClass::Int, .. } = code.func.insts[inst as usize + 1]
        {
            let next_pregs = allocation.inst_pregs(inst + 1);
            let next_src = next_pregs[0];
            let next_dst = next_pregs[1];
            if next_src == dst_p && next_dst != dst_p && live.gpr_dead_after(inst + 1, &code.func.insts, allocation, edit_cursor, dst_p) {
                rewrite_pure_def_gpr(&mut physical, next_dst);
                fused_copy_next = true;
            }
        }
        let eff_inst = if fused_copy_next { inst + 1 } else { inst };
        if !emitter.stencil
            && emitter.frame.has_uncovered_disp32
            && !emitter.frame.frame_pointer
            && !keeps_defs
            && !fused_copy_next
            && copied == BLOCK_NONE
            && inst >= next_anchor_scan
            && let Some(Amode::Slot { slot, offset }) = inst_amode(&physical)
            && let Mem::Base {
                base: Gpr::Rsp,
                index: None,
                disp: first_disp,
            } = emitter.frame.slot_mem(*slot, *offset)
            && first_disp >= 128
            && mirrors.find_near_stack_addr(first_disp, true).is_none()
        {
            let mut offs = [0i32; 24];
            let mut off_insts = [0u32; 24];
            offs[0] = first_disp;
            off_insts[0] = inst;
            let mut n_offs = 1usize;
            let scan_limit = seg_end.min(inst + 20);
            let has_edits = !allocation.edits.is_empty();
            let mut ec_scan = edit_cursor;
            for j in (inst + 1)..scan_limit {
                if n_offs >= 20 {
                    break;
                }
                if has_edits {
                    while ec_scan < allocation.edits.len() && allocation.edits[ec_scan].inst < j {
                        ec_scan += 1;
                    }
                    while ec_scan < allocation.edits.len() && allocation.edits[ec_scan].inst == j {
                        let e = allocation.edits[ec_scan];
                        ec_scan += 1;
                        for loc in [e.from, e.to] {
                            if let Location::Slot(sl) = loc
                                && is_remat_slot(sl).is_none()
                                && emitter.xmm_spill(sl).is_none()
                                && let Mem::Base {
                                    base: Gpr::Rsp,
                                    index: None,
                                    disp,
                                } = emitter.frame.spill_mem_at(sl, 0)
                                && disp >= 128
                                && mirrors.find_near_stack_addr(disp, true).is_none()
                                && n_offs < 24
                            {
                                offs[n_offs] = disp;
                                off_insts[n_offs] = j;
                                n_offs += 1;
                            }
                        }
                    }
                }
                if allocation.is_remat_dead(j) {
                    continue;
                }
                let ahead = &code.func.insts[j as usize];
                if matches!(
                    ahead,
                    MInst::Call { .. }
                        | MInst::TailCall { .. }
                        | MInst::TlsGetAddr { .. }
                        | MInst::RepMovsb
                        | MInst::RepStosb
                        | MInst::Jmp { .. }
                        | MInst::Jcc { .. }
                        | MInst::JumpTable { .. }
                        | MInst::Ret { .. }
                        | MInst::Trap
                        | MInst::Unreachable
                ) {
                    break;
                }
                if let Some(Amode::Slot { slot: s2, offset: o2 }) = inst_amode(ahead)
                    && let Mem::Base {
                        base: Gpr::Rsp,
                        index: None,
                        disp,
                    } = emitter.frame.slot_mem(*s2, *o2)
                    && disp >= 128
                    && mirrors.find_near_stack_addr(disp, true).is_none()
                    && n_offs < 24
                {
                    offs[n_offs] = disp;
                    off_insts[n_offs] = j;
                    n_offs += 1;
                }
            }
            if n_offs >= 2 {
                let mut best_anchor = first_disp;
                let mut best_hits = 0usize;
                let cand_limit = n_offs.min(4);
                for ci in 0..cand_limit {
                    for cand in [offs[ci], offs[ci].saturating_add(120)] {
                        let d0 = first_disp.wrapping_sub(cand);
                        if !(-128..=127).contains(&d0) {
                            continue;
                        }
                        let mut hits = 0usize;
                        for &off in &offs[..n_offs] {
                            let d = off.wrapping_sub(cand);
                            if (-128..=127).contains(&d) {
                                hits += 1;
                            }
                        }
                        if hits > best_hits || (hits == best_hits && cand == first_disp) {
                            best_hits = hits;
                            best_anchor = cand;
                        }
                    }
                }
                let near_src = mirrors.find_near_stack_addr(best_anchor, true);
                let need_hits = if near_src.is_some() { 2 } else { 3 };
                if best_hits >= need_hits {
                    let (inst_u, inst_d) = raw_inst.gpr_use_def(allocation.inst_pregs(inst));
                    let mut touched_at_inst = inst_u | inst_d;
                    for &p in allocation.inst_pregs(inst) {
                        if p.class() == RegClass::Int {
                            touched_at_inst |= 1u16 << p.index();
                        }
                    }
                    for e in inst_edits {
                        if e.after {
                            if let Location::Reg(p) = e.from
                                && p.class() == RegClass::Int
                            {
                                touched_at_inst |= 1u16 << p.index();
                            }
                            if let Location::Reg(p) = e.to
                                && p.class() == RegClass::Int
                            {
                                touched_at_inst |= 1u16 << p.index();
                            }
                        }
                    }
                    let mut hit_counts = [0u8; 16];
                    let mut active_mask = (!touched_at_inst) & 0x0ff7u16;
                    let mut prev_j = inst;
                    let mut ec_chk = edit_cursor;
                    for k in 0..n_offs {
                        let target_j = off_insts[k];
                        while prev_j < target_j && active_mask != 0 {
                            prev_j += 1;
                            while ec_chk < allocation.edits.len() && allocation.edits[ec_chk].inst < prev_j {
                                ec_chk += 1;
                            }
                            while ec_chk < allocation.edits.len() && allocation.edits[ec_chk].inst == prev_j {
                                let e = allocation.edits[ec_chk];
                                ec_chk += 1;
                                if let Location::Reg(p) = e.from
                                    && p.class() == RegClass::Int
                                {
                                    active_mask &= !(1u16 << p.index());
                                }
                                if let Location::Reg(p) = e.to
                                    && p.class() == RegClass::Int
                                {
                                    active_mask &= !(1u16 << p.index());
                                }
                            }
                            if active_mask == 0 {
                                break;
                            }
                            if !allocation.is_remat_dead(prev_j) {
                                match code.func.insts[prev_j as usize] {
                                    MInst::Call { .. } | MInst::TailCall { .. } | MInst::TlsGetAddr { .. } => {
                                        active_mask = 0;
                                        break;
                                    }
                                    _ => {
                                        let (pu, pd) = code.func.insts[prev_j as usize].gpr_use_def(allocation.inst_pregs(prev_j));
                                        active_mask &= !(pu | pd);
                                        for &p in allocation.inst_pregs(prev_j) {
                                            if p.class() == RegClass::Int {
                                                active_mask &= !(1u16 << p.index());
                                            }
                                        }
                                    }
                                }
                            }
                        }
                        if active_mask == 0 {
                            break;
                        }
                        let d = offs[k].wrapping_sub(best_anchor);
                        if (-128..=127).contains(&d) {
                            let mut m = active_mask;
                            while m != 0 {
                                let bit = m.trailing_zeros() as usize;
                                m &= m - 1;
                                hit_counts[bit] = hit_counts[bit].saturating_add(1);
                            }
                        }
                    }
                    let mut chosen: Option<Gpr> = None;
                    for pass in 0..2 {
                        for g in SCRATCH_GPRS {
                            let bit = g.number() as usize;
                            if (emitter.frame.anchor_mask & (1u16 << bit)) != 0 {
                                continue;
                            }
                            if (hit_counts[bit] as usize) < need_hits {
                                continue;
                            }
                            let p = crate::minst::gpr_preg(g);
                            if pass == 0 && ((mirrors.has_stack_addr & (1u16 << bit)) != 0 || mirrors.zeroed.contains(p)) {
                                continue;
                            }
                            if live.gpr_dead_after(inst, &code.func.insts, allocation, edit_cursor, p) {
                                chosen = Some(g);
                                break;
                            }
                        }
                        if chosen.is_some() {
                            break;
                        }
                    }
                    if let Some(g) = chosen {
                        let p = crate::minst::gpr_preg(g);
                        let src_mem = if let Some((base_gpr, delta)) = near_src {
                            Mem::base(base_gpr, delta)
                        } else {
                            Mem::base(Gpr::Rsp, best_anchor)
                        };
                        emitter.put(Inst::Lea {
                            width: Width::W64,
                            dst: g,
                            src: src_mem,
                        });
                        mirrors.forget(p);
                        mirrors.set_stack_addr(p, best_anchor);
                    } else {
                        next_anchor_scan = inst + 6;
                    }
                } else {
                    next_anchor_scan = inst + 4;
                }
            } else {
                next_anchor_scan = inst + 4;
            }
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
                        && inst + 1 < seg_end
                        && copied == BLOCK_NONE
                        && live.flags_dead_after(inst + 1, &code.func.insts, allocation, dst_p)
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
                                        let (base_gpr, idx_gpr) = if preg_gpr(rhs_p) == Gpr::Rsp {
                                            (preg_gpr(rhs_p), preg_gpr(src_p))
                                        } else {
                                            (preg_gpr(src_p), preg_gpr(rhs_p))
                                        };
                                        if idx_gpr != Gpr::Rsp {
                                            emitter.put(Inst::Lea {
                                                width: w,
                                                dst: preg_gpr(dst_p),
                                                src: Mem::Base {
                                                    base: base_gpr,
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
                                        let next_edits = &allocation.edits[edit_cursor..next_edit_end];
                                        let mut folded_cmp = false;
                                        if disp != 0
                                            && next_edits.is_empty()
                                            && inst + 3 < seg_end
                                            && matches!(
                                                code.func.insts[inst as usize + 3],
                                                MInst::Jcc {
                                                    cond: Cond::E | Cond::Ne,
                                                    ..
                                                }
                                            )
                                            && !(next_edit_end < allocation.edits.len()
                                                && (allocation.edits[next_edit_end].inst == inst + 2
                                                    || (allocation.edits[next_edit_end].inst == inst + 3
                                                        && !allocation.edits[next_edit_end].after)))
                                            && live.gpr_dead_after(inst + 2, &code.func.insts, allocation, next_edit_end, dst_p)
                                        {
                                            let cmp_imm = if matches!(
                                                code.func.insts[inst as usize + 2],
                                                MInst::Test { width: tw, .. } if tw == w
                                            ) && allocation.inst_pregs(inst + 2) == [dst_p, dst_p]
                                            {
                                                disp.checked_neg()
                                            } else if let MInst::AluImm {
                                                op: AluOp::Cmp,
                                                width: cw,
                                                imm: c,
                                                ..
                                            } = code.func.insts[inst as usize + 2]
                                                && cw == w
                                                && allocation.inst_pregs(inst + 2) == [dst_p]
                                            {
                                                i64::from(c).checked_sub(i64::from(disp)).and_then(|v| i32::try_from(v).ok())
                                            } else {
                                                None
                                            };
                                            if let Some(cmp_imm) = cmp_imm {
                                                if cmp_imm == 0 {
                                                    emitter.put(Inst::TestRR {
                                                        width: w,
                                                        dst: preg_gpr(src_p),
                                                        src: preg_gpr(src_p),
                                                    });
                                                    mirrors.flags = Some((src_p, w, true));
                                                    mirrors.cmp_flags = None;
                                                } else {
                                                    emitter.put(Inst::AluRI {
                                                        op: AluOp::Cmp,
                                                        width: w,
                                                        dst: preg_gpr(src_p),
                                                        imm: cmp_imm,
                                                    });
                                                    mirrors.flags = None;
                                                    mirrors.cmp_flags = Some(CmpFlags::Imm(src_p, w, cmp_imm));
                                                }
                                                mirrors.setcc_flags = None;
                                                edit_cursor = next_edit_end;
                                                inst += 3;
                                                fused = true;
                                                folded_cmp = true;
                                            }
                                        }
                                        if !folded_cmp {
                                            if let Some(sv) = mirrors.known_imm(src_p) {
                                                let res = if w == Width::W32 {
                                                    i64::from((sv as i32).wrapping_add(disp) as u32)
                                                } else {
                                                    sv.wrapping_add(i64::from(disp))
                                                };
                                                if res == 0
                                                    && live.flags_dead_after(
                                                        next_inst,
                                                        &code.func.insts,
                                                        allocation,
                                                        PReg::new(RegClass::Int, 0),
                                                    )
                                                {
                                                    if !mirrors.zeroed.contains(dst_p) {
                                                        emitter.put(Inst::AluRR {
                                                            op: AluOp::Xor,
                                                            width: Width::W32,
                                                            dst: preg_gpr(dst_p),
                                                            src: preg_gpr(dst_p),
                                                        });
                                                        mirrors.flags = None;
                                                        mirrors.cmp_flags = None;
                                                        mirrors.setcc_flags = None;
                                                        mirrors.forget(dst_p);
                                                        mirrors.set_imm(dst_p, 0);
                                                    }
                                                } else if !mirrors.has_exact_imm(w, dst_p, res) {
                                                    let (mw, mi) = if w == Width::W32 || (0..=i64::from(u32::MAX)).contains(&res) {
                                                        (Width::W32, i64::from(res as u32))
                                                    } else {
                                                        (Width::W64, res)
                                                    };
                                                    emitter.put(Inst::MovRI {
                                                        width: mw,
                                                        dst: preg_gpr(dst_p),
                                                        imm: mi,
                                                    });
                                                    mirrors.forget(dst_p);
                                                    mirrors.set_imm(dst_p, res);
                                                    if mw == Width::W32 {
                                                        mirrors.zext32.insert(dst_p);
                                                    }
                                                }
                                            } else {
                                                emitter.put(Inst::Lea {
                                                    width: w,
                                                    dst: preg_gpr(dst_p),
                                                    src: Mem::base(preg_gpr(src_p), disp),
                                                });
                                                mirrors.forget(dst_p);
                                                if w == Width::W32 {
                                                    mirrors.zext32.insert(dst_p);
                                                }
                                            }
                                            edit_cursor = next_edit_end;
                                            for edit in next_edits.iter().filter(|edit| edit.after) {
                                                emitter.edit_move(edit.class, edit.from, edit.to, mirrors);
                                            }
                                            inst += 2;
                                            fused = true;
                                        }
                                    }
                                }
                                MInst::Shift {
                                    op: ShiftOp::Shl,
                                    width: w @ (Width::W32 | Width::W64),
                                    amount: 1,
                                    ..
                                } => {
                                    let next_pregs = allocation.inst_pregs(next_inst);
                                    if next_pregs[0] == dst_p && preg_gpr(src_p) != Gpr::Rsp {
                                        emitter.put(Inst::Lea {
                                            width: w,
                                            dst: preg_gpr(dst_p),
                                            src: Mem::Base {
                                                base: preg_gpr(src_p),
                                                index: Some((preg_gpr(src_p), Scale::S1)),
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
                                _ => {}
                            }
                        }
                    }
                    if !fused
                        && class == RegClass::Int
                        && !keeps_defs
                        && !inst_edits.iter().any(|edit| edit.after)
                        && inst + 1 < seg_end
                        && copied == BLOCK_NONE
                    {
                        let next_inst = inst + 1;
                        let mut next_edit_end = edit_cursor;
                        while next_edit_end < allocation.edits.len() && allocation.edits[next_edit_end].inst == next_inst {
                            next_edit_end += 1;
                        }
                        let next_edits = &allocation.edits[edit_cursor..next_edit_end];
                        if !next_edits.iter().any(|edit| !edit.after)
                            && let MInst::Copy { class: RegClass::Int, .. } = code.func.insts[next_inst as usize]
                        {
                            let mut next_phys = code.func.insts[next_inst as usize];
                            next_phys.instantiate(allocation.inst_pregs(next_inst));
                            if let MInst::Copy {
                                dst: Reg::Physical(nd),
                                src: Reg::Physical(ns),
                                ..
                            } = next_phys
                                && ns == dst_p
                                && nd != dst_p
                                && live.gpr_dead_after(next_inst, &code.func.insts, allocation, next_edit_end, dst_p)
                            {
                                if nd != src_p && !mirrors.is_alias(nd, src_p) {
                                    let same_zero = mirrors.zeroed.contains(nd) && mirrors.zeroed.contains(src_p);
                                    let same_imm = mirrors.known_imm(src_p).is_some()
                                        && mirrors.known_imm(src_p) == mirrors.known_imm(nd)
                                        && (!mirrors.zext32.contains(src_p) || mirrors.zext32.contains(nd));
                                    if !same_zero && !same_imm {
                                        let mw = if mirrors.zext32.contains(src_p) { Width::W32 } else { Width::W64 };
                                        emitter.put(Inst::MovRR {
                                            width: mw,
                                            dst: preg_gpr(nd),
                                            src: preg_gpr(src_p),
                                        });
                                        mirrors.record_copy(nd, src_p);
                                    }
                                }
                                edit_cursor = next_edit_end;
                                for edit in next_edits.iter().filter(|edit| edit.after) {
                                    emitter.edit_move(edit.class, edit.from, edit.to, mirrors);
                                }
                                inst += 2;
                                fused = true;
                            }
                        }
                    }
                    if fused {
                        continue;
                    }
                    let same_val = class == RegClass::Int
                        && !keeps_defs
                        && ((mirrors.zeroed.contains(dst_p) && mirrors.zeroed.contains(src_p))
                            || (mirrors.known_imm(src_p).is_some()
                                && mirrors.known_imm(src_p) == mirrors.known_imm(dst_p)
                                && (!mirrors.zext32.contains(src_p) || mirrors.zext32.contains(dst_p))));
                    if !same_val {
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
            }
            MInst::Lea {
                dst: Reg::Physical(d),
                src:
                    Amode::Base {
                        base: Reg::Physical(b),
                        index: None,
                        disp,
                    },
            }
            | MInst::Lea32 {
                dst: Reg::Physical(d),
                src:
                    Amode::Base {
                        base: Reg::Physical(b),
                        index: None,
                        disp,
                    },
            } if disp != 0
                && !keeps_defs
                && !inst_edits.iter().any(|edit| edit.after)
                && inst + 2 < seg_end
                && copied == BLOCK_NONE
                && matches!(
                    code.func.insts[inst as usize + 2],
                    MInst::Jcc {
                        cond: Cond::E | Cond::Ne,
                        ..
                    }
                )
                && !(edit_cursor < allocation.edits.len()
                    && (allocation.edits[edit_cursor].inst == inst + 1
                        || (allocation.edits[edit_cursor].inst == inst + 2 && !allocation.edits[edit_cursor].after)))
                && {
                    let lw = if matches!(physical, MInst::Lea32 { .. }) {
                        Width::W32
                    } else {
                        Width::W64
                    };
                    let next_matches_test = matches!(code.func.insts[inst as usize + 1], MInst::Test { width: w, .. } if w == lw)
                        && allocation.inst_pregs(inst + 1) == [d, d];
                    let next_matches_cmp = matches!(
                        code.func.insts[inst as usize + 1],
                        MInst::AluImm {
                            op: AluOp::Cmp,
                            width: w,
                            imm: c,
                            ..
                        } if w == lw && i64::from(c).checked_sub(i64::from(disp)).and_then(|v| i32::try_from(v).ok()).is_some()
                    ) && allocation.inst_pregs(inst + 1) == [d];
                    let d_dead = (next_matches_test || next_matches_cmp)
                        && live.gpr_dead_after(inst + 1, &code.func.insts, allocation, edit_cursor, d)
                        && (!next_matches_test || disp.checked_neg().is_some());
                    d_dead || (d == b && next_matches_test)
                } =>
            {
                let lw = if matches!(physical, MInst::Lea32 { .. }) {
                    Width::W32
                } else {
                    Width::W64
                };
                let next_is_test = matches!(code.func.insts[inst as usize + 1], MInst::Test { .. });
                let d_dead = live.gpr_dead_after(inst + 1, &code.func.insts, allocation, edit_cursor, d)
                    && (!next_is_test || disp.checked_neg().is_some());
                if d_dead {
                    let cmp_imm = if next_is_test {
                        -disp
                    } else if let MInst::AluImm { imm: c, .. } = code.func.insts[inst as usize + 1] {
                        (i64::from(c) - i64::from(disp)) as i32
                    } else {
                        unreachable!()
                    };
                    if cmp_imm == 0 {
                        emitter.put(Inst::TestRR {
                            width: lw,
                            dst: preg_gpr(b),
                            src: preg_gpr(b),
                        });
                        mirrors.flags = Some((b, lw, true));
                        mirrors.cmp_flags = None;
                    } else {
                        emitter.put(Inst::AluRI {
                            op: AluOp::Cmp,
                            width: lw,
                            dst: preg_gpr(b),
                            imm: cmp_imm,
                        });
                        mirrors.flags = None;
                        mirrors.cmp_flags = Some(CmpFlags::Imm(b, lw, cmp_imm));
                    }
                    mirrors.setcc_flags = None;
                    fused_copy_next = true;
                } else {
                    if disp == 1 {
                        emitter.put(Inst::Inc {
                            width: lw,
                            dst: preg_gpr(d),
                        });
                    } else if disp == -1 {
                        emitter.put(Inst::Dec {
                            width: lw,
                            dst: preg_gpr(d),
                        });
                    } else {
                        emitter.put(Inst::AluRI {
                            op: AluOp::Add,
                            width: lw,
                            dst: preg_gpr(d),
                            imm: disp,
                        });
                    }
                    mirrors.forget(d);
                    if lw == Width::W32 {
                        mirrors.zext32.insert(d);
                    }
                    mirrors.flags = Some((d, lw, false));
                    mirrors.cmp_flags = None;
                    mirrors.setcc_flags = None;
                }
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
                    if !keeps_defs {
                        mirrors.set_imm(dst_p, 0);
                    }
                }
            }
            MInst::MovImm {
                width,
                dst: Reg::Physical(dst_p),
                imm,
            } => {
                let norm = match width {
                    Width::W64 => imm,
                    Width::W32 => i64::from(imm as u32),
                    Width::W16 => i64::from(imm as u16),
                    Width::W8 => i64::from(imm as u8),
                };
                if !keeps_defs && mirrors.has_exact_imm(width, dst_p, norm) {
                } else if let Some(held) = mirrors.find_imm(width, norm) {
                    if held != dst_p && !mirrors.is_alias(dst_p, held) {
                        let mov_w = if width != Width::W64 || (0..=i64::from(u32::MAX)).contains(&norm) {
                            Width::W32
                        } else {
                            Width::W64
                        };
                        emitter.put(Inst::MovRR {
                            width: mov_w,
                            dst: preg_gpr(dst_p),
                            src: preg_gpr(held),
                        });
                        if !keeps_defs {
                            mirrors.record_copy(dst_p, held);
                            mirrors.set_imm(dst_p, norm);
                        }
                    }
                } else if let Some((base_gpr, delta, lea_w)) = mirrors.find_near_imm(width, norm) {
                    emitter.put(Inst::Lea {
                        width: lea_w,
                        dst: preg_gpr(dst_p),
                        src: Mem::base(base_gpr, delta),
                    });
                    mirrors.after_inst(&physical, keeps_defs);
                    if !keeps_defs {
                        mirrors.set_imm(dst_p, norm);
                    }
                } else {
                    emitter.inst(&physical, next_block);
                    mirrors.after_inst(&physical, keeps_defs);
                    if !keeps_defs {
                        mirrors.set_imm(dst_p, norm);
                    }
                }
            }
            MInst::Lea {
                dst: Reg::Physical(dst_p),
                src: Amode::Slot { slot, offset },
            } if !emitter.stencil => {
                let rsp_off = emitter.frame.slot_rsp_offset(slot, offset);
                if let Some(held) = mirrors.find_exact_stack_addr(rsp_off) {
                    if held != dst_p && !mirrors.is_alias(dst_p, held) {
                        emitter.put(Inst::MovRR {
                            width: Width::W64,
                            dst: preg_gpr(dst_p),
                            src: preg_gpr(held),
                        });
                        if !keeps_defs {
                            mirrors.record_copy(dst_p, held);
                        }
                    }
                } else {
                    let default_mem = emitter.frame.slot_mem(slot, offset);
                    let use_mem = match default_mem {
                        Mem::Base {
                            base: Gpr::Rsp,
                            index: None,
                            disp,
                        } if disp != 0 => {
                            if let Some((base_gpr, delta)) = mirrors.find_near_stack_addr(rsp_off, disp >= 128) {
                                Mem::base(base_gpr, delta)
                            } else {
                                default_mem
                            }
                        }
                        _ => default_mem,
                    };
                    match use_mem {
                        Mem::Base {
                            base,
                            index: None,
                            disp: 0,
                        } if base == preg_gpr(dst_p) => {}
                        Mem::Base {
                            base,
                            index: None,
                            disp: 0,
                        } if base.low() == 4 || base.low() == 5 => {
                            emitter.put(Inst::MovRR {
                                width: Width::W64,
                                dst: preg_gpr(dst_p),
                                src: base,
                            });
                        }
                        _ => emitter.put(Inst::Lea {
                            width: Width::W64,
                            dst: preg_gpr(dst_p),
                            src: use_mem,
                        }),
                    }
                    mirrors.after_inst(&physical, keeps_defs);
                    if !keeps_defs {
                        mirrors.set_stack_addr(dst_p, rsp_off);
                    }
                }
            }
            MInst::Lea {
                dst: Reg::Physical(dst_p),
                src: Amode::Symbol { symbol, addend, access },
            } => {
                let acc = access as u8;
                if let Some(held) = mirrors.find_sym(symbol.0, addend, acc) {
                    if held != dst_p && !mirrors.is_alias(dst_p, held) {
                        emitter.put(Inst::MovRR {
                            width: Width::W64,
                            dst: preg_gpr(dst_p),
                            src: preg_gpr(held),
                        });
                        if !keeps_defs {
                            mirrors.record_copy(dst_p, held);
                        }
                    }
                } else {
                    emitter.inst(&physical, next_block);
                    mirrors.after_inst(&physical, keeps_defs);
                    if !keeps_defs {
                        mirrors.set_sym(dst_p, symbol.0, addend, acc);
                    }
                }
            }
            MInst::Lea {
                dst: Reg::Physical(dst_p),
                src:
                    Amode::Base {
                        base: Reg::Physical(base_p),
                        index: None,
                        disp,
                    },
            }
            | MInst::Lea32 {
                dst: Reg::Physical(dst_p),
                src:
                    Amode::Base {
                        base: Reg::Physical(base_p),
                        index: None,
                        disp,
                    },
            } if !keeps_defs && (mirrors.known_imm(base_p).is_some() || disp == 0) => {
                let is32 = matches!(physical, MInst::Lea32 { .. });
                if let Some(bv) = mirrors.known_imm(base_p) {
                    let res = if is32 {
                        i64::from((bv as i32).wrapping_add(disp) as u32)
                    } else {
                        bv.wrapping_add(i64::from(disp))
                    };
                    let w = if is32 { Width::W32 } else { Width::W64 };
                    if res == 0 && live.flags_dead_after(eff_inst, &code.func.insts, allocation, PReg::new(RegClass::Int, 0)) {
                        if !mirrors.zeroed.contains(dst_p) {
                            emitter.put(Inst::AluRR {
                                op: AluOp::Xor,
                                width: Width::W32,
                                dst: preg_gpr(dst_p),
                                src: preg_gpr(dst_p),
                            });
                            mirrors.flags = None;
                            mirrors.cmp_flags = None;
                            mirrors.setcc_flags = None;
                            mirrors.forget(dst_p);
                            mirrors.set_imm(dst_p, 0);
                        }
                    } else if !mirrors.has_exact_imm(w, dst_p, res) {
                        let (mw, mi) = if is32 || (0..=i64::from(u32::MAX)).contains(&res) {
                            (Width::W32, i64::from(res as u32))
                        } else {
                            (Width::W64, res)
                        };
                        emitter.put(Inst::MovRI {
                            width: mw,
                            dst: preg_gpr(dst_p),
                            imm: mi,
                        });
                        mirrors.forget(dst_p);
                        mirrors.set_imm(dst_p, res);
                        if mw == Width::W32 {
                            mirrors.zext32.insert(dst_p);
                        }
                    }
                } else if is32 {
                    if dst_p != base_p || !mirrors.zext32.contains(base_p) {
                        emitter.put(Inst::MovRR {
                            width: Width::W32,
                            dst: preg_gpr(dst_p),
                            src: preg_gpr(base_p),
                        });
                        if mirrors.zext32.contains(base_p) {
                            mirrors.record_copy(dst_p, base_p);
                        } else {
                            mirrors.forget(dst_p);
                            mirrors.zext32.insert(dst_p);
                        }
                    }
                } else if dst_p != base_p && !mirrors.is_alias(dst_p, base_p) {
                    let mw = if mirrors.zext32.contains(base_p) { Width::W32 } else { Width::W64 };
                    emitter.put(Inst::MovRR {
                        width: mw,
                        dst: preg_gpr(dst_p),
                        src: preg_gpr(base_p),
                    });
                    mirrors.record_copy(dst_p, base_p);
                }
            }
            MInst::Lea {
                dst: Reg::Physical(dst_p),
                src:
                    Amode::Base {
                        base: Reg::Physical(base_p),
                        index: Some((Reg::Physical(idx_p), scale)),
                        disp,
                    },
            }
            | MInst::Lea32 {
                dst: Reg::Physical(dst_p),
                src:
                    Amode::Base {
                        base: Reg::Physical(base_p),
                        index: Some((Reg::Physical(idx_p), scale)),
                        disp,
                    },
            } if !keeps_defs
                && mirrors.known_imm(idx_p).is_some_and(|iv| {
                    let sf = match scale {
                        Scale::S1 => 1i64,
                        Scale::S2 => 2,
                        Scale::S4 => 4,
                        Scale::S8 => 8,
                    };
                    iv.checked_mul(sf)
                        .and_then(|s| s.checked_add(i64::from(disp)))
                        .and_then(|d| i32::try_from(d).ok())
                        .is_some()
                }) =>
            {
                let is32 = matches!(physical, MInst::Lea32 { .. });
                let iv = mirrors.known_imm(idx_p).unwrap();
                let sf = match scale {
                    Scale::S1 => 1i64,
                    Scale::S2 => 2,
                    Scale::S4 => 4,
                    Scale::S8 => 8,
                };
                let new_disp = (iv * sf + i64::from(disp)) as i32;
                let w = if is32 { Width::W32 } else { Width::W64 };
                if let Some(bv) = mirrors.known_imm(base_p) {
                    let res = if is32 {
                        i64::from((bv as i32).wrapping_add(new_disp) as u32)
                    } else {
                        bv.wrapping_add(i64::from(new_disp))
                    };
                    if !mirrors.has_exact_imm(w, dst_p, res) {
                        let (mw, mi) = if is32 || (0..=i64::from(u32::MAX)).contains(&res) {
                            (Width::W32, i64::from(res as u32))
                        } else {
                            (Width::W64, res)
                        };
                        emitter.put(Inst::MovRI {
                            width: mw,
                            dst: preg_gpr(dst_p),
                            imm: mi,
                        });
                        mirrors.forget(dst_p);
                        mirrors.set_imm(dst_p, res);
                        if mw == Width::W32 {
                            mirrors.zext32.insert(dst_p);
                        }
                    }
                } else if new_disp == 0 && !is32 {
                    if dst_p != base_p && !mirrors.is_alias(dst_p, base_p) {
                        emitter.put(Inst::MovRR {
                            width: Width::W64,
                            dst: preg_gpr(dst_p),
                            src: preg_gpr(base_p),
                        });
                        mirrors.record_copy(dst_p, base_p);
                    }
                } else {
                    emitter.put(Inst::Lea {
                        width: w,
                        dst: preg_gpr(dst_p),
                        src: Mem::base(preg_gpr(base_p), new_disp),
                    });
                    mirrors.forget(dst_p);
                    if is32 {
                        mirrors.zext32.insert(dst_p);
                    }
                }
            }
            MInst::StoreImm { width, imm, dst } => {
                let mem = emitter.mem_with_mirrors(&dst, mirrors, emitter.stencil);
                let src_reg = if imm == 0 {
                    mirrors.any_zero_gpr(width == Width::W8)
                } else if matches!(width, Width::W64 | Width::W32) {
                    let norm = if width == Width::W64 {
                        i64::from(imm)
                    } else {
                        i64::from(imm as u32)
                    };
                    mirrors.find_imm(width, norm).map(preg_gpr)
                } else if width == Width::W16 {
                    mirrors.find_imm(Width::W32, i64::from(imm as u16)).map(preg_gpr)
                } else {
                    mirrors
                        .find_imm(Width::W32, i64::from(imm as u8))
                        .map(preg_gpr)
                        .filter(|g| g.number() < 4)
                };
                let mut src_reg = src_reg;
                if src_reg.is_none()
                    && !keeps_defs
                    && copied == BLOCK_NONE
                    && matches!(width, Width::W64 | Width::W32)
                    && (imm != 0 || live.flags_dead_after(inst, &code.func.insts, allocation, PReg::new(RegClass::Int, 0)))
                {
                    let need_more = if imm == 0 {
                        0usize
                    } else if imm > 0 && width == Width::W64 {
                        1usize
                    } else {
                        2usize
                    };
                    let scan_end = (inst + 16).min(seg_end);
                    let mut matches_ahead = 0usize;
                    let mut first_match = 0u32;
                    if need_more > 0 {
                        for j in (inst + 1)..scan_end {
                            match code.func.insts[j as usize] {
                                MInst::StoreImm {
                                    width: w2 @ (Width::W64 | Width::W32),
                                    imm: imm2,
                                    ..
                                } if imm2 == imm && (w2 == width || imm >= 0) => {
                                    if matches_ahead == 0 {
                                        first_match = j;
                                    }
                                    matches_ahead += 1;
                                    if matches_ahead >= need_more {
                                        break;
                                    }
                                }
                                MInst::Call { .. }
                                | MInst::TailCall { .. }
                                | MInst::Jmp { .. }
                                | MInst::Jcc { .. }
                                | MInst::JumpTable { .. }
                                | MInst::Ret { .. } => break,
                                _ => {}
                            }
                        }
                    }
                    if matches_ahead >= need_more {
                        let scan = EditScan {
                            insts: &code.func.insts,
                            allocation,
                            inst,
                            end: seg_end,
                            inst_edits,
                            next_edit_cursor: edit_cursor,
                        };
                        let mem_uses = |g: Gpr| -> bool {
                            match mem {
                                Mem::Base { base, index, .. } => base == g || index.is_some_and(|(idx, _)| idx == g),
                                _ => false,
                            }
                        };
                        let mut chosen = None;
                        for g in SCRATCH_GPRS {
                            if g.number() >= 8 || (emitter.frame.anchor_mask & (1u16 << g.number())) != 0 || mem_uses(g) {
                                continue;
                            }
                            let p = crate::minst::gpr_preg(g);
                            if !reg_dead_at_before_edit(&scan, p, inst_edits.len())
                                || inst_edits.iter().any(|e| e.after && e.from == Location::Reg(p))
                            {
                                continue;
                            }
                            let mut survives = true;
                            for j in (inst + 1)..first_match {
                                if inst_reg_effect(&code.func.insts, allocation, j, p).is_some() {
                                    survives = false;
                                    break;
                                }
                            }
                            if survives {
                                chosen = Some((g, p));
                                break;
                            }
                        }
                        if let Some((g, p)) = chosen {
                            if imm == 0 {
                                if emitter.flags_live {
                                    emitter.put(Inst::MovRI {
                                        width: Width::W32,
                                        dst: g,
                                        imm: 0,
                                    });
                                } else {
                                    emitter.put(Inst::AluRR {
                                        op: AluOp::Xor,
                                        width: Width::W32,
                                        dst: g,
                                        src: g,
                                    });
                                    mirrors.flags = None;
                                    mirrors.cmp_flags = None;
                                    mirrors.setcc_flags = None;
                                }
                                mirrors.forget(p);
                                mirrors.zeroed.insert(p);
                                mirrors.zext8.insert(p);
                                mirrors.zext16.insert(p);
                                mirrors.zext32.insert(p);
                                mirrors.set_imm(p, 0);
                            } else {
                                let norm = if width == Width::W64 {
                                    i64::from(imm)
                                } else {
                                    i64::from(imm as u32)
                                };
                                emitter.put(Inst::MovRI {
                                    width: if norm >= 0 { Width::W32 } else { Width::W64 },
                                    dst: g,
                                    imm: norm,
                                });
                                mirrors.forget(p);
                                mirrors.set_imm(p, norm);
                                if (0..=0xff).contains(&norm) {
                                    mirrors.zext8.insert(p);
                                    mirrors.zext16.insert(p);
                                    mirrors.zext32.insert(p);
                                } else if (0..=0xffff).contains(&norm) {
                                    mirrors.zext16.insert(p);
                                    mirrors.zext32.insert(p);
                                } else if norm >= 0 {
                                    mirrors.zext32.insert(p);
                                }
                            }
                            src_reg = Some(g);
                        }
                    }
                }
                if let Some(src) = src_reg {
                    emitter.put(Inst::Store { width, dst: mem, src });
                } else if width == Width::W64
                    && imm == 0
                    && let Some(xmm) = mirrors.any_zero_xmm()
                {
                    emitter.put(Inst::StoreScalar {
                        precision: Precision::F64,
                        dst: mem,
                        src: xmm,
                    });
                } else {
                    emitter.put(Inst::StoreI { width, dst: mem, imm });
                }
                mirrors.after_inst(&physical, keeps_defs);
            }
            MInst::Setcc { dst: Reg::Physical(d), .. }
                if !keeps_defs
                    && !inst_edits.iter().any(|edit| edit.after)
                    && live.gpr_dead_after(eff_inst, &code.func.insts, allocation, edit_cursor, d) => {}
            MInst::Extend {
                signed,
                from,
                to,
                dst: Reg::Physical(dst_p),
                src: Reg::Physical(src_p),
            } if !keeps_defs && mirrors.known_imm(src_p).is_some() => {
                let v = mirrors.known_imm(src_p).unwrap();
                let res = match (signed, from) {
                    (false, Width::W8) => i64::from(v as u8),
                    (false, Width::W16) => i64::from(v as u16),
                    (false, Width::W32) => i64::from(v as u32),
                    (true, Width::W8) => i64::from(v as i8),
                    (true, Width::W16) => i64::from(v as i16),
                    (true, Width::W32) => i64::from(v as i32),
                    (_, Width::W64) => v,
                };
                let norm = if to == Width::W64 { res } else { i64::from(res as u32) };
                if norm == 0 && live.flags_dead_after(eff_inst, &code.func.insts, allocation, PReg::new(RegClass::Int, 0)) {
                    if !mirrors.zeroed.contains(dst_p) {
                        emitter.put(Inst::AluRR {
                            op: AluOp::Xor,
                            width: Width::W32,
                            dst: preg_gpr(dst_p),
                            src: preg_gpr(dst_p),
                        });
                        mirrors.flags = None;
                        mirrors.cmp_flags = None;
                        mirrors.setcc_flags = None;
                        mirrors.forget(dst_p);
                        mirrors.set_imm(dst_p, 0);
                    }
                } else if !mirrors.has_exact_imm(to, dst_p, norm) {
                    let (mw, mi) = if to != Width::W64 || (0..=i64::from(u32::MAX)).contains(&norm) {
                        (Width::W32, i64::from(norm as u32))
                    } else {
                        (Width::W64, norm)
                    };
                    emitter.put(Inst::MovRI {
                        width: mw,
                        dst: preg_gpr(dst_p),
                        imm: mi,
                    });
                    mirrors.forget(dst_p);
                    mirrors.set_imm(dst_p, norm);
                    if mw == Width::W32 {
                        mirrors.zext32.insert(dst_p);
                    }
                }
            }
            MInst::Extend {
                signed: false,
                from,
                dst: Reg::Physical(dst_p),
                src: Reg::Physical(src_p),
                ..
            } if mirrors.is_zext(src_p, from) => {
                let same_val = !keeps_defs
                    && ((mirrors.zeroed.contains(dst_p) && mirrors.zeroed.contains(src_p))
                        || (mirrors.known_imm(src_p).is_some()
                            && mirrors.known_imm(src_p) == mirrors.known_imm(dst_p)
                            && mirrors.is_zext(dst_p, from)));
                if dst_p != src_p && !mirrors.is_alias(dst_p, src_p) && !same_val {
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
                let next_uses_eq_ne = if inst + 1 < seg_end && copied == BLOCK_NONE {
                    matches!(
                        code.func.insts[inst as usize + 1],
                        MInst::Jcc {
                            cond: Cond::E | Cond::Ne,
                            ..
                        } | MInst::Setcc {
                            cond: Cond::E | Cond::Ne,
                            ..
                        } | MInst::Cmov {
                            cond: Cond::E | Cond::Ne,
                            ..
                        } | MInst::CmovMem {
                            cond: Cond::E | Cond::Ne,
                            ..
                        }
                    )
                } else {
                    false
                };
                let next_jcc = if next_uses_eq_ne {
                    match code.func.insts[inst as usize + 1] {
                        MInst::Jcc { cond: c, .. } => Some(c),
                        _ => None,
                    }
                } else {
                    None
                };
                let redundant = match mirrors.flags {
                    Some((freg, fw, true)) if freg == l && fw == width => true,
                    Some((freg, fw, false)) if freg == l && fw == width => next_uses_eq_ne,
                    Some((freg, fw, _)) if freg == l && fw > width && mirrors.is_zext(l, width) => next_uses_eq_ne,
                    Some((freg, fw, _)) if freg == l && fw < width && mirrors.is_zext(l, fw) => next_uses_eq_ne,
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
                } else if !keeps_defs
                    && ((width == Width::W64 && mirrors.zext16.contains(l))
                        || (next_uses_eq_ne
                            && ((width == Width::W64 && mirrors.zext32.contains(l))
                                || (width == Width::W16 && mirrors.zext16.contains(l))
                                || (width == Width::W8 && mirrors.zext8.contains(l) && (4..8).contains(&preg_gpr(l).number())))))
                {
                    emitter.put(Inst::TestRR {
                        width: Width::W32,
                        dst: preg_gpr(l),
                        src: preg_gpr(l),
                    });
                    mirrors.flags = Some((l, Width::W32, true));
                    mirrors.cmp_flags = None;
                    mirrors.setcc_flags = None;
                } else {
                    emitter.inst(&physical, next_block);
                    mirrors.after_inst(&physical, keeps_defs);
                }
            }
            MInst::AluImm {
                op: op @ (AluOp::Add | AluOp::Sub | AluOp::And | AluOp::Or | AluOp::Xor),
                width: width @ (Width::W32 | Width::W64),
                dst: Reg::Physical(d),
                imm,
            } if !keeps_defs
                && live.flags_dead_after(inst, &code.func.insts, allocation, d)
                && (mirrors.known_imm(d).is_some()
                    || (imm == 0
                        && matches!(op, AluOp::Add | AluOp::Sub | AluOp::Or | AluOp::Xor)
                        && (width == Width::W64 || mirrors.zext32.contains(d)))) =>
            {
                if let Some(v) = mirrors.known_imm(d) {
                    let raw_res = match op {
                        AluOp::Add => v.wrapping_add(i64::from(imm)),
                        AluOp::Sub => v.wrapping_sub(i64::from(imm)),
                        AluOp::And => v & i64::from(imm),
                        AluOp::Or => v | i64::from(imm),
                        AluOp::Xor => v ^ i64::from(imm),
                        _ => unreachable!(),
                    };
                    let res = if width == Width::W32 { i64::from(raw_res as u32) } else { raw_res };
                    if res == 0 {
                        if !mirrors.zeroed.contains(d) {
                            emitter.put(Inst::AluRR {
                                op: AluOp::Xor,
                                width: Width::W32,
                                dst: preg_gpr(d),
                                src: preg_gpr(d),
                            });
                            mirrors.flags = None;
                            mirrors.cmp_flags = None;
                            mirrors.setcc_flags = None;
                            mirrors.forget(d);
                            mirrors.set_imm(d, 0);
                        }
                    } else if !mirrors.has_exact_imm(width, d, res) {
                        let (mw, mi) = if width == Width::W32 || (0..=i64::from(u32::MAX)).contains(&res) {
                            (Width::W32, i64::from(res as u32))
                        } else {
                            (Width::W64, res)
                        };
                        emitter.put(Inst::MovRI {
                            width: mw,
                            dst: preg_gpr(d),
                            imm: mi,
                        });
                        mirrors.forget(d);
                        mirrors.set_imm(d, res);
                        if mw == Width::W32 {
                            mirrors.zext32.insert(d);
                        }
                    }
                }
            }
            MInst::AluImm {
                op: AluOp::Cmp,
                width: Width::W8,
                dst: Reg::Physical(d),
                imm: 0,
            } if !inst_edits.iter().any(|edit| edit.after)
                && inst + 1 < seg_end
                && copied == BLOCK_NONE
                && matches!(
                    code.func.insts[inst as usize + 1],
                    MInst::Jcc {
                        cond: Cond::E | Cond::Ne,
                        ..
                    }
                )
                && matches!(mirrors.setcc_flags, Some((sreg, _)) if sreg == d) =>
            {
                let (_, cc) = mirrors.setcc_flags.unwrap();
                let jcc_cond = match code.func.insts[inst as usize + 1] {
                    MInst::Jcc { cond, .. } => cond,
                    _ => unreachable!(),
                };
                override_jcc = Some(if jcc_cond == Cond::Ne { cc } else { cc.invert() });
            }
            MInst::AluImm {
                op: AluOp::Cmp,
                width: Width::W64,
                dst: Reg::Physical(d),
                imm,
            } if imm > 0
                && !keeps_defs
                && (mirrors.zext16.contains(d)
                    || (mirrors.zext32.contains(d)
                        && inst + 1 < seg_end
                        && copied == BLOCK_NONE
                        && matches!(
                            code.func.insts[inst as usize + 1],
                            MInst::Jcc {
                                cond: Cond::E | Cond::Ne | Cond::B | Cond::Be | Cond::A | Cond::Ae,
                                ..
                            }
                        ))) =>
            {
                emitter.put(Inst::AluRI {
                    op: AluOp::Cmp,
                    width: Width::W32,
                    dst: preg_gpr(d),
                    imm,
                });
                mirrors.flags = None;
                mirrors.cmp_flags = Some(CmpFlags::Imm(
                    d,
                    if mirrors.zext16.contains(d) { Width::W64 } else { Width::W32 },
                    imm,
                ));
                mirrors.setcc_flags = None;
            }
            MInst::Alu {
                op: AluOp::Cmp,
                width: Width::W64,
                dst: Reg::Physical(d),
                src: Reg::Physical(s),
            } if !keeps_defs
                && ((mirrors.zext16.contains(d) && mirrors.zext16.contains(s))
                    || (mirrors.zext32.contains(d)
                        && mirrors.zext32.contains(s)
                        && inst + 1 < seg_end
                        && copied == BLOCK_NONE
                        && matches!(
                            code.func.insts[inst as usize + 1],
                            MInst::Jcc {
                                cond: Cond::E | Cond::Ne | Cond::B | Cond::Be | Cond::A | Cond::Ae,
                                ..
                            }
                        ))) =>
            {
                emitter.put(Inst::AluRR {
                    op: AluOp::Cmp,
                    width: Width::W32,
                    dst: preg_gpr(d),
                    src: preg_gpr(s),
                });
                mirrors.flags = None;
                mirrors.cmp_flags = Some(CmpFlags::RR(
                    d,
                    s,
                    if mirrors.zext16.contains(d) && mirrors.zext16.contains(s) {
                        Width::W64
                    } else {
                        Width::W32
                    },
                ));
                mirrors.setcc_flags = None;
            }
            MInst::AluImm {
                op: op @ (AluOp::Or | AluOp::Xor),
                width: Width::W64,
                dst: Reg::Physical(d),
                imm,
            } if imm >= 0 && !keeps_defs && mirrors.zext32.contains(d) && live.flags_dead_after(inst, &code.func.insts, allocation, d) => {
                emitter.put(Inst::AluRI {
                    op,
                    width: Width::W32,
                    dst: preg_gpr(d),
                    imm,
                });
                mirrors.after_inst(&physical, keeps_defs);
            }
            MInst::Alu {
                op: op @ (AluOp::And | AluOp::Or | AluOp::Xor),
                width: Width::W64,
                dst: Reg::Physical(d),
                src: Reg::Physical(s),
            } if !keeps_defs
                && ((op == AluOp::And && (mirrors.zext32.contains(d) || mirrors.zext32.contains(s)))
                    || (op != AluOp::And && mirrors.zext32.contains(d) && mirrors.zext32.contains(s)))
                && live.flags_dead_after(inst, &code.func.insts, allocation, d) =>
            {
                emitter.put(Inst::AluRR {
                    op,
                    width: Width::W32,
                    dst: preg_gpr(d),
                    src: preg_gpr(s),
                });
                mirrors.after_inst(&physical, keeps_defs);
            }
            MInst::AluImm {
                op: AluOp::And,
                width: Width::W32 | Width::W64,
                dst: Reg::Physical(d),
                imm: imm @ (0xff | 0xffff),
            } if !keeps_defs && live.flags_dead_after(inst, &code.func.insts, allocation, d) => {
                let from = if imm == 0xff { ExtendFrom::W8 } else { ExtendFrom::W16 };
                let g = preg_gpr(d);
                emitter.put(Inst::MovzxRR {
                    from,
                    to: Width::W32,
                    dst: g,
                    src: g,
                });
                mirrors.forget(d);
                if imm == 0xff {
                    mirrors.zext8.insert(d);
                }
                mirrors.zext16.insert(d);
                mirrors.zext32.insert(d);
            }
            MInst::AluImm {
                op: AluOp::And,
                width: Width::W64,
                dst: Reg::Physical(d),
                imm,
            } if imm >= 0 => {
                emitter.put(Inst::AluRI {
                    op: AluOp::And,
                    width: Width::W32,
                    dst: preg_gpr(d),
                    imm,
                });
                mirrors.after_inst(&physical, keeps_defs);
            }
            MInst::AluImm {
                op: op @ (AluOp::Add | AluOp::Sub),
                width: width @ (Width::W32 | Width::W64),
                dst: Reg::Physical(d),
                imm: imm @ (1 | -1),
            } if live.flags_no_cf_after(inst, &code.func.insts, allocation) => {
                let is_inc = (op == AluOp::Add) == (imm == 1);
                let g = preg_gpr(d);
                if is_inc {
                    emitter.put(Inst::Inc { width, dst: g });
                } else {
                    emitter.put(Inst::Dec { width, dst: g });
                }
                mirrors.forget(d);
                if width == Width::W32 {
                    mirrors.zext32.insert(d);
                }
                mirrors.flags = Some((d, width, false));
                mirrors.cmp_flags = None;
                mirrors.setcc_flags = None;
            }
            MInst::AluMemImm {
                op: op @ (AluOp::Add | AluOp::Sub),
                width,
                dst,
                imm: imm @ (1 | -1),
            } if live.flags_no_cf_after(inst, &code.func.insts, allocation) => {
                let mem = emitter.mem_with_mirrors(&dst, mirrors, emitter.stencil);
                let is_inc = (op == AluOp::Add) == (imm == 1);
                if is_inc {
                    emitter.put(Inst::IncM { width, dst: mem });
                } else {
                    emitter.put(Inst::DecM { width, dst: mem });
                }
                mirrors.after_inst(&physical, keeps_defs);
            }
            MInst::TestImm {
                width,
                left: Reg::Physical(l),
                imm,
            } if width != Width::W8
                && ((0..=0x7f).contains(&imm)
                    || ((0x80..=0xff).contains(&imm)
                        && inst + 1 < seg_end
                        && copied == BLOCK_NONE
                        && matches!(
                            code.func.insts[inst as usize + 1],
                            MInst::Jcc {
                                cond: Cond::E | Cond::Ne,
                                ..
                            }
                        ))) =>
            {
                emitter.put(Inst::TestRI {
                    width: Width::W8,
                    dst: preg_gpr(l),
                    imm,
                });
                mirrors.flags = None;
                mirrors.cmp_flags = None;
                mirrors.setcc_flags = None;
            }
            MInst::TestImm {
                width: Width::W64,
                left: Reg::Physical(l),
                imm,
            } if imm >= 0 => {
                emitter.put(Inst::TestRI {
                    width: Width::W32,
                    dst: preg_gpr(l),
                    imm,
                });
                mirrors.flags = None;
                mirrors.cmp_flags = None;
                mirrors.setcc_flags = None;
            }
            MInst::TestMemImm { width, dst, imm }
                if width != Width::W8
                    && ((0..=0x7f).contains(&imm)
                        || ((0x80..=0xff).contains(&imm)
                            && inst + 1 < seg_end
                            && copied == BLOCK_NONE
                            && matches!(
                                code.func.insts[inst as usize + 1],
                                MInst::Jcc {
                                    cond: Cond::E | Cond::Ne,
                                    ..
                                }
                            ))) =>
            {
                let mem = emitter.mem_with_mirrors(&dst, mirrors, emitter.stencil);
                emitter.put(Inst::TestMI {
                    width: Width::W8,
                    dst: mem,
                    imm,
                });
                mirrors.flags = None;
                mirrors.cmp_flags = None;
                mirrors.setcc_flags = None;
            }
            MInst::TestMemImm {
                width: Width::W64,
                dst,
                imm,
            } if imm >= 0 => {
                let mem = emitter.mem_with_mirrors(&dst, mirrors, emitter.stencil);
                emitter.put(Inst::TestMI {
                    width: Width::W32,
                    dst: mem,
                    imm,
                });
                mirrors.flags = None;
                mirrors.cmp_flags = None;
                mirrors.setcc_flags = None;
            }
            MInst::AluImm {
                op: AluOp::Cmp,
                width: Width::W8,
                dst: Reg::Physical(d),
                imm,
            } if (1..=0x7f).contains(&imm)
                && preg_gpr(d) != Gpr::Rax
                && mirrors.zext8.contains(d)
                && inst + 1 < seg_end
                && copied == BLOCK_NONE
                && matches!(
                    code.func.insts[inst as usize + 1],
                    MInst::Jcc {
                        cond: Cond::E | Cond::Ne | Cond::B | Cond::Ae | Cond::Be | Cond::A,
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
                mirrors.cmp_flags = None;
                mirrors.setcc_flags = None;
            }
            MInst::Lea {
                dst: Reg::Physical(d),
                src:
                    Amode::Base {
                        base: Reg::Physical(b),
                        index: None,
                        disp: 0,
                    },
            } => {
                if d != b && !mirrors.is_alias(d, b) {
                    emitter.put(Inst::MovRR {
                        width: Width::W64,
                        dst: preg_gpr(d),
                        src: preg_gpr(b),
                    });
                    if !keeps_defs {
                        mirrors.record_copy(d, b);
                    } else {
                        mirrors.forget(d);
                    }
                }
            }
            MInst::Lea32 {
                dst: Reg::Physical(d),
                src:
                    Amode::Base {
                        base: Reg::Physical(b),
                        index: None,
                        disp: 0,
                    },
            } => {
                if d != b || !mirrors.zext32.contains(d) {
                    emitter.put(Inst::MovRR {
                        width: Width::W32,
                        dst: preg_gpr(d),
                        src: preg_gpr(b),
                    });
                    mirrors.after_inst(&physical, keeps_defs);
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
                && (disp == 1 || disp == -1 || preg_gpr(d).low() == 4 || (preg_gpr(d) == Gpr::Rax && !(-128..=127).contains(&disp)))
                && live.flags_dead_after(inst, &code.func.insts, allocation, d) =>
            {
                let g = preg_gpr(d);
                if disp == 1 {
                    emitter.put(Inst::Inc { width: Width::W64, dst: g });
                    mirrors.forget(d);
                    mirrors.flags = Some((d, Width::W64, false));
                } else if disp == -1 {
                    emitter.put(Inst::Dec { width: Width::W64, dst: g });
                    mirrors.forget(d);
                    mirrors.flags = Some((d, Width::W64, false));
                } else {
                    emitter.put(Inst::AluRI {
                        op: AluOp::Add,
                        width: Width::W64,
                        dst: g,
                        imm: disp,
                    });
                    mirrors.forget(d);
                    mirrors.flags = Some((d, Width::W64, false));
                }
                mirrors.cmp_flags = None;
                mirrors.setcc_flags = None;
            }

            MInst::Lea {
                dst: Reg::Physical(d),
                src:
                    Amode::Base {
                        base: Reg::Physical(b),
                        index: Some((Reg::Physical(idx), Scale::S1)),
                        disp: 0,
                    },
            } if (d == b || d == idx) && live.flags_dead_after(inst, &code.func.insts, allocation, d) => {
                let other = if d == b { idx } else { b };
                emitter.put(Inst::AluRR {
                    op: AluOp::Add,
                    width: Width::W64,
                    dst: preg_gpr(d),
                    src: preg_gpr(other),
                });
                mirrors.forget(d);
                mirrors.flags = Some((d, Width::W64, false));
                mirrors.cmp_flags = None;
                mirrors.setcc_flags = None;
            }
            MInst::Lea32 {
                dst: Reg::Physical(d),
                src:
                    Amode::Base {
                        base: Reg::Physical(b),
                        index: Some((Reg::Physical(idx), Scale::S1)),
                        disp: 0,
                    },
            } if (d == b || d == idx) && live.flags_dead_after(inst, &code.func.insts, allocation, d) => {
                let other = if d == b { idx } else { b };
                emitter.put(Inst::AluRR {
                    op: AluOp::Add,
                    width: Width::W32,
                    dst: preg_gpr(d),
                    src: preg_gpr(other),
                });
                mirrors.forget(d);
                mirrors.zext32.insert(d);
                mirrors.flags = Some((d, Width::W32, false));
                mirrors.cmp_flags = None;
                mirrors.setcc_flags = None;
            }
            MInst::Rorx {
                width,
                dst: Reg::Physical(d),
                src: Reg::Physical(s),
                amount,
            } if d == s && live.flags_dead_after(inst, &code.func.insts, allocation, d) => {
                let bits = if width == Width::W32 { 32u8 } else { 64u8 };
                let (op, imm) = if amount >= bits / 2 {
                    (ShiftOp::Rol, bits - amount)
                } else {
                    (ShiftOp::Ror, amount)
                };
                emitter.put(Inst::ShiftRI {
                    op,
                    width,
                    dst: preg_gpr(d),
                    amount: imm,
                });
                mirrors.forget(d);
                if width == Width::W32 {
                    mirrors.zext32.insert(d);
                }
                mirrors.flags = None;
                mirrors.cmp_flags = None;
                mirrors.setcc_flags = None;
            }
            MInst::Lea32 {
                dst: Reg::Physical(d),
                src:
                    Amode::Base {
                        base: Reg::Physical(b),
                        index: None,
                        disp: disp @ (1 | -1),
                    },
            } if d == b && live.flags_dead_after(inst, &code.func.insts, allocation, d) => {
                let g = preg_gpr(d);
                if disp == 1 {
                    emitter.put(Inst::Inc { width: Width::W32, dst: g });
                } else {
                    emitter.put(Inst::Dec { width: Width::W32, dst: g });
                }
                mirrors.forget(d);
                mirrors.zext32.insert(d);
                mirrors.flags = Some((d, Width::W32, false));
                mirrors.cmp_flags = None;
                mirrors.setcc_flags = None;
            }
            MInst::Alu {
                op: op @ (AluOp::And | AluOp::Or | AluOp::Xor),
                width: Width::W32,
                dst: Reg::Physical(d),
                src: Reg::Physical(s),
            } if !keeps_defs
                && !fused_copy_next
                && !inst_edits.iter().any(|edit| edit.after)
                && inst + 1 < seg_end
                && copied == BLOCK_NONE
                && (edit_cursor == allocation.edits.len() || allocation.edits[edit_cursor].inst != inst + 1)
                && {
                    let mut next_phys = code.func.insts[inst as usize + 1];
                    next_phys.instantiate(allocation.inst_pregs(inst + 1));
                    matches!(
                        next_phys,
                        MInst::Test {
                            width: Width::W8,
                            left: Reg::Physical(l),
                            right: Reg::Physical(r),
                        } if l == d && r == d
                    ) || matches!(
                        next_phys,
                        MInst::AluImm {
                            op: AluOp::Cmp,
                            width: Width::W8,
                            dst: Reg::Physical(l),
                            imm: 0,
                        } if l == d
                    )
                }
                && live.gpr_dead_after(inst + 1, &code.func.insts, allocation, edit_cursor, d) =>
            {
                if op == AluOp::And {
                    emitter.put(Inst::TestRR {
                        width: Width::W8,
                        dst: preg_gpr(d),
                        src: preg_gpr(s),
                    });
                } else {
                    emitter.put(Inst::AluRR {
                        op,
                        width: Width::W8,
                        dst: preg_gpr(d),
                        src: preg_gpr(s),
                    });
                    mirrors.forget(d);
                }
                mirrors.flags = None;
                mirrors.cmp_flags = None;
                mirrors.setcc_flags = None;
                inst += 2;
                continue;
            }
            MInst::AluImm {
                op: AluOp::Add | AluOp::Sub | AluOp::Or | AluOp::Xor,
                width: Width::W64,
                dst: Reg::Physical(d),
                imm: 0,
            } if live.flags_dead_after(inst, &code.func.insts, allocation, d) => {}
            MInst::AluImm {
                op: AluOp::And,
                width: Width::W64,
                dst: Reg::Physical(d),
                imm: -1,
            } if live.flags_dead_after(inst, &code.func.insts, allocation, d) => {}
            MInst::AluImm {
                op: AluOp::And,
                width: Width::W32 | Width::W64,
                dst: Reg::Physical(d),
                imm: 0,
            } if live.flags_dead_after(inst, &code.func.insts, allocation, d) => {
                let g = preg_gpr(d);
                emitter.put(Inst::AluRR {
                    op: AluOp::Xor,
                    width: Width::W32,
                    dst: g,
                    src: g,
                });
                mirrors.forget(d);
                if !keeps_defs {
                    mirrors.zeroed.insert(d);
                    mirrors.zext8.insert(d);
                    mirrors.zext16.insert(d);
                    mirrors.zext32.insert(d);
                    mirrors.set_imm(d, 0);
                }
                mirrors.flags = None;
                mirrors.cmp_flags = None;
                mirrors.setcc_flags = None;
            }
            MInst::AluImm {
                op: op @ (AluOp::Add | AluOp::Sub),
                width: width @ (Width::W32 | Width::W64),
                dst: Reg::Physical(d),
                imm: 128,
            } if live.flags_dead_after(inst, &code.func.insts, allocation, d) => {
                let flipped = if op == AluOp::Add { AluOp::Sub } else { AluOp::Add };
                emitter.put(Inst::AluRI {
                    op: flipped,
                    width,
                    dst: preg_gpr(d),
                    imm: -128,
                });
                mirrors.forget(d);
                if width == Width::W32 && !keeps_defs {
                    mirrors.zext32.insert(d);
                }
                mirrors.flags = None;
                mirrors.cmp_flags = None;
                mirrors.setcc_flags = None;
            }
            MInst::TestImm {
                width: width @ (Width::W32 | Width::W64),
                left: Reg::Physical(l),
                imm: -1,
            } => {
                let g = preg_gpr(l);
                emitter.put(Inst::TestRR { width, dst: g, src: g });
                mirrors.flags = Some((l, width, true));
                mirrors.cmp_flags = None;
                mirrors.setcc_flags = None;
            }
            MInst::AluImm {
                op: AluOp::And,
                width: Width::W32 | Width::W64,
                dst: Reg::Physical(d),
                imm: 0xff,
            } if mirrors.is_zext(d, Width::W8) && live.flags_dead_after(inst, &code.func.insts, allocation, d) => {}
            MInst::AluImm {
                op: AluOp::And,
                width: Width::W32 | Width::W64,
                dst: Reg::Physical(d),
                imm: 0xffff,
            } if mirrors.is_zext(d, Width::W16) && live.flags_dead_after(inst, &code.func.insts, allocation, d) => {}
            MInst::AluImm {
                op: AluOp::Cmp,
                width,
                dst: Reg::Physical(d),
                imm,
            } if imm != 0 && mirrors.cmp_flags == Some(CmpFlags::Imm(d, width, imm)) => {}
            MInst::Alu {
                op: AluOp::Cmp,
                width,
                dst: Reg::Physical(d),
                src: Reg::Physical(s),
            } if mirrors.cmp_flags == Some(CmpFlags::RR(d, s, width)) => {}
            MInst::Alu {
                op: AluOp::Add,
                width: width @ (Width::W32 | Width::W64),
                dst: Reg::Physical(d),
                src: Reg::Physical(s),
            } if !keeps_defs
                && !fused_copy_next
                && copied == BLOCK_NONE
                && mirrors.cmp_flags.is_some()
                && preg_gpr(d) != Gpr::Rsp
                && preg_gpr(s) != Gpr::Rsp
                && {
                    let cf = mirrors.cmp_flags.unwrap();
                    let touches_cf = |p: PReg| match cf {
                        CmpFlags::RR(a, b, _) => p == a || p == b,
                        CmpFlags::Imm(a, _, _) => p == a,
                    };
                    if touches_cf(d) {
                        false
                    } else {
                        let mut found = false;
                        let limit = seg_end.min(inst + 5);
                        let mut ec = edit_cursor;
                        for j in (inst + 1)..limit {
                            while ec < allocation.edits.len() && allocation.edits[ec].inst < j {
                                ec += 1;
                            }
                            if ec < allocation.edits.len() && allocation.edits[ec].inst == j {
                                break;
                            }
                            let mut next_phys = code.func.insts[j as usize];
                            next_phys.instantiate(allocation.inst_pregs(j));
                            let matches_cf = match (cf, next_phys) {
                                (
                                    CmpFlags::RR(a, b, w),
                                    MInst::Alu {
                                        op: AluOp::Cmp,
                                        width: nw,
                                        dst: Reg::Physical(na),
                                        src: Reg::Physical(nb),
                                    },
                                ) => na == a && nb == b && nw == w,
                                (
                                    CmpFlags::Imm(a, w, imm),
                                    MInst::AluImm {
                                        op: AluOp::Cmp,
                                        width: nw,
                                        dst: Reg::Physical(na),
                                        imm: nimm,
                                    },
                                ) => na == a && nw == w && nimm == imm,
                                _ => false,
                            };
                            if matches_cf {
                                found = true;
                                break;
                            }
                            if !next_phys.preserves_flags() {
                                break;
                            }
                            let mut reads_flags = false;
                            if matches!(
                                next_phys,
                                MInst::Jcc { .. } | MInst::Setcc { .. } | MInst::Cmov { .. } | MInst::CmovMem { .. }
                            ) {
                                reads_flags = true;
                            }
                            if reads_flags {
                                break;
                            }
                            let mut clobbers_cf = false;
                            next_phys.visit(&mut |r, k| {
                                if k != OperandKind::Use
                                    && let Reg::Physical(p) = *r
                                    && touches_cf(p)
                                {
                                    clobbers_cf = true;
                                }
                            });
                            if clobbers_cf {
                                break;
                            }
                        }
                        found
                    }
                } =>
            {
                emitter.put(Inst::Lea {
                    width,
                    dst: preg_gpr(d),
                    src: Mem::indexed(preg_gpr(d), preg_gpr(s), crate::inst::Scale::S1, 0),
                });
                mirrors.forget(d);
                if width == Width::W32 {
                    mirrors.zext32.insert(d);
                }
            }
            MInst::Alu {
                op: AluOp::Cmp,
                width,
                dst: Reg::Physical(d),
                src: Reg::Physical(s),
            } if !keeps_defs
                && !fused_copy_next
                && copied == BLOCK_NONE
                && !inst_edits.iter().any(|e| e.after)
                && upcoming_setcc_dst(code, allocation, edit_cursor, inst, seg_end, &physical, mirrors).is_some() =>
            {
                if let Some(sd) = upcoming_setcc_dst(code, allocation, edit_cursor, inst, seg_end, &physical, mirrors) {
                    emitter.put(Inst::AluRR {
                        op: AluOp::Xor,
                        width: Width::W32,
                        dst: preg_gpr(sd),
                        src: preg_gpr(sd),
                    });
                    mirrors.forget(sd);
                    mirrors.set_imm(sd, 0);
                    mirrors.zeroed.insert(sd);
                }
                emitter.put(Inst::AluRR {
                    op: AluOp::Cmp,
                    width,
                    dst: preg_gpr(d),
                    src: preg_gpr(s),
                });
                mirrors.after_inst(&physical, keeps_defs);
            }
            MInst::AluMem {
                op: AluOp::Cmp,
                width,
                dst: Reg::Physical(d),
                src,
            } if !keeps_defs
                && !fused_copy_next
                && copied == BLOCK_NONE
                && !inst_edits.iter().any(|e| e.after)
                && upcoming_setcc_dst(code, allocation, edit_cursor, inst, seg_end, &physical, mirrors).is_some() =>
            {
                if let Some(sd) = upcoming_setcc_dst(code, allocation, edit_cursor, inst, seg_end, &physical, mirrors) {
                    emitter.put(Inst::AluRR {
                        op: AluOp::Xor,
                        width: Width::W32,
                        dst: preg_gpr(sd),
                        src: preg_gpr(sd),
                    });
                    mirrors.forget(sd);
                    mirrors.set_imm(sd, 0);
                    mirrors.zeroed.insert(sd);
                }
                let src_mem = emitter.mem_with_mirrors(&src, mirrors, emitter.stencil);
                emitter.put(Inst::AluRM {
                    op: AluOp::Cmp,
                    width,
                    dst: preg_gpr(d),
                    src: src_mem,
                });
                mirrors.after_inst(&physical, keeps_defs);
            }
            MInst::AluImm {
                op: AluOp::Cmp,
                width,
                dst: Reg::Physical(d),
                imm,
            } if imm != 0
                && !keeps_defs
                && !fused_copy_next
                && copied == BLOCK_NONE
                && !inst_edits.iter().any(|e| e.after)
                && upcoming_setcc_dst(code, allocation, edit_cursor, inst, seg_end, &physical, mirrors).is_some() =>
            {
                if let Some(sd) = upcoming_setcc_dst(code, allocation, edit_cursor, inst, seg_end, &physical, mirrors) {
                    emitter.put(Inst::AluRR {
                        op: AluOp::Xor,
                        width: Width::W32,
                        dst: preg_gpr(sd),
                        src: preg_gpr(sd),
                    });
                    mirrors.forget(sd);
                    mirrors.set_imm(sd, 0);
                    mirrors.zeroed.insert(sd);
                }
                emitter.put(Inst::AluRI {
                    op: AluOp::Cmp,
                    width,
                    dst: preg_gpr(d),
                    imm,
                });
                mirrors.after_inst(&physical, keeps_defs);
            }
            MInst::AluImm {
                op: AluOp::Cmp,
                width,
                dst: Reg::Physical(d),
                imm: 0,
            } => {
                let next_is_jcc_eq = inst + 1 < seg_end
                    && copied == BLOCK_NONE
                    && matches!(
                        code.func.insts[inst as usize + 1],
                        MInst::Jcc {
                            cond: Cond::E | Cond::Ne,
                            ..
                        }
                    );
                let redundant = match mirrors.flags {
                    Some((freg, fw, true)) if freg == d && fw == width => true,
                    Some((freg, fw, false)) if freg == d && fw == width => next_is_jcc_eq,
                    Some((freg, fw, _)) if freg == d && fw > width && mirrors.is_zext(d, width) => next_is_jcc_eq,
                    Some((freg, fw, _)) if freg == d && fw < width && mirrors.is_zext(d, fw) => next_is_jcc_eq,
                    _ => false,
                };
                if !redundant {
                    if !keeps_defs
                        && !fused_copy_next
                        && copied == BLOCK_NONE
                        && !inst_edits.iter().any(|e| e.after)
                        && let Some(sd) = upcoming_setcc_dst(code, allocation, edit_cursor, inst, seg_end, &physical, mirrors)
                    {
                        emitter.put(Inst::AluRR {
                            op: AluOp::Xor,
                            width: Width::W32,
                            dst: preg_gpr(sd),
                            src: preg_gpr(sd),
                        });
                        mirrors.forget(sd);
                        mirrors.set_imm(sd, 0);
                        mirrors.zeroed.insert(sd);
                    }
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
            } if mirrors.find_slot_store(slot, offset, StoreKind::Vec128).is_some() => {
                let held = mirrors.find_slot_store(slot, offset, StoreKind::Vec128).expect("matched");
                if dst_p != held && !mirrors.is_alias(dst_p, held) {
                    if emitter.uses_ymm {
                        emitter.put(Inst::VexMovYmm {
                            dst: preg_xmm(dst_p),
                            src: preg_xmm(held),
                        });
                    } else {
                        emitter.put(Inst::MovapsRR {
                            dst: preg_xmm(dst_p),
                            src: preg_xmm(held),
                        });
                    }
                    if !keeps_defs {
                        mirrors.record_copy(dst_p, held);
                    }
                }
            }
            MInst::FloatLoad {
                precision,
                dst: Reg::Physical(dst_p),
                src: Amode::Slot { slot, offset },
            } if mirrors.find_slot_store(slot, offset, StoreKind::Float(precision)).is_some() => {
                let held = mirrors.find_slot_store(slot, offset, StoreKind::Float(precision)).expect("matched");
                if dst_p != held && !mirrors.is_alias(dst_p, held) {
                    if emitter.uses_ymm {
                        emitter.put(Inst::VexMovYmm {
                            dst: preg_xmm(dst_p),
                            src: preg_xmm(held),
                        });
                    } else {
                        emitter.put(Inst::MovapsRR {
                            dst: preg_xmm(dst_p),
                            src: preg_xmm(held),
                        });
                    }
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
            } if mirrors.find_slot_store(slot, offset, StoreKind::Gpr(width)).is_some() => {
                let held = mirrors.find_slot_store(slot, offset, StoreKind::Gpr(width)).expect("matched");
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
            MInst::Jmp { target } if !emitter.stencil && next_block != Some(target) => {
                let tblk = code.func.blocks[target as usize];
                let single_no_edit =
                    tblk.insts_end == tblk.insts_start + 1 && allocation.edits.binary_search_by_key(&tblk.insts_start, |e| e.inst).is_err();
                if single_no_edit {
                    match code.func.insts[tblk.insts_start as usize] {
                        MInst::Trap => {
                            emitter.put(Inst::Ud2);
                        }
                        MInst::Unreachable if emitter.encoder.offset() > 0 => {}
                        MInst::Ret { .. }
                            if emitter.frame.frame_bytes == 0 && emitter.frame.saved.is_empty() && !emitter.frame.frame_pointer =>
                        {
                            emitter.emit_vzeroupper_if_dirty();
                            emitter.put(Inst::Ret);
                        }
                        _ => emitter.inst(&physical, next_block),
                    }
                } else {
                    emitter.inst(&physical, next_block);
                }
            }
            _ => {
                let mut emitted = physical;
                if !emitter.stencil
                    && mirrors.has_stack_addr != 0
                    && let Some(amode) = inst_amode_mut(&mut emitted)
                    && let Amode::Slot { slot, offset } = *amode
                {
                    let default_mem = emitter.frame.slot_mem(slot, offset);
                    if let Mem::Base {
                        base: Gpr::Rsp,
                        index: None,
                        disp,
                    } = default_mem
                        && disp != 0
                    {
                        let rsp_off = emitter.frame.slot_rsp_offset(slot, offset);
                        if let Some((base_gpr, delta)) = mirrors.find_near_stack_addr(rsp_off, disp >= 128) {
                            *amode = Amode::Base {
                                base: Reg::Physical(crate::minst::gpr_preg(base_gpr)),
                                index: None,
                                disp: delta,
                            };
                        }
                    }
                }
                emitter.inst(&emitted, next_block);
                mirrors.after_inst(&physical, keeps_defs);
            }
        }
        let next_inst = inst + 1;
        let next_is_simple = next_inst < seg_end
            && copied == BLOCK_NONE
            && !matches!(
                code.func.insts[next_inst as usize],
                MInst::Call { .. }
                    | MInst::Jmp { .. }
                    | MInst::Jcc { .. }
                    | MInst::TailCall { .. }
                    | MInst::Ret { .. }
                    | MInst::Trap
                    | MInst::Unreachable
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
        let eff_inst = if fused_copy_next { inst + 1 } else { inst };
        emitter.flags_live = !live.flags_dead_after(eff_inst, &code.func.insts, allocation, PReg::new(RegClass::Int, 0));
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
                mirrors.add_slot(from_reg, slot);
                elided_slot = Some(slot);
                continue;
            }
            emitter.edit_move(edit.class, edit.from, edit.to, mirrors);
        }
        inst += if fused_copy_next { 2 } else { 1 };
    }
    if let Some((_, target_label)) = tail_jump {
        emitter.put(Inst::Jmp {
            target: Label(target_label),
        });
    }
}

const BLOCK_NONE: u32 = u32::MAX;
const LOOP_ALIGN_BYTES: u32 = 16;

fn compute_machine_loops(func: &MachFunction<MInst>, forward: &[u32], tables: &[Vec<u32>], s: &mut EmitScratch) -> bool {
    let count = func.blocks.len();
    if count <= 1 {
        return false;
    }
    let mut has_backward = false;
    for (index, block) in func.blocks.iter().enumerate() {
        match func.insts[block.insts_end as usize - 1] {
            MInst::Jmp { target } if forward[target as usize] as usize <= index => {
                has_backward = true;
                break;
            }
            MInst::Jcc { taken, not_taken, .. }
                if forward[not_taken as usize] as usize <= index || forward[taken as usize] as usize <= index =>
            {
                has_backward = true;
                break;
            }
            MInst::JumpTable { table, .. } if tables[table as usize].iter().any(|&t| forward[t as usize] as usize <= index) => {
                has_backward = true;
                break;
            }
            _ => {}
        }
    }
    if !has_backward {
        return false;
    }
    refill(&mut s.loop_depth, count, 0);
    refill(&mut s.loop_header, count, u32::MAX);
    refill(&mut s.loop_succs, count, [u32::MAX; 2]);
    refill(&mut s.loop_succ_len, count, 0);
    for (index, block) in func.blocks.iter().enumerate() {
        match func.insts[block.insts_end as usize - 1] {
            MInst::Jmp { target } => {
                s.loop_succs[index][0] = forward[target as usize];
                s.loop_succ_len[index] = 1;
            }
            MInst::Jcc { taken, not_taken, .. } => {
                s.loop_succs[index][0] = forward[not_taken as usize];
                s.loop_succs[index][1] = forward[taken as usize];
                s.loop_succ_len[index] = 2;
            }
            MInst::JumpTable { table, .. } => {
                s.loop_succs[index][0] = table;
                s.loop_succ_len[index] = u8::MAX;
            }
            _ => {}
        }
    }
    refill(&mut s.loop_state, count, 0);
    s.loop_stack.clear();
    s.loop_backedges.clear();
    s.loop_state[0] = 1;
    s.loop_stack.push((0, 0));
    while let Some((b, idx)) = s.loop_stack.last_mut() {
        let bi = *b as usize;
        let slen = s.loop_succ_len[bi];
        let next_opt = if slen == u8::MAX {
            let tbl = &tables[s.loop_succs[bi][0] as usize];
            if (*idx as usize) < tbl.len() {
                let target = forward[tbl[*idx as usize] as usize];
                *idx += 1;
                Some(target)
            } else {
                None
            }
        } else if *idx < u32::from(slen) {
            let target = s.loop_succs[bi][*idx as usize];
            *idx += 1;
            Some(target)
        } else {
            None
        };
        if let Some(next) = next_opt {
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
        let len = s.loop_succ_len[index];
        if len == u8::MAX {
            for &t in &tables[s.loop_succs[index][0] as usize] {
                s.loop_preds_start[forward[t as usize] as usize + 1] += 1;
            }
        } else if len >= 1 {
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
        let len = s.loop_succ_len[index];
        if len == u8::MAX {
            for &t in &tables[s.loop_succs[index][0] as usize] {
                let a = forward[t as usize] as usize;
                let slot = &mut s.loop_preds_start[a];
                s.loop_preds[*slot as usize] = index as u32;
                *slot += 1;
            }
        } else if len >= 1 {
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
    if s.loop_backedges.len() > 1 {
        s.loop_backedges.sort_unstable_by_key(|&(latch, header)| (header, latch));
    }
    let mut gen_id = 0u32;
    let mut idx = 0usize;
    while idx < s.loop_backedges.len() {
        let header = s.loop_backedges[idx].1;
        let mut group_end = idx + 1;
        while group_end < s.loop_backedges.len() && s.loop_backedges[group_end].1 == header {
            group_end += 1;
        }
        gen_id += 1;
        s.loop_bfs.clear();
        s.loop_seen[header as usize] = gen_id;
        for edge_i in idx..group_end {
            let latch = s.loop_backedges[edge_i].0;
            if latch != header && s.loop_seen[latch as usize] != gen_id {
                s.loop_seen[latch as usize] = gen_id;
                s.loop_bfs.push(latch);
            }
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
        idx = group_end;
    }
    true
}

fn block_order(
    func: &MachFunction<MInst>,
    tables: &[Vec<u32>],
    cold_blocks: &DenseBitSet<usize>,
    has_landing_pads: bool,
    s: &mut EmitScratch,
) {
    let count = func.blocks.len();
    let forward = std::mem::take(&mut s.forward);
    let mut cold = std::mem::take(&mut s.cold);
    refill(&mut cold, count, false);
    let mut any_cold = false;
    for index in cold_blocks.iter() {
        if index < count {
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
        if count > 1 {
            let mut reach = std::mem::take(&mut s.placed);
            refill(&mut reach, count, false);
            let mut stack = std::mem::take(&mut s.ready_stack);
            stack.clear();
            reach[0] = true;
            stack.push(0);
            while let Some(b) = stack.pop() {
                let blk = func.blocks[b as usize];
                if blk.insts_end <= blk.insts_start {
                    continue;
                }
                match func.insts[blk.insts_end as usize - 1] {
                    MInst::Jmp { target } => {
                        for t in [target, forward[target as usize]] {
                            if !reach[t as usize] {
                                reach[t as usize] = true;
                                stack.push(t);
                            }
                        }
                    }
                    MInst::Jcc { taken, not_taken, .. } => {
                        for t in [taken, forward[taken as usize], not_taken, forward[not_taken as usize]] {
                            if !reach[t as usize] {
                                reach[t as usize] = true;
                                stack.push(t);
                            }
                        }
                    }
                    MInst::JumpTable { table, .. } => {
                        for &target in &tables[table as usize] {
                            for t in [target, forward[target as usize]] {
                                if !reach[t as usize] {
                                    reach[t as usize] = true;
                                    stack.push(t);
                                }
                            }
                        }
                    }
                    _ => {}
                }
            }
            for (index, &seen) in reach.iter().enumerate() {
                if !seen {
                    cold[index] = true;
                    any_cold = true;
                }
            }
            s.placed = reach;
            s.ready_stack = stack;
        }
    }
    for (index, block) in func.blocks.iter().enumerate() {
        if matches!(func.insts[block.insts_end as usize - 1], MInst::Trap | MInst::Unreachable) {
            cold[index] = true;
            any_cold = true;
        }
    }
    if any_cold {
        loop {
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
                    MInst::JumpTable { table, .. } => {
                        let tbl = &tables[table as usize];
                        !tbl.is_empty() && tbl.iter().all(|&t| cold[forward[t as usize] as usize])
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
    let has_loops = compute_machine_loops(func, &forward, tables, s);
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
    let mut has_call = std::mem::take(&mut s.has_call);
    refill(&mut has_call, count, false);
    let mut reaches_loop = std::mem::take(&mut s.reaches_loop);
    refill(&mut reaches_loop, count, false);
    for (index, block) in func.blocks.iter().enumerate() {
        if cold[index] {
            continue;
        }
        for i in block.insts_start..block.insts_end {
            if matches!(func.insts[i as usize], MInst::Call { .. } | MInst::TailCall { .. }) {
                has_call[index] = true;
                break;
            }
        }
    }
    if has_loops {
        let mut queue = std::mem::take(&mut s.loop_queue);
        queue.clear();
        for (index, &depth) in loop_depth.iter().enumerate() {
            if depth > 0 && !cold[index] {
                reaches_loop[index] = true;
                queue.push(index as u32);
            }
        }
        let mut qpos = 0usize;
        while qpos < queue.len() {
            let cur = queue[qpos];
            qpos += 1;
            let p_start = s.loop_preds_start[cur as usize] as usize;
            let p_end = s.loop_preds_start[cur as usize + 1] as usize;
            for &pred in &s.loop_preds[p_start..p_end] {
                let pred = pred as usize;
                if !cold[pred] && !reaches_loop[pred] {
                    reaches_loop[pred] = true;
                    queue.push(pred as u32);
                }
            }
        }
        s.loop_queue = queue;
    }
    let mut rem_preds = std::mem::take(&mut s.rem_preds);
    refill(&mut rem_preds, count, 0);
    for (index, block) in func.blocks.iter().enumerate() {
        if (index > 0 && forward[index] != index as u32) || cold[index] {
            continue;
        }
        let idx = index as u32;
        match func.insts[block.insts_end as usize - 1] {
            MInst::Jmp { target } => {
                let t = forward[target as usize];
                if t != idx && (!has_loops || !s.loop_heads[t as usize] || loop_depth[idx as usize] < loop_depth[t as usize]) {
                    rem_preds[t as usize] += 1;
                }
            }
            MInst::Jcc { taken, not_taken, .. } => {
                let a = forward[not_taken as usize];
                let b = forward[taken as usize];
                if a != idx && (!has_loops || !s.loop_heads[a as usize] || loop_depth[idx as usize] < loop_depth[a as usize]) {
                    rem_preds[a as usize] += 1;
                }
                if b != idx && b != a && (!has_loops || !s.loop_heads[b as usize] || loop_depth[idx as usize] < loop_depth[b as usize]) {
                    rem_preds[b as usize] += 1;
                }
            }
            MInst::JumpTable { table, .. } => {
                for &target in &tables[table as usize] {
                    let t = forward[target as usize];
                    if t != idx && (!has_loops || !s.loop_heads[t as usize] || loop_depth[idx as usize] < loop_depth[t as usize]) {
                        rem_preds[t as usize] += 1;
                    }
                }
            }
            _ => {}
        }
    }
    let mut ready_stack = std::mem::take(&mut s.ready_stack);
    ready_stack.clear();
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
                if !placed[candidate as usize] && !cold[candidate as usize] {
                    chosen = Some(candidate);
                    break;
                }
            }
        }
        if chosen.is_none() && !cold_pass {
            while let Some(candidate) = ready_stack.pop() {
                if !placed[candidate as usize] && !cold[candidate as usize] {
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
                if !cold_pass && rem_preds[seed] > 0 {
                    if let Some(ready_idx) = (seed + 1..count).find(|&i| !placed[i] && !cold[i] && rem_preds[i] == 0) {
                        ready_idx as u32
                    } else {
                        seed as u32
                    }
                } else {
                    seed as u32
                }
            }
        };
        loop {
            placed[current as usize] = true;
            order.push(current);
            if has_loops {
                last_header = loop_header[current as usize];
            }
            let block = func.blocks[current as usize];
            let cur_depth = if has_loops { loop_depth[current as usize] } else { 0 };
            let cur_hdr = if has_loops { loop_header[current as usize] } else { u32::MAX };
            let has_unplaced_in_loop = |hdr: u32, placed: &[bool], cold: &[bool], s: &EmitScratch| -> bool {
                if hdr == u32::MAX {
                    return false;
                }
                let h = hdr as usize;
                let h_end = s.hdr_blocks_start[h + 1] as usize;
                (s.hdr_cursor[h] as usize..h_end).any(|i| {
                    let c = s.hdr_blocks[i] as usize;
                    !placed[c] && !cold[c]
                })
            };
            let next = match func.insts[block.insts_end as usize - 1] {
                MInst::Jmp { target } => {
                    let t = forward[target as usize];
                    if !cold_pass && t != current && rem_preds[t as usize] > 0 {
                        rem_preds[t as usize] -= 1;
                        if rem_preds[t as usize] == 0 && !placed[t as usize] && !cold[t as usize] {
                            ready_stack.push(t);
                        }
                    }
                    let leaves_open_loop = !cold_pass
                        && has_loops
                        && cur_depth > 0
                        && loop_depth[t as usize] < cur_depth
                        && has_unplaced_in_loop(cur_hdr, &placed, &cold, s);
                    if !leaves_open_loop
                        && !placed[t as usize]
                        && cold[t as usize] == cold_pass
                        && (cold_pass || rem_preds[t as usize] == 0 || ready_stack.is_empty() || (has_loops && s.loop_heads[t as usize]))
                    {
                        Some(t)
                    } else if !cold_pass
                        && placed[t as usize]
                        && has_loops
                        && s.loop_heads[t as usize]
                        && loop_header[current as usize] == t
                    {
                        let h = t as usize;
                        let h_end = s.hdr_blocks_start[h + 1] as usize;
                        let more_in_loop = (s.hdr_cursor[h] as usize..h_end).any(|i| {
                            let c = s.hdr_blocks[i] as usize;
                            !placed[c] && !cold[c]
                        });
                        if more_in_loop {
                            None
                        } else {
                            let hblk = func.blocks[h];
                            match func.insts[hblk.insts_end as usize - 1] {
                                MInst::Jcc { taken, not_taken, .. } => {
                                    let ta = forward[not_taken as usize];
                                    let tb = forward[taken as usize];
                                    let cur_d = loop_depth[current as usize];
                                    if !placed[ta as usize]
                                        && !cold[ta as usize]
                                        && loop_depth[ta as usize] < cur_d
                                        && rem_preds[ta as usize] == 0
                                    {
                                        Some(ta)
                                    } else if !placed[tb as usize]
                                        && !cold[tb as usize]
                                        && loop_depth[tb as usize] < cur_d
                                        && rem_preds[tb as usize] == 0
                                    {
                                        Some(tb)
                                    } else {
                                        None
                                    }
                                }
                                _ => None,
                            }
                        }
                    } else {
                        None
                    }
                }
                MInst::Jcc { taken, not_taken, .. } => {
                    let a = forward[not_taken as usize];
                    let b = forward[taken as usize];
                    if !cold_pass {
                        if a != current && rem_preds[a as usize] > 0 {
                            rem_preds[a as usize] -= 1;
                        }
                        if b != current && b != a && rem_preds[b as usize] > 0 {
                            rem_preds[b as usize] -= 1;
                        }
                    }
                    let a_ok = !placed[a as usize] && cold[a as usize] == cold_pass;
                    let b_ok = !placed[b as usize] && cold[b as usize] == cold_pass;
                    let (first, second) = if has_loops {
                        let cur_hdr = loop_header[current as usize];
                        let is_direct_latch = |x: u32| -> bool {
                            let xi = x as usize;
                            if cur_hdr == u32::MAX
                                || cur_depth == 0
                                || loop_header[xi] != cur_hdr
                                || loop_depth[xi] != cur_depth
                                || has_call[xi]
                            {
                                return false;
                            }
                            let xb = func.blocks[xi];
                            if xb.insts_end <= xb.insts_start || xb.insts_end - xb.insts_start > 12 {
                                return false;
                            }
                            match func.insts[xb.insts_end as usize - 1] {
                                MInst::Jmp { target } => forward[target as usize] == cur_hdr,
                                MInst::Jcc { taken, not_taken, .. } => {
                                    forward[taken as usize] == cur_hdr || forward[not_taken as usize] == cur_hdr
                                }
                                _ => false,
                            }
                        };
                        let is_simple_diamond_body = |v: u32, latch: u32| -> bool {
                            let vi = v as usize;
                            if has_call[vi] {
                                return false;
                            }
                            let vb = func.blocks[vi];
                            if vb.insts_end <= vb.insts_start || vb.insts_end - vb.insts_start > 8 {
                                return false;
                            }
                            matches!(func.insts[vb.insts_end as usize - 1], MInst::Jmp { target } if forward[target as usize] == latch)
                        };
                        if !cold_pass && a_ok && b_ok && cur_depth > 0 && cur_hdr != u32::MAX {
                            let a_latch = is_direct_latch(a) && (rem_preds[a as usize] == 0 || rem_preds[b as usize] != 0);
                            let b_latch = is_direct_latch(b) && (rem_preds[b as usize] == 0 || rem_preds[a as usize] != 0);
                            if a_latch && !b_latch && !is_simple_diamond_body(b, a) {
                                (a, b)
                            } else if b_latch && !a_latch && !is_simple_diamond_body(a, b) {
                                (b, a)
                            } else {
                                let score_a = (
                                    loop_depth[a as usize],
                                    loop_header[a as usize] == cur_hdr,
                                    rem_preds[a as usize] == 0,
                                    reaches_loop[a as usize],
                                    !has_call[a as usize],
                                );
                                let score_b = (
                                    loop_depth[b as usize],
                                    loop_header[b as usize] == cur_hdr,
                                    rem_preds[b as usize] == 0,
                                    reaches_loop[b as usize],
                                    !has_call[b as usize],
                                );
                                if score_b > score_a { (b, a) } else { (a, b) }
                            }
                        } else {
                            let score_a = (
                                loop_depth[a as usize],
                                loop_header[a as usize] == cur_hdr,
                                !cold_pass && rem_preds[a as usize] == 0,
                                !cold_pass && reaches_loop[a as usize],
                                !cold_pass && !has_call[a as usize],
                            );
                            let score_b = (
                                loop_depth[b as usize],
                                loop_header[b as usize] == cur_hdr,
                                !cold_pass && rem_preds[b as usize] == 0,
                                !cold_pass && reaches_loop[b as usize],
                                !cold_pass && !has_call[b as usize],
                            );
                            if score_b > score_a { (b, a) } else { (a, b) }
                        }
                    } else if !cold_pass && a_ok && b_ok {
                        let score_a = (rem_preds[a as usize] == 0, !has_call[a as usize]);
                        let score_b = (rem_preds[b as usize] == 0, !has_call[b as usize]);
                        if score_b > score_a { (b, a) } else { (a, b) }
                    } else {
                        (a, b)
                    };
                    let mut chosen_next = if !placed[first as usize] && cold[first as usize] == cold_pass {
                        Some(first)
                    } else if !placed[second as usize] && cold[second as usize] == cold_pass {
                        Some(second)
                    } else {
                        None
                    };
                    if !cold_pass
                        && has_loops
                        && cur_depth > 0
                        && let Some(cand) = chosen_next
                        && loop_depth[cand as usize] < cur_depth
                        && has_unplaced_in_loop(cur_hdr, &placed, &cold, s)
                    {
                        chosen_next = None;
                    }
                    if !cold_pass {
                        for other in [a, b] {
                            if Some(other) != chosen_next
                                && !placed[other as usize]
                                && !cold[other as usize]
                                && rem_preds[other as usize] == 0
                            {
                                ready_stack.push(other);
                            }
                        }
                    }
                    chosen_next
                }
                MInst::JumpTable { table, .. } => {
                    if !cold_pass {
                        for &target in &tables[table as usize] {
                            let t = forward[target as usize];
                            if t != current && rem_preds[t as usize] > 0 {
                                rem_preds[t as usize] -= 1;
                                if rem_preds[t as usize] == 0 && !placed[t as usize] && !cold[t as usize] {
                                    ready_stack.push(t);
                                }
                            }
                        }
                    }
                    None
                }
                _ => None,
            };
            let Some(next) = next else {
                break;
            };
            current = next;
        }
    }
    s.has_call = has_call;
    s.reaches_loop = reaches_loop;
    s.rem_preds = rem_preds;
    s.ready_stack = ready_stack;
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
    pub float_spill_bytes: u32,
    pub align_max: u32,
    pub frame_bytes: u32,
    pub red_zone_bias: i32,
    pub red_zone_scratch: Option<i32>,
    pub frame_pointer: bool,
    pub base_anchor: Option<(Gpr, i32)>,
    pub base_anchor2: Option<(Gpr, i32)>,
    pub base_anchor3: Option<(Gpr, i32)>,
    pub anchor_mask: u16,
    pub has_uncovered_disp32: bool,
    pub preserve_none: bool,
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
        callee_saved: &[u8],
    ) -> Option<Frame> {
        let mut frame = Frame::default();
        let mut wide_slot = Vec::new();
        let mut slot_order = Vec::new();
        if frame.layout_into(
            slots,
            spill_slots,
            edits,
            outgoing_bytes,
            outgoing_align,
            used,
            leaf,
            false,
            callee_saved,
            &mut wide_slot,
            &mut slot_order,
            SPILL_SLOT_BYTES,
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
        allow_red_zone: bool,
        callee_saved: &[u8],
        float_spill_bytes: u32,
        scratch: &mut EmitScratch,
    ) -> bool {
        let mut wide_slot = std::mem::take(&mut scratch.wide_slot);
        let mut slot_order = std::mem::take(&mut scratch.slot_order);
        let ok = self.layout_into(
            slots,
            spill_slots,
            edits,
            outgoing_bytes,
            outgoing_align,
            used,
            leaf,
            allow_red_zone,
            callee_saved,
            &mut wide_slot,
            &mut slot_order,
            float_spill_bytes,
        );
        scratch.wide_slot = wide_slot;
        scratch.slot_order = slot_order;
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
        allow_red_zone: bool,
        callee_saved: &[u8],
        wide_slot: &mut Vec<bool>,
        slot_order: &mut Vec<usize>,
        float_spill_bytes: u32,
    ) -> bool {
        self.float_spill_bytes = float_spill_bytes;
        self.saved.clear();
        for gpr in callee_saved.iter().map(|&number| Gpr::from_number(number)) {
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
        let mut align_max = STACK_ALIGN_BYTES.max(outgoing_align);
        let has_overaligned = slots.iter().any(|&(_, align)| align > STACK_ALIGN_BYTES);
        refill(&mut self.spill_offsets, spill_slots as usize, 0);
        self.slot_offsets.clear();
        if has_overaligned {
            self.slot_offsets.resize(slots.len(), 0);
            slot_order.clear();
            slot_order.extend(0..slots.len());
            slot_order.sort_by(|&a, &b| slots[b].1.cmp(&slots[a].1).then(a.cmp(&b)));
            for &idx in slot_order.iter() {
                let (size, align) = slots[idx];
                assert!(align.is_power_of_two());
                align_max = align_max.max(align);
                cursor = cursor.next_multiple_of(u64::from(align.max(1)));
                self.slot_offsets[idx] = cursor as u32;
                cursor += u64::from(size);
                if cursor > u64::from(FRAME_BYTES_MAX) {
                    return false;
                }
            }
            for (slot, &wide) in wide_slot.iter().enumerate() {
                if wide {
                    cursor = cursor.next_multiple_of(u64::from(SPILL_SLOT_BYTES));
                    self.spill_offsets[slot] = cursor as u32;
                    cursor += u64::from(float_spill_bytes);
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
        } else {
            for (slot, &wide) in wide_slot.iter().enumerate() {
                if wide {
                    cursor = cursor.next_multiple_of(u64::from(SPILL_SLOT_BYTES));
                    self.spill_offsets[slot] = cursor as u32;
                    cursor += u64::from(float_spill_bytes);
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
        }
        let frame_pointer = align_max > STACK_ALIGN_BYTES;
        assert!(
            !frame_pointer || !self.saved.contains(&Gpr::Rbp) || nanorust_sim_core::armed(Canary::X86RbpUnderFramePointer),
            "rbp is allocated only without a frame pointer"
        );
        let has_slot_to_slot = edits
            .iter()
            .any(|e| matches!((e.from, e.to), (Location::Slot(_), Location::Slot(_))));
        let mut red_zone_bias = 0i32;
        let mut red_zone_scratch = None;
        let frame_bytes = if frame_pointer {
            (cursor + saved_bytes).next_multiple_of(u64::from(STACK_ALIGN_BYTES)) - saved_bytes
        } else if leaf && cursor == 0 {
            0
        } else if allow_red_zone && leaf && outgoing_bytes == 0 {
            let needs_16 = wide_slot.iter().any(|&w| w) || slots.iter().any(|&(_, a)| a > 8);
            let rz = if needs_16 {
                (cursor + saved_bytes + RETURN_ADDRESS_BYTES).next_multiple_of(u64::from(STACK_ALIGN_BYTES))
                    - saved_bytes
                    - RETURN_ADDRESS_BYTES
            } else {
                cursor.next_multiple_of(8)
            };
            let scratch_bytes = if has_slot_to_slot { 8 } else { 0 };
            if rz + scratch_bytes <= 128 {
                red_zone_bias = -(rz as i32);
                if has_slot_to_slot {
                    red_zone_scratch = Some(-((rz + 8) as i32));
                }
                0
            } else {
                (cursor + saved_bytes + RETURN_ADDRESS_BYTES).next_multiple_of(u64::from(STACK_ALIGN_BYTES))
                    - saved_bytes
                    - RETURN_ADDRESS_BYTES
            }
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
        self.red_zone_bias = red_zone_bias;
        self.red_zone_scratch = red_zone_scratch;
        self.frame_pointer = frame_pointer;
        self.base_anchor = None;
        self.base_anchor2 = None;
        self.base_anchor3 = None;
        self.anchor_mask = 0;
        self.has_uncovered_disp32 = frame_bytes > 128;
        true
    }

    #[allow(clippy::too_many_arguments)]
    pub fn layout_for_func(
        &mut self,
        slots: &[(u32, u32)],
        spill_slots: u32,
        edits: &[nanorust_codegen::Edit],
        insts: &[MInst],
        outgoing_bytes: u32,
        outgoing_align: u32,
        used: PRegSet,
        leaf: bool,
        stencil: bool,
        fast: bool,
        callee_saved: &[u8],
        scratch: &mut EmitScratch,
    ) -> bool {
        self.saved.clear();
        for gpr in callee_saved.iter().map(|&number| Gpr::from_number(number)) {
            if used.contains(crate::minst::gpr_preg(gpr)) {
                self.saved.push(gpr);
            }
        }
        let float_spill_bytes = if insts.iter().any(MInst::uses_zmm) {
            ZMM_SPILL_SLOT_BYTES
        } else if insts.iter().any(MInst::uses_ymm) {
            YMM_SPILL_SLOT_BYTES
        } else {
            SPILL_SLOT_BYTES
        };
        self.float_spill_bytes = float_spill_bytes;
        let mut quick_est = u64::from(outgoing_bytes) + u64::from(spill_slots) * u64::from(float_spill_bytes);
        if !fast {
            for &(size, align) in slots {
                quick_est = quick_est.next_multiple_of(u64::from(align.max(1))) + u64::from(size);
            }
        }
        if fast || (quick_est <= 128 && (slots.len() + spill_slots as usize) <= 16) {
            let allow_red_zone =
                leaf && !stencil && !fast && outgoing_bytes == 0 && !insts.iter().any(|inst| matches!(inst, MInst::TailCall { .. }));
            return self.layout_with_scratch(
                slots,
                spill_slots,
                edits,
                outgoing_bytes,
                outgoing_align,
                used,
                leaf,
                allow_red_zone,
                callee_saved,
                float_spill_bytes,
                scratch,
            );
        }
        let mut wide_slot = std::mem::take(&mut scratch.wide_slot);
        let mut spill_weights = std::mem::take(&mut scratch.spill_weights);
        let mut slot_weights = std::mem::take(&mut scratch.slot_weights);
        let mut items = std::mem::take(&mut scratch.frame_items);
        let mut accesses = std::mem::take(&mut scratch.stack_accesses);
        let mut slot_accesses = std::mem::take(&mut scratch.slot_accesses);
        slot_accesses.clear();
        refill(&mut wide_slot, spill_slots as usize, false);
        refill(&mut spill_weights, spill_slots as usize, 0);
        refill(&mut slot_weights, slots.len(), 0);
        for edit in edits {
            if let Location::Slot(slot) = edit.from
                && (slot as usize) < spill_weights.len()
            {
                spill_weights[slot as usize] = spill_weights[slot as usize].saturating_add(1);
                if edit.class == RegClass::Float {
                    wide_slot[slot as usize] = true;
                }
            }
            if let Location::Slot(slot) = edit.to
                && (slot as usize) < spill_weights.len()
            {
                spill_weights[slot as usize] = spill_weights[slot as usize].saturating_add(1);
                if edit.class == RegClass::Float {
                    wide_slot[slot as usize] = true;
                }
            }
        }
        let mut ret_count = 0u32;
        let mut tail_call_count = 0u32;
        let mut has_rep = false;
        for inst in insts {
            if let Some(amode) = inst_amode(inst) {
                match *amode {
                    Amode::Slot { slot, offset } if (slot as usize) < slot_weights.len() => {
                        slot_weights[slot as usize] = slot_weights[slot as usize].saturating_add(1);
                        slot_accesses.push((slot, offset, false));
                    }
                    Amode::SlotIndexed { slot, offset, .. } if (slot as usize) < slot_weights.len() => {
                        slot_weights[slot as usize] = slot_weights[slot as usize].saturating_add(1);
                        slot_accesses.push((slot, offset, true));
                    }
                    _ => {}
                }
            }
            match *inst {
                MInst::Ret { .. } => ret_count = ret_count.saturating_add(1),
                MInst::TailCall { .. } => tail_call_count = tail_call_count.saturating_add(1),
                MInst::RepMovsb | MInst::RepStosb => has_rep = true,
                _ => {}
            }
        }
        items.clear();
        for (slot, &wide) in wide_slot.iter().enumerate() {
            let size = if wide { float_spill_bytes } else { 8 };
            let align = if wide { SPILL_SLOT_BYTES } else { 8 };
            items.push((slot as u32, size, align, spill_weights[slot], true));
        }
        let mut align_max = STACK_ALIGN_BYTES.max(outgoing_align);
        for (index, &(size, align)) in slots.iter().enumerate() {
            assert!(align.is_power_of_two());
            align_max = align_max.max(align);
            items.push((index as u32, size, align.max(1), slot_weights[index], false));
        }
        let has_overaligned = align_max > STACK_ALIGN_BYTES;
        items.sort_unstable_by(|a, b| {
            if has_overaligned {
                let a_over = a.2 > STACK_ALIGN_BYTES;
                let b_over = b.2 > STACK_ALIGN_BYTES;
                if a_over != b_over {
                    return b_over.cmp(&a_over);
                }
                if a_over && a.2 != b.2 {
                    return b.2.cmp(&a.2);
                }
            }
            let lhs = u64::from(b.3) * u64::from(a.1.max(1));
            let rhs = u64::from(a.3) * u64::from(b.1.max(1));
            lhs.cmp(&rhs)
                .then_with(|| a.1.cmp(&b.1))
                .then_with(|| b.4.cmp(&a.4))
                .then_with(|| a.0.cmp(&b.0))
        });
        refill(&mut self.spill_offsets, spill_slots as usize, 0);
        refill(&mut self.slot_offsets, slots.len(), 0);
        let mut cursor = u64::from(outgoing_bytes);
        let mut holes: [(u64, u32); 4] = [(0, 0); 4];
        let mut hole_count = 0usize;
        for &(id, size, align, _, is_spill) in &items {
            let mut placed = None;
            if size > 0 {
                let mut h = 0usize;
                while h < hole_count {
                    let (h_start, h_len) = holes[h];
                    let aligned = h_start.next_multiple_of(u64::from(align));
                    let pad = aligned - h_start;
                    if pad + u64::from(size) <= u64::from(h_len) {
                        placed = Some(aligned);
                        let after = aligned + u64::from(size);
                        let rem = (h_start + u64::from(h_len)) - after;
                        if pad > 0 {
                            holes[h] = (h_start, pad as u32);
                            if rem > 0 && hole_count < holes.len() {
                                holes[hole_count] = (after, rem as u32);
                                hole_count += 1;
                            }
                        } else if rem > 0 {
                            holes[h] = (after, rem as u32);
                        } else {
                            hole_count -= 1;
                            holes[h] = holes[hole_count];
                        }
                        break;
                    }
                    h += 1;
                }
            }
            let offset = if let Some(off) = placed {
                off
            } else {
                let aligned = cursor.next_multiple_of(u64::from(align));
                if aligned > cursor && hole_count < holes.len() {
                    holes[hole_count] = (cursor, (aligned - cursor) as u32);
                    hole_count += 1;
                }
                cursor = aligned + u64::from(size);
                if cursor > u64::from(FRAME_BYTES_MAX) {
                    scratch.wide_slot = wide_slot;
                    scratch.spill_weights = spill_weights;
                    scratch.slot_weights = slot_weights;
                    scratch.frame_items = items;
                    scratch.stack_accesses = accesses;
                    scratch.slot_accesses = slot_accesses;
                    return false;
                }
                aligned
            };
            if is_spill {
                self.spill_offsets[id as usize] = offset as u32;
            } else {
                self.slot_offsets[id as usize] = offset as u32;
            }
        }
        let saved_bytes = 8 * self.saved.len() as u64;
        let frame_pointer = align_max > STACK_ALIGN_BYTES;
        assert!(
            !frame_pointer || !self.saved.contains(&Gpr::Rbp) || nanorust_sim_core::armed(Canary::X86RbpUnderFramePointer),
            "rbp is allocated only without a frame pointer"
        );
        let has_slot_to_slot = edits
            .iter()
            .any(|e| matches!((e.from, e.to), (Location::Slot(_), Location::Slot(_))));
        let mut red_zone_bias = 0i32;
        let mut red_zone_scratch = None;
        let mut frame_bytes = if frame_pointer {
            (cursor + saved_bytes).next_multiple_of(u64::from(STACK_ALIGN_BYTES)) - saved_bytes
        } else if leaf && cursor == 0 {
            0
        } else if leaf && tail_call_count == 0 && !stencil && outgoing_bytes == 0 {
            let needs_16 = wide_slot.iter().any(|&w| w) || slots.iter().any(|&(_, a)| a > 8);
            let rz = if needs_16 {
                (cursor + saved_bytes + RETURN_ADDRESS_BYTES).next_multiple_of(u64::from(STACK_ALIGN_BYTES))
                    - saved_bytes
                    - RETURN_ADDRESS_BYTES
            } else {
                cursor.next_multiple_of(8)
            };
            let scratch_bytes = if has_slot_to_slot { 8 } else { 0 };
            if rz + scratch_bytes <= 128 {
                red_zone_bias = -(rz as i32);
                if has_slot_to_slot {
                    red_zone_scratch = Some(-((rz + 8) as i32));
                }
                0
            } else {
                (cursor + saved_bytes + RETURN_ADDRESS_BYTES).next_multiple_of(u64::from(STACK_ALIGN_BYTES))
                    - saved_bytes
                    - RETURN_ADDRESS_BYTES
            }
        } else {
            (cursor + saved_bytes + RETURN_ADDRESS_BYTES).next_multiple_of(u64::from(STACK_ALIGN_BYTES))
                - saved_bytes
                - RETURN_ADDRESS_BYTES
        };
        if frame_bytes + saved_bytes > u64::from(FRAME_BYTES_MAX) {
            scratch.wide_slot = wide_slot;
            scratch.spill_weights = spill_weights;
            scratch.slot_weights = slot_weights;
            scratch.frame_items = items;
            scratch.stack_accesses = accesses;
            scratch.slot_accesses = slot_accesses;
            return false;
        }
        let mut base_anchor: Option<(Gpr, i32)> = None;
        let mut base_anchor2: Option<(Gpr, i32)> = None;
        let mut base_anchor3: Option<(Gpr, i32)> = None;
        let mut anchor_mask: u16 = 0;

        let leaf_free_ok = leaf && tail_call_count == 0 && !has_rep;
        const LEAF_CALLER_CANDS: [Gpr; 7] = [Gpr::Rsi, Gpr::Rdi, Gpr::Rcx, Gpr::Rdx, Gpr::R8, Gpr::R9, Gpr::R10];
        const CALLEE_CANDS: [Gpr; 6] = [Gpr::Rbp, Gpr::Rbx, Gpr::R14, Gpr::R15, Gpr::R13, Gpr::R12];
        let anchor_candidate: Option<(Gpr, bool)> =
            if !stencil && !frame_pointer && frame_bytes > 128 && !armed(Canary::X86RbpUnderFramePointer) {
                if leaf_free_ok
                    && let Some(reg) = LEAF_CALLER_CANDS
                        .iter()
                        .copied()
                        .find(|&reg| !used.contains(crate::minst::gpr_preg(reg)))
                {
                    Some((reg, false))
                } else {
                    CALLEE_CANDS
                        .iter()
                        .copied()
                        .find(|reg| {
                            callee_saved.contains(&reg.number())
                                && !used.contains(crate::minst::gpr_preg(*reg))
                                && !self.saved.contains(reg)
                        })
                        .map(|reg| (reg, true))
                }
            } else {
                None
            };
        if let Some((anchor_reg, needs_save)) = anchor_candidate {
            let is_ext = anchor_reg.number() >= 8;
            let push_pop_cost = if !needs_save {
                0
            } else if is_ext {
                2
            } else {
                1
            };
            accesses.clear();
            for edit in edits {
                if let Location::Slot(slot) = edit.from
                    && (slot as usize) < self.spill_offsets.len()
                {
                    accesses.push((self.spill_offsets[slot as usize] as i32, false));
                }
                if let Location::Slot(slot) = edit.to
                    && (slot as usize) < self.spill_offsets.len()
                {
                    accesses.push((self.spill_offsets[slot as usize] as i32, false));
                }
            }
            for &(slot, offset, indexed) in &slot_accesses {
                let base = self.slot_offsets[slot as usize] as i32;
                if let Some(off) = base.checked_add(offset) {
                    accesses.push((off, indexed));
                }
            }
            if accesses.len() >= 3 {
                accesses.sort_unstable_by_key(|&(off, _)| off);
                let mut best_net = 0i32;
                let mut best_anchor = 0i32;
                let epilogue_pops = if ret_count > 1 { 1 } else { ret_count } + tail_call_count;
                let mut right = 0usize;
                let mut gain = 0i32;
                let is_sib = anchor_reg.low() == 4;
                let access_gain = |off: i32, indexed: bool| -> i32 {
                    if off >= 128 {
                        if indexed || is_ext || is_sib { 3 } else { 4 }
                    } else if off > 0 && !indexed && !is_ext && !is_sib {
                        1
                    } else {
                        0
                    }
                };
                for left in 0..accesses.len() {
                    let lo = accesses[left].0;
                    while right < accesses.len() && i64::from(accesses[right].0) <= i64::from(lo) + 255 {
                        let (off, indexed) = accesses[right];
                        gain += access_gain(off, indexed);
                        right += 1;
                    }
                    let hi = accesses[right - 1].0;
                    let anchor_lo = (i64::from(hi) - 127).max(0);
                    let anchor_hi = i64::from(lo) + 128;
                    if anchor_lo <= anchor_hi {
                        let anchor = if anchor_lo <= 127 && 127 <= anchor_hi {
                            127i32
                        } else if anchor_lo <= 127 {
                            anchor_lo as i32
                        } else {
                            anchor_hi.min(i64::from(i32::MAX)) as i32
                        };
                        let lea_cost = if anchor == 0 {
                            3
                        } else if anchor <= 127 {
                            5
                        } else {
                            8
                        };
                        let cost = push_pop_cost * (1 + epilogue_pops as i32) + lea_cost;
                        let net = gain - cost;
                        if net > best_net {
                            best_net = net;
                            best_anchor = anchor;
                        }
                    }
                    let (off, indexed) = accesses[left];
                    gain -= access_gain(off, indexed);
                }
                if best_net >= 3 {
                    let new_saved_bytes = if needs_save { saved_bytes + 8 } else { saved_bytes };
                    let new_frame_bytes = if needs_save {
                        (cursor + new_saved_bytes + RETURN_ADDRESS_BYTES).next_multiple_of(u64::from(STACK_ALIGN_BYTES))
                            - new_saved_bytes
                            - RETURN_ADDRESS_BYTES
                    } else {
                        frame_bytes
                    };
                    if new_frame_bytes + new_saved_bytes <= u64::from(FRAME_BYTES_MAX) {
                        if needs_save {
                            self.saved.push(anchor_reg);
                        }
                        anchor_mask |= 1u16 << anchor_reg.number();
                        frame_bytes = new_frame_bytes;
                        base_anchor = Some((anchor_reg, best_anchor));
                        if frame_bytes > 384 {
                            const CANDIDATES2: [Gpr; 5] = [Gpr::Rbx, Gpr::R14, Gpr::R15, Gpr::R13, Gpr::R12];
                            let cand2: Option<(Gpr, bool)> = if leaf_free_ok
                                && let Some(reg) = LEAF_CALLER_CANDS
                                    .iter()
                                    .copied()
                                    .find(|&reg| (anchor_mask & (1u16 << reg.number())) == 0 && !used.contains(crate::minst::gpr_preg(reg)))
                            {
                                Some((reg, false))
                            } else {
                                CANDIDATES2
                                    .iter()
                                    .copied()
                                    .find(|reg| {
                                        callee_saved.contains(&reg.number())
                                            && !used.contains(crate::minst::gpr_preg(*reg))
                                            && !self.saved.contains(reg)
                                    })
                                    .map(|reg| (reg, true))
                            };
                            if let Some((reg2, needs_save2)) = cand2 {
                                let ext2 = reg2.number() >= 8;
                                let pp2 = if !needs_save2 {
                                    0
                                } else if ext2 {
                                    2
                                } else {
                                    1
                                };
                                accesses.retain(|&(off, _)| {
                                    off >= 128
                                        && !(i64::from(off) >= i64::from(best_anchor) - 128
                                            && i64::from(off) <= i64::from(best_anchor) + 127)
                                });
                                if accesses.len() >= 4 {
                                    let mut best_net2 = 0i32;
                                    let mut best_anchor2 = 0i32;
                                    let mut r2 = 0usize;
                                    let mut g2 = 0i32;
                                    let gain2 = |indexed: bool| -> i32 { if indexed || ext2 { 3 } else { 4 } };
                                    for l2 in 0..accesses.len() {
                                        let lo = accesses[l2].0;
                                        while r2 < accesses.len() && i64::from(accesses[r2].0) <= i64::from(lo) + 255 {
                                            g2 += gain2(accesses[r2].1);
                                            r2 += 1;
                                        }
                                        let hi = accesses[r2 - 1].0;
                                        let alo = (i64::from(hi) - 127).max(0);
                                        let ahi = i64::from(lo) + 128;
                                        if alo <= ahi {
                                            let a2 = ahi.min(i64::from(i32::MAX)) as i32;
                                            let lea_cost = if a2 <= 127 { 5 } else { 8 };
                                            let cost = pp2 * (1 + epilogue_pops as i32) + lea_cost;
                                            let net = g2 - cost;
                                            if net > best_net2 {
                                                best_net2 = net;
                                                best_anchor2 = a2;
                                            }
                                        }
                                        g2 -= gain2(accesses[l2].1);
                                    }
                                    if best_net2 >= 4 {
                                        let sb2 = if needs_save2 { new_saved_bytes + 8 } else { new_saved_bytes };
                                        let fb2 = if needs_save2 {
                                            (cursor + sb2 + RETURN_ADDRESS_BYTES).next_multiple_of(u64::from(STACK_ALIGN_BYTES))
                                                - sb2
                                                - RETURN_ADDRESS_BYTES
                                        } else {
                                            frame_bytes
                                        };
                                        if fb2 + sb2 <= u64::from(FRAME_BYTES_MAX) {
                                            if needs_save2 {
                                                self.saved.push(reg2);
                                            }
                                            anchor_mask |= 1u16 << reg2.number();
                                            frame_bytes = fb2;
                                            base_anchor2 = Some((reg2, best_anchor2));
                                            if frame_bytes > 640 {
                                                let cand3: Option<(Gpr, bool)> = if leaf_free_ok
                                                    && let Some(reg) = LEAF_CALLER_CANDS.iter().copied().find(|&reg| {
                                                        (anchor_mask & (1u16 << reg.number())) == 0
                                                            && !used.contains(crate::minst::gpr_preg(reg))
                                                    }) {
                                                    Some((reg, false))
                                                } else {
                                                    CANDIDATES2
                                                        .iter()
                                                        .copied()
                                                        .find(|reg| {
                                                            callee_saved.contains(&reg.number())
                                                                && !used.contains(crate::minst::gpr_preg(*reg))
                                                                && !self.saved.contains(reg)
                                                        })
                                                        .map(|reg| (reg, true))
                                                };
                                                if let Some((reg3, needs_save3)) = cand3 {
                                                    let ext3 = reg3.number() >= 8;
                                                    let pp3 = if !needs_save3 {
                                                        0
                                                    } else if ext3 {
                                                        2
                                                    } else {
                                                        1
                                                    };
                                                    accesses.retain(|&(off, _)| {
                                                        off >= 128
                                                            && !(i64::from(off) >= i64::from(best_anchor2) - 128
                                                                && i64::from(off) <= i64::from(best_anchor2) + 127)
                                                    });
                                                    if accesses.len() >= 4 {
                                                        let mut best_net3 = 0i32;
                                                        let mut best_anchor3 = 0i32;
                                                        let mut r3 = 0usize;
                                                        let mut g3 = 0i32;
                                                        let gain3 = |indexed: bool| -> i32 { if indexed || ext3 { 3 } else { 4 } };
                                                        for l3 in 0..accesses.len() {
                                                            let lo = accesses[l3].0;
                                                            while r3 < accesses.len() && i64::from(accesses[r3].0) <= i64::from(lo) + 255 {
                                                                g3 += gain3(accesses[r3].1);
                                                                r3 += 1;
                                                            }
                                                            let hi = accesses[r3 - 1].0;
                                                            let alo = (i64::from(hi) - 127).max(0);
                                                            let ahi = i64::from(lo) + 128;
                                                            if alo <= ahi {
                                                                let a3 = ahi.min(i64::from(i32::MAX)) as i32;
                                                                let lea_cost = if a3 <= 127 { 5 } else { 8 };
                                                                let cost = pp3 * (1 + epilogue_pops as i32) + lea_cost;
                                                                let net = g3 - cost;
                                                                if net > best_net3 {
                                                                    best_net3 = net;
                                                                    best_anchor3 = a3;
                                                                }
                                                            }
                                                            g3 -= gain3(accesses[l3].1);
                                                        }
                                                        if best_net3 >= 4 {
                                                            let sb3 = if needs_save3 { sb2 + 8 } else { sb2 };
                                                            let fb3 = if needs_save3 {
                                                                (cursor + sb3 + RETURN_ADDRESS_BYTES)
                                                                    .next_multiple_of(u64::from(STACK_ALIGN_BYTES))
                                                                    - sb3
                                                                    - RETURN_ADDRESS_BYTES
                                                            } else {
                                                                frame_bytes
                                                            };
                                                            if fb3 + sb3 <= u64::from(FRAME_BYTES_MAX) {
                                                                if needs_save3 {
                                                                    self.saved.push(reg3);
                                                                }
                                                                anchor_mask |= 1u16 << reg3.number();
                                                                frame_bytes = fb3;
                                                                base_anchor3 = Some((reg3, best_anchor3));
                                                            }
                                                        }
                                                    }
                                                }
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
        scratch.wide_slot = wide_slot;
        scratch.spill_weights = spill_weights;
        scratch.slot_weights = slot_weights;
        scratch.frame_items = items;
        scratch.stack_accesses = accesses;
        scratch.slot_accesses = slot_accesses;
        self.spill_slots = spill_slots;
        self.align_max = align_max;
        self.frame_bytes = frame_bytes as u32;
        self.red_zone_bias = red_zone_bias;
        self.red_zone_scratch = red_zone_scratch;
        self.frame_pointer = frame_pointer;
        let has_uncovered_disp32 = !stencil
            && !frame_pointer
            && frame_bytes > 128
            && (anchor_candidate.is_none()
                || scratch.stack_accesses.iter().any(|&(off, _)| {
                    off >= 128
                        && !base_anchor.is_some_and(|(_, a)| i64::from(off) >= i64::from(a) - 128 && i64::from(off) <= i64::from(a) + 127)
                        && !base_anchor2.is_some_and(|(_, a)| i64::from(off) >= i64::from(a) - 128 && i64::from(off) <= i64::from(a) + 127)
                        && !base_anchor3.is_some_and(|(_, a)| i64::from(off) >= i64::from(a) - 128 && i64::from(off) <= i64::from(a) + 127)
                }));
        self.base_anchor = base_anchor;
        self.base_anchor2 = base_anchor2;
        self.base_anchor3 = base_anchor3;
        self.anchor_mask = anchor_mask;
        self.has_uncovered_disp32 = has_uncovered_disp32;
        true
    }

    fn saved_bytes(&self) -> u32 {
        8 * self.saved.len() as u32
    }

    fn rsp_mem(&self, offset: i32) -> Mem {
        if let Some((anchor_reg, anchor)) = self.base_anchor
            && offset != 0
            && let Some(rel) = offset.checked_sub(anchor)
            && (-128..=127).contains(&rel)
        {
            return Mem::base(anchor_reg, rel);
        }
        if let Some((anchor_reg, anchor)) = self.base_anchor2
            && offset != 0
            && let Some(rel) = offset.checked_sub(anchor)
            && (-128..=127).contains(&rel)
        {
            return Mem::base(anchor_reg, rel);
        }
        if let Some((anchor_reg, anchor)) = self.base_anchor3
            && offset != 0
            && let Some(rel) = offset.checked_sub(anchor)
            && (-128..=127).contains(&rel)
        {
            return Mem::base(anchor_reg, rel);
        }
        Mem::base(Gpr::Rsp, offset)
    }

    pub fn spill_mem(&self, slot: u32) -> Mem {
        self.spill_mem_at(slot, 0)
    }

    pub fn slot_rsp_offset(&self, slot: u32, offset: i32) -> i32 {
        self.slot_offsets[slot as usize] as i32 + offset + self.red_zone_bias
    }

    pub fn spill_mem_at(&self, slot: u32, offset: u32) -> Mem {
        assert!(slot < self.spill_slots);
        assert!(offset < self.float_spill_bytes.max(SPILL_SLOT_BYTES));
        self.rsp_mem((self.spill_offsets[slot as usize] + offset) as i32 + self.red_zone_bias)
    }

    pub fn slot_mem(&self, slot: u32, offset: i32) -> Mem {
        self.rsp_mem(self.slot_rsp_offset(slot, offset))
    }
}

fn inst_kills_flags(inst: &MInst) -> bool {
    matches!(
        inst,
        MInst::Jmp { .. }
            | MInst::Ret { .. }
            | MInst::TailCall { .. }
            | MInst::JumpTable { .. }
            | MInst::Trap
            | MInst::Unreachable
            | MInst::Call { .. }
            | MInst::Test { .. }
            | MInst::TestImm { .. }
            | MInst::TestMemImm { .. }
            | MInst::CmpMemImm { .. }
            | MInst::Ucomi { .. }
            | MInst::UcomiMem { .. }
            | MInst::VexPtest { .. }
            | MInst::Bt { .. }
            | MInst::BtImm { .. }
            | MInst::BitImm { .. }
            | MInst::BitScan { .. }
            | MInst::Andn { .. }
            | MInst::AndnMem { .. }
            | MInst::Imul { .. }
            | MInst::ImulImm { .. }
            | MInst::ImulMem { .. }
            | MInst::ImulMemImm { .. }
            | MInst::MulDiv { .. }
            | MInst::Shift { .. }
            | MInst::ShiftCl { .. }
            | MInst::DoubleShift { .. }
            | MInst::DoubleShiftCl { .. }
            | MInst::Unary { .. }
    ) || matches!(
        inst,
        MInst::Alu { op, .. }
            | MInst::AluImm { op, .. }
            | MInst::AluMem { op, .. }
            | MInst::AluMemImm { op, .. }
            | MInst::AluMemReg { op, .. }
            if !matches!(op, AluOp::Adc | AluOp::Sbb)
    )
}

fn shift_rsp_mem(mem: Mem, delta: i32) -> Mem {
    match mem {
        Mem::Base {
            base: Gpr::Rsp,
            index,
            disp,
        } => Mem::Base {
            base: Gpr::Rsp,
            index,
            disp: disp + delta,
        },
        other => other,
    }
}

fn inst_preserves_flags(inst: &Inst) -> bool {
    matches!(
        inst,
        Inst::MovRR { .. }
            | Inst::MovRI { .. }
            | Inst::RoundFloat { .. }
            | Inst::RoundPacked { .. }
            | Inst::CvtFloatToIntRound { .. }
            | Inst::CvtPackedFloatToInt { .. }
            | Inst::VexVarShift { .. }
            | Inst::VexFma { .. }
            | Inst::VexFmaMem { .. }
            | Inst::VexLoadYmm { .. }
            | Inst::VexStoreYmm { .. }
            | Inst::VexLoadDquYmm { .. }
            | Inst::VexStoreDquYmm { .. }
            | Inst::VexLoadDqaYmm { .. }
            | Inst::VexStoreDqaYmm { .. }
            | Inst::VexLoadXmm { .. }
            | Inst::VexStoreXmm { .. }
            | Inst::VexMovYmm { .. }
            | Inst::VexMovToXmm { .. }
            | Inst::VexMovFromXmm { .. }
            | Inst::VexBroadcast { .. }
            | Inst::VexBroadcastI128 { .. }
            | Inst::VexInsertI128 { .. }
            | Inst::VexExtractI128 { .. }
            | Inst::VexPackedRR { .. }
            | Inst::VexPackedRM { .. }
            | Inst::VexPackedImmRR { .. }
            | Inst::VexPackedImmRM { .. }
            | Inst::VexShuffleImm { .. }
            | Inst::VexShuffleImmRM { .. }
            | Inst::VexShiftImm { .. }
            | Inst::VexPblendvb { .. }
            | Inst::VexMovmsk { .. }
            | Inst::EvexLoadZmm { .. }
            | Inst::EvexStoreZmm { .. }
            | Inst::EvexMovZmm { .. }
            | Inst::EvexMovXmm { .. }
            | Inst::EvexLoadXmm { .. }
            | Inst::EvexStoreXmm { .. }
            | Inst::EvexMovqLoad { .. }
            | Inst::EvexMovqStore { .. }
            | Inst::EvexMovqToXmm { .. }
            | Inst::EvexMovqFromXmm { .. }
            | Inst::EvexBroadcastI32x4 { .. }
            | Inst::EvexBroadcastQFromGpr { .. }
            | Inst::EvexExtractI64x4 { .. }
            | Inst::EvexInsertI64x4 { .. }
            | Inst::EvexPackedRR { .. }
            | Inst::EvexPackedRM { .. }
            | Inst::EvexRotateImm { .. }
            | Inst::EvexShiftImm { .. }
            | Inst::EvexShuffleImm { .. }
            | Inst::EvexAlignD { .. }
            | Inst::EvexShufpd { .. }
            | Inst::EvexFma { .. }
            | Inst::EvexFmaMem { .. }
            | Inst::EvexTernlogRR { .. }
            | Inst::EvexTernlogRM { .. }
            | Inst::EvexCmpMaskRR { .. }
            | Inst::EvexCmpMaskRM { .. }
            | Inst::EvexCmpImmRR { .. }
            | Inst::EvexCmpImmRM { .. }
            | Inst::EvexIfmaRR { .. }
            | Inst::EvexIfmaRM { .. }
            | Inst::KmovQFromK { .. }
            | Inst::Vzeroupper
            | Inst::Load { .. }
            | Inst::Store { .. }
            | Inst::StoreI { .. }
            | Inst::MovzxRR { .. }
            | Inst::MovzxRM { .. }
            | Inst::MovsxRR { .. }
            | Inst::MovsxRM { .. }
            | Inst::Lea { .. }
            | Inst::CmovRR { .. }
            | Inst::CmovRM { .. }
            | Inst::Setcc { .. }
            | Inst::XchgRR { .. }
            | Inst::XchgMR { .. }
            | Inst::Push { .. }
            | Inst::Pop { .. }
            | Inst::PushM { .. }
            | Inst::PopM { .. }
            | Inst::Bswap { .. }
            | Inst::Nop
            | Inst::Jmp { .. }
            | Inst::Jcc { .. }
            | Inst::MovapsRR { .. }
            | Inst::MovToXmm { .. }
            | Inst::MovFromXmm { .. }
            | Inst::Packed { .. }
            | Inst::PackedRM { .. }
            | Inst::PackedImm { .. }
            | Inst::PackedImmRM { .. }
            | Inst::PackedShiftImm { .. }
            | Inst::Pextrw { .. }
            | Inst::Pinsrw { .. }
            | Inst::Pextr { .. }
            | Inst::Pinsr { .. }
            | Inst::Movmsk { .. }
            | Inst::Movhlps { .. }
    )
}

fn inst_amode_mut(inst: &mut MInst) -> Option<&mut Amode> {
    match inst {
        MInst::Load { src, .. }
        | MInst::FloatLoad { src, .. }
        | MInst::VectorLoad { src, .. }
        | MInst::AluMem { src, .. }
        | MInst::ImulMem { src, .. }
        | MInst::ImulMemImm { src, .. }
        | MInst::AndnMem { src2: src, .. }
        | MInst::RorxMem { src, .. }
        | MInst::MulxMem { src, .. }
        | MInst::AdcxMem { src, .. }
        | MInst::AdoxMem { src, .. }
        | MInst::CmovMem { src, .. }
        | MInst::SseMem { src, .. }
        | MInst::VexLoadDquYmm { src, .. }
        | MInst::VexBroadcastI128 { src, .. }
        | MInst::VexPackedRM { src2: src, .. }
        | MInst::VexFmaMem { src2: src, .. }
        | MInst::EvexLoadZmm { src, .. }
        | MInst::EvexMovqLoad { src, .. }
        | MInst::EvexBroadcastI32x4 { src, .. }
        | MInst::EvexPackedRM { src2: src, .. }
        | MInst::EvexFmaMem { src2: src, .. }
        | MInst::EvexTernlogMem { src2: src, .. }
        | MInst::EvexCmpMaskMemToGpr { src2: src, .. }
        | MInst::EvexCmpImmMemToGpr { src2: src, .. }
        | MInst::EvexIfmaMem { src2: src, .. } => Some(src),
        MInst::UcomiMem { right, .. } => Some(right),
        MInst::Store { dst, .. }
        | MInst::StoreImm { dst, .. }
        | MInst::FloatStore { dst, .. }
        | MInst::VectorStore { dst, .. }
        | MInst::VexStoreDquYmm { dst, .. }
        | MInst::EvexStoreZmm { dst, .. }
        | MInst::EvexMovqStore { dst, .. }
        | MInst::CmpMemImm { dst, .. }
        | MInst::TestMemImm { dst, .. }
        | MInst::AluMemImm { dst, .. }
        | MInst::AluMemReg { dst, .. }
        | MInst::PrefetchT0 { src: dst }
        | MInst::Xchg { dst, .. }
        | MInst::LockXadd { dst, .. }
        | MInst::LockCmpxchg { dst, .. }
        | MInst::LockCmpxchg16b { dst }
        | MInst::LockAlu { dst, .. } => Some(dst),
        _ => None,
    }
}

fn inst_amode(inst: &MInst) -> Option<&Amode> {
    match inst {
        MInst::Load { src, .. }
        | MInst::FloatLoad { src, .. }
        | MInst::VectorLoad { src, .. }
        | MInst::Lea { src, .. }
        | MInst::Lea32 { src, .. }
        | MInst::AluMem { src, .. }
        | MInst::ImulMem { src, .. }
        | MInst::ImulMemImm { src, .. }
        | MInst::AndnMem { src2: src, .. }
        | MInst::RorxMem { src, .. }
        | MInst::MulxMem { src, .. }
        | MInst::AdcxMem { src, .. }
        | MInst::AdoxMem { src, .. }
        | MInst::CmovMem { src, .. }
        | MInst::SseMem { src, .. }
        | MInst::VexLoadDquYmm { src, .. }
        | MInst::VexBroadcastI128 { src, .. }
        | MInst::VexPackedRM { src2: src, .. }
        | MInst::VexFmaMem { src2: src, .. }
        | MInst::EvexLoadZmm { src, .. }
        | MInst::EvexMovqLoad { src, .. }
        | MInst::EvexBroadcastI32x4 { src, .. }
        | MInst::EvexPackedRM { src2: src, .. }
        | MInst::EvexFmaMem { src2: src, .. }
        | MInst::EvexTernlogMem { src2: src, .. }
        | MInst::EvexCmpMaskMemToGpr { src2: src, .. }
        | MInst::EvexCmpImmMemToGpr { src2: src, .. }
        | MInst::EvexIfmaMem { src2: src, .. } => Some(src),
        MInst::UcomiMem { right, .. } => Some(right),
        MInst::Store { dst, .. }
        | MInst::StoreImm { dst, .. }
        | MInst::FloatStore { dst, .. }
        | MInst::VectorStore { dst, .. }
        | MInst::VexStoreDquYmm { dst, .. }
        | MInst::EvexStoreZmm { dst, .. }
        | MInst::EvexMovqStore { dst, .. }
        | MInst::CmpMemImm { dst, .. }
        | MInst::TestMemImm { dst, .. }
        | MInst::AluMemImm { dst, .. }
        | MInst::AluMemReg { dst, .. }
        | MInst::PrefetchT0 { src: dst }
        | MInst::Xchg { dst, .. }
        | MInst::LockXadd { dst, .. }
        | MInst::LockCmpxchg { dst, .. }
        | MInst::LockCmpxchg16b { dst }
        | MInst::LockAlu { dst, .. } => Some(dst),
        _ => None,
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
    pub constants_len: u32,
    pub constants256_len: u32,
    pub encoder: &'a mut Encoder,
    pub cfi: &'a mut Vec<(u32, Cfi)>,
    pub cfa_offset: i64,
    pub epilogue_needs_restore: bool,
    pub frame: &'a Frame,
    pub insts: &'a [MInst],
    pub calls: &'a mut Vec<(u32, u32, u32)>,
    pub stencil: bool,
    pub flags_live: bool,
    pub epilogue_label: Option<Label>,
    pub epilogue_bound: bool,
    pub epilogue_bind_at: u32,
    pub bare_ret: bool,
    pub jcc_remap: Option<(u32, Label)>,
    pub flags_touched: bool,
    pub uses_ymm: bool,
    pub uses_zmm: bool,
    pub uses_evex_xmm: bool,
    pub xmm_spills: Vec<u8>,
    pub skip_edge_store: Option<(u32, PReg, u32)>,
    pub ymm_dirty: bool,
    pub epilogue_has_vzeroupper: bool,
    pub tm_ymm_dirty: bool,
    pub hoist_ret_vzu: bool,
}

impl Emitter<'_> {
    fn mem_with_mirrors(&self, amode: &Amode, mirrors: &Mirrors, stencil: bool) -> Mem {
        if !stencil
            && mirrors.has_stack_addr != 0
            && let Amode::Slot { slot, offset } = *amode
        {
            let default_mem = self.frame.slot_mem(slot, offset);
            if let Mem::Base {
                base: Gpr::Rsp,
                index: None,
                disp,
            } = default_mem
                && disp != 0
            {
                let rsp_off = self.frame.slot_rsp_offset(slot, offset);
                if let Some((base_gpr, delta)) = mirrors.find_near_stack_addr(rsp_off, disp >= 128) {
                    return Mem::base(base_gpr, delta);
                }
            }
            return default_mem;
        }
        self.mem(amode)
    }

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
            Amode::Label { label, addend } if label.0 >= crate::lower_inst::BYTE_LUT_LABEL_BASE => Mem::Label {
                label: Label(
                    self.blocks + self.tables + self.constants_len + self.constants256_len + label.0
                        - crate::lower_inst::BYTE_LUT_LABEL_BASE,
                ),
                addend,
            },
            Amode::Label { label, addend } if label.0 >= crate::lower_inst::VECTOR_CONSTANT256_LABEL_BASE => Mem::Label {
                label: Label(self.blocks + self.tables + self.constants_len + label.0 - crate::lower_inst::VECTOR_CONSTANT256_LABEL_BASE),
                addend,
            },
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

    fn finish_epilogue_cfi(&mut self) {
        if self.epilogue_needs_restore {
            self.epilogue_needs_restore = false;
            self.cfi.push((self.encoder.offset(), Cfi::RestoreState));
        }
    }

    fn adjust_cfa(&mut self, delta: i64) {
        if !self.stencil && !self.frame.frame_pointer {
            self.cfa_offset += delta;
            self.cfi.push((self.encoder.offset(), Cfi::DefCfaOffset(self.cfa_offset)));
        }
    }

    fn has_epilogue_cfi(&self) -> bool {
        !self.stencil && (self.frame.frame_pointer || self.frame.frame_bytes > 0 || !self.frame.saved.is_empty())
    }

    fn put(&mut self, inst: Inst) {
        self.finish_epilogue_cfi();
        if !inst_preserves_flags(&inst) {
            self.flags_touched = true;
        }
        if self.uses_ymm {
            if inst.touches_ymm() {
                self.ymm_dirty = true;
            } else if matches!(inst, Inst::Vzeroupper) {
                self.ymm_dirty = false;
            }
        }
        self.encoder.emit(&inst);
    }

    #[inline]
    fn emit_vzeroupper_if_dirty(&mut self) {
        if self.uses_ymm && self.ymm_dirty {
            self.put(Inst::Vzeroupper);
        }
    }

    fn sub_rsp_probed(&mut self, bytes: u32) {
        assert!(bytes > 0 && bytes <= FRAME_BYTES_MAX && bytes % 8 == 0);
        if bytes < STACK_PROBE_PAGE_BYTES {
            self.put(Inst::AluRI {
                op: AluOp::Sub,
                width: Width::W64,
                dst: Gpr::Rsp,
                imm: bytes as i32,
            });
            self.adjust_cfa(i64::from(bytes));
            return;
        }
        let pages = bytes / STACK_PROBE_PAGE_BYTES;
        let rem = bytes % STACK_PROBE_PAGE_BYTES;
        if pages == 1 {
            self.put(Inst::AluRI {
                op: AluOp::Sub,
                width: Width::W64,
                dst: Gpr::Rsp,
                imm: STACK_PROBE_PAGE_BYTES as i32,
            });
            self.adjust_cfa(i64::from(STACK_PROBE_PAGE_BYTES));
            self.put(Inst::StoreI {
                width: Width::W64,
                dst: Mem::base(Gpr::Rsp, 0),
                imm: 0,
            });
        } else {
            let target = if self.frame.preserve_none { Gpr::R10 } else { Gpr::R11 };
            let span = (pages * STACK_PROBE_PAGE_BYTES) as i32;
            self.put(Inst::Lea {
                width: Width::W64,
                dst: target,
                src: Mem::base(Gpr::Rsp, -span),
            });
            if !self.stencil && !self.frame.frame_pointer {
                self.cfa_offset += i64::from(span);
                self.cfi.push((
                    self.encoder.offset(),
                    Cfi::DefCfa {
                        register: dwarf_register(target),
                        offset: self.cfa_offset,
                    },
                ));
            }
            let loop_label = self.encoder.label();
            self.encoder.bind(loop_label);
            self.put(Inst::AluRI {
                op: AluOp::Sub,
                width: Width::W64,
                dst: Gpr::Rsp,
                imm: STACK_PROBE_PAGE_BYTES as i32,
            });
            self.put(Inst::StoreI {
                width: Width::W64,
                dst: Mem::base(Gpr::Rsp, 0),
                imm: 0,
            });
            self.put(Inst::AluRR {
                op: AluOp::Cmp,
                width: Width::W64,
                dst: Gpr::Rsp,
                src: target,
            });
            self.put(Inst::Jcc {
                cond: Cond::Ne,
                target: loop_label,
            });
            if !self.stencil && !self.frame.frame_pointer {
                self.cfi.push((self.encoder.offset(), Cfi::DefCfaRegister(X86_64_RSP)));
            }
        }
        if rem > 0 {
            self.put(Inst::AluRI {
                op: AluOp::Sub,
                width: Width::W64,
                dst: Gpr::Rsp,
                imm: rem as i32,
            });
            self.adjust_cfa(i64::from(rem));
            self.put(Inst::StoreI {
                width: Width::W64,
                dst: Mem::base(Gpr::Rsp, 0),
                imm: 0,
            });
        }
    }

    pub fn prologue(&mut self) {
        self.cfa_offset = 8;
        if !self.frame.frame_pointer {
            for index in 0..self.frame.saved.len() {
                let src = self.frame.saved[index];
                self.put(Inst::Push { src });
                let pushed = 8 * (index as i64 + 1);
                self.cfa_offset = 8 + pushed;
                self.cfi.push((self.encoder.offset(), Cfi::DefCfaOffset(self.cfa_offset)));
                self.cfi.push((
                    self.encoder.offset(),
                    Cfi::Offset {
                        register: dwarf_register(src),
                        cfa_offset: -8 - pushed,
                    },
                ));
            }
            if self.frame.frame_bytes == 8 {
                self.put(Inst::Push { src: Gpr::Rax });
                self.adjust_cfa(8);
            } else if self.frame.frame_bytes == 128 {
                self.put(Inst::AluRI {
                    op: AluOp::Add,
                    width: Width::W64,
                    dst: Gpr::Rsp,
                    imm: -128,
                });
                self.adjust_cfa(128);
            } else if self.frame.frame_bytes > 0 {
                self.sub_rsp_probed(self.frame.frame_bytes);
            }
            if let Some((anchor_reg, anchor)) = self.frame.base_anchor {
                if anchor == 0 {
                    self.put(Inst::MovRR {
                        width: Width::W64,
                        dst: anchor_reg,
                        src: Gpr::Rsp,
                    });
                } else {
                    self.put(Inst::Lea {
                        width: Width::W64,
                        dst: anchor_reg,
                        src: Mem::base(Gpr::Rsp, anchor),
                    });
                }
                if let Some((anchor_reg2, anchor2)) = self.frame.base_anchor2 {
                    let src = match anchor2.checked_sub(anchor) {
                        Some(rel) if (-128..=127).contains(&rel) => Mem::base(anchor_reg, rel),
                        _ => Mem::base(Gpr::Rsp, anchor2),
                    };
                    self.put(Inst::Lea {
                        width: Width::W64,
                        dst: anchor_reg2,
                        src,
                    });
                    if let Some((anchor_reg3, anchor3)) = self.frame.base_anchor3 {
                        let src3 = match anchor3.checked_sub(anchor2) {
                            Some(rel) if (-128..=127).contains(&rel) => Mem::base(anchor_reg2, rel),
                            _ => match anchor3.checked_sub(anchor) {
                                Some(rel) if (-128..=127).contains(&rel) => Mem::base(anchor_reg, rel),
                                _ => Mem::base(Gpr::Rsp, anchor3),
                            },
                        };
                        self.put(Inst::Lea {
                            width: Width::W64,
                            dst: anchor_reg3,
                            src: src3,
                        });
                    }
                }
            }
            return;
        }
        self.put(Inst::Push { src: Gpr::Rbp });
        self.cfa_offset = 16;
        self.cfi.push((self.encoder.offset(), Cfi::DefCfaOffset(16)));
        self.cfi.push((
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
        self.cfi.push((self.encoder.offset(), Cfi::DefCfaRegister(X86_64_RBP)));
        for index in 0..self.frame.saved.len() {
            let src = self.frame.saved[index];
            self.put(Inst::Push { src });
            let cfa_offset = -16 - 8 * (index as i64 + 1);
            self.cfi.push((
                self.encoder.offset(),
                Cfi::Offset {
                    register: dwarf_register(src),
                    cfa_offset,
                },
            ));
        }
        if self.frame.frame_bytes > 0 {
            self.sub_rsp_probed(self.frame.frame_bytes);
        }
        if self.frame.align_max > STACK_ALIGN_BYTES && !nanorust_sim_core::armed(nanorust_sim_core::Canary::X86FrameRealign) {
            if self.frame.align_max > STACK_PROBE_PAGE_BYTES {
                let target = if self.frame.preserve_none { Gpr::R10 } else { Gpr::R11 };
                self.put(Inst::MovRR {
                    width: Width::W64,
                    dst: target,
                    src: Gpr::Rsp,
                });
                self.put(Inst::AluRI {
                    op: AluOp::And,
                    width: Width::W64,
                    dst: target,
                    imm: -(self.frame.align_max as i32),
                });
                let loop_label = self.encoder.label();
                let clamp_label = self.encoder.label();
                let done_label = self.encoder.label();
                self.put(Inst::AluRR {
                    op: AluOp::Cmp,
                    width: Width::W64,
                    dst: Gpr::Rsp,
                    src: target,
                });
                self.put(Inst::Jcc {
                    cond: Cond::E,
                    target: done_label,
                });
                self.encoder.bind(loop_label);
                self.put(Inst::AluRI {
                    op: AluOp::Sub,
                    width: Width::W64,
                    dst: Gpr::Rsp,
                    imm: STACK_PROBE_PAGE_BYTES as i32,
                });
                self.put(Inst::AluRR {
                    op: AluOp::Cmp,
                    width: Width::W64,
                    dst: Gpr::Rsp,
                    src: target,
                });
                self.put(Inst::Jcc {
                    cond: Cond::Be,
                    target: clamp_label,
                });
                self.put(Inst::StoreI {
                    width: Width::W64,
                    dst: Mem::base(Gpr::Rsp, 0),
                    imm: 0,
                });
                self.put(Inst::Jmp { target: loop_label });
                self.encoder.bind(clamp_label);
                self.put(Inst::MovRR {
                    width: Width::W64,
                    dst: Gpr::Rsp,
                    src: target,
                });
                self.put(Inst::StoreI {
                    width: Width::W64,
                    dst: Mem::base(Gpr::Rsp, 0),
                    imm: 0,
                });
                self.encoder.bind(done_label);
            } else {
                self.put(Inst::AluRI {
                    op: AluOp::And,
                    width: Width::W64,
                    dst: Gpr::Rsp,
                    imm: -(self.frame.align_max as i32),
                });
                if u64::from(self.frame.frame_bytes) + u64::from(self.frame.align_max) >= u64::from(STACK_PROBE_PAGE_BYTES) {
                    self.put(Inst::StoreI {
                        width: Width::W64,
                        dst: Mem::base(Gpr::Rsp, 0),
                        imm: 0,
                    });
                }
            }
        }
    }

    pub fn epilogue_body(&mut self) {
        let emit_cfi = !self.stencil;
        if !self.frame.frame_pointer {
            let mut cur_cfa = 8 + i64::from(self.frame.saved_bytes()) + i64::from(self.frame.frame_bytes);
            if self.frame.frame_bytes == 128 {
                self.put(Inst::AluRI {
                    op: AluOp::Sub,
                    width: Width::W64,
                    dst: Gpr::Rsp,
                    imm: -128,
                });
                cur_cfa -= 128;
                if emit_cfi {
                    self.cfi.push((self.encoder.offset(), Cfi::DefCfaOffset(cur_cfa)));
                }
            } else if self.frame.frame_bytes > 0 {
                self.put(Inst::AluRI {
                    op: AluOp::Add,
                    width: Width::W64,
                    dst: Gpr::Rsp,
                    imm: self.frame.frame_bytes as i32,
                });
                cur_cfa -= i64::from(self.frame.frame_bytes);
                if emit_cfi {
                    self.cfi.push((self.encoder.offset(), Cfi::DefCfaOffset(cur_cfa)));
                }
            }
            for index in (0..self.frame.saved.len()).rev() {
                let dst = self.frame.saved[index];
                self.put(Inst::Pop { dst });
                cur_cfa -= 8;
                if emit_cfi {
                    self.cfi.push((self.encoder.offset(), Cfi::DefCfaOffset(cur_cfa)));
                    self.cfi.push((self.encoder.offset(), Cfi::Restore(dwarf_register(dst))));
                }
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
                if emit_cfi {
                    self.cfi.push((self.encoder.offset(), Cfi::Restore(dwarf_register(dst))));
                }
            }
        }
        self.put(Inst::Pop { dst: Gpr::Rbp });
        if emit_cfi {
            self.cfi.push((
                self.encoder.offset(),
                Cfi::DefCfa {
                    register: X86_64_RSP,
                    offset: 8,
                },
            ));
            self.cfi.push((self.encoder.offset(), Cfi::Restore(X86_64_RBP)));
        }
    }

    pub fn epilogue(&mut self) {
        let track_cfi = self.has_epilogue_cfi();
        if track_cfi {
            self.finish_epilogue_cfi();
            self.cfi.push((self.encoder.offset(), Cfi::RememberState));
        }
        if !self.frame.frame_pointer && self.frame.frame_bytes == 8 {
            let mut cur_cfa = 8 + i64::from(self.frame.saved_bytes()) + 8;
            self.put(Inst::Pop { dst: Gpr::Rcx });
            cur_cfa -= 8;
            if track_cfi {
                self.cfi.push((self.encoder.offset(), Cfi::DefCfaOffset(cur_cfa)));
            }
            for index in (0..self.frame.saved.len()).rev() {
                let dst = self.frame.saved[index];
                self.put(Inst::Pop { dst });
                cur_cfa -= 8;
                if track_cfi {
                    self.cfi.push((self.encoder.offset(), Cfi::DefCfaOffset(cur_cfa)));
                    self.cfi.push((self.encoder.offset(), Cfi::Restore(dwarf_register(dst))));
                }
            }
            let emit_vzu = if self.epilogue_label.is_some() {
                self.epilogue_has_vzeroupper
            } else {
                self.uses_ymm && self.ymm_dirty
            };
            if emit_vzu {
                self.put(Inst::Vzeroupper);
            }
            self.put(Inst::Ret);
            if track_cfi {
                self.epilogue_needs_restore = true;
            }
            return;
        }
        self.epilogue_body();
        let emit_vzu = if self.epilogue_label.is_some() {
            self.epilogue_has_vzeroupper
        } else {
            self.uses_ymm && self.ymm_dirty
        };
        if emit_vzu {
            self.put(Inst::Vzeroupper);
        }
        self.put(Inst::Ret);
        if track_cfi {
            self.epilogue_needs_restore = true;
        }
    }

    fn xmm_spill(&self, slot: u32) -> Option<Xmm> {
        let k = *self.xmm_spills.get(slot as usize)?;
        (k < 32).then(|| preg_xmm(PReg::new(RegClass::Float, k)))
    }

    fn has_xmm_spills(&self) -> bool {
        self.xmm_spills.iter().any(|&k| k < 32)
    }

    fn spill_mem_mirrored(&self, slot: u32, offset: u32, mirrors: &Mirrors) -> Mem {
        let mem = self.frame.spill_mem_at(slot, offset);
        if !self.stencil
            && mirrors.has_stack_addr != 0
            && let Mem::Base {
                base: Gpr::Rsp,
                index: None,
                disp,
            } = mem
            && disp >= 128
            && let Some((base_gpr, delta)) = mirrors.find_near_stack_addr(disp, true)
        {
            return Mem::base(base_gpr, delta);
        }
        mem
    }

    fn location_move_mirrored(&mut self, class: RegClass, from: Location, to: Location, mirrors: &Mirrors) {
        if class == RegClass::Int {
            match (from, to) {
                (Location::Slot(slot), Location::Reg(to)) if let Some(x) = self.xmm_spill(slot) => {
                    if self.uses_evex_xmm || x.number() >= 16 {
                        self.put(Inst::EvexMovqFromXmm { dst: preg_gpr(to), src: x });
                    } else {
                        self.put(Inst::MovFromXmm {
                            width: Width::W64,
                            dst: preg_gpr(to),
                            src: x,
                        });
                    }
                    return;
                }
                (Location::Reg(from), Location::Slot(slot)) if let Some(x) = self.xmm_spill(slot) => {
                    if self.uses_evex_xmm || x.number() >= 16 {
                        self.put(Inst::EvexMovqToXmm {
                            dst: x,
                            src: preg_gpr(from),
                        });
                    } else {
                        self.put(Inst::MovToXmm {
                            width: Width::W64,
                            dst: x,
                            src: preg_gpr(from),
                        });
                    }
                    return;
                }
                (Location::Slot(from), Location::Slot(to)) => match (self.xmm_spill(from), self.xmm_spill(to)) {
                    (Some(xf), Some(xt)) => {
                        if self.uses_evex_xmm || xf.number() >= 16 || xt.number() >= 16 {
                            self.put(Inst::EvexMovXmm { dst: xt, src: xf });
                        } else {
                            self.put(Inst::MovapsRR { dst: xt, src: xf });
                        }
                        return;
                    }
                    (Some(xf), None) => {
                        let dst = self.spill_mem_mirrored(to, 0, mirrors);
                        if self.uses_evex_xmm || xf.number() >= 16 {
                            self.put(Inst::EvexMovqStore { dst, src: xf });
                        } else {
                            self.put(Inst::StoreScalar {
                                precision: Precision::F64,
                                dst,
                                src: xf,
                            });
                        }
                        return;
                    }
                    (None, Some(xt)) => {
                        let src = self.spill_mem_mirrored(from, 0, mirrors);
                        if self.uses_evex_xmm || xt.number() >= 16 {
                            self.put(Inst::EvexMovqLoad { dst: xt, src });
                        } else {
                            self.put(Inst::LoadScalar {
                                precision: Precision::F64,
                                dst: xt,
                                src,
                            });
                        }
                        return;
                    }
                    (None, None) => {}
                },
                _ => {}
            }
        }
        match (from, to) {
            (Location::Slot(slot), Location::Reg(to)) => {
                let src = self.spill_mem_mirrored(slot, 0, mirrors);
                match class {
                    RegClass::Int => self.put(Inst::Load {
                        width: Width::W64,
                        dst: preg_gpr(to),
                        src,
                    }),
                    RegClass::Float => {
                        let dst = preg_xmm(to);
                        if self.uses_zmm {
                            self.put(Inst::EvexLoadZmm { dst, src, fp: false });
                        } else if self.uses_ymm {
                            self.put(Inst::VexLoadDquYmm { dst, src });
                        } else if self.uses_evex_xmm || dst.number() >= 16 {
                            self.put(Inst::EvexLoadXmm { dst, src });
                        } else {
                            self.put(Inst::LoadVector { dst, src });
                        }
                    }
                }
            }
            (Location::Reg(from), Location::Slot(slot)) => {
                let dst = self.spill_mem_mirrored(slot, 0, mirrors);
                match class {
                    RegClass::Int => self.put(Inst::Store {
                        width: Width::W64,
                        dst,
                        src: preg_gpr(from),
                    }),
                    RegClass::Float => {
                        let src = preg_xmm(from);
                        if self.uses_zmm {
                            self.put(Inst::EvexStoreZmm { dst, src, fp: false });
                        } else if self.uses_ymm {
                            self.put(Inst::VexStoreDquYmm { dst, src });
                        } else if self.uses_evex_xmm || src.number() >= 16 {
                            self.put(Inst::EvexStoreXmm { dst, src });
                        } else {
                            self.put(Inst::StoreVector { dst, src });
                        }
                    }
                }
            }
            (Location::Slot(from), Location::Slot(to)) => {
                let words = if class == RegClass::Float {
                    if self.uses_zmm {
                        8
                    } else if self.uses_ymm {
                        4
                    } else {
                        2
                    }
                } else {
                    1
                };
                if let Some(scratch_disp) = self.frame.red_zone_scratch {
                    let save_mem = self.frame.rsp_mem(scratch_disp);
                    self.put(Inst::Store {
                        width: Width::W64,
                        dst: save_mem,
                        src: Gpr::R11,
                    });
                    for word in 0..words {
                        let src = self.frame.spill_mem_at(from, 8 * word);
                        let dst = self.frame.spill_mem_at(to, 8 * word);
                        self.put(Inst::Load {
                            width: Width::W64,
                            dst: Gpr::R11,
                            src,
                        });
                        self.put(Inst::Store {
                            width: Width::W64,
                            dst,
                            src: Gpr::R11,
                        });
                    }
                    self.put(Inst::Load {
                        width: Width::W64,
                        dst: Gpr::R11,
                        src: save_mem,
                    });
                } else {
                    for word in 0..words {
                        let src = self.spill_mem_mirrored(from, 8 * word, mirrors);
                        let dst = self.spill_mem_mirrored(to, 8 * word, mirrors);
                        self.put(Inst::PushM { src });
                        self.adjust_cfa(8);
                        self.put(Inst::PopM { dst });
                        self.adjust_cfa(-8);
                    }
                }
            }
            _ => self.location_move(class, from, to),
        }
    }

    fn emit_remat_move(&mut self, def_inst: u32, to: Location, mut mirrors: Option<&mut Mirrors>) {
        match self.insts[def_inst as usize] {
            MInst::MovImm { width, imm, .. } => {
                let norm = if width == Width::W32 { i64::from(imm as u32) } else { imm };
                match to {
                    Location::Reg(to_p) => {
                        if let Some(ref m) = mirrors {
                            if imm == 0 && m.zeroed.contains(to_p) {
                                return;
                            }
                            if m.has_exact_imm(width, to_p, norm) {
                                return;
                            }
                        }
                        if imm == 0 {
                            if self.flags_live {
                                self.put(Inst::MovRI {
                                    width: Width::W32,
                                    dst: preg_gpr(to_p),
                                    imm: 0,
                                });
                            } else {
                                self.put(Inst::AluRR {
                                    op: AluOp::Xor,
                                    width: Width::W32,
                                    dst: preg_gpr(to_p),
                                    src: preg_gpr(to_p),
                                });
                                if let Some(ref mut m) = mirrors {
                                    m.flags = None;
                                    m.cmp_flags = None;
                                    m.setcc_flags = None;
                                }
                            }
                            if let Some(m) = mirrors {
                                m.forget(to_p);
                                m.set_imm(to_p, 0);
                            }
                            return;
                        }
                        let held = mirrors.as_deref().and_then(|m| m.find_imm(width, norm));
                        if let Some(held) = held {
                            if held != to_p {
                                let w = if width == Width::W32 || (0..=i64::from(u32::MAX)).contains(&norm) {
                                    Width::W32
                                } else {
                                    Width::W64
                                };
                                self.put(Inst::MovRR {
                                    width: w,
                                    dst: preg_gpr(to_p),
                                    src: preg_gpr(held),
                                });
                                if let Some(m) = mirrors {
                                    m.record_copy(to_p, held);
                                }
                            }
                            return;
                        }
                        let (emit_w, emit_imm) = if width == Width::W32 || (0..=i64::from(u32::MAX)).contains(&norm) {
                            (Width::W32, i64::from(norm as u32))
                        } else {
                            (Width::W64, norm)
                        };
                        self.put(Inst::MovRI {
                            width: emit_w,
                            dst: preg_gpr(to_p),
                            imm: emit_imm,
                        });
                        if let Some(m) = mirrors {
                            m.forget(to_p);
                            m.set_imm(to_p, norm);
                            if emit_w == Width::W32 {
                                m.zext32.insert(to_p);
                            }
                        }
                    }
                    Location::Slot(dst_slot) => {
                        let dst_mem = match mirrors {
                            Some(ref m) => self.spill_mem_mirrored(dst_slot, 0, m),
                            None => self.frame.spill_mem(dst_slot),
                        };
                        if let Ok(imm32) = i32::try_from(norm) {
                            if imm32 == 0
                                && let Some(z) = mirrors.as_deref().and_then(|m| m.any_zero_gpr(false))
                            {
                                self.put(Inst::Store {
                                    width: Width::W64,
                                    dst: dst_mem,
                                    src: z,
                                });
                            } else {
                                self.put(Inst::StoreI {
                                    width: Width::W64,
                                    dst: dst_mem,
                                    imm: imm32,
                                });
                            }
                        } else {
                            let lo = norm as u32 as i32;
                            let hi = (norm >> 32) as u32 as i32;
                            let dst_hi = match mirrors {
                                Some(ref m) => self.spill_mem_mirrored(dst_slot, 4, m),
                                None => self.frame.spill_mem_at(dst_slot, 4),
                            };
                            self.put(Inst::StoreI {
                                width: Width::W32,
                                dst: dst_mem,
                                imm: lo,
                            });
                            self.put(Inst::StoreI {
                                width: Width::W32,
                                dst: dst_hi,
                                imm: hi,
                            });
                        }
                        if let Some(m) = mirrors {
                            m.forget_slot(dst_slot);
                        }
                    }
                }
            }
            MInst::FloatZero { .. } => match to {
                Location::Reg(to_p) => {
                    if mirrors.as_deref().is_some_and(|m| m.zeroed.contains(to_p)) {
                        return;
                    }
                    let dst_x = preg_xmm(to_p);
                    if self.uses_zmm {
                        self.put(Inst::EvexPackedRR {
                            op: crate::inst::EvexPackedOp::Vpxord,
                            width: crate::inst::EvexWidth::W512,
                            dst: dst_x,
                            src1: dst_x,
                            src2: dst_x,
                        });
                    } else if self.uses_ymm {
                        self.put(Inst::VexPackedRR {
                            op: crate::inst::VexPackedOp::Vpxor,
                            wide: false,
                            dst: dst_x,
                            src1: dst_x,
                            src2: dst_x,
                        });
                    } else if self.uses_evex_xmm || dst_x.number() >= 16 {
                        self.put(Inst::EvexPackedRR {
                            op: crate::inst::EvexPackedOp::Vpxord,
                            width: crate::inst::EvexWidth::W128,
                            dst: dst_x,
                            src1: dst_x,
                            src2: dst_x,
                        });
                    } else {
                        self.put(Inst::Logic {
                            op: LogicOp::Xor,
                            precision: Precision::F32,
                            dst: dst_x,
                            src: dst_x,
                        });
                    }
                    if let Some(m) = mirrors {
                        m.forget(to_p);
                        m.zeroed.insert(to_p);
                    }
                }
                Location::Slot(dst_slot) => {
                    let words = if self.uses_zmm {
                        8u32
                    } else if self.uses_ymm {
                        4u32
                    } else {
                        2u32
                    };
                    let z = mirrors.as_deref().and_then(|m| m.any_zero_gpr(false));
                    for word in 0..words {
                        let dst = match mirrors {
                            Some(ref m) => self.spill_mem_mirrored(dst_slot, 8 * word, m),
                            None => self.frame.spill_mem_at(dst_slot, 8 * word),
                        };
                        if let Some(z) = z {
                            self.put(Inst::Store {
                                width: Width::W64,
                                dst,
                                src: z,
                            });
                        } else {
                            self.put(Inst::StoreI {
                                width: Width::W64,
                                dst,
                                imm: 0,
                            });
                        }
                    }
                    if let Some(m) = mirrors {
                        m.forget_slot(dst_slot);
                    }
                }
            },
            MInst::Lea {
                src: Amode::Slot { slot, offset },
                ..
            } => {
                let sp_off = self.frame.slot_rsp_offset(slot, offset);
                match to {
                    Location::Reg(to_p) => {
                        if let Some(held) = mirrors.as_deref().and_then(|m| m.find_exact_stack_addr(sp_off)) {
                            if held != to_p {
                                self.put(Inst::MovRR {
                                    width: Width::W64,
                                    dst: preg_gpr(to_p),
                                    src: preg_gpr(held),
                                });
                                if let Some(m) = mirrors {
                                    m.record_copy(to_p, held);
                                }
                            }
                            return;
                        }
                        let src_mem = match mirrors {
                            Some(ref m) => self.mem_with_mirrors(&Amode::Slot { slot, offset }, m, self.stencil),
                            None => self.frame.slot_mem(slot, offset),
                        };
                        self.put(Inst::Lea {
                            width: Width::W64,
                            dst: preg_gpr(to_p),
                            src: src_mem,
                        });
                        if let Some(m) = mirrors {
                            m.forget(to_p);
                            m.set_stack_addr(to_p, sp_off);
                        }
                    }
                    Location::Slot(dst_slot) => {
                        let tmp = [Gpr::Rax, Gpr::Rcx, Gpr::Rdx, Gpr::R11]
                            .into_iter()
                            .find(|g| (self.frame.anchor_mask & (1u16 << g.number())) == 0)
                            .unwrap_or(Gpr::Rax);
                        let src_mem = shift_rsp_mem(self.frame.slot_mem(slot, offset), 8);
                        let dst_mem = shift_rsp_mem(self.frame.spill_mem(dst_slot), 8);
                        self.put(Inst::Push { src: tmp });
                        self.adjust_cfa(8);
                        self.put(Inst::Lea {
                            width: Width::W64,
                            dst: tmp,
                            src: src_mem,
                        });
                        self.put(Inst::Store {
                            width: Width::W64,
                            dst: dst_mem,
                            src: tmp,
                        });
                        self.put(Inst::Pop { dst: tmp });
                        self.adjust_cfa(-8);
                        if let Some(m) = mirrors {
                            m.forget_slot(dst_slot);
                        }
                    }
                }
            }
            MInst::Lea {
                src: Amode::Symbol { symbol, addend, access },
                ..
            } => {
                let acc = access as u8;
                match to {
                    Location::Reg(to_p) => {
                        if let Some(held) = mirrors.as_deref().and_then(|m| m.find_sym(symbol.0, addend, acc)) {
                            if held != to_p {
                                self.put(Inst::MovRR {
                                    width: Width::W64,
                                    dst: preg_gpr(to_p),
                                    src: preg_gpr(held),
                                });
                                if let Some(m) = mirrors {
                                    m.record_copy(to_p, held);
                                }
                            }
                            return;
                        }
                        let src_mem = self.mem(&Amode::Symbol { symbol, addend, access });
                        self.put(Inst::Lea {
                            width: Width::W64,
                            dst: preg_gpr(to_p),
                            src: src_mem,
                        });
                        if let Some(m) = mirrors {
                            m.forget(to_p);
                            m.set_sym(to_p, symbol.0, addend, acc);
                        }
                    }
                    Location::Slot(dst_slot) => {
                        let tmp = [Gpr::Rax, Gpr::Rcx, Gpr::Rdx, Gpr::R11]
                            .into_iter()
                            .find(|g| (self.frame.anchor_mask & (1u16 << g.number())) == 0)
                            .unwrap_or(Gpr::Rax);
                        let src_mem = self.mem(&Amode::Symbol { symbol, addend, access });
                        let dst_mem = shift_rsp_mem(self.frame.spill_mem(dst_slot), 8);
                        self.put(Inst::Push { src: tmp });
                        self.adjust_cfa(8);
                        self.put(Inst::Lea {
                            width: Width::W64,
                            dst: tmp,
                            src: src_mem,
                        });
                        self.put(Inst::Store {
                            width: Width::W64,
                            dst: dst_mem,
                            src: tmp,
                        });
                        self.put(Inst::Pop { dst: tmp });
                        self.adjust_cfa(-8);
                        if let Some(m) = mirrors {
                            m.forget_slot(dst_slot);
                        }
                    }
                }
            }
            MInst::Lea {
                src: Amode::Label { label, addend },
                ..
            } => match to {
                Location::Reg(to_p) => {
                    if let Some(held) = mirrors.as_deref().and_then(|m| m.find_sym(label.0, addend, 2)) {
                        if held != to_p {
                            self.put(Inst::MovRR {
                                width: Width::W64,
                                dst: preg_gpr(to_p),
                                src: preg_gpr(held),
                            });
                            if let Some(m) = mirrors {
                                m.record_copy(to_p, held);
                            }
                        }
                        return;
                    }
                    let src_mem = self.mem(&Amode::Label { label, addend });
                    self.put(Inst::Lea {
                        width: Width::W64,
                        dst: preg_gpr(to_p),
                        src: src_mem,
                    });
                    if let Some(m) = mirrors {
                        m.forget(to_p);
                        m.set_sym(to_p, label.0, addend, 2);
                    }
                }
                Location::Slot(dst_slot) => {
                    let tmp = [Gpr::Rax, Gpr::Rcx, Gpr::Rdx, Gpr::R11]
                        .into_iter()
                        .find(|g| (self.frame.anchor_mask & (1u16 << g.number())) == 0)
                        .unwrap_or(Gpr::Rax);
                    let src_mem = self.mem(&Amode::Label { label, addend });
                    let dst_mem = shift_rsp_mem(self.frame.spill_mem(dst_slot), 8);
                    self.put(Inst::Push { src: tmp });
                    self.adjust_cfa(8);
                    self.put(Inst::Lea {
                        width: Width::W64,
                        dst: tmp,
                        src: src_mem,
                    });
                    self.put(Inst::Store {
                        width: Width::W64,
                        dst: dst_mem,
                        src: tmp,
                    });
                    self.put(Inst::Pop { dst: tmp });
                    self.adjust_cfa(-8);
                    if let Some(m) = mirrors {
                        m.forget_slot(dst_slot);
                    }
                }
            },
            _ => unreachable!("non-rematerializable instruction"),
        }
    }

    pub fn edit_move(&mut self, class: RegClass, from: Location, to: Location, mirrors: &mut Mirrors) {
        if let Location::Slot(slot) = from
            && let Some(def_inst) = is_remat_slot(slot)
        {
            self.emit_remat_move(def_inst, to, Some(mirrors));
            return;
        }
        match (from, to) {
            (Location::Slot(slot), Location::Reg(to_reg)) => {
                if mirrors.has_slot(to_reg, slot) {
                    return;
                }
                let holder = mirrors.holder(slot, class);
                match holder {
                    Some(held) if class == RegClass::Int && mirrors.zext32.contains(held) => {
                        self.put(Inst::MovRR {
                            width: Width::W32,
                            dst: preg_gpr(to_reg),
                            src: preg_gpr(held),
                        });
                    }
                    Some(held) => self.location_move(class, Location::Reg(held), to),
                    None => self.location_move_mirrored(class, from, to, mirrors),
                }
                mirrors.forget(to_reg);
                mirrors.set(to_reg, slot);
                if let Some(held) = holder {
                    mirrors.set_alias(to_reg, held);
                }
            }
            (Location::Reg(from_reg), Location::Slot(slot)) => {
                if mirrors.has_slot(from_reg, slot) {
                    return;
                }
                self.location_move_mirrored(class, from, to, mirrors);
                mirrors.forget_slot(slot);
                mirrors.add_slot(from_reg, slot);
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
                    self.location_move_mirrored(class, Location::Reg(held), to, mirrors);
                } else {
                    self.location_move_mirrored(class, from, to, mirrors);
                }
                mirrors.forget_slot(slot);
            }
        }
    }

    pub fn location_move(&mut self, class: RegClass, from: Location, to: Location) {
        if let Location::Slot(slot) = from
            && let Some(def_inst) = is_remat_slot(slot)
        {
            self.emit_remat_move(def_inst, to, None);
            return;
        }
        match (from, to) {
            (Location::Reg(from), Location::Reg(to)) => match class {
                RegClass::Int => self.put(Inst::MovRR {
                    width: Width::W64,
                    dst: preg_gpr(to),
                    src: preg_gpr(from),
                }),
                RegClass::Float => {
                    let dst = preg_xmm(to);
                    let src = preg_xmm(from);
                    if self.uses_zmm {
                        self.put(Inst::EvexMovZmm { dst, src });
                    } else if self.uses_ymm {
                        self.put(Inst::VexMovYmm { dst, src });
                    } else if self.uses_evex_xmm || dst.number() >= 16 || src.number() >= 16 {
                        self.put(Inst::EvexMovXmm { dst, src });
                    } else {
                        self.put(Inst::MovapsRR { dst, src });
                    }
                }
            },
            (Location::Slot(slot), Location::Reg(to)) => {
                if class == RegClass::Int
                    && let Some(x) = self.xmm_spill(slot)
                {
                    if self.uses_evex_xmm || x.number() >= 16 {
                        self.put(Inst::EvexMovqFromXmm { dst: preg_gpr(to), src: x });
                    } else {
                        self.put(Inst::MovFromXmm {
                            width: Width::W64,
                            dst: preg_gpr(to),
                            src: x,
                        });
                    }
                    return;
                }
                let src = self.frame.spill_mem(slot);
                match class {
                    RegClass::Int => self.put(Inst::Load {
                        width: Width::W64,
                        dst: preg_gpr(to),
                        src,
                    }),
                    RegClass::Float => {
                        let dst = preg_xmm(to);
                        if self.uses_zmm {
                            self.put(Inst::EvexLoadZmm { dst, src, fp: false });
                        } else if self.uses_ymm {
                            self.put(Inst::VexLoadDquYmm { dst, src });
                        } else if self.uses_evex_xmm || dst.number() >= 16 {
                            self.put(Inst::EvexLoadXmm { dst, src });
                        } else {
                            self.put(Inst::LoadVector { dst, src });
                        }
                    }
                }
            }
            (Location::Reg(from), Location::Slot(slot)) => {
                if class == RegClass::Int
                    && let Some(x) = self.xmm_spill(slot)
                {
                    if self.uses_evex_xmm || x.number() >= 16 {
                        self.put(Inst::EvexMovqToXmm {
                            dst: x,
                            src: preg_gpr(from),
                        });
                    } else {
                        self.put(Inst::MovToXmm {
                            width: Width::W64,
                            dst: x,
                            src: preg_gpr(from),
                        });
                    }
                    return;
                }
                let dst = self.frame.spill_mem(slot);
                match class {
                    RegClass::Int => self.put(Inst::Store {
                        width: Width::W64,
                        dst,
                        src: preg_gpr(from),
                    }),
                    RegClass::Float => {
                        let src = preg_xmm(from);
                        if self.uses_zmm {
                            self.put(Inst::EvexStoreZmm { dst, src, fp: false });
                        } else if self.uses_ymm {
                            self.put(Inst::VexStoreDquYmm { dst, src });
                        } else if self.uses_evex_xmm || src.number() >= 16 {
                            self.put(Inst::EvexStoreXmm { dst, src });
                        } else {
                            self.put(Inst::StoreVector { dst, src });
                        }
                    }
                }
            }
            (Location::Slot(from), Location::Slot(to)) => {
                if class == RegClass::Int {
                    match (self.xmm_spill(from), self.xmm_spill(to)) {
                        (Some(xf), Some(xt)) => {
                            if self.uses_evex_xmm || xf.number() >= 16 || xt.number() >= 16 {
                                self.put(Inst::EvexMovXmm { dst: xt, src: xf });
                            } else {
                                self.put(Inst::MovapsRR { dst: xt, src: xf });
                            }
                            return;
                        }
                        (Some(xf), None) => {
                            let dst = self.frame.spill_mem(to);
                            if self.uses_evex_xmm || xf.number() >= 16 {
                                self.put(Inst::EvexMovqStore { dst, src: xf });
                            } else {
                                self.put(Inst::StoreScalar {
                                    precision: Precision::F64,
                                    dst,
                                    src: xf,
                                });
                            }
                            return;
                        }
                        (None, Some(xt)) => {
                            let src = self.frame.spill_mem(from);
                            if self.uses_evex_xmm || xt.number() >= 16 {
                                self.put(Inst::EvexMovqLoad { dst: xt, src });
                            } else {
                                self.put(Inst::LoadScalar {
                                    precision: Precision::F64,
                                    dst: xt,
                                    src,
                                });
                            }
                            return;
                        }
                        (None, None) => {}
                    }
                }
                let words = if class == RegClass::Float {
                    if self.uses_zmm {
                        8
                    } else if self.uses_ymm {
                        4
                    } else {
                        2
                    }
                } else {
                    1
                };
                if let Some(scratch_disp) = self.frame.red_zone_scratch {
                    let save_mem = self.frame.rsp_mem(scratch_disp);
                    self.put(Inst::Store {
                        width: Width::W64,
                        dst: save_mem,
                        src: Gpr::R11,
                    });
                    for word in 0..words {
                        let src = self.frame.spill_mem_at(from, 8 * word);
                        let dst = self.frame.spill_mem_at(to, 8 * word);
                        self.put(Inst::Load {
                            width: Width::W64,
                            dst: Gpr::R11,
                            src,
                        });
                        self.put(Inst::Store {
                            width: Width::W64,
                            dst,
                            src: Gpr::R11,
                        });
                    }
                    self.put(Inst::Load {
                        width: Width::W64,
                        dst: Gpr::R11,
                        src: save_mem,
                    });
                } else {
                    for word in 0..words {
                        let src = self.frame.spill_mem_at(from, 8 * word);
                        let dst = self.frame.spill_mem_at(to, 8 * word);
                        self.put(Inst::PushM { src });
                        self.adjust_cfa(8);
                        self.put(Inst::PopM { dst });
                        self.adjust_cfa(-8);
                    }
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
            MInst::AluMemImm { op, width, dst, imm } => {
                let dst = self.mem(&dst);
                self.put(Inst::AluMI { op, width, dst, imm });
            }
            MInst::AluMemReg { op, width, dst, src } => {
                let dst = self.mem(&dst);
                self.put(Inst::AluMR {
                    op,
                    width,
                    dst,
                    src: gpr(src),
                });
            }
            MInst::Lea32 { dst, src } => {
                let dst = gpr(dst);
                let src = self.mem(&src);
                if let Mem::Base {
                    base,
                    index: None,
                    disp: 0,
                } = src
                {
                    self.put(Inst::MovRR {
                        width: Width::W32,
                        dst,
                        src: base,
                    });
                } else {
                    self.put(Inst::Lea {
                        width: Width::W32,
                        dst,
                        src,
                    });
                }
            }
            MInst::ImulMem { width, dst, src } => {
                let src = self.mem(&src);
                self.put(Inst::ImulRM { width, dst: gpr(dst), src });
            }
            MInst::ImulMemImm { width, dst, src, imm } => {
                let src = self.mem(&src);
                self.put(Inst::ImulRMI {
                    width,
                    dst: gpr(dst),
                    src,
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
            MInst::TestMemImm { width, dst, imm } => {
                let dst = self.mem(&dst);
                let width = if width != Width::W8 && (0..=0x7f).contains(&imm) {
                    Width::W8
                } else if width == Width::W64 && imm >= 0 {
                    Width::W32
                } else {
                    width
                };
                self.put(Inst::TestMI { width, dst, imm });
            }
            MInst::BtImm { width, left, bit } => {
                self.put(Inst::BtRI {
                    width,
                    dst: gpr(left),
                    bit,
                });
            }
            MInst::Bt { width, left, bit } => {
                self.put(Inst::BtRR {
                    width,
                    dst: gpr(left),
                    bit: gpr(bit),
                });
            }
            MInst::BitImm { op, width, dst, bit } => {
                self.put(Inst::BitRI {
                    op,
                    width,
                    dst: gpr(dst),
                    bit,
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
                        RegClass::Float => {
                            let d = xmm(dst);
                            let s = xmm(src);
                            if self.uses_zmm {
                                self.put(Inst::EvexMovZmm { dst: d, src: s });
                            } else if self.uses_ymm {
                                self.put(Inst::VexMovYmm { dst: d, src: s });
                            } else if self.uses_evex_xmm || d.number() >= 16 || s.number() >= 16 {
                                self.put(Inst::EvexMovXmm { dst: d, src: s });
                            } else {
                                self.put(Inst::MovapsRR { dst: d, src: s });
                            }
                        }
                    }
                }
            }
            MInst::MovImm { width, dst, imm } => {
                if imm == 0 {
                    if self.flags_live {
                        self.put(Inst::MovRI {
                            width: Width::W32,
                            dst: gpr(dst),
                            imm: 0,
                        });
                    } else {
                        self.put(Inst::AluRR {
                            op: AluOp::Xor,
                            width: Width::W32,
                            dst: gpr(dst),
                            src: gpr(dst),
                        });
                    }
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
                let dst = gpr(dst);
                let src = self.mem(&src);
                if let Mem::Base {
                    base,
                    index: None,
                    disp: 0,
                } = src
                {
                    if dst != base {
                        self.put(Inst::MovRR {
                            width: Width::W64,
                            dst,
                            src: base,
                        });
                    }
                } else {
                    self.put(Inst::Lea {
                        width: Width::W64,
                        dst,
                        src,
                    });
                }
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
            MInst::CmovMem { cond, width, dst, src } => {
                let src = self.mem(&src);
                self.put(Inst::CmovRM {
                    cond,
                    width,
                    dst: gpr(dst),
                    src,
                });
            }
            MInst::BitScan { op, width, dst, src } => self.put(Inst::BitCount {
                op,
                width,
                dst: gpr(dst),
                src: gpr(src),
            }),
            MInst::Andn { width, dst, src1, src2 } => self.put(Inst::AndnRR {
                width,
                dst: gpr(dst),
                src1: gpr(src1),
                src2: gpr(src2),
            }),
            MInst::AndnMem { width, dst, src1, src2 } => {
                let src2 = self.mem(&src2);
                self.put(Inst::AndnRM {
                    width,
                    dst: gpr(dst),
                    src1: gpr(src1),
                    src2,
                });
            }
            MInst::Rorx { width, dst, src, amount } => self.put(Inst::RorxRI {
                width,
                dst: gpr(dst),
                src: gpr(src),
                amount,
            }),
            MInst::RorxMem { width, dst, src, amount } => {
                let src = self.mem(&src);
                self.put(Inst::RorxMI {
                    width,
                    dst: gpr(dst),
                    src,
                    amount,
                });
            }
            MInst::Mulx {
                width,
                dst_hi,
                dst_lo,
                src,
            } => self.put(Inst::MulxRR {
                width,
                dst_hi: gpr(dst_hi),
                dst_lo: gpr(dst_lo),
                src: gpr(src),
            }),
            MInst::MulxMem {
                width,
                dst_hi,
                dst_lo,
                src,
            } => {
                let src = self.mem(&src);
                self.put(Inst::MulxRM {
                    width,
                    dst_hi: gpr(dst_hi),
                    dst_lo: gpr(dst_lo),
                    src,
                });
            }
            MInst::Adcx { width, dst, src } => self.put(Inst::AdcxRR {
                width,
                dst: gpr(dst),
                src: gpr(src),
            }),
            MInst::AdcxMem { width, dst, src } => {
                let src = self.mem(&src);
                self.put(Inst::AdcxRM { width, dst: gpr(dst), src });
            }
            MInst::Adox { width, dst, src } => self.put(Inst::AdoxRR {
                width,
                dst: gpr(dst),
                src: gpr(src),
            }),
            MInst::AdoxMem { width, dst, src } => {
                let src = self.mem(&src);
                self.put(Inst::AdoxRM { width, dst: gpr(dst), src });
            }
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
            MInst::PrefetchT0 { src } => {
                let src = self.mem(&src);
                self.put(Inst::PrefetchT0 { src });
            }
            MInst::Jmp { target } => {
                if self.hoist_ret_vzu {
                    self.emit_vzeroupper_if_dirty();
                }
                if next_block != Some(target) {
                    self.put(Inst::Jmp { target: Label(target) });
                }
            }
            MInst::Jcc { cond, taken, not_taken } => {
                let remap = self.jcc_remap;
                let target_label = |b: u32| -> Label {
                    if let Some((from, to)) = remap
                        && b == from
                    {
                        to
                    } else {
                        Label(b)
                    }
                };
                if next_block == Some(taken) {
                    self.put(Inst::Jcc {
                        cond: cond.invert(),
                        target: target_label(not_taken),
                    });
                } else {
                    self.put(Inst::Jcc {
                        cond,
                        target: target_label(taken),
                    });
                    if next_block != Some(not_taken) {
                        self.put(Inst::Jmp {
                            target: target_label(not_taken),
                        });
                    }
                }
            }
            MInst::Call { target, landing_pad, .. } => {
                self.emit_vzeroupper_if_dirty();
                let start = self.encoder.offset();
                match target {
                    CallTarget::Symbol(symbol) => self.put(Inst::Call { target: symbol }),
                    CallTarget::GotSymbol(symbol) => self.put(Inst::CallM {
                        target: Mem::Symbol {
                            symbol,
                            addend: 0,
                            access: crate::SymbolAccess::Got,
                        },
                    }),
                    CallTarget::Reg(reg) => self.put(Inst::CallR { target: gpr(reg) }),
                }
                let end = self.encoder.offset();
                self.calls.push((start, end, landing_pad));
            }
            MInst::TailCall { target, uses } => {
                if !self.stencil {
                    let track_cfi = self.has_epilogue_cfi();
                    if track_cfi {
                        self.finish_epilogue_cfi();
                        self.cfi.push((self.encoder.offset(), Cfi::RememberState));
                    }
                    let r10_live =
                        uses.contains(crate::minst::gpr_preg(Gpr::R10)) || matches!(target, CallTarget::Reg(reg) if gpr(reg) == Gpr::R10);
                    if !self.frame.frame_pointer && self.frame.frame_bytes == 8 && !r10_live {
                        let mut cur_cfa = 8 + i64::from(self.frame.saved_bytes()) + 8;
                        self.put(Inst::Pop { dst: Gpr::R10 });
                        cur_cfa -= 8;
                        if track_cfi {
                            self.cfi.push((self.encoder.offset(), Cfi::DefCfaOffset(cur_cfa)));
                        }
                        for index in (0..self.frame.saved.len()).rev() {
                            let dst = self.frame.saved[index];
                            self.put(Inst::Pop { dst });
                            cur_cfa -= 8;
                            if track_cfi {
                                self.cfi.push((self.encoder.offset(), Cfi::DefCfaOffset(cur_cfa)));
                                self.cfi.push((self.encoder.offset(), Cfi::Restore(dwarf_register(dst))));
                            }
                        }
                    } else {
                        self.epilogue_body();
                    }
                    self.emit_vzeroupper_if_dirty();
                    match target {
                        CallTarget::Symbol(target) => self.put(Inst::JmpSym { target }),
                        CallTarget::GotSymbol(symbol) => self.put(Inst::JmpM {
                            target: Mem::Symbol {
                                symbol,
                                addend: 0,
                                access: crate::SymbolAccess::Got,
                            },
                        }),
                        CallTarget::Reg(reg) => self.put(Inst::JmpR { target: gpr(reg) }),
                    }
                    if track_cfi {
                        self.epilogue_needs_restore = true;
                    }
                }
            }
            MInst::Ret { .. } => {
                if !self.stencil {
                    if self.bare_ret {
                        self.emit_vzeroupper_if_dirty();
                        self.put(Inst::Ret);
                    } else if let Some(label) = self.epilogue_label {
                        if !self.epilogue_has_vzeroupper {
                            self.emit_vzeroupper_if_dirty();
                        }
                        if !self.epilogue_bound && self.epilogue_bind_at == 0 {
                            self.encoder.bind(label);
                            self.epilogue_bound = true;
                            self.epilogue();
                        } else {
                            if !self.epilogue_bound {
                                self.epilogue_bind_at -= 1;
                            }
                            self.put(Inst::Jmp { target: label });
                        }
                    } else {
                        self.epilogue();
                    }
                }
            }
            MInst::Trap => self.put(Inst::Ud2),
            MInst::Unreachable => {
                if self.encoder.offset() == 0 {
                    self.put(Inst::Ud2);
                }
            }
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
            MInst::SseMem { op, precision, dst, src } => {
                let src = self.mem(&src);
                self.put(Inst::SseRM {
                    op,
                    precision,
                    dst: xmm(dst),
                    src,
                });
            }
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
            MInst::MovToXmm { width, dst, src } => {
                if self.uses_ymm {
                    self.put(Inst::VexMovToXmm {
                        width,
                        dst: xmm(dst),
                        src: gpr(src),
                    });
                } else {
                    self.put(Inst::MovToXmm {
                        width,
                        dst: xmm(dst),
                        src: gpr(src),
                    });
                }
            }
            MInst::MovFromXmm { width, dst, src } => {
                if self.uses_ymm {
                    self.put(Inst::VexMovFromXmm {
                        width,
                        dst: gpr(dst),
                        src: xmm(src),
                    });
                } else {
                    self.put(Inst::MovFromXmm {
                        width,
                        dst: gpr(dst),
                        src: xmm(src),
                    });
                }
            }
            MInst::Ucomi { precision, left, right } => self.put(Inst::Ucomi {
                precision,
                left: xmm(left),
                right: xmm(right),
            }),
            MInst::UcomiMem { precision, left, right } => {
                let right = self.mem(&right);
                self.put(Inst::UcomiRM {
                    precision,
                    left: xmm(left),
                    right,
                });
            }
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
            MInst::FloatRound { precision, dst, src, mode } | MInst::RoundScalarVec { precision, dst, src, mode } => {
                self.put(Inst::RoundFloat {
                    precision,
                    dst: xmm(dst),
                    src: xmm(src),
                    mode,
                })
            }
            MInst::RoundPacked { precision, dst, src, mode } => self.put(Inst::RoundPacked {
                precision,
                dst: xmm(dst),
                src: xmm(src),
                mode,
            }),
            MInst::CvtFloatToIntRound {
                width,
                precision,
                dst,
                src,
            } => self.put(Inst::CvtFloatToIntRound {
                width,
                precision,
                dst: gpr(dst),
                src: xmm(src),
            }),
            MInst::CvtPackedFloatToInt {
                precision,
                truncate,
                dst,
                src,
            } => self.put(Inst::CvtPackedFloatToInt {
                precision,
                truncate,
                dst: xmm(dst),
                src: xmm(src),
            }),
            MInst::VexVarShift { op, dst, src, count } => self.put(Inst::VexVarShift {
                op,
                wide: false,
                dst: xmm(dst),
                src: xmm(src),
                count: xmm(count),
            }),
            MInst::VexFma {
                kind,
                wide,
                precision,
                scalar,
                dst,
                src1,
                src2,
            } => self.put(Inst::VexFma {
                kind,
                wide,
                precision,
                scalar,
                dst: xmm(dst),
                src1: xmm(src1),
                src2: xmm(src2),
            }),
            MInst::VexFmaMem {
                kind,
                wide,
                precision,
                scalar,
                dst,
                src1,
                src2,
            } => {
                let mem = self.mem(&src2);
                self.put(Inst::VexFmaMem {
                    kind,
                    wide,
                    precision,
                    scalar,
                    dst: xmm(dst),
                    src1: xmm(src1),
                    src2: mem,
                });
            }
            MInst::Vex256FmaMem {
                kind,
                precision,
                dst_ptr,
                a_ptr,
                b_ptr,
                c_ptr,
            } => {
                self.put(Inst::VexLoadYmm {
                    dst: Xmm::new(0),
                    src: Mem::base(gpr(a_ptr), 0),
                });
                self.put(Inst::VexLoadYmm {
                    dst: Xmm::new(1),
                    src: Mem::base(gpr(b_ptr), 0),
                });
                self.put(Inst::VexLoadYmm {
                    dst: Xmm::new(2),
                    src: Mem::base(gpr(c_ptr), 0),
                });
                self.put(Inst::VexFma {
                    kind,
                    wide: true,
                    precision,
                    scalar: false,
                    dst: Xmm::new(0),
                    src1: Xmm::new(1),
                    src2: Xmm::new(2),
                });
                self.put(Inst::VexStoreYmm {
                    dst: Mem::base(gpr(dst_ptr), 0),
                    src: Xmm::new(0),
                });
                self.put(Inst::Vzeroupper);
            }
            MInst::Vex256VarShiftMem { op, dst_ptr, a_ptr, b_ptr } => {
                self.put(Inst::VexLoadYmm {
                    dst: Xmm::new(0),
                    src: Mem::base(gpr(a_ptr), 0),
                });
                self.put(Inst::VexLoadYmm {
                    dst: Xmm::new(1),
                    src: Mem::base(gpr(b_ptr), 0),
                });
                self.put(Inst::VexVarShift {
                    op,
                    wide: true,
                    dst: Xmm::new(0),
                    src: Xmm::new(0),
                    count: Xmm::new(1),
                });
                self.put(Inst::VexStoreYmm {
                    dst: Mem::base(gpr(dst_ptr), 0),
                    src: Xmm::new(0),
                });
                self.put(Inst::Vzeroupper);
            }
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
            MInst::Packed { op, dst, src } => {
                if self.uses_ymm
                    && let Some(vop) = packed_op_to_vex(op)
                {
                    let d = xmm(dst);
                    self.put(Inst::VexPackedRR {
                        op: vop,
                        wide: false,
                        dst: d,
                        src1: d,
                        src2: xmm(src),
                    });
                } else {
                    self.put(Inst::Packed {
                        op,
                        dst: xmm(dst),
                        src: xmm(src),
                    });
                }
            }
            MInst::PackedImm { op, dst, src, imm } => {
                if self.uses_ymm {
                    let d = xmm(dst);
                    let s = xmm(src);
                    match op {
                        crate::packed::PackedImmOp::Pshufd => self.put(Inst::VexShuffleImm {
                            op: crate::inst::VexShuffleImmOp::Vpshufd,
                            wide: false,
                            dst: d,
                            src: s,
                            imm,
                        }),
                        crate::packed::PackedImmOp::Pshuflw => self.put(Inst::VexShuffleImm {
                            op: crate::inst::VexShuffleImmOp::Vpshuflw,
                            wide: false,
                            dst: d,
                            src: s,
                            imm,
                        }),
                        crate::packed::PackedImmOp::Pshufhw => self.put(Inst::VexShuffleImm {
                            op: crate::inst::VexShuffleImmOp::Vpshufhw,
                            wide: false,
                            dst: d,
                            src: s,
                            imm,
                        }),
                        crate::packed::PackedImmOp::Palignr => self.put(Inst::VexPackedImmRR {
                            op: crate::inst::VexPackedImmOp::Vpalignr,
                            wide: false,
                            dst: d,
                            src1: d,
                            src2: s,
                            imm,
                        }),
                        crate::packed::PackedImmOp::Pblendw => self.put(Inst::VexPackedImmRR {
                            op: crate::inst::VexPackedImmOp::Vpblendw,
                            wide: false,
                            dst: d,
                            src1: d,
                            src2: s,
                            imm,
                        }),
                        _ => self.put(Inst::PackedImm { op, dst: d, src: s, imm }),
                    }
                } else {
                    self.put(Inst::PackedImm {
                        op,
                        dst: xmm(dst),
                        src: xmm(src),
                        imm,
                    });
                }
            }
            MInst::PackedShiftImm { op, dst, imm } => {
                if self.uses_ymm {
                    let d = xmm(dst);
                    self.put(Inst::VexShiftImm {
                        op: packed_shift_op_to_vex(op),
                        wide: false,
                        dst: d,
                        src: d,
                        imm,
                    });
                } else {
                    self.put(Inst::PackedShiftImm { op, dst: xmm(dst), imm });
                }
            }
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
            MInst::Pextr { width, dst, src, imm } => self.put(Inst::Pextr {
                width,
                dst: gpr(dst),
                src: xmm(src),
                imm,
            }),
            MInst::Pinsr { width, dst, src, imm } => self.put(Inst::Pinsr {
                width,
                dst: xmm(dst),
                src: gpr(src),
                imm,
            }),
            MInst::Movmsk { op, dst, src } => {
                if self.uses_ymm {
                    self.put(Inst::VexMovmsk {
                        op,
                        wide: false,
                        dst: gpr(dst),
                        src: xmm(src),
                    });
                } else {
                    self.put(Inst::Movmsk {
                        op,
                        dst: gpr(dst),
                        src: xmm(src),
                    });
                }
            }
            MInst::Crc32 { width, dst, src } => self.put(Inst::Crc32 {
                width,
                dst: gpr(dst),
                src: gpr(src),
            }),
            MInst::VectorLoad { dst, src } => {
                let src = self.mem(&src);
                if self.uses_ymm {
                    self.put(Inst::VexLoadXmm { dst: xmm(dst), src });
                } else {
                    self.put(Inst::LoadVector { dst: xmm(dst), src });
                }
            }
            MInst::VectorStore { src, dst } => {
                let dst = self.mem(&dst);
                if self.uses_ymm {
                    self.put(Inst::VexStoreXmm { dst, src: xmm(src) });
                } else {
                    self.put(Inst::StoreVector { dst, src: xmm(src) });
                }
            }
            MInst::VexLoadDquYmm { dst, src } => {
                let src = self.mem(&src);
                self.put(Inst::VexLoadDquYmm { dst: xmm(dst), src });
            }
            MInst::VexStoreDquYmm { src, dst } => {
                let dst = self.mem(&dst);
                self.put(Inst::VexStoreDquYmm { dst, src: xmm(src) });
            }
            MInst::VexMovYmm { dst, src } => {
                let d = xmm(dst);
                let s = xmm(src);
                if d != s {
                    self.put(Inst::VexMovYmm { dst: d, src: s });
                }
            }
            MInst::VexMovToXmm { width, dst, src } => self.put(Inst::VexMovToXmm {
                width,
                dst: xmm(dst),
                src: gpr(src),
            }),
            MInst::VexMovFromXmm { width, dst, src } => self.put(Inst::VexMovFromXmm {
                width,
                dst: gpr(dst),
                src: xmm(src),
            }),
            MInst::VexBroadcast { op, wide, dst, src } => self.put(Inst::VexBroadcast {
                op,
                wide,
                dst: xmm(dst),
                src: xmm(src),
            }),
            MInst::VexBroadcastI128 { dst, src } => {
                let src = self.mem(&src);
                self.put(Inst::VexBroadcastI128 { dst: xmm(dst), src });
            }
            MInst::VexInsertI128 { dst, src1, src2, imm } => self.put(Inst::VexInsertI128 {
                dst: xmm(dst),
                src1: xmm(src1),
                src2: xmm(src2),
                imm,
            }),
            MInst::VexExtractI128 { dst, src, imm } => self.put(Inst::VexExtractI128 {
                dst: xmm(dst),
                src: xmm(src),
                imm,
            }),
            MInst::VexPackedRR { op, wide, dst, src1, src2 } => self.put(Inst::VexPackedRR {
                op,
                wide,
                dst: xmm(dst),
                src1: xmm(src1),
                src2: xmm(src2),
            }),
            MInst::VexPackedRM { op, wide, dst, src1, src2 } => {
                let src2 = self.mem(&src2);
                self.put(Inst::VexPackedRM {
                    op,
                    wide,
                    dst: xmm(dst),
                    src1: xmm(src1),
                    src2,
                });
            }
            MInst::VexPackedImmRR {
                op,
                wide,
                dst,
                src1,
                src2,
                imm,
            } => self.put(Inst::VexPackedImmRR {
                op,
                wide,
                dst: xmm(dst),
                src1: xmm(src1),
                src2: xmm(src2),
                imm,
            }),
            MInst::VexPackedImmRM {
                op,
                wide,
                dst,
                src1,
                src2,
                imm,
            } => {
                let src2 = self.mem(&src2);
                self.put(Inst::VexPackedImmRM {
                    op,
                    wide,
                    dst: xmm(dst),
                    src1: xmm(src1),
                    src2,
                    imm,
                });
            }
            MInst::VexShuffleImm { op, wide, dst, src, imm } => self.put(Inst::VexShuffleImm {
                op,
                wide,
                dst: xmm(dst),
                src: xmm(src),
                imm,
            }),
            MInst::VexShuffleImmRM { op, wide, dst, src, imm } => {
                let src = self.mem(&src);
                self.put(Inst::VexShuffleImmRM {
                    op,
                    wide,
                    dst: xmm(dst),
                    src,
                    imm,
                });
            }
            MInst::VexShiftImm { op, wide, dst, src, imm } => self.put(Inst::VexShiftImm {
                op,
                wide,
                dst: xmm(dst),
                src: xmm(src),
                imm,
            }),
            MInst::VexPblendvb {
                wide,
                dst,
                src1,
                src2,
                mask,
            } => self.put(Inst::VexPblendvb {
                wide,
                dst: xmm(dst),
                src1: xmm(src1),
                src2: xmm(src2),
                mask: xmm(mask),
            }),
            MInst::VexMovmsk { op, wide, dst, src } => self.put(Inst::VexMovmsk {
                op,
                wide,
                dst: gpr(dst),
                src: xmm(src),
            }),
            MInst::VexPtest { wide, a, b } => self.put(Inst::VexPtest {
                wide,
                a: xmm(a),
                b: xmm(b),
            }),
            MInst::VexOnesYmm { dst } => {
                let d = xmm(dst);
                self.put(Inst::VexPackedRR {
                    op: crate::inst::VexPackedOp::Vpcmpeqd,
                    wide: true,
                    dst: d,
                    src1: d,
                    src2: d,
                });
            }
            MInst::EvexLoadZmm { dst, src, fp } => {
                let src = self.mem(&src);
                self.put(Inst::EvexLoadZmm { dst: xmm(dst), src, fp });
            }
            MInst::EvexStoreZmm { src, dst, fp } => {
                let dst = self.mem(&dst);
                self.put(Inst::EvexStoreZmm { dst, src: xmm(src), fp });
            }
            MInst::EvexMovZmm { dst, src } => self.put(Inst::EvexMovZmm {
                dst: xmm(dst),
                src: xmm(src),
            }),
            MInst::EvexMovXmm { dst, src } => {
                let d = xmm(dst);
                let s = xmm(src);
                if d != s {
                    self.put(Inst::EvexMovXmm { dst: d, src: s });
                }
            }
            MInst::EvexMovqLoad { dst, src } => {
                let src = self.mem(&src);
                self.put(Inst::EvexMovqLoad { dst: xmm(dst), src });
            }
            MInst::EvexMovqStore { src, dst } => {
                let dst = self.mem(&dst);
                self.put(Inst::EvexMovqStore { dst, src: xmm(src) });
            }
            MInst::EvexMovqToXmm { dst, src } => self.put(Inst::EvexMovqToXmm {
                dst: xmm(dst),
                src: gpr(src),
            }),
            MInst::EvexMovqFromXmm { dst, src } => self.put(Inst::EvexMovqFromXmm {
                dst: gpr(dst),
                src: xmm(src),
            }),
            MInst::EvexBroadcastI32x4 { dst, src } => {
                let src = self.mem(&src);
                self.put(Inst::EvexBroadcastI32x4 { dst: xmm(dst), src });
            }
            MInst::EvexBroadcastQFromGpr { dst, src } => {
                self.put(Inst::EvexBroadcastQFromGpr {
                    dst: xmm(dst),
                    src: gpr(src),
                });
            }
            MInst::EvexExtractI64x4 { dst, src, imm } => self.put(Inst::EvexExtractI64x4 {
                dst: xmm(dst),
                src: xmm(src),
                imm,
            }),
            MInst::EvexInsertI64x4 { dst, src1, src2, imm } => self.put(Inst::EvexInsertI64x4 {
                dst: xmm(dst),
                src1: xmm(src1),
                src2: xmm(src2),
                imm,
            }),
            MInst::EvexPackedRR {
                op,
                width,
                dst,
                src1,
                src2,
            } => self.put(Inst::EvexPackedRR {
                op,
                width,
                dst: xmm(dst),
                src1: xmm(src1),
                src2: xmm(src2),
            }),
            MInst::EvexPackedRM {
                op,
                width,
                dst,
                src1,
                src2,
            } => {
                let src2 = self.mem(&src2);
                self.put(Inst::EvexPackedRM {
                    op,
                    width,
                    dst: xmm(dst),
                    src1: xmm(src1),
                    src2,
                });
            }
            MInst::EvexRotateImm {
                right,
                qword,
                width,
                dst,
                src,
                imm,
            } => self.put(Inst::EvexRotateImm {
                right,
                qword,
                width,
                dst: xmm(dst),
                src: xmm(src),
                imm,
            }),
            MInst::EvexShiftImm { op, width, dst, src, imm } => self.put(Inst::EvexShiftImm {
                op,
                width,
                dst: xmm(dst),
                src: xmm(src),
                imm,
            }),
            MInst::EvexShuffleImm { op, width, dst, src, imm } => self.put(Inst::EvexShuffleImm {
                op,
                width,
                dst: xmm(dst),
                src: xmm(src),
                imm,
            }),
            MInst::EvexAlignD {
                width,
                dst,
                src1,
                src2,
                imm,
            } => self.put(Inst::EvexAlignD {
                width,
                dst: xmm(dst),
                src1: xmm(src1),
                src2: xmm(src2),
                imm,
            }),
            MInst::EvexShufpd {
                width,
                dst,
                src1,
                src2,
                imm,
            } => self.put(Inst::EvexShufpd {
                width,
                dst: xmm(dst),
                src1: xmm(src1),
                src2: xmm(src2),
                imm,
            }),
            MInst::EvexFma {
                kind,
                width,
                precision,
                dst,
                src1,
                src2,
            } => self.put(Inst::EvexFma {
                kind,
                width,
                precision,
                dst: xmm(dst),
                src1: xmm(src1),
                src2: xmm(src2),
            }),
            MInst::EvexFmaMem {
                kind,
                width,
                precision,
                dst,
                src1,
                src2,
            } => {
                let src2 = self.mem(&src2);
                self.put(Inst::EvexFmaMem {
                    kind,
                    width,
                    precision,
                    dst: xmm(dst),
                    src1: xmm(src1),
                    src2,
                });
            }
            MInst::EvexTernlog {
                qword,
                width,
                dst,
                src1,
                src2,
                imm,
            } => self.put(Inst::EvexTernlogRR {
                qword,
                width,
                dst: xmm(dst),
                src1: xmm(src1),
                src2: xmm(src2),
                imm,
            }),
            MInst::EvexTernlogMem {
                qword,
                width,
                dst,
                src1,
                src2,
                imm,
            } => {
                let src2 = self.mem(&src2);
                self.put(Inst::EvexTernlogRM {
                    qword,
                    width,
                    dst: xmm(dst),
                    src1: xmm(src1),
                    src2,
                    imm,
                });
            }
            MInst::EvexCmpMaskToGpr {
                op,
                width,
                dst,
                src1,
                src2,
            } => {
                self.put(Inst::EvexCmpMaskRR {
                    op,
                    width,
                    dst_k: 1,
                    src1: xmm(src1),
                    src2: xmm(src2),
                });
                self.put(Inst::KmovQFromK { dst: gpr(dst), src_k: 1 });
            }
            MInst::EvexCmpMaskMemToGpr {
                op,
                width,
                dst,
                src1,
                src2,
            } => {
                let src2 = self.mem(&src2);
                self.put(Inst::EvexCmpMaskRM {
                    op,
                    width,
                    dst_k: 1,
                    src1: xmm(src1),
                    src2,
                });
                self.put(Inst::KmovQFromK { dst: gpr(dst), src_k: 1 });
            }
            MInst::EvexCmpImmToGpr {
                unsigned,
                width,
                dst,
                src1,
                src2,
                imm,
            } => {
                self.put(Inst::EvexCmpImmRR {
                    unsigned,
                    width,
                    dst_k: 1,
                    src1: xmm(src1),
                    src2: xmm(src2),
                    imm,
                });
                self.put(Inst::KmovQFromK { dst: gpr(dst), src_k: 1 });
            }
            MInst::EvexCmpImmMemToGpr {
                unsigned,
                width,
                dst,
                src1,
                src2,
                imm,
            } => {
                let src2 = self.mem(&src2);
                self.put(Inst::EvexCmpImmRM {
                    unsigned,
                    width,
                    dst_k: 1,
                    src1: xmm(src1),
                    src2,
                    imm,
                });
                self.put(Inst::KmovQFromK { dst: gpr(dst), src_k: 1 });
            }
            MInst::EvexIfma {
                op,
                width,
                dst,
                src1,
                src2,
            } => self.put(Inst::EvexIfmaRR {
                op,
                width,
                dst: xmm(dst),
                src1: xmm(src1),
                src2: xmm(src2),
            }),
            MInst::EvexIfmaMem {
                op,
                width,
                dst,
                src1,
                src2,
            } => {
                let src2 = self.mem(&src2);
                self.put(Inst::EvexIfmaRM {
                    op,
                    width,
                    dst: xmm(dst),
                    src1: xmm(src1),
                    src2,
                });
            }
            MInst::EvexTestMask { op, width, src1, src2 } => {
                self.put(Inst::EvexCmpMaskRR {
                    op,
                    width,
                    dst_k: 1,
                    src1: xmm(src1),
                    src2: xmm(src2),
                });
                self.put(Inst::KortestQ { a_k: 1, b_k: 1 });
            }
            MInst::LockCmpxchg16b { dst } => {
                let dst = self.mem(&dst);
                self.put(Inst::LockCmpxchg16b { dst });
            }
            MInst::JumpTable { target, .. } => self.put(Inst::JmpR { target: gpr(target) }),
            MInst::Punpcklqdq { dst, src } => {
                if self.uses_ymm {
                    let d = xmm(dst);
                    self.put(Inst::VexPackedRR {
                        op: crate::inst::VexPackedOp::Vpunpcklqdq,
                        wide: false,
                        dst: d,
                        src1: d,
                        src2: xmm(src),
                    });
                } else {
                    self.put(Inst::Punpcklqdq {
                        dst: xmm(dst),
                        src: xmm(src),
                    });
                }
            }
            MInst::Movhlps { dst, src } => self.put(Inst::Movhlps {
                dst: xmm(dst),
                src: xmm(src),
            }),
            MInst::TlsGetAddr { symbol, get_addr, .. } => {
                self.emit_vzeroupper_if_dirty();
                self.put(Inst::TlsGd { symbol, get_addr });
            }
            MInst::FloatZero { dst } => {
                let d = xmm(dst);
                if self.uses_zmm {
                    self.put(Inst::EvexPackedRR {
                        op: crate::inst::EvexPackedOp::Vpxord,
                        width: crate::inst::EvexWidth::W512,
                        dst: d,
                        src1: d,
                        src2: d,
                    });
                } else if self.uses_ymm {
                    self.put(Inst::VexPackedRR {
                        op: crate::inst::VexPackedOp::Vpxor,
                        wide: false,
                        dst: d,
                        src1: d,
                        src2: d,
                    });
                } else if self.uses_evex_xmm || d.number() >= 16 {
                    self.put(Inst::EvexPackedRR {
                        op: crate::inst::EvexPackedOp::Vpxord,
                        width: crate::inst::EvexWidth::W128,
                        dst: d,
                        src1: d,
                        src2: d,
                    });
                } else {
                    self.put(Inst::Logic {
                        op: LogicOp::Xor,
                        precision: Precision::F32,
                        dst: d,
                        src: d,
                    });
                }
            }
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
                if allocation.is_remat_dead(inst) {
                    continue;
                }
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

fn block_needs_no_frame(block_idx: usize, func: &MachFunction<MInst>, allocation: &Allocation, saved_mask: PRegSet) -> bool {
    let block = &func.blocks[block_idx];
    for inst_idx in block.insts_start..block.insts_end {
        if allocation.is_remat_dead(inst_idx) {
            continue;
        }
        let inst = &func.insts[inst_idx as usize];
        match *inst {
            MInst::Call { .. } | MInst::TailCall { .. } | MInst::TlsGetAddr { .. } | MInst::JumpTable { .. } => return false,
            MInst::Ret { uses } if (uses.0 & saved_mask.0) != 0 => return false,
            _ => {}
        }
        if let Some(amode) = inst_amode(inst)
            && matches!(
                *amode,
                Amode::Slot { .. } | Amode::SlotIndexed { .. } | Amode::Incoming { .. } | Amode::Outgoing { .. }
            )
        {
            return false;
        }
        for &preg in allocation.inst_pregs(inst_idx) {
            if saved_mask.contains(preg) {
                return false;
            }
        }
    }
    let mut edit_idx = allocation.edits.partition_point(|e| e.inst < block.insts_start);
    while edit_idx < allocation.edits.len() && allocation.edits[edit_idx].inst < block.insts_end {
        let edit = allocation.edits[edit_idx];
        match edit.from {
            Location::Slot(_) => return false,
            Location::Reg(p) if saved_mask.contains(p) => return false,
            Location::Reg(_) => {}
        }
        match edit.to {
            Location::Slot(_) => return false,
            Location::Reg(p) if saved_mask.contains(p) => return false,
            Location::Reg(_) => {}
        }
        edit_idx += 1;
    }
    true
}

pub(crate) fn compute_leaf_xmm_spills(
    func: &MachFunction<MInst>,
    allocation: &Allocation,
    disabled: bool,
    has_avx512: bool,
) -> (Vec<u8>, bool) {
    if disabled || allocation.spill_slots == 0 || allocation.edits.is_empty() {
        return (Vec::new(), false);
    }
    let max_xmms = if has_avx512 { 32u8 } else { 16u8 };
    let mut used_xmm_mask = 0u32;
    let mut ops = Vec::new();
    for blk in &func.blocks {
        if blk.insts_end <= blk.insts_start {
            continue;
        }
        let diverges = matches!(func.insts[blk.insts_end as usize - 1], MInst::Trap | MInst::Unreachable);
        for ii in blk.insts_start..blk.insts_end {
            let inst = &func.insts[ii as usize];
            if !diverges && matches!(inst, MInst::Call { .. } | MInst::TailCall { .. } | MInst::TlsGetAddr { .. }) {
                return (Vec::new(), false);
            }
            if inst.uses_ymm() || inst.uses_zmm() {
                return (Vec::new(), false);
            }
            for &p in allocation.inst_pregs(ii) {
                if p.class() == RegClass::Float && p.hardware() < max_xmms {
                    used_xmm_mask |= 1u32 << p.hardware();
                }
            }
            ops.clear();
            inst.collect_operands(&mut ops);
            for op in &ops {
                if let Reg::Physical(p) = op.reg
                    && p.class() == RegClass::Float
                    && p.hardware() < max_xmms
                {
                    used_xmm_mask |= 1u32 << p.hardware();
                }
            }
            for p in inst.clobbers().iter() {
                if p.class() == RegClass::Float && p.hardware() < max_xmms {
                    used_xmm_mask |= 1u32 << p.hardware();
                }
            }
        }
    }
    let n = allocation.spill_slots as usize;
    let mut used_slot = vec![false; n];
    let mut strict_eligible = vec![true; n];
    let mut all_int_eligible = vec![true; n];
    let mut freq = vec![0u32; n];
    for edit in &allocation.edits {
        if edit.class == RegClass::Float {
            if matches!((edit.from, edit.to), (Location::Slot(_), Location::Slot(_))) {
                used_xmm_mask |= 0x80ff;
            }
            for loc in [edit.from, edit.to] {
                if let Location::Reg(p) = loc
                    && p.hardware() < max_xmms
                {
                    used_xmm_mask |= 1u32 << p.hardware();
                }
                if let Location::Slot(s) = loc
                    && is_remat_slot(s).is_none()
                    && (s as usize) < n
                {
                    used_slot[s as usize] = true;
                    strict_eligible[s as usize] = false;
                    all_int_eligible[s as usize] = false;
                }
            }
            continue;
        }
        let from_remat = matches!(edit.from, Location::Slot(s) if is_remat_slot(s).is_some());
        if from_remat {
            if let Location::Slot(ts) = edit.to
                && (ts as usize) < n
            {
                used_slot[ts as usize] = true;
                strict_eligible[ts as usize] = false;
                all_int_eligible[ts as usize] = false;
            }
            continue;
        }
        if !edit.after
            && edit.stage == EDIT_STAGE_OPERAND
            && let (Location::Slot(s), Location::Reg(_)) = (edit.from, edit.to)
            && is_remat_slot(s).is_none()
            && (s as usize) < n
            && matches!(
                func.insts.get(edit.inst as usize),
                Some(
                    MInst::Alu { .. }
                        | MInst::AluImm { .. }
                        | MInst::Test { .. }
                        | MInst::TestImm { .. }
                        | MInst::Andn { .. }
                        | MInst::Rorx { .. }
                        | MInst::Mulx { .. }
                        | MInst::Adcx { .. }
                        | MInst::Adox { .. }
                        | MInst::Cmov { .. }
                        | MInst::Imul { .. }
                        | MInst::ImulImm { .. }
                        | MInst::Extend { .. }
                )
            )
        {
            strict_eligible[s as usize] = false;
        }
        for loc in [edit.from, edit.to] {
            if let Location::Slot(s) = loc
                && is_remat_slot(s).is_none()
                && (s as usize) < n
            {
                used_slot[s as usize] = true;
                freq[s as usize] = freq[s as usize].saturating_add(1);
            }
        }
    }
    let free_xmms: Vec<u8> = (0u8..max_xmms).filter(|&k| (used_xmm_mask & (1u32 << k)) == 0).collect();
    if free_xmms.is_empty() {
        return (Vec::new(), false);
    }
    let total_used = used_slot.iter().filter(|&&u| u).count();
    let can_promote_all = total_used > 0 && total_used <= free_xmms.len() && (0..n).all(|s| !used_slot[s] || all_int_eligible[s]);
    if can_promote_all {
        let mut ranked: Vec<(u32, usize)> = (0..n).filter(|&s| used_slot[s]).map(|s| (freq[s], s)).collect();
        ranked.sort_unstable_by(|a, b| b.0.cmp(&a.0).then_with(|| a.1.cmp(&b.1)));
        let mut map = vec![u8::MAX; n];
        for (&xk, &(_, s)) in free_xmms.iter().zip(ranked.iter()) {
            map[s] = xk;
        }
        return (map, true);
    }
    let cap = if has_avx512 { 16 } else { 8 };
    let mut ranked: Vec<(u32, usize)> = (0..n)
        .filter(|&s| strict_eligible[s] && freq[s] > 0)
        .map(|s| (freq[s], s))
        .collect();
    if ranked.is_empty() {
        return (Vec::new(), false);
    }
    ranked.sort_unstable_by(|a, b| b.0.cmp(&a.0).then_with(|| a.1.cmp(&b.1)));
    let mut map = vec![u8::MAX; n];
    for (&xk, &(_, s)) in free_xmms.iter().take(cap).zip(ranked.iter()) {
        map[s] = xk;
    }
    (map, false)
}

fn find_shrink_wrap(
    func: &MachFunction<MInst>,
    allocation: &Allocation,
    frame: &Frame,
    forward: &[u32],
    duplicate: &[u32],
    inherit: &[u32],
) -> Option<(u32, u32)> {
    let b0 = &func.blocks[0];
    if b0.insts_start == b0.insts_end {
        return None;
    }
    let MInst::Jcc { taken, not_taken, .. } = func.insts[b0.insts_end as usize - 1] else {
        return None;
    };
    let t = forward[taken as usize];
    let f = forward[not_taken as usize];
    if t == f || t == 0 || f == 0 {
        return None;
    }
    let mut pred0 = 0u32;
    let mut pred_t = 0u32;
    let mut pred_f = 0u32;
    for (idx, block) in func.blocks.iter().enumerate() {
        if block.insts_start == block.insts_end {
            continue;
        }
        if idx > 0 && forward[idx] != idx as u32 {
            continue;
        }
        match func.insts[block.insts_end as usize - 1] {
            MInst::Jmp { target } => {
                let d = forward[target as usize];
                if d == 0 {
                    pred0 += 1;
                } else if d == t {
                    pred_t += 1;
                } else if d == f {
                    pred_f += 1;
                }
            }
            MInst::Jcc { taken, not_taken, .. } => {
                let d1 = forward[taken as usize];
                let d2 = forward[not_taken as usize];
                for d in [d1, d2] {
                    if d == 0 {
                        pred0 += 1;
                    } else if d == t {
                        pred_t += 1;
                    } else if d == f {
                        pred_f += 1;
                    }
                }
            }
            _ => {}
        }
    }
    if pred0 != 0 || duplicate[0] != BLOCK_NONE {
        return None;
    }
    let mut saved_mask = PRegSet::EMPTY;
    for &gpr in &frame.saved {
        saved_mask.insert(crate::minst::gpr_preg(gpr));
    }
    if !block_needs_no_frame(0, func, allocation, saved_mask) {
        return None;
    }
    for (early, body, early_preds) in [(t, f, pred_t), (f, t, pred_f)] {
        if early_preds != 1 {
            continue;
        }
        if duplicate[early as usize] != BLOCK_NONE || duplicate.contains(&early) {
            continue;
        }
        if inherit[body as usize] != 0 && inherit[body as usize] != BLOCK_NONE {
            continue;
        }
        let be = &func.blocks[early as usize];
        if be.insts_start == be.insts_end {
            continue;
        }
        if !matches!(func.insts[be.insts_end as usize - 1], MInst::Ret { .. }) {
            continue;
        }
        if block_needs_no_frame(early as usize, func, allocation, saved_mask) {
            return Some((early, body));
        }
    }
    None
}

fn inst_reads_flags(inst: &MInst) -> bool {
    matches!(
        inst,
        MInst::Jcc { .. }
            | MInst::Setcc { .. }
            | MInst::Cmov { .. }
            | MInst::CmovMem { .. }
            | MInst::Adcx { .. }
            | MInst::AdcxMem { .. }
            | MInst::Adox { .. }
            | MInst::AdoxMem { .. }
            | MInst::RepMovsb
            | MInst::RepStosb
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
            }
            | MInst::AluMemImm {
                op: AluOp::Adc | AluOp::Sbb,
                ..
            }
            | MInst::AluMemReg {
                op: AluOp::Adc | AluOp::Sbb,
                ..
            }
    )
}

fn inst_est_bytes(inst: &MInst) -> u32 {
    match inst {
        MInst::Copy { .. } => 3,
        MInst::MovImm { imm, .. } => {
            if *imm == 0 {
                2
            } else if i32::try_from(*imm).is_ok() {
                5
            } else {
                10
            }
        }
        MInst::Call { .. } => 5,
        MInst::TailCall { .. } => 5,
        MInst::Trap => 2,
        MInst::Unreachable => 0,
        MInst::Jmp { .. } => 0,
        MInst::Ret { .. } => 1,
        MInst::Lea {
            src: Amode::Symbol { .. }, ..
        } => 7,
        MInst::StoreImm { .. } => 7,
        MInst::Load { .. } | MInst::Store { .. } | MInst::FloatLoad { .. } | MInst::FloatStore { .. } => 4,
        MInst::VectorLoad { .. } | MInst::VectorStore { .. } => 5,
        MInst::Alu { .. } | MInst::Test { .. } | MInst::Shift { .. } | MInst::Unary { .. } => 3,
        MInst::AluImm { imm, .. } => {
            if i8::try_from(*imm).is_ok() {
                4
            } else {
                7
            }
        }
        MInst::CmpMemImm { .. } | MInst::TestMemImm { .. } | MInst::AluMemImm { .. } | MInst::ImulMemImm { .. } => 6,
        MInst::BtImm { .. } | MInst::BitImm { .. } | MInst::PrefetchT0 { .. } => 5,
        _ => 4,
    }
}

fn phys_inst_resolved(func: &MachFunction<MInst>, allocation: &Allocation, forward: &[u32], inst: u32) -> MInst {
    let mut physical = func.insts[inst as usize];
    physical.instantiate(allocation.inst_pregs(inst));
    match &mut physical {
        MInst::Jmp { target } => *target = forward[*target as usize],
        MInst::Jcc { taken, not_taken, .. } => {
            *taken = forward[*taken as usize];
            *not_taken = forward[*not_taken as usize];
        }
        MInst::Call { landing_pad, .. } if *landing_pad != LANDING_PAD_NONE => {
            *landing_pad = forward[*landing_pad as usize];
        }
        _ => {}
    }
    physical
}

fn mix64(h: u64, v: u64) -> u64 {
    h.wrapping_mul(0x9e37_79b9_7f4a_7c15).wrapping_add(v)
}

fn inst_edits_slice<'a>(edits: &'a [nanorust_codegen::Edit], edit_starts: &[u32], inst: u32) -> &'a [nanorust_codegen::Edit] {
    if edits.is_empty() {
        return &[];
    }
    let start = edit_starts[inst as usize] as usize;
    let end = edit_starts[inst as usize + 1] as usize;
    &edits[start..end]
}

fn inst_has_real_edits(edits: &[nanorust_codegen::Edit]) -> bool {
    edits.iter().any(|e| e.from != e.to)
}

fn is_noop_copy(func: &MachFunction<MInst>, allocation: &Allocation, edits: &[nanorust_codegen::Edit], inst: u32) -> bool {
    if allocation.is_remat_dead(inst) && !inst_has_real_edits(edits) {
        return true;
    }
    if let MInst::Copy { .. } = func.insts[inst as usize] {
        let pregs = allocation.inst_pregs(inst);
        if pregs[0] == pregs[1] && !inst_has_real_edits(edits) {
            return true;
        }
    }
    false
}

fn edits_equal(a: &[nanorust_codegen::Edit], b: &[nanorust_codegen::Edit]) -> bool {
    let mut ia = 0usize;
    let mut ib = 0usize;
    loop {
        while ia < a.len() && a[ia].from == a[ia].to {
            ia += 1;
        }
        while ib < b.len() && b[ib].from == b[ib].to {
            ib += 1;
        }
        if ia == a.len() || ib == b.len() {
            return ia == a.len() && ib == b.len();
        }
        let ea = a[ia];
        let eb = b[ib];
        if ea.after != eb.after || ea.class != eb.class || ea.from != eb.from || ea.to != eb.to || ea.stage != eb.stage {
            return false;
        }
        ia += 1;
        ib += 1;
    }
}

fn hash_edit(mut h: u64, e: &nanorust_codegen::Edit) -> u64 {
    let loc_id = |loc: Location| -> u64 {
        match loc {
            Location::Reg(p) => p.index() as u64,
            Location::Slot(s) => 0x1_0000 | s as u64,
        }
    };
    h = mix64(h, ((e.after as u64) << 16) | ((e.class as u64) << 8) | e.stage as u64);
    h = mix64(h, loc_id(e.from));
    mix64(h, loc_id(e.to))
}

fn hash_phys_inst(
    func: &MachFunction<MInst>,
    allocation: &Allocation,
    forward: &[u32],
    edits: &[nanorust_codegen::Edit],
    inst: u32,
) -> u64 {
    if allocation.is_remat_dead(inst) {
        let mut h = mix64(0x5245_4d41, 1);
        for e in edits {
            if e.from != e.to {
                h = hash_edit(h, e);
            }
        }
        return h;
    }
    let raw = &func.insts[inst as usize];
    let mut h = match raw {
        MInst::Jmp { target } => mix64(1, forward[*target as usize] as u64),
        MInst::Jcc { cond, taken, not_taken } => mix64(
            mix64(mix64(2, *cond as u64), forward[*taken as usize] as u64),
            forward[*not_taken as usize] as u64,
        ),
        MInst::Call { target, landing_pad, .. } => {
            let t = match target {
                CallTarget::Symbol(sym) => sym.0 as u64,
                CallTarget::GotSymbol(sym) => (1u64 << 31) | (sym.0 as u64),
                CallTarget::Reg(_) => u64::MAX,
            };
            let lp = if *landing_pad != LANDING_PAD_NONE {
                forward[*landing_pad as usize] as u64
            } else {
                u64::MAX
            };
            mix64(mix64(3, t), lp)
        }
        MInst::MovImm { width, imm, .. } => mix64(mix64(4, *width as u64), *imm as u64),
        MInst::StoreImm { width, imm, .. } => mix64(mix64(5, *width as u64), *imm as u64),
        MInst::AluImm { op, width, imm, .. } => mix64(mix64(6, ((*op as u64) << 8) | *width as u64), *imm as u64),
        MInst::CmpMemImm { width, imm, .. } => mix64(mix64(7, *width as u64), *imm as u64),
        MInst::TestMemImm { width, imm, .. } => mix64(mix64(17, *width as u64), *imm as u64),
        MInst::BtImm { width, bit, .. } => mix64(mix64(18, *width as u64), *bit as u64),
        MInst::BitImm { op, width, bit, .. } => mix64(mix64(19, ((*op as u64) << 8) | *width as u64), *bit as u64),
        MInst::AluMemImm { op, width, imm, .. } => mix64(mix64(8, ((*op as u64) << 8) | *width as u64), *imm as u64),
        MInst::PrefetchT0 {
            src: Amode::Base { disp, .. },
        } => mix64(20, *disp as u64),
        MInst::Lea {
            src: Amode::Symbol { symbol, addend, access },
            ..
        } => mix64(mix64(9, ((symbol.0 as u64) << 8) | *access as u64), *addend as u64),
        MInst::Lea {
            src: Amode::Base { disp, .. },
            ..
        } => mix64(10, *disp as u64),
        MInst::Load { width, extend, .. } => mix64(11, ((*width as u64) << 8) | *extend as u64),
        MInst::Store { width, .. } => mix64(12, *width as u64),
        MInst::Alu { op, width, .. } => mix64(13, ((*op as u64) << 8) | *width as u64),
        MInst::Ret { .. } => 14,
        MInst::Trap => 15,
        MInst::Unreachable => 17,
        _ => mix64(0, 16),
    };
    for &p in allocation.inst_pregs(inst) {
        h = mix64(h, p.index() as u64);
    }
    for e in edits {
        if e.from != e.to {
            h = hash_edit(h, e);
        }
    }
    h
}

fn virt_operand_mask(inst: &MInst) -> u8 {
    let mut copy = *inst;
    let mut mask = 0u8;
    let mut bit = 1u8;
    copy.visit(&mut |reg, _| {
        if matches!(reg, Reg::Virtual(_)) {
            mask |= bit;
        }
        bit = bit.wrapping_shl(1);
    });
    mask
}

fn phys_insts_equal(
    func: &MachFunction<MInst>,
    allocation: &Allocation,
    forward: &[u32],
    edits: &[nanorust_codegen::Edit],
    edit_starts: &[u32],
    ia: u32,
    ib: u32,
) -> bool {
    let ra = allocation.is_remat_dead(ia);
    let rb = allocation.is_remat_dead(ib);
    if ra != rb {
        return false;
    }
    if ra {
        let ea = inst_edits_slice(edits, edit_starts, ia);
        let eb = inst_edits_slice(edits, edit_starts, ib);
        return edits_equal(ea, eb);
    }
    if std::mem::discriminant(&func.insts[ia as usize]) != std::mem::discriminant(&func.insts[ib as usize]) {
        return false;
    }
    if allocation.inst_pregs(ia) != allocation.inst_pregs(ib) {
        return false;
    }
    let ea = inst_edits_slice(edits, edit_starts, ia);
    let eb = inst_edits_slice(edits, edit_starts, ib);
    if !edits_equal(ea, eb) {
        return false;
    }
    if inst_has_real_edits(ea) && virt_operand_mask(&func.insts[ia as usize]) != virt_operand_mask(&func.insts[ib as usize]) {
        return false;
    }
    phys_inst_resolved(func, allocation, forward, ia) == phys_inst_resolved(func, allocation, forward, ib)
}

fn build_edit_starts(inst_count: usize, edits: &[nanorust_codegen::Edit], edit_starts: &mut Vec<u32>) {
    if edits.is_empty() {
        edit_starts.clear();
        return;
    }
    refill(edit_starts, inst_count + 1, 0);
    let mut cursor = 0usize;
    for (inst, slot) in edit_starts.iter_mut().enumerate().take(inst_count) {
        *slot = cursor as u32;
        while cursor < edits.len() && edits[cursor].inst as usize == inst {
            cursor += 1;
        }
    }
    edit_starts[inst_count] = cursor as u32;
}

fn blocks_phys_equal(func: &MachFunction<MInst>, allocation: &Allocation, forward: &[u32], edit_starts: &[u32], ba: u32, bb: u32) -> bool {
    let edits = allocation.edits.as_slice();
    let a = func.blocks[ba as usize];
    let b = func.blocks[bb as usize];
    let mut ia = a.insts_start;
    let mut ib = b.insts_start;
    loop {
        while ia < a.insts_end && is_noop_copy(func, allocation, inst_edits_slice(edits, edit_starts, ia), ia) {
            ia += 1;
        }
        while ib < b.insts_end && is_noop_copy(func, allocation, inst_edits_slice(edits, edit_starts, ib), ib) {
            ib += 1;
        }
        if ia == a.insts_end || ib == b.insts_end {
            return ia == a.insts_end && ib == b.insts_end;
        }
        if !phys_insts_equal(func, allocation, forward, edits, edit_starts, ia, ib) {
            return false;
        }
        ia += 1;
        ib += 1;
    }
}

fn dedup_blocks(
    func: &MachFunction<MInst>,
    allocation: &Allocation,
    cold_blocks: &DenseBitSet<usize>,
    catch_pads: &[u32],
    has_landing_pads: bool,
    s: &mut EmitScratch,
) {
    let count = func.blocks.len();
    if count <= 3 {
        return;
    }
    let mut pinned = std::mem::take(&mut s.pinned);
    refill(&mut pinned, count, false);
    pinned[0] = true;
    for &cp in catch_pads {
        if (cp as usize) < count {
            pinned[cp as usize] = true;
        }
    }
    if has_landing_pads {
        for block in &func.blocks {
            for inst in block.insts_start..block.insts_end {
                if let MInst::Call { landing_pad, .. } = func.insts[inst as usize]
                    && landing_pad != LANDING_PAD_NONE
                {
                    pinned[landing_pad as usize] = true;
                }
            }
        }
    }
    let mut edit_starts = std::mem::take(&mut s.edit_starts);
    build_edit_starts(func.insts.len(), &allocation.edits, &mut edit_starts);
    let edits = allocation.edits.as_slice();
    let mut forward = std::mem::take(&mut s.forward);
    let mut table = std::mem::take(&mut s.dedup_table);
    let mut hashes = std::mem::take(&mut s.dedup_hashes);
    refill(&mut hashes, count, 0);
    let mut merged = std::mem::take(&mut s.dedup_merged);
    refill(&mut merged, count, false);
    let cap = (count * 2).next_power_of_two().max(16);
    let mask = cap - 1;
    let has_multi_cold = cold_blocks.iter().filter(|&b| b != 0).take(2).count() >= 2;
    table.clear();
    table.resize(cap, (0, BLOCK_NONE));
    let mut any_dup_term = false;
    for b in 1..count {
        if forward[b] != b as u32 {
            continue;
        }
        let blk = func.blocks[b];
        if blk.insts_end <= blk.insts_start {
            continue;
        }
        let last = blk.insts_end - 1;
        let ie = inst_edits_slice(edits, &edit_starts, last);
        let mut th = hash_phys_inst(func, allocation, &forward, ie, last);
        if th == 0 {
            th = 1;
        }
        let mut slot = (th as usize) & mask;
        loop {
            let (eh, eb) = table[slot];
            if eb == BLOCK_NONE {
                table[slot] = (th, b as u32);
                break;
            }
            if eh == th {
                hashes[eb as usize] = 1;
                hashes[b] = 1;
                any_dup_term = true;
                break;
            }
            slot = (slot + 1) & mask;
        }
    }
    for round in 0..if any_dup_term { 3 } else { 0 } {
        table.clear();
        table.resize(cap, (0, BLOCK_NONE));
        let mut changed = false;
        for pass_cold in [false, true] {
            if pass_cold && !has_multi_cold {
                continue;
            }
            for b in 1..count {
                if forward[b] != b as u32 {
                    continue;
                }
                let is_cold = b < cold_blocks.domain_size() && cold_blocks.contains(b);
                if is_cold != pass_cold {
                    continue;
                }
                let blk = func.blocks[b];
                if blk.insts_end <= blk.insts_start {
                    continue;
                }
                if round == 0 && hashes[b] == 0 {
                    continue;
                }
                let need_hash = if round == 0 || hashes[b] == 0 {
                    true
                } else {
                    match func.insts[blk.insts_end as usize - 1] {
                        MInst::Jmp { target } => merged[target as usize],
                        MInst::Jcc { taken, not_taken, .. } => merged[taken as usize] || merged[not_taken as usize],
                        _ => false,
                    }
                };
                let h = if need_hash {
                    let mut h = 0xcbf2_9ce4_8422_2325u64;
                    let mut eff = 0u32;
                    for inst in blk.insts_start..blk.insts_end {
                        let ie = inst_edits_slice(edits, &edit_starts, inst);
                        if is_noop_copy(func, allocation, ie, inst) {
                            continue;
                        }
                        h = mix64(h, hash_phys_inst(func, allocation, &forward, ie, inst));
                        eff += 1;
                    }
                    h = mix64(h, eff as u64);
                    if h == 0 {
                        h = 1;
                    }
                    hashes[b] = h;
                    h
                } else {
                    hashes[b]
                };
                let mut slot = (h as usize) & mask;
                loop {
                    let (eh, eb) = table[slot];
                    if eb == BLOCK_NONE {
                        table[slot] = (h, b as u32);
                        break;
                    }
                    if eh == h && blocks_phys_equal(func, allocation, &forward, &edit_starts, eb, b as u32) {
                        if !pinned[b] {
                            forward[b] = eb;
                            merged[b] = true;
                            changed = true;
                        } else if !pinned[eb as usize]
                            && (eb as usize >= cold_blocks.domain_size() || cold_blocks.contains(eb as usize) == is_cold)
                        {
                            forward[eb as usize] = b as u32;
                            merged[eb as usize] = true;
                            table[slot] = (h, b as u32);
                            changed = true;
                        }
                        break;
                    }
                    slot = (slot + 1) & mask;
                }
            }
        }
        if !changed {
            break;
        }
        for i in 0..count {
            let mut cur = forward[i];
            while forward[cur as usize] != cur {
                cur = forward[cur as usize];
            }
            if cur != forward[i] {
                merged[i] = true;
            }
            forward[i] = cur;
        }
    }
    s.pinned = pinned;
    s.edit_starts = edit_starts;
    s.dedup_hashes = hashes;
    s.dedup_merged = merged;
    s.forward = forward;
    s.dedup_table = table;
}

#[allow(clippy::too_many_arguments)]
fn tail_merge_blocks(
    func: &MachFunction<MInst>,
    allocation: &Allocation,
    forward: &[u32],
    cold: &[bool],
    duplicate: &[u32],
    inherit: &mut [u32],
    heirs: &mut [u32],
    shrink_wrap: Option<(u32, u32)>,
    epilogue_est: usize,
    base_label: u32,
    s: &mut EmitScratch,
) -> u32 {
    let count = func.blocks.len();
    let mut tm_tail_jump = std::mem::take(&mut s.tm_tail_jump);
    refill(&mut tm_tail_jump, count, (BLOCK_NONE, BLOCK_NONE));
    let mut tm_labels = std::mem::take(&mut s.tm_labels);
    tm_labels.clear();
    let mut tm_label_starts = std::mem::take(&mut s.tm_label_starts);
    refill(&mut tm_label_starts, count + 1, 0);
    if count <= 3 {
        s.tm_tail_jump = tm_tail_jump;
        s.tm_labels = tm_labels;
        s.tm_label_starts = tm_label_starts;
        return 0;
    }
    let edits = allocation.edits.as_slice();
    let mut edit_starts = std::mem::take(&mut s.edit_starts);
    if !edits.is_empty() && edit_starts.len() != func.insts.len() + 1 {
        build_edit_starts(func.insts.len(), edits, &mut edit_starts);
    }
    let mut groups = std::mem::take(&mut s.tm_groups);
    groups.clear();
    let early_ret = shrink_wrap.map(|(e, _)| e);
    for b in 1..count {
        let bu = b as u32;
        if forward[b] != bu || duplicate[b] != BLOCK_NONE || heirs[b] > 0 || early_ret == Some(bu) {
            continue;
        }
        let blk = func.blocks[b];
        if blk.insts_end <= blk.insts_start {
            continue;
        }
        let last = blk.insts_end - 1;
        let cold_bit = (cold[b] as u64) << 32;
        let key = match func.insts[last as usize] {
            MInst::Jmp { target } => cold_bit | (forward[target as usize] as u64),
            MInst::Ret { .. } => (1u64 << 33) | cold_bit,
            MInst::Trap => (2u64 << 33) | cold_bit,
            MInst::Unreachable => (3u64 << 33) | cold_bit,
            MInst::TailCall {
                target: CallTarget::Symbol(target),
                ..
            } => (4u64 << 33) | cold_bit | u64::from(target.0),
            MInst::TailCall {
                target: CallTarget::GotSymbol(target),
                ..
            } => (5u64 << 33) | cold_bit | u64::from(target.0),
            _ => continue,
        };
        groups.push((key, bu));
    }
    if groups.len() <= 1 {
        s.tm_tail_jump = tm_tail_jump;
        s.tm_labels = tm_labels;
        s.tm_label_starts = tm_label_starts;
        s.edit_starts = edit_starts;
        s.tm_groups = groups;
        return 0;
    }
    groups.sort_unstable();
    let mut inst_ranges = std::mem::take(&mut s.tm_inst_ranges);
    refill(&mut inst_ranges, count, (0, 0));
    let mut insts_buf = std::mem::take(&mut s.tm_insts);
    insts_buf.clear();
    let mut prefilter = std::mem::take(&mut s.tm_prefilter);
    let mut next_label = base_label;
    let mut g_start = 0usize;
    while g_start < groups.len() {
        let key = groups[g_start].0;
        let mut g_end = g_start + 1;
        while g_end < groups.len() && groups[g_end].0 == key {
            g_end += 1;
        }
        if g_end - g_start >= 2 {
            let term_kind = key >> 33;
            let min_bytes: u32 = match term_kind {
                0 => 6,
                1 => 7,
                _ => 7,
            };
            let ret_bonus: u32 = if term_kind == 1 { epilogue_est.min(5) as u32 } else { 0 };
            prefilter.clear();
            for &(_, bu) in &groups[g_start..g_end] {
                let blk = func.blocks[bu as usize];
                let last = blk.insts_end - 1;
                let last_inst = &func.insts[last as usize];
                let last_edits = if matches!(last_inst, MInst::Trap | MInst::Unreachable) {
                    &edits[0..0]
                } else {
                    inst_edits_slice(edits, &edit_starts, last)
                };
                let mut h = hash_phys_inst(func, allocation, forward, last_edits, last);
                let real_edits = last_edits.iter().filter(|e| e.from != e.to).count() as u32;
                let term_est = inst_est_bytes(last_inst) + real_edits * 4 + ret_bonus;
                if term_est < min_bytes {
                    let mut p = last;
                    while p > blk.insts_start {
                        p -= 1;
                        let ie = inst_edits_slice(edits, &edit_starts, p);
                        if !is_noop_copy(func, allocation, ie, p) {
                            h = mix64(h, hash_phys_inst(func, allocation, forward, ie, p));
                            break;
                        }
                    }
                }
                prefilter.push((h, bu));
            }
            prefilter.sort_unstable();
            let mut s_start = 0usize;
            while s_start < prefilter.len() {
                let sh = prefilter[s_start].0;
                let mut s_end = s_start + 1;
                while s_end < prefilter.len() && prefilter[s_end].0 == sh {
                    s_end += 1;
                }
                if s_end - s_start == 2 {
                    let b0 = prefilter[s_start].1;
                    let b1 = prefilter[s_start + 1].1;
                    let (canon, donor) = if b0 < b1 { (b0, b1) } else { (b1, b0) };
                    let blk_c = func.blocks[canon as usize];
                    let blk_d = func.blocks[donor as usize];
                    let mut ic = blk_c.insts_end;
                    let mut id = blk_d.insts_end;
                    let mut est = ret_bonus;
                    let mut best_c = BLOCK_NONE;
                    let mut best_d = BLOCK_NONE;
                    loop {
                        while ic > blk_c.insts_start {
                            let p = ic - 1;
                            let ie = if matches!(func.insts[p as usize], MInst::Trap | MInst::Unreachable) {
                                &edits[0..0]
                            } else {
                                inst_edits_slice(edits, &edit_starts, p)
                            };
                            if !is_noop_copy(func, allocation, ie, p) {
                                break;
                            }
                            ic = p;
                        }
                        while id > blk_d.insts_start {
                            let p = id - 1;
                            let ie = if matches!(func.insts[p as usize], MInst::Trap | MInst::Unreachable) {
                                &edits[0..0]
                            } else {
                                inst_edits_slice(edits, &edit_starts, p)
                            };
                            if !is_noop_copy(func, allocation, ie, p) {
                                break;
                            }
                            id = p;
                        }
                        if ic == blk_c.insts_start || id == blk_d.insts_start {
                            break;
                        }
                        ic -= 1;
                        id -= 1;
                        if !phys_insts_equal(func, allocation, forward, edits, &edit_starts, ic, id) {
                            break;
                        }
                        est += inst_est_bytes(&func.insts[ic as usize]);
                        if !matches!(func.insts[ic as usize], MInst::Trap | MInst::Unreachable) {
                            for e in inst_edits_slice(edits, &edit_starts, ic) {
                                if e.from != e.to {
                                    est += 4;
                                }
                            }
                        }
                        if !inst_reads_flags(&func.insts[ic as usize]) && est >= min_bytes {
                            best_c = ic;
                            best_d = id;
                        }
                    }
                    if best_c != BLOCK_NONE {
                        let (canon, donor, canon_split, donor_split) = if best_d == blk_d.insts_start && best_c != blk_c.insts_start {
                            (donor, canon, best_d, best_c)
                        } else {
                            (canon, donor, best_c, best_d)
                        };
                        let target_label = if canon_split == func.blocks[canon as usize].insts_start {
                            let pred = inherit[canon as usize];
                            if pred != BLOCK_NONE {
                                heirs[pred as usize] -= 1;
                                inherit[canon as usize] = BLOCK_NONE;
                            }
                            canon
                        } else if let Some(&(_, _, existing)) = tm_labels.iter().find(|&&(cb, si, _)| cb == canon && si == canon_split) {
                            existing
                        } else {
                            let lbl = next_label;
                            next_label += 1;
                            tm_labels.push((canon, canon_split, lbl));
                            lbl
                        };
                        tm_tail_jump[donor as usize] = (donor_split, target_label);
                    }
                } else if s_end - s_start > 2 {
                    for &(_, bu) in &prefilter[s_start..s_end] {
                        let blk = func.blocks[bu as usize];
                        let r_start = insts_buf.len() as u32;
                        for inst in blk.insts_start..blk.insts_end {
                            let ie = if matches!(func.insts[inst as usize], MInst::Trap | MInst::Unreachable) {
                                &edits[0..0]
                            } else {
                                inst_edits_slice(edits, &edit_starts, inst)
                            };
                            if !is_noop_copy(func, allocation, ie, inst) {
                                let h = hash_phys_inst(func, allocation, forward, ie, inst);
                                insts_buf.push((h, inst));
                            }
                        }
                        inst_ranges[bu as usize] = (r_start, insts_buf.len() as u32);
                    }
                    let slice = &mut prefilter[s_start..s_end];
                    slice.sort_by(|&(_, ba), &(_, bb)| {
                        let (as0, ae0) = inst_ranges[ba as usize];
                        let (bs0, be0) = inst_ranges[bb as usize];
                        let sa = &insts_buf[as0 as usize..ae0 as usize];
                        let sb = &insts_buf[bs0 as usize..be0 as usize];
                        let mut ia = sa.len();
                        let mut ib = sb.len();
                        while ia > 0 && ib > 0 {
                            ia -= 1;
                            ib -= 1;
                            let ha = sa[ia].0;
                            let hb = sb[ib].0;
                            if ha != hb {
                                return ha.cmp(&hb);
                            }
                        }
                        sb.len().cmp(&sa.len()).then_with(|| ba.cmp(&bb))
                    });
                    let mut canon = slice[0].1;
                    for &(_, donor) in slice.iter().skip(1) {
                        let (cs0, ce0) = inst_ranges[canon as usize];
                        let (ds0, de0) = inst_ranges[donor as usize];
                        let sc = &insts_buf[cs0 as usize..ce0 as usize];
                        let sd = &insts_buf[ds0 as usize..de0 as usize];
                        let mut k = 0usize;
                        let mut best_k = 0usize;
                        let mut est = ret_bonus;
                        let max_k = sc.len().min(sd.len());
                        while k < max_k {
                            let (hc, ic) = sc[sc.len() - 1 - k];
                            let (hd, id) = sd[sd.len() - 1 - k];
                            if hc != hd || !phys_insts_equal(func, allocation, forward, edits, &edit_starts, ic, id) {
                                break;
                            }
                            est += inst_est_bytes(&func.insts[ic as usize]);
                            if !matches!(func.insts[ic as usize], MInst::Trap | MInst::Unreachable) {
                                for e in inst_edits_slice(edits, &edit_starts, ic) {
                                    if e.from != e.to {
                                        est += 4;
                                    }
                                }
                            }
                            k += 1;
                            if !inst_reads_flags(&func.insts[ic as usize]) && est >= min_bytes {
                                best_k = k;
                            }
                        }
                        if best_k > 0 {
                            let canon_split = sc[sc.len() - best_k].1;
                            let donor_split = sd[sd.len() - best_k].1;
                            let target_label = if canon_split == func.blocks[canon as usize].insts_start {
                                let pred = inherit[canon as usize];
                                if pred != BLOCK_NONE {
                                    heirs[pred as usize] -= 1;
                                    inherit[canon as usize] = BLOCK_NONE;
                                }
                                canon
                            } else if let Some(&(_, _, existing)) = tm_labels.iter().find(|&&(cb, si, _)| cb == canon && si == canon_split)
                            {
                                existing
                            } else {
                                let lbl = next_label;
                                next_label += 1;
                                tm_labels.push((canon, canon_split, lbl));
                                lbl
                            };
                            tm_tail_jump[donor as usize] = (donor_split, target_label);
                        } else {
                            canon = donor;
                        }
                    }
                }
                s_start = s_end;
            }
        }
        g_start = g_end;
    }
    s.tm_prefilter = prefilter;
    tm_labels.sort_unstable();
    let mut cur = 0usize;
    for (b, slot) in tm_label_starts.iter_mut().enumerate().take(count) {
        *slot = cur as u32;
        while cur < tm_labels.len() && tm_labels[cur].0 as usize == b {
            cur += 1;
        }
    }
    tm_label_starts[count] = cur as u32;
    s.edit_starts = edit_starts;
    s.tm_groups = groups;
    s.tm_inst_ranges = inst_ranges;
    s.tm_insts = insts_buf;
    s.tm_tail_jump = tm_tail_jump;
    s.tm_labels = tm_labels;
    s.tm_label_starts = tm_label_starts;
    next_label - base_label
}

fn compute_ymm_dirty(
    func: &MachFunction<MInst>,
    allocation: &Allocation,
    tables: &[Vec<u32>],
    forward: &[u32],
    scratch: &mut EmitScratch,
) -> (bool, bool) {
    let count = func.blocks.len();
    refill(&mut scratch.ymm_dirty_in, count, false);
    refill(&mut scratch.ymm_dirty_out, count, false);
    refill(&mut scratch.ymm_gen, count, false);
    refill(&mut scratch.ymm_kill, count, false);
    let edits = &allocation.edits;
    let mut edit_cursor = 0usize;
    for bi in 0..count {
        let block = func.blocks[bi];
        let mut makes_dirty = false;
        let mut kill = false;
        for inst in block.insts_start..block.insts_end {
            while edit_cursor < edits.len() && edits[edit_cursor].inst < inst {
                edit_cursor += 1;
            }
            let edit_start = edit_cursor;
            while edit_cursor < edits.len() && edits[edit_cursor].inst == inst {
                edit_cursor += 1;
            }
            let inst_edits = &edits[edit_start..edit_cursor];
            for e in inst_edits {
                if !e.after && e.from != e.to && e.class == RegClass::Float {
                    makes_dirty = true;
                }
            }
            if !allocation.is_remat_dead(inst) {
                let raw = func.insts[inst as usize];
                match raw {
                    MInst::Call { .. } | MInst::TlsGetAddr { .. } | MInst::Vex256FmaMem { .. } | MInst::Vex256VarShiftMem { .. } => {
                        makes_dirty = false;
                        kill = true;
                    }
                    MInst::Copy {
                        class: RegClass::Float, ..
                    }
                    | MInst::FloatLoad { .. }
                    | MInst::VectorLoad { .. } => {
                        makes_dirty = true;
                    }
                    _ if raw.uses_ymm() => {
                        makes_dirty = true;
                    }
                    _ => {}
                }
            }
            for e in inst_edits {
                if e.after && e.from != e.to && e.class == RegClass::Float {
                    makes_dirty = true;
                }
            }
        }
        scratch.ymm_gen[bi] = makes_dirty;
        scratch.ymm_kill[bi] = kill;
    }
    for _ in 0..count.max(1) {
        let mut changed = false;
        for bi in 0..count {
            let out_b = scratch.ymm_gen[bi] || (scratch.ymm_dirty_in[bi] && !scratch.ymm_kill[bi]);
            scratch.ymm_dirty_out[bi] = out_b;
            if !out_b {
                continue;
            }
            let block = func.blocks[bi];
            scratch.ymm_succs.clear();
            for i in block.insts_start..block.insts_end {
                let raw = func.insts[i as usize];
                raw.branch_targets(&mut scratch.ymm_succs);
                if let MInst::JumpTable { table, .. } = raw {
                    for &t in &tables[table as usize] {
                        scratch.ymm_succs.push(t);
                    }
                }
            }
            for k in 0..scratch.ymm_succs.len() {
                let raw_t = scratch.ymm_succs[k] as usize;
                if raw_t < count && !scratch.ymm_dirty_in[raw_t] {
                    scratch.ymm_dirty_in[raw_t] = true;
                    changed = true;
                }
                if !forward.is_empty() && raw_t < forward.len() {
                    let fwd_t = forward[raw_t] as usize;
                    if fwd_t < count && !scratch.ymm_dirty_in[fwd_t] {
                        scratch.ymm_dirty_in[fwd_t] = true;
                        changed = true;
                    }
                }
            }
        }
        if !changed {
            break;
        }
    }
    for bi in 0..count {
        scratch.ymm_dirty_out[bi] = scratch.ymm_gen[bi] || (scratch.ymm_dirty_in[bi] && !scratch.ymm_kill[bi]);
    }
    let mut tm_dirty = false;
    if scratch.tm_tail_jump.len() == count {
        for bi in 0..count {
            if scratch.tm_tail_jump[bi].0 != BLOCK_NONE && (scratch.ymm_dirty_in[bi] || scratch.ymm_gen[bi]) {
                tm_dirty = true;
                break;
            }
        }
    }
    refill(&mut scratch.ymm_hoist_ret, count, false);
    let no_tail_merges = scratch.tm_tail_jump.iter().all(|&(sp, _)| sp == BLOCK_NONE);
    if !forward.is_empty() && no_tail_merges {
        for bi in 0..count {
            let block = func.blocks[bi];
            if block.insts_end <= block.insts_start
                || !matches!(func.insts[block.insts_end as usize - 1], MInst::Ret { .. })
                || scratch.ymm_gen[bi]
                || !scratch.ymm_dirty_in[bi]
            {
                continue;
            }
            let mut has_clean_pred = false;
            let mut has_dirty_pred = false;
            let mut all_dirty_are_jmp = true;
            for pred in 0..count {
                let pblk = func.blocks[pred];
                if pblk.insts_end <= pblk.insts_start {
                    continue;
                }
                scratch.ymm_succs.clear();
                for i in pblk.insts_start..pblk.insts_end {
                    let raw = func.insts[i as usize];
                    raw.branch_targets(&mut scratch.ymm_succs);
                    if let MInst::JumpTable { table, .. } = raw {
                        for &t in &tables[table as usize] {
                            scratch.ymm_succs.push(t);
                        }
                    }
                }
                let hits_bi = scratch.ymm_succs.iter().any(|&t| {
                    let t = t as usize;
                    t == bi || (t < forward.len() && forward[t] as usize == bi)
                });
                if !hits_bi {
                    continue;
                }
                if scratch.ymm_dirty_out[pred] {
                    has_dirty_pred = true;
                    let last = func.insts[pblk.insts_end as usize - 1];
                    if let MInst::Jmp { target } = last {
                        let t = target as usize;
                        if !(t == bi || (t < forward.len() && forward[t] as usize == bi)) {
                            all_dirty_are_jmp = false;
                        }
                    } else {
                        all_dirty_are_jmp = false;
                    }
                } else {
                    has_clean_pred = true;
                }
            }
            if has_clean_pred && has_dirty_pred && all_dirty_are_jmp {
                scratch.ymm_hoist_ret[bi] = true;
                scratch.ymm_dirty_in[bi] = false;
                scratch.ymm_dirty_out[bi] = false;
            }
        }
    }
    let mut any_ret = false;
    let mut all_ret_dirty = true;
    for bi in 0..count {
        let block = func.blocks[bi];
        if block.insts_end > block.insts_start && matches!(func.insts[block.insts_end as usize - 1], MInst::Ret { .. }) {
            any_ret = true;
            if !scratch.ymm_dirty_out[bi] {
                all_ret_dirty = false;
            }
        }
    }
    (any_ret && all_ret_dirty, tm_dirty)
}

pub fn emit_function(
    lowered: &crate::lower::LoweredFunction,
    allocation: &Allocation,
    frame: &Frame,
    encoder: &mut Encoder,
    cfi: &mut Vec<(u32, Cfi)>,
    scratch: &mut EmitScratch,
) {
    scratch.has_32b_align = false;
    let func = &lowered.func;
    let tables = &lowered.tables;
    let constants = &lowered.constants;
    let constants256 = &lowered.constants256;
    let byte_luts = &lowered.byte_luts;
    let constants_total = constants.len() as u32 + constants256.len() as u32 + byte_luts.len() as u32;
    let saved_pop_bytes: usize = frame.saved.iter().map(|r| if r.number() >= 8 { 2 } else { 1 }).sum();
    let epilogue_est = if frame.frame_pointer {
        3 + saved_pop_bytes + 2
    } else {
        let frame_add = if frame.frame_bytes == 0 {
            0
        } else if frame.frame_bytes == 8 {
            1
        } else if frame.frame_bytes <= 128 {
            4
        } else {
            7
        };
        frame_add + saved_pop_bytes + 1
    };
    let epilogue_label = if !scratch.stencil && (epilogue_est >= 5 || (epilogue_est >= 3 && func.insts.len() <= 48)) {
        Some(Label(func.blocks.len() as u32 + tables.len() as u32 + constants_total))
    } else {
        None
    };
    let extra_labels = u32::from(epilogue_label.is_some()) + 1;
    let base_extra_labels = func.blocks.len() as u32 + tables.len() as u32 + constants_total + extra_labels;
    let mut calls = std::mem::take(&mut scratch.calls);
    calls.clear();
    let mut emitter = Emitter {
        stencil: scratch.stencil,
        blocks: func.blocks.len() as u32,
        tables: tables.len() as u32,
        constants_len: constants.len() as u32,
        constants256_len: constants256.len() as u32,
        encoder,
        cfi,
        cfa_offset: 8,
        epilogue_needs_restore: false,
        frame,
        insts: &func.insts,
        calls: &mut calls,
        flags_live: scratch.fast,
        epilogue_label,
        epilogue_bound: false,
        epilogue_bind_at: 0,
        bare_ret: false,
        jcc_remap: None,
        flags_touched: true,
        uses_ymm: func.insts.iter().any(MInst::uses_ymm),
        uses_zmm: func.insts.iter().any(MInst::uses_zmm),
        uses_evex_xmm: func.insts.iter().any(MInst::uses_evex_xmm),
        xmm_spills: std::mem::take(&mut scratch.xmm_spills),
        skip_edge_store: None,
        ymm_dirty: false,
        epilogue_has_vzeroupper: false,
        tm_ymm_dirty: false,
        hoist_ret_vzu: false,
    };
    if scratch.fast && !scratch.stencil && !armed(Canary::X86LayoutFallthrough) && !armed(Canary::X86MirrorKeepsDefs) {
        scratch.elide_forwarded = false;
        let block_count = func.blocks.len();
        emitter.epilogue_label = None;
        emitter
            .encoder
            .labels_reserve(block_count as u32 + tables.len() as u32 + constants_total);
        emitter.prologue();
        let edits = &allocation.edits;
        let mut edit_cursor = 0usize;
        if emitter.uses_ymm {
            compute_ymm_dirty(func, allocation, tables, &[], scratch);
        }
        for block_index in 0..block_count {
            emitter.ymm_dirty = emitter.uses_ymm && scratch.ymm_dirty_in[block_index];
            emitter.encoder.bind(Label(block_index as u32));
            let block = func.blocks[block_index];
            let next_block = if block_index + 1 < block_count {
                Some(block_index as u32 + 1)
            } else {
                None
            };
            for inst in block.insts_start..block.insts_end {
                let edit_start = edit_cursor;
                while edit_cursor < edits.len() && edits[edit_cursor].inst == inst {
                    edit_cursor += 1;
                }
                let inst_edits = &edits[edit_start..edit_cursor];
                let raw = func.insts[inst as usize];
                if !inst_edits.is_empty() && !matches!(raw, MInst::Trap | MInst::Unreachable) {
                    for edit in inst_edits {
                        if !edit.after && edit.from != edit.to {
                            emitter.location_move(edit.class, edit.from, edit.to);
                        }
                    }
                }
                if !allocation.is_remat_dead(inst) {
                    let mut physical = raw;
                    physical.instantiate(allocation.inst_pregs(inst));
                    emitter.inst(&physical, next_block);
                }
                if !inst_edits.is_empty() {
                    for edit in inst_edits {
                        if edit.after && edit.from != edit.to {
                            emitter.location_move(edit.class, edit.from, edit.to);
                        }
                    }
                }
            }
        }
        for (index, table) in tables.iter().enumerate() {
            emitter.encoder.pad_to(JUMP_TABLE_ALIGN_BYTES);
            let base = emitter.encoder.offset();
            emitter.encoder.bind(Label(block_count as u32 + index as u32));
            for &target in table {
                emitter.encoder.put_label_delta(Label(target), base);
            }
        }
        if !constants.is_empty() {
            emitter.encoder.pad_to(VECTOR_CONSTANT_ALIGN_BYTES);
        }
        let drop_high = armed(Canary::X86VectorConstantHalves);
        for (index, &constant) in constants.iter().enumerate() {
            emitter.encoder.bind(Label(block_count as u32 + tables.len() as u32 + index as u32));
            let constant = if drop_high { constant & u128::from(u64::MAX) } else { constant };
            emitter.encoder.put_data(&constant.to_le_bytes());
        }
        if !constants256.is_empty() {
            emitter.encoder.pad_to(32);
        }
        for (index, &constant) in constants256.iter().enumerate() {
            emitter.encoder.bind(Label(
                block_count as u32 + tables.len() as u32 + constants.len() as u32 + index as u32,
            ));
            let bytes = constant.to_le_bytes();
            emitter.encoder.put_data(&bytes);
            emitter.encoder.put_data(&bytes);
        }
        if !byte_luts.is_empty() {
            emitter.encoder.pad_to(32);
        }
        for (index, lut) in byte_luts.iter().enumerate() {
            emitter.encoder.bind(Label(
                block_count as u32 + tables.len() as u32 + constants.len() as u32 + constants256.len() as u32 + index as u32,
            ));
            emitter.encoder.put_data(lut);
        }
        scratch.calls = calls;
        return;
    }
    if func.blocks.len() == 1 {
        emitter.encoder.labels_reserve(base_extra_labels);
        if !scratch.stencil {
            emitter.prologue();
        }
        const ZERO_U32: [u32; 1] = [0];
        const ZERO_BOOL: [bool; 1] = [false];
        let code = Code {
            func,
            allocation,
            forward: &ZERO_U32,
            order: &ZERO_U32,
            position: &ZERO_U32,
            cold: &ZERO_BOOL,
            dup_chain: &[],
            fold_spills: scratch.fold_spills,
        };
        emitter.encoder.reserve_bytes(func.insts.len() * 6);
        let mut mirrors = scratch.mirrors;
        let mut block_liveness = std::mem::take(&mut scratch.block_liveness);
        mirrors.clear();
        emitter.ymm_dirty = false;
        emitter.epilogue_has_vzeroupper = false;
        emitter.encoder.bind(Label(0));
        let block = &func.blocks[0];
        emit_insts(
            &mut emitter,
            &code,
            0,
            BLOCK_NONE,
            (block.insts_start, block.insts_end),
            None,
            &mut mirrors,
            &[],
            None,
            &mut block_liveness,
        );
        scratch.mirrors = mirrors;
        scratch.block_liveness = block_liveness;
        for (index, table) in tables.iter().enumerate() {
            emitter.encoder.pad_to(JUMP_TABLE_ALIGN_BYTES);
            let base = emitter.encoder.offset();
            emitter.encoder.bind(Label(1 + index as u32));
            for target in table {
                emitter.encoder.put_label_delta(Label(*target), base);
            }
        }
        if !constants.is_empty() {
            emitter.encoder.pad_to(VECTOR_CONSTANT_ALIGN_BYTES);
        }
        for (index, constant) in constants.iter().enumerate() {
            emitter.encoder.bind(Label(1 + tables.len() as u32 + index as u32));
            let constant = if armed(Canary::X86VectorConstantHalves) {
                constant & u128::from(u64::MAX)
            } else {
                *constant
            };
            emitter.encoder.put_data(&constant.to_le_bytes());
        }
        if !constants256.is_empty() {
            emitter.encoder.pad_to(32);
        }
        for (index, &constant) in constants256.iter().enumerate() {
            emitter
                .encoder
                .bind(Label(1 + tables.len() as u32 + constants.len() as u32 + index as u32));
            let bytes = constant.to_le_bytes();
            emitter.encoder.put_data(&bytes);
            emitter.encoder.put_data(&bytes);
        }
        if !byte_luts.is_empty() {
            emitter.encoder.pad_to(32);
        }
        for (index, lut) in byte_luts.iter().enumerate() {
            emitter.encoder.bind(Label(
                1 + tables.len() as u32 + constants.len() as u32 + constants256.len() as u32 + index as u32,
            ));
            emitter.encoder.put_data(lut);
        }
        scratch.calls = calls;
        return;
    } else if scratch.fast && !scratch.stencil && !armed(Canary::X86LayoutFallthrough) {
        let count = func.blocks.len();
        scratch.forward.clear();
        scratch.order.clear();
        scratch.position.clear();
        for i in 0..count {
            scratch.forward.push(i as u32);
            scratch.order.push(i as u32);
            scratch.position.push(i as u32);
        }
        refill(&mut scratch.cold, count, false);
        refill(&mut scratch.loop_heads, count, false);
        refill(&mut scratch.duplicate, count, BLOCK_NONE);
        refill(&mut scratch.dup_chain, count, ([BLOCK_NONE; 4], 0));
        refill(&mut scratch.inherit, count, BLOCK_NONE);
        refill(&mut scratch.heirs, count, 0);
    } else {
        let layout_fallthrough_early = armed(Canary::X86LayoutFallthrough);
        forwarding_targets(func, allocation, scratch);
        if !scratch.stencil && !layout_fallthrough_early {
            dedup_blocks(
                func,
                allocation,
                &lowered.cold_blocks,
                &lowered.catch_pads,
                lowered.has_landing_pads,
                scratch,
            );
        }
        block_order(func, tables, &lowered.cold_blocks, lowered.has_landing_pads, scratch);
        refill(&mut scratch.position, func.blocks.len(), 0);
        for at in 0..scratch.order.len() {
            let block = scratch.order[at];
            scratch.position[block as usize] = at as u32;
        }
        tail_duplicates(func, allocation, scratch);
        inherited_states(func, tables, lowered.has_landing_pads, scratch);
    }
    let forward = std::mem::take(&mut scratch.forward);
    let mut order = std::mem::take(&mut scratch.order);
    let mut inherit = std::mem::take(&mut scratch.inherit);
    let mut heirs = std::mem::take(&mut scratch.heirs);
    let mut saved = std::mem::take(&mut scratch.saved);
    saved.clear();
    let duplicate = std::mem::take(&mut scratch.duplicate);
    let dup_chain = std::mem::take(&mut scratch.dup_chain);
    let mut position = std::mem::take(&mut scratch.position);
    let layout_fallthrough = armed(Canary::X86LayoutFallthrough);
    let elide_forwarded = !layout_fallthrough;
    scratch.elide_forwarded = elide_forwarded;
    let shrink_wrap = if !scratch.fast
        && !scratch.stencil
        && !frame.frame_pointer
        && (!frame.saved.is_empty() || frame.frame_bytes > 0)
        && frame.frame_bytes < STACK_PROBE_PAGE_BYTES
        && !lowered.has_landing_pads
        && !layout_fallthrough
        && tables.is_empty()
    {
        find_shrink_wrap(func, allocation, frame, &forward, &duplicate, &inherit)
    } else {
        None
    };
    let tail_label_count = if !scratch.fast && !scratch.stencil && elide_forwarded {
        let cold_tmp = std::mem::take(&mut scratch.cold);
        let n = tail_merge_blocks(
            func,
            allocation,
            &forward,
            &cold_tmp,
            &duplicate,
            &mut inherit,
            &mut heirs,
            shrink_wrap,
            epilogue_est,
            base_extra_labels,
            scratch,
        );
        scratch.cold = cold_tmp;
        n
    } else {
        scratch.tm_tail_jump.clear();
        scratch.tm_labels.clear();
        scratch.tm_label_starts.clear();
        0
    };
    if emitter.epilogue_label.is_some() {
        let mut ret_sites = 0u32;
        for &b in &order {
            if let Some((early_ret, _)) = shrink_wrap
                && (b == 0 || b == early_ret)
            {
                continue;
            }
            if elide_forwarded && b > 0 && forward[b as usize] != b && heirs[b as usize] == 0 {
                continue;
            }
            if !scratch.tm_tail_jump.is_empty() && scratch.tm_tail_jump[b as usize].0 != BLOCK_NONE {
                continue;
            }
            let blk = func.blocks[b as usize];
            if blk.insts_end > blk.insts_start && matches!(func.insts[blk.insts_end as usize - 1], MInst::Ret { .. }) {
                ret_sites += 1;
            }
        }
        if ret_sites >= 3 {
            emitter.epilogue_bind_at = ret_sites / 2;
        }
    }
    emitter.encoder.labels_reserve(base_extra_labels + tail_label_count);
    emitter.encoder.reserve_bytes(func.insts.len() * 6);
    let mut mirrors = scratch.mirrors;
    let mut block_liveness = std::mem::take(&mut scratch.block_liveness);
    if let Some((early_ret, body)) = shrink_wrap {
        if inherit[body as usize] == 0 {
            inherit[body as usize] = BLOCK_NONE;
            heirs[0] -= 1;
        }
        let body_pos = position[body as usize] as usize;
        let first_rem = order.iter().position(|&b| b != 0 && b != early_ret).unwrap_or(body_pos);
        if body_pos > first_rem {
            order[first_rem..=body_pos].rotate_right(1);
            for (at, &b) in order.iter().enumerate() {
                position[b as usize] = at as u32;
            }
        }
        let prologue_label =
            Label(func.blocks.len() as u32 + tables.len() as u32 + constants.len() as u32 + u32::from(epilogue_label.is_some()));
        if emitter.uses_ymm {
            let (ep_vzu, tm_vzu) = compute_ymm_dirty(func, allocation, tables, &forward, scratch);
            emitter.epilogue_has_vzeroupper = ep_vzu;
            emitter.tm_ymm_dirty = tm_vzu;
        }
        let code = Code {
            func,
            allocation,
            forward: &forward,
            order: &order,
            position: &position,
            cold: &scratch.cold,
            dup_chain: &[],
            fold_spills: scratch.fold_spills,
        };
        emitter.encoder.bind(Label(0));
        mirrors.clear();
        emitter.flags_touched = false;
        emitter.ymm_dirty = false;
        emitter.jcc_remap = Some((body, prologue_label));
        let b0 = &func.blocks[0];
        emit_insts(
            &mut emitter,
            &code,
            0,
            BLOCK_NONE,
            (b0.insts_start, b0.insts_end),
            Some(early_ret),
            &mut mirrors,
            &[],
            None,
            &mut block_liveness,
        );
        emitter.jcc_remap = None;
        emitter.encoder.bind(Label(early_ret));
        if inherit[early_ret as usize] != 0 {
            mirrors.clear();
        } else {
            if emitter.flags_touched {
                mirrors.known_cond = None;
            }
            if let Some((jcond, jtaken, jnot)) = mirrors.last_jcc.take()
                && jtaken != jnot
            {
                if early_ret == jtaken {
                    mirrors.known_cond = Some((jcond, true));
                } else if early_ret == jnot {
                    mirrors.known_cond = Some((jcond, false));
                }
            }
        }
        emitter.flags_touched = false;
        emitter.ymm_dirty = emitter.uses_ymm && scratch.ymm_dirty_in[early_ret as usize];
        emitter.bare_ret = true;
        let be = &func.blocks[early_ret as usize];
        emit_insts(
            &mut emitter,
            &code,
            position[early_ret as usize],
            BLOCK_NONE,
            (be.insts_start, be.insts_end),
            None,
            &mut mirrors,
            &[],
            None,
            &mut block_liveness,
        );
        emitter.bare_ret = false;
        emitter.encoder.bind(prologue_label);
        emitter.prologue();
    } else if !scratch.stencil {
        if emitter.uses_ymm {
            let (ep_vzu, tm_vzu) = compute_ymm_dirty(func, allocation, tables, &forward, scratch);
            emitter.epilogue_has_vzeroupper = ep_vzu;
            emitter.tm_ymm_dirty = tm_vzu;
        }
        emitter.prologue();
    } else if emitter.uses_ymm {
        let (ep_vzu, tm_vzu) = compute_ymm_dirty(func, allocation, tables, &forward, scratch);
        emitter.epilogue_has_vzeroupper = ep_vzu;
        emitter.tm_ymm_dirty = tm_vzu;
    }
    let mut backedge_spans: Vec<(u32, u32)> = Vec::new();
    if !scratch.stencil {
        let mut live_backedge = std::mem::take(&mut scratch.placed);
        refill(&mut live_backedge, func.blocks.len(), false);
        for &b in &order {
            let bi = b as usize;
            if scratch.cold[bi] {
                continue;
            }
            if elide_forwarded && bi > 0 && forward[bi] != b && heirs[bi] == 0 {
                continue;
            }
            if !scratch.tm_tail_jump.is_empty() && scratch.tm_tail_jump[bi].0 != BLOCK_NONE {
                continue;
            }
            let src_b = if bi < dup_chain.len() && dup_chain[bi].1 > 0 {
                dup_chain[bi].0[dup_chain[bi].1 as usize - 1] as usize
            } else if duplicate[bi] != BLOCK_NONE {
                duplicate[bi] as usize
            } else {
                bi
            };
            let blk = func.blocks[src_b];
            if blk.insts_end == blk.insts_start {
                continue;
            }
            let bpos = position[bi];
            match func.insts[blk.insts_end as usize - 1] {
                MInst::Jmp { target } => {
                    let t = forward[target as usize] as usize;
                    if !scratch.cold[t] && position[t] <= bpos {
                        live_backedge[t] = true;
                        backedge_spans.push((position[t], bpos));
                    }
                }
                MInst::Jcc { taken, not_taken, .. } => {
                    let t1 = forward[taken as usize] as usize;
                    let t2 = forward[not_taken as usize] as usize;
                    if !scratch.cold[t1] && position[t1] <= bpos {
                        live_backedge[t1] = true;
                        backedge_spans.push((position[t1], bpos));
                    }
                    if !scratch.cold[t2] && position[t2] <= bpos {
                        live_backedge[t2] = true;
                        backedge_spans.push((position[t2], bpos));
                    }
                }
                _ => {}
            }
        }
        if scratch.loop_heads.len() < live_backedge.len() {
            scratch.loop_heads.resize(live_backedge.len(), false);
        }
        for (h, &live) in scratch.loop_heads.iter_mut().zip(live_backedge.iter()) {
            *h &= live;
        }
        if scratch.loop_header.len() == func.blocks.len() {
            for bi in 0..func.blocks.len() {
                let hdr = scratch.loop_header[bi];
                if hdr == u32::MAX || !scratch.loop_heads[hdr as usize] {
                    continue;
                }
                if bi != hdr as usize && scratch.loop_heads[bi] {
                    scratch.loop_heads[hdr as usize] = false;
                    continue;
                }
                let blk = func.blocks[bi];
                for inst in &func.insts[blk.insts_start as usize..blk.insts_end as usize] {
                    if matches!(inst, MInst::Call { .. } | MInst::TlsGetAddr { .. }) {
                        scratch.loop_heads[hdr as usize] = false;
                        break;
                    }
                }
            }
        }
        scratch.placed = live_backedge;
    }
    let code = Code {
        func,
        allocation,
        forward: &forward,
        order: &order,
        position: &position,
        cold: &scratch.cold,
        dup_chain: &dup_chain,
        fold_spills: scratch.fold_spills,
    };
    let mut prev_emitted_block: Option<usize> = None;
    for (at, &block_index) in order.iter().enumerate() {
        if let Some((early_ret, _)) = shrink_wrap
            && (block_index == 0 || block_index == early_ret)
        {
            continue;
        }
        let block_index = block_index as usize;
        if elide_forwarded && block_index > 0 && forward[block_index] != block_index as u32 && heirs[block_index] == 0 {
            continue;
        }
        let block = &func.blocks[block_index];
        let in_loop_fallthrough = prev_emitted_block.is_some_and(|pb| {
            if pb < scratch.loop_depth.len()
                && block_index < scratch.loop_depth.len()
                && (scratch.loop_depth[pb] < scratch.loop_depth[block_index] || scratch.loop_header[pb] != scratch.loop_header[block_index])
            {
                return false;
            }
            let ppos = position[pb];
            let cpos = position[block_index];
            if !backedge_spans.iter().any(|&(dst_p, src_p)| dst_p <= ppos && src_p >= cpos) {
                return false;
            }
            let psrc = if pb < dup_chain.len() && dup_chain[pb].1 > 0 {
                dup_chain[pb].0[dup_chain[pb].1 as usize - 1] as usize
            } else if duplicate[pb] != BLOCK_NONE {
                duplicate[pb] as usize
            } else {
                pb
            };
            let pblk = &func.blocks[psrc];
            if pblk.insts_end <= pblk.insts_start {
                return false;
            }
            match func.insts[pblk.insts_end as usize - 1] {
                MInst::Jcc { taken, not_taken, .. } => {
                    forward[taken as usize] as usize == block_index || forward[not_taken as usize] as usize == block_index
                }
                MInst::Jmp { target } => forward[target as usize] as usize == block_index,
                _ => false,
            }
        });
        if at > 0 && !scratch.stencil && scratch.loop_heads[block_index] && !scratch.cold[block_index] && !in_loop_fallthrough {
            emitter.finish_epilogue_cfi();
            if !scratch.fast {
                scratch.has_32b_align = true;
                emitter.encoder.align_code_max(LOOP_ALIGN_SPEED_BYTES, LOOP_ALIGN_SPEED_MAX_PAD);
            } else {
                emitter.encoder.align_code_max(LOOP_ALIGN_BYTES, LOOP_ALIGN_MAX_PAD);
            }
        }
        prev_emitted_block = Some(block_index);
        emitter.encoder.bind(Label(block_index as u32));
        mirrors.clear();
        let pred = inherit[block_index];
        if pred != BLOCK_NONE {
            let position = saved
                .iter()
                .position(|(owner, _)| *owner == pred)
                .expect("a single predecessor is emitted first");
            mirrors = saved[position].1;
            if let Some((jcond, jtaken, jnot)) = mirrors.last_jcc.take()
                && jtaken != jnot
            {
                if block_index as u32 == jtaken {
                    mirrors.known_cond = Some((jcond, true));
                } else if block_index as u32 == jnot {
                    mirrors.known_cond = Some((jcond, false));
                }
            }
            heirs[pred as usize] -= 1;
            if heirs[pred as usize] == 0 {
                saved.swap_remove(position);
            }
        }
        emitter.flags_touched = false;
        emitter.ymm_dirty = emitter.uses_ymm && scratch.ymm_dirty_in[block_index];
        emitter.hoist_ret_vzu = false;
        if emitter.uses_ymm
            && !scratch.ymm_hoist_ret.is_empty()
            && block.insts_end > block.insts_start
            && let MInst::Jmp { target } = func.insts[block.insts_end as usize - 1]
        {
            let resolved = forward[target as usize] as usize;
            if scratch.ymm_hoist_ret[resolved] || scratch.ymm_hoist_ret[target as usize] {
                emitter.hoist_ret_vzu = true;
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
        let block_tail_labels = if !scratch.tm_label_starts.is_empty() {
            let ls = scratch.tm_label_starts[block_index] as usize;
            let le = scratch.tm_label_starts[block_index + 1] as usize;
            &scratch.tm_labels[ls..le]
        } else {
            &[]
        };
        let block_tail_jump = if !scratch.tm_tail_jump.is_empty() {
            let (sp, lbl) = scratch.tm_tail_jump[block_index];
            if sp != BLOCK_NONE { Some((sp, lbl)) } else { None }
        } else {
            None
        };
        emit_insts(
            &mut emitter,
            &code,
            at as u32,
            duplicate[block_index],
            (block.insts_start, block.insts_end),
            next_block,
            &mut mirrors,
            block_tail_labels,
            block_tail_jump,
            &mut block_liveness,
        );
        if heirs[block_index] > 0 {
            if emitter.flags_touched {
                mirrors.known_cond = None;
            }
            saved.push((block_index as u32, mirrors));
        }
    }
    if let Some(label) = emitter.epilogue_label
        && !emitter.epilogue_bound
        && emitter.epilogue_bind_at > 0
    {
        emitter.encoder.bind(label);
        emitter.epilogue_bound = true;
        emitter.epilogue();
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
    if !constants256.is_empty() {
        scratch.has_32b_align = true;
        emitter.encoder.pad_to(32);
    }
    for (index, &constant) in constants256.iter().enumerate() {
        emitter.encoder.bind(Label(
            func.blocks.len() as u32 + tables.len() as u32 + constants.len() as u32 + index as u32,
        ));
        let bytes = constant.to_le_bytes();
        emitter.encoder.put_data(&bytes);
        emitter.encoder.put_data(&bytes);
    }
    if !byte_luts.is_empty() {
        scratch.has_32b_align = true;
        emitter.encoder.pad_to(32);
    }
    for (index, lut) in byte_luts.iter().enumerate() {
        emitter.encoder.bind(Label(
            func.blocks.len() as u32 + tables.len() as u32 + constants.len() as u32 + constants256.len() as u32 + index as u32,
        ));
        emitter.encoder.put_data(lut);
    }
    scratch.mirrors = mirrors;
    scratch.block_liveness = block_liveness;
    scratch.forward = forward;
    scratch.order = order;
    scratch.inherit = inherit;
    scratch.heirs = heirs;
    scratch.saved = saved;
    scratch.duplicate = duplicate;
    scratch.dup_chain = dup_chain;
    scratch.position = position;
    scratch.calls = calls;
}

fn packed_shift_op_to_vex(op: crate::packed::PackedShiftOp) -> crate::inst::VexShiftImmOp {
    use crate::inst::VexShiftImmOp as V;
    use crate::packed::PackedShiftOp as P;
    match op {
        P::Psllw => V::Vpsllw,
        P::Pslld => V::Vpslld,
        P::Psllq => V::Vpsllq,
        P::Psrlw => V::Vpsrlw,
        P::Psrld => V::Vpsrld,
        P::Psrlq => V::Vpsrlq,
        P::Psraw => V::Vpsraw,
        P::Psrad => V::Vpsrad,
        P::Psrldq => V::Vpsrldq,
        P::Pslldq => V::Vpslldq,
    }
}

fn packed_op_to_vex(op: crate::packed::PackedOp) -> Option<crate::inst::VexPackedOp> {
    use crate::inst::VexPackedOp as V;
    use crate::packed::PackedOp as P;
    Some(match op {
        P::Paddb => V::Vpaddb,
        P::Paddw => V::Vpaddw,
        P::Paddd => V::Vpaddd,
        P::Paddq => V::Vpaddq,
        P::Psubb => V::Vpsubb,
        P::Psubw => V::Vpsubw,
        P::Psubd => V::Vpsubd,
        P::Psubq => V::Vpsubq,
        P::Pmullw => V::Vpmullw,
        P::Pmulld => V::Vpmulld,
        P::Pmuludq => V::Vpmuludq,
        P::Pmulhw => V::Vpmulhw,
        P::Pmulhuw => V::Vpmulhuw,
        P::Pminsw => V::Vpminsw,
        P::Pmaxsw => V::Vpmaxsw,
        P::Pminub => V::Vpminub,
        P::Pmaxub => V::Vpmaxub,
        P::Pminsb => V::Vpminsb,
        P::Pmaxsb => V::Vpmaxsb,
        P::Pminsd => V::Vpminsd,
        P::Pmaxsd => V::Vpmaxsd,
        P::Pminuw => V::Vpminuw,
        P::Pmaxuw => V::Vpmaxuw,
        P::Pminud => V::Vpminud,
        P::Pmaxud => V::Vpmaxud,
        P::Pand => V::Vpand,
        P::Por => V::Vpor,
        P::Pxor => V::Vpxor,
        P::Pandn => V::Vpandn,
        P::Pcmpeqb => V::Vpcmpeqb,
        P::Pcmpeqw => V::Vpcmpeqw,
        P::Pcmpeqd => V::Vpcmpeqd,
        P::Pcmpeqq => V::Vpcmpeqq,
        P::Pcmpgtb => V::Vpcmpgtb,
        P::Pcmpgtw => V::Vpcmpgtw,
        P::Pcmpgtd => V::Vpcmpgtd,
        P::Pcmpgtq => V::Vpcmpgtq,
        P::Pavgb => V::Vpavgb,
        P::Pavgw => V::Vpavgw,
        P::Paddsb => V::Vpaddsb,
        P::Paddsw => V::Vpaddsw,
        P::Paddusb => V::Vpaddusb,
        P::Paddusw => V::Vpaddusw,
        P::Psubsb => V::Vpsubsb,
        P::Psubsw => V::Vpsubsw,
        P::Psubusb => V::Vpsubusb,
        P::Psubusw => V::Vpsubusw,
        P::Punpcklbw => V::Vpunpcklbw,
        P::Punpcklwd => V::Vpunpcklwd,
        P::Punpckldq => V::Vpunpckldq,
        P::Punpcklqdq => V::Vpunpcklqdq,
        P::Punpckhbw => V::Vpunpckhbw,
        P::Punpckhwd => V::Vpunpckhwd,
        P::Punpckhdq => V::Vpunpckhdq,
        P::Punpckhqdq => V::Vpunpckhqdq,
        P::Packsswb => V::Vpacksswb,
        P::Packssdw => V::Vpackssdw,
        P::Packuswb => V::Vpackuswb,
        P::Packusdw => V::Vpackusdw,
        P::Psllw => V::Vpsllw,
        P::Pslld => V::Vpslld,
        P::Psllq => V::Vpsllq,
        P::Psrlw => V::Vpsrlw,
        P::Psrld => V::Vpsrld,
        P::Psrlq => V::Vpsrlq,
        P::Psraw => V::Vpsraw,
        P::Psrad => V::Vpsrad,
        P::Pshufb => V::Vpshufb,
        P::Pmaddwd => V::Vpmaddwd,
        P::Psadbw => V::Vpsadbw,
        P::Addps => V::Vaddps,
        P::Addpd => V::Vaddpd,
        P::Subps => V::Vsubps,
        P::Subpd => V::Vsubpd,
        P::Mulps => V::Vmulps,
        P::Mulpd => V::Vmulpd,
        P::Divps => V::Vdivps,
        P::Divpd => V::Vdivpd,
        P::Minps => V::Vminps,
        P::Minpd => V::Vminpd,
        P::Maxps => V::Vmaxps,
        P::Maxpd => V::Vmaxpd,
        _ => return None,
    })
}
