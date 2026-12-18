use crate::inst::{EvexCmpMaskOp, EvexPackedOp, EvexWidth, VexBroadcastOp, VexPackedImmOp, VexPackedOp, VexShiftImmOp, VexShuffleImmOp};
use crate::lower::{Lower, Lowered, Vals};
use crate::minst::{Amode, MInst};
use crate::packed::MovmskOp;
use crate::regs::{Cond, Width};
use nanorust_codegen::{Reg, RegClass, VReg};
use nanorust_ir::{
    BinaryOp, Block, BlockCall, Body, Inst, InstData, Lanes, MemFlags, Type, Value, ValueDef, VectorOp, VectorShiftOp, X86Op, features,
};

pub const PAIR_NONE: u32 = u32::MAX;
const LOOKAHEAD_MAX: usize = 256;
const CONST_EVAL_DEPTH_MAX: u32 = 8;
const BCAST_PROMOTE_ROUNDS_MAX: usize = 4;
const PAIR_TABLE_MIN_CAP: usize = 64;

fn virt(reg: VReg) -> Reg {
    Reg::Virtual(reg)
}

#[derive(Default)]
pub struct PairLookupTable {
    keys: Vec<(u32, u32)>,
    vals: Vec<u32>,
    stamps: Vec<u32>,
    epoch: u32,
    len: usize,
}

impl PairLookupTable {
    pub fn reset(&mut self) {
        self.len = 0;
        if self.stamps.is_empty() {
            return;
        }
        self.epoch = self.epoch.wrapping_add(1);
        if self.epoch == 0 {
            self.stamps.fill(0);
            self.epoch = 1;
        }
    }

    #[inline]
    fn hash_key(lo: u32, hi: u32) -> usize {
        let mut x = (u64::from(lo) << 32) | u64::from(hi);
        x ^= x >> 30;
        x = x.wrapping_mul(0xbf58_476d_1ce4_e5b9);
        x ^= x >> 27;
        x = x.wrapping_mul(0x94d0_49bb_1331_11eb);
        x ^= x >> 31;
        x as usize
    }

    fn grow(&mut self) {
        let old_cap = self.stamps.len();
        let new_cap = (old_cap * 2).max(PAIR_TABLE_MIN_CAP);
        assert!(new_cap.is_power_of_two());
        let old_epoch = self.epoch;
        let old_keys = std::mem::replace(&mut self.keys, vec![(0, 0); new_cap]);
        let old_vals = std::mem::replace(&mut self.vals, vec![0; new_cap]);
        let old_stamps = std::mem::replace(&mut self.stamps, vec![0; new_cap]);
        self.epoch = 1;
        let mask = new_cap - 1;
        for i in 0..old_cap {
            if old_stamps[i] == old_epoch {
                let (k0, k1) = old_keys[i];
                let mut slot = Self::hash_key(k0, k1) & mask;
                while self.stamps[slot] == 1 {
                    slot = (slot + 1) & mask;
                }
                self.keys[slot] = (k0, k1);
                self.vals[slot] = old_vals[i];
                self.stamps[slot] = 1;
            }
        }
    }

    pub fn insert(&mut self, key: (u32, u32), val: u32) {
        if self.stamps.is_empty() || (self.len + 1) * 2 > self.stamps.len() {
            self.grow();
        }
        let epoch = self.epoch;
        let mask = self.stamps.len() - 1;
        let mut slot = Self::hash_key(key.0, key.1) & mask;
        loop {
            if self.stamps[slot] != epoch {
                self.keys[slot] = key;
                self.vals[slot] = val;
                self.stamps[slot] = epoch;
                self.len += 1;
                return;
            }
            if self.keys[slot] == key {
                self.vals[slot] = val;
                return;
            }
            slot = (slot + 1) & mask;
        }
    }

    #[inline]
    pub fn get(&self, key: (u32, u32)) -> Option<u32> {
        if self.len == 0 {
            return None;
        }
        let epoch = self.epoch;
        let mask = self.stamps.len() - 1;
        let mut slot = Self::hash_key(key.0, key.1) & mask;
        loop {
            if self.stamps[slot] != epoch {
                return None;
            }
            if self.keys[slot] == key {
                return Some(self.vals[slot]);
            }
            slot = (slot + 1) & mask;
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum PairOperand {
    Pair(u32),
    Broadcast(Value),
    Assemble(Value, Value),
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum PairKind {
    Load32 {
        addr: Value,
        offset: i32,
        lo_inst: Inst,
        hi_inst: Inst,
    },
    Load32I64x4 {
        addr: Value,
        offset: i32,
        emit_at: Inst,
    },
    BroadcastLoad16 {
        addr: Value,
        offset: i32,
    },
    Alias(u32),
    BlockParam {
        vreg: VReg,
    },
    Broadcast {
        v: Value,
    },
    Binary {
        op: VexPackedOp,
        lhs: PairOperand,
        rhs: PairOperand,
        commutative: bool,
        folded_load: Option<u32>,
    },
    BinaryConst {
        op: VexPackedOp,
        src: PairOperand,
        imm: u128,
    },
    ShiftImm {
        op: VexShiftImmOp,
        src: PairOperand,
        imm: u8,
    },
    RotateImm {
        right: bool,
        qword: bool,
        src: PairOperand,
        imm: u8,
    },
    ShiftReg {
        op: VexPackedOp,
        src: PairOperand,
        count: Value,
    },
    PackedImm {
        op: VexPackedImmOp,
        lhs: PairOperand,
        rhs: PairOperand,
        imm: u8,
        folded_load: Option<u32>,
    },
    ShuffleImm {
        op: VexShuffleImmOp,
        src: PairOperand,
        imm: u8,
        folded_load: Option<u32>,
    },
    ShuffleBytes {
        src: PairOperand,
        mask: u128,
    },
    Pblendvb {
        a: PairOperand,
        b: PairOperand,
        mask: PairOperand,
    },
    Fma {
        precision: crate::regs::Precision,
        a: PairOperand,
        b: PairOperand,
        c: PairOperand,
        folded_load: Option<u32>,
    },
    Ternlog {
        qword: bool,
        a: PairOperand,
        b: PairOperand,
        c: PairOperand,
        imm: u8,
    },
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct YmmPair {
    pub lo: Value,
    pub hi: Value,
    pub kind: PairKind,
    pub hi_needs_extract: bool,
    pub hi_extract_block: u32,
    pub folded_away: bool,
    pub reg: Option<VReg>,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum InstAction {
    Normal,
    Skip,
    EmitPair(u32),
    EmitBroadcast {
        pair_idx: u32,
        skip_scalar_def: bool,
    },
    EmitMovemask {
        op: MovmskOp,
        pair_idx: u32,
    },
    EmitStore32 {
        addr: Value,
        offset: i32,
        src: PairOperand,
    },
    EmitSplitBrif {
        op: MovmskOp,
        pair_idx: u32,
        hit_dest: BlockCall,
        miss_dest: BlockCall,
    },
    EmitPtestBrif {
        a: PairOperand,
        b: PairOperand,
        zero_dest: BlockCall,
        nonzero_dest: BlockCall,
        defer_and_pair: u32,
    },
    EmitI64PairBind {
        slot_idx: u32,
    },
    EmitZmmQuad(u32),
    EmitStore64 {
        addr: Value,
        offset: i32,
        src: ZmmOperand,
        fp: bool,
    },
    EmitEvexRotate {
        src: Value,
        imm: u8,
        right: bool,
        qword: bool,
    },
    EmitEvexTernlog {
        a: Value,
        b: Value,
        c: Value,
        imm: u8,
        qword: bool,
    },
    EmitEvexByteCount {
        op: EvexCmpMaskOp,
        lhs: ZmmOperand,
        rhs: ZmmOperand,
        acc: Value,
        acc_ty: Type,
    },
    EmitEvexByteMask(u32),
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ZmmOperand {
    Quad(u32),
    BroadcastConst(u128),
    BroadcastVal(Value),
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ZmmKind {
    Load64 {
        addr: Value,
        offset: i32,
        fp: bool,
    },
    Binary {
        op: EvexPackedOp,
        lhs: ZmmOperand,
        rhs: ZmmOperand,
        folded_load: Option<(Value, i32)>,
    },
    ShiftImm {
        op: VexShiftImmOp,
        src: ZmmOperand,
        imm: u8,
    },
    RotateImm {
        right: bool,
        qword: bool,
        src: ZmmOperand,
        imm: u8,
    },
    ShuffleImm {
        op: VexShuffleImmOp,
        src: ZmmOperand,
        imm: u8,
    },
    Fma {
        precision: crate::regs::Precision,
        a: ZmmOperand,
        b: ZmmOperand,
        c: ZmmOperand,
        folded_load: Option<(Value, i32)>,
    },
    Ternlog {
        qword: bool,
        a: ZmmOperand,
        b: ZmmOperand,
        c: ZmmOperand,
        imm: u8,
    },
    BlockParam {
        vreg: VReg,
    },
}

#[derive(Clone, Debug)]
pub enum EvexMaskExpr {
    CmpEq {
        lhs: ZmmOperand,
        rhs: ZmmOperand,
    },
    CmpEqMem {
        lhs: ZmmOperand,
        addr: Value,
        offset: i32,
    },
    CmpImm {
        unsigned: bool,
        lhs: ZmmOperand,
        rhs: ZmmOperand,
        imm: u8,
    },
    CmpImmMem {
        unsigned: bool,
        lhs: ZmmOperand,
        addr: Value,
        offset: i32,
        imm: u8,
    },
    Or(Box<EvexMaskExpr>, Box<EvexMaskExpr>),
    And(Box<EvexMaskExpr>, Box<EvexMaskExpr>),
    Not(Box<EvexMaskExpr>),
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct ZmmQuad {
    pub lo_pair: u32,
    pub hi_pair: u32,
    pub kind: ZmmKind,
    pub reg: Option<VReg>,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct I64PairParam {
    pub p0_idx: u32,
    pub p1_idx: u32,
    pub vec_val: Value,
    pub vreg: VReg,
    pub hi_lane: bool,
    pub merged_into_v256: bool,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct V128PairParam {
    pub p0_idx: u32,
    pub pair_idx: u32,
    pub vreg: VReg,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum I64EdgeSource {
    ScalarVec(Value),
    HiLanePair(u32),
    HiLaneConst(Value),
    YmmOperand(PairOperand),
    ZmmOperand(ZmmOperand),
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct EdgeArgEntry {
    pub call_id: u32,
    pub param_idx: u32,
    pub src: I64EdgeSource,
}

#[derive(Default)]
pub struct Avx2Plan {
    pub active: bool,
    pub pairs: Vec<YmmPair>,
    pub pair_lookup: PairLookupTable,
    pub value_pair: Vec<(u32, u8)>,
    pub value_hi_lane_param: Vec<u32>,
    pub inst_action: Vec<InstAction>,
    pub block_skip: Vec<bool>,
    pub i64_pair_params: Vec<I64PairParam>,
    pub i64_pair_ranges: Vec<(u32, u32)>,
    pub v128_pair_params: Vec<V128PairParam>,
    pub v128_pair_ranges: Vec<(u32, u32)>,
    pub param_skip: Vec<bool>,
    pub param_skip_ranges: Vec<(u32, u32)>,
    pub edge_entries: Vec<EdgeArgEntry>,
    inst_block: Vec<u32>,
    inst_pos: Vec<u32>,
    incoming_counts: Vec<u32>,
    incoming_starts: Vec<u32>,
    incoming_calls: Vec<BlockCall>,
    used_param: Vec<bool>,
    edge_vecs: Vec<(BlockCall, Inst, Inst, Value)>,
    extract_edge_uses: Vec<u32>,
    extract_insts: Vec<Inst>,
    broadcast_needed: Vec<Value>,
    pair_uses: Vec<u32>,
    scalar_uses: Vec<u32>,
    non_assemble_uses: Vec<u32>,
    bcast_mark: Vec<u32>,
    bcast_epoch: u32,
    bcast_user_count: Vec<u32>,
    bcast_order: Vec<(u32, Value, Inst)>,
    pub defer_pair_start: Vec<u32>,
    pub defer_pair_list: Vec<u32>,
    pub hi_extract_start: Vec<u32>,
    pub hi_extract_pairs: Vec<u32>,
    const_bcasts: Vec<(u32, u128, u32)>,
    bcast_still_used: Vec<bool>,
    pub quads: Vec<ZmmQuad>,
    pub zmm_const_cache: Vec<(u32, u128, VReg)>,
    pub evex_masks: Vec<EvexMaskExpr>,
}

impl Avx2Plan {
    pub fn clear(&mut self) {
        self.active = false;
        self.pairs.clear();
        self.pair_lookup.reset();
        self.value_pair.clear();
        self.value_hi_lane_param.clear();
        self.inst_action.clear();
        self.block_skip.clear();
        self.i64_pair_params.clear();
        self.i64_pair_ranges.clear();
        self.v128_pair_params.clear();
        self.v128_pair_ranges.clear();
        self.param_skip.clear();
        self.param_skip_ranges.clear();
        self.edge_entries.clear();
        self.defer_pair_start.clear();
        self.defer_pair_list.clear();
        self.hi_extract_start.clear();
        self.hi_extract_pairs.clear();
        self.const_bcasts.clear();
        self.bcast_still_used.clear();
        self.quads.clear();
        self.zmm_const_cache.clear();
        self.evex_masks.clear();
    }

    pub fn block_has_prefix(&self, block: Block) -> bool {
        if !self.active {
            return false;
        }
        let bi = block.index();
        (!self.defer_pair_start.is_empty() && self.defer_pair_start[bi] < self.defer_pair_start[bi + 1])
            || (!self.hi_extract_start.is_empty() && self.hi_extract_start[bi] < self.hi_extract_start[bi + 1])
    }

    pub fn is_block_skipped(&self, block: Block) -> bool {
        self.active && self.block_skip.get(block.index()).copied().unwrap_or(false)
    }

    #[inline]
    pub fn lookup_pair(&self, lo: Value, hi: Value) -> Option<u32> {
        self.pair_lookup.get((lo.0, hi.0))
    }

    #[inline]
    fn find_edge_entry(&self, call_id: u32, param_idx: u32) -> Option<I64EdgeSource> {
        for e in &self.edge_entries {
            if e.call_id == call_id && e.param_idx == param_idx {
                return Some(e.src);
            }
        }
        None
    }

    fn bump_bcast_epoch(&mut self, num_values: usize) -> u32 {
        if self.bcast_mark.len() < num_values {
            self.bcast_mark.resize(num_values, 0);
        }
        if self.bcast_user_count.len() < num_values {
            self.bcast_user_count.resize(num_values, 0);
        }
        self.bcast_epoch = self.bcast_epoch.wrapping_add(1);
        if self.bcast_epoch == 0 {
            self.bcast_mark.fill(0);
            self.bcast_epoch = 1;
        }
        self.bcast_epoch
    }
}

fn has_memory_effect(data: &InstData) -> bool {
    match *data {
        InstData::Load { flags, .. } => flags.volatile,
        InstData::Store { .. }
        | InstData::Call { .. }
        | InstData::TailCall { .. }
        | InstData::Invoke { .. }
        | InstData::Memcpy { .. }
        | InstData::Memmove { .. }
        | InstData::Memset { .. }
        | InstData::AtomicLoad { .. }
        | InstData::AtomicStore { .. }
        | InstData::AtomicRmw { .. }
        | InstData::AtomicCas { .. }
        | InstData::Fence { .. } => true,
        _ => false,
    }
}

fn is_pure_x86_call(module: &nanorust_ir::Module, data: &InstData) -> bool {
    if let InstData::Call {
        callee: nanorust_ir::Callee::Direct(func),
        ..
    } = *data
    {
        let name = module.func(func).name.as_str();
        return matches!(
            name,
            "__nanorust_x86_pmaddubsw" | "__nanorust_x86_vptestz256" | "__nanorust_x86_vptestc256" | "__nanorust_x86_vptestnzc256"
        );
    }
    false
}

fn has_mem_barrier(module: &nanorust_ir::Module, data: &InstData) -> bool {
    has_memory_effect(data) && !is_pure_x86_call(module, data)
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum MemRoot {
    Slot(u32),
    Data(u32),
    EntryParam(u32),
}

fn mem_root_of(body: &nanorust_ir::Body, mut cur: Value) -> Option<MemRoot> {
    for _ in 0..8 {
        cur = body.resolve(cur);
        match body.values[cur.index()].def {
            ValueDef::Param(pblk, idx) if pblk == body.entry() => return Some(MemRoot::EntryParam(idx)),
            ValueDef::Result(inst, 0) => match body.insts[inst.index()] {
                InstData::StackAddr { slot, .. } => return Some(MemRoot::Slot(slot.0)),
                InstData::DataAddr { data, .. } => return Some(MemRoot::Data(data.0)),
                InstData::Binary {
                    op: BinaryOp::Iadd | BinaryOp::Isub,
                    args: [a, b],
                } => {
                    if body.value_type(a) == Type::Ptr {
                        cur = a;
                        continue;
                    }
                    if body.value_type(b) == Type::Ptr {
                        cur = b;
                        continue;
                    }
                    return None;
                }
                _ => return None,
            },
            _ => return None,
        }
    }
    None
}

fn mem_roots_disjoint(body: &nanorust_ir::Body, a: Value, b: Value) -> bool {
    match (mem_root_of(body, a), mem_root_of(body, b)) {
        (Some(MemRoot::Slot(s1)), Some(MemRoot::Slot(s2))) => s1 != s2,
        (Some(MemRoot::Slot(_)), Some(MemRoot::EntryParam(_) | MemRoot::Data(_)))
        | (Some(MemRoot::EntryParam(_) | MemRoot::Data(_)), Some(MemRoot::Slot(_))) => true,
        _ => false,
    }
}

fn mem_ranges_disjoint(body: &nanorust_ir::Body, a_canon: Value, a_off: i64, a_len: i64, b_canon: Value, b_off: i64, b_len: i64) -> bool {
    let a = body.resolve(a_canon);
    let b = body.resolve(b_canon);
    if a == b {
        return a_off.checked_add(a_len).is_some_and(|e| e <= b_off) || b_off.checked_add(b_len).is_some_and(|e| e <= a_off);
    }
    mem_roots_disjoint(body, a, b)
}

fn map_vector_op(op: VectorOp, lanes: Lanes) -> Option<(VexPackedOp, bool)> {
    use VexPackedOp as V;
    match (op, lanes) {
        (VectorOp::And, _) => Some((V::Vpand, true)),
        (VectorOp::Or, _) => Some((V::Vpor, true)),
        (VectorOp::Xor, _) => Some((V::Vpxor, true)),
        (VectorOp::AndNot, _) => Some((V::Vpandn, false)),
        (VectorOp::Add, Lanes::I8x16) => Some((V::Vpaddb, true)),
        (VectorOp::Add, Lanes::I16x8) => Some((V::Vpaddw, true)),
        (VectorOp::Add, Lanes::I32x4) => Some((V::Vpaddd, true)),
        (VectorOp::Add, Lanes::I64x2) => Some((V::Vpaddq, true)),
        (VectorOp::Add, Lanes::F32x4) => Some((V::Vaddps, true)),
        (VectorOp::Add, Lanes::F64x2) => Some((V::Vaddpd, true)),
        (VectorOp::Sub, Lanes::I8x16) => Some((V::Vpsubb, false)),
        (VectorOp::Sub, Lanes::I16x8) => Some((V::Vpsubw, false)),
        (VectorOp::Sub, Lanes::I32x4) => Some((V::Vpsubd, false)),
        (VectorOp::Sub, Lanes::I64x2) => Some((V::Vpsubq, false)),
        (VectorOp::Sub, Lanes::F32x4) => Some((V::Vsubps, false)),
        (VectorOp::Sub, Lanes::F64x2) => Some((V::Vsubpd, false)),
        (VectorOp::Mul, Lanes::I16x8) => Some((V::Vpmullw, true)),
        (VectorOp::Mul, Lanes::I32x4) => Some((V::Vpmulld, true)),
        (VectorOp::Mul, Lanes::F32x4) => Some((V::Vmulps, true)),
        (VectorOp::Mul, Lanes::F64x2) => Some((V::Vmulpd, true)),
        (VectorOp::Div, Lanes::F32x4) => Some((V::Vdivps, false)),
        (VectorOp::Div, Lanes::F64x2) => Some((V::Vdivpd, false)),
        (VectorOp::FMin, Lanes::F32x4) => Some((V::Vminps, false)),
        (VectorOp::FMin, Lanes::F64x2) => Some((V::Vminpd, false)),
        (VectorOp::FMax, Lanes::F32x4) => Some((V::Vmaxps, false)),
        (VectorOp::FMax, Lanes::F64x2) => Some((V::Vmaxpd, false)),
        (VectorOp::CmpEq, Lanes::I8x16) => Some((V::Vpcmpeqb, true)),
        (VectorOp::CmpEq, Lanes::I16x8) => Some((V::Vpcmpeqw, true)),
        (VectorOp::CmpEq, Lanes::I32x4) => Some((V::Vpcmpeqd, true)),
        (VectorOp::CmpEq, Lanes::I64x2) => Some((V::Vpcmpeqq, true)),
        (VectorOp::CmpGtS, Lanes::I8x16) => Some((V::Vpcmpgtb, false)),
        (VectorOp::CmpGtS, Lanes::I16x8) => Some((V::Vpcmpgtw, false)),
        (VectorOp::CmpGtS, Lanes::I32x4) => Some((V::Vpcmpgtd, false)),
        (VectorOp::CmpGtS, Lanes::I64x2) => Some((V::Vpcmpgtq, false)),
        (VectorOp::MinS, Lanes::I8x16) => Some((V::Vpminsb, true)),
        (VectorOp::MaxS, Lanes::I8x16) => Some((V::Vpmaxsb, true)),
        (VectorOp::MinU, Lanes::I8x16) => Some((V::Vpminub, true)),
        (VectorOp::MaxU, Lanes::I8x16) => Some((V::Vpmaxub, true)),
        (VectorOp::MinS, Lanes::I16x8) => Some((V::Vpminsw, true)),
        (VectorOp::MaxS, Lanes::I16x8) => Some((V::Vpmaxsw, true)),
        (VectorOp::MinU, Lanes::I16x8) => Some((V::Vpminuw, true)),
        (VectorOp::MaxU, Lanes::I16x8) => Some((V::Vpmaxuw, true)),
        (VectorOp::MinS, Lanes::I32x4) => Some((V::Vpminsd, true)),
        (VectorOp::MaxS, Lanes::I32x4) => Some((V::Vpmaxsd, true)),
        (VectorOp::MinU, Lanes::I32x4) => Some((V::Vpminud, true)),
        (VectorOp::MaxU, Lanes::I32x4) => Some((V::Vpmaxud, true)),
        (VectorOp::AvgU, Lanes::I8x16) => Some((V::Vpavgb, true)),
        (VectorOp::AvgU, Lanes::I16x8) => Some((V::Vpavgw, true)),
        (VectorOp::AddSatS, Lanes::I8x16) => Some((V::Vpaddsb, true)),
        (VectorOp::AddSatS, Lanes::I16x8) => Some((V::Vpaddsw, true)),
        (VectorOp::AddSatU, Lanes::I8x16) => Some((V::Vpaddusb, true)),
        (VectorOp::AddSatU, Lanes::I16x8) => Some((V::Vpaddusw, true)),
        (VectorOp::SubSatS, Lanes::I8x16) => Some((V::Vpsubsb, false)),
        (VectorOp::SubSatS, Lanes::I16x8) => Some((V::Vpsubsw, false)),
        (VectorOp::SubSatU, Lanes::I8x16) => Some((V::Vpsubusb, false)),
        (VectorOp::SubSatU, Lanes::I16x8) => Some((V::Vpsubusw, false)),
        (VectorOp::MulHiS, Lanes::I16x8) => Some((V::Vpmulhw, true)),
        (VectorOp::MulHiU, Lanes::I16x8) => Some((V::Vpmulhuw, true)),
        (VectorOp::PackS, Lanes::I16x8) => Some((V::Vpacksswb, false)),
        (VectorOp::PackS, Lanes::I32x4) => Some((V::Vpackssdw, false)),
        (VectorOp::PackU, Lanes::I16x8) => Some((V::Vpackuswb, false)),
        (VectorOp::PackU, Lanes::I32x4) => Some((V::Vpackusdw, false)),
        (VectorOp::UnpackLo, Lanes::I8x16) => Some((V::Vpunpcklbw, false)),
        (VectorOp::UnpackLo, Lanes::I16x8) => Some((V::Vpunpcklwd, false)),
        (VectorOp::UnpackLo, Lanes::I32x4 | Lanes::F32x4) => Some((V::Vpunpckldq, false)),
        (VectorOp::UnpackLo, Lanes::I64x2 | Lanes::F64x2) => Some((V::Vpunpcklqdq, false)),
        (VectorOp::UnpackHi, Lanes::I8x16) => Some((V::Vpunpckhbw, false)),
        (VectorOp::UnpackHi, Lanes::I16x8) => Some((V::Vpunpckhwd, false)),
        (VectorOp::UnpackHi, Lanes::I32x4 | Lanes::F32x4) => Some((V::Vpunpckhdq, false)),
        (VectorOp::UnpackHi, Lanes::I64x2 | Lanes::F64x2) => Some((V::Vpunpckhqdq, false)),
        _ => None,
    }
}

fn map_shift_imm_op(op: VectorShiftOp, lanes: Lanes) -> Option<VexShiftImmOp> {
    match (op, lanes) {
        (VectorShiftOp::Shl, Lanes::I16x8) => Some(VexShiftImmOp::Vpsllw),
        (VectorShiftOp::Shl, Lanes::I32x4) => Some(VexShiftImmOp::Vpslld),
        (VectorShiftOp::Shl, Lanes::I64x2) => Some(VexShiftImmOp::Vpsllq),
        (VectorShiftOp::ShrU, Lanes::I16x8) => Some(VexShiftImmOp::Vpsrlw),
        (VectorShiftOp::ShrU, Lanes::I32x4) => Some(VexShiftImmOp::Vpsrld),
        (VectorShiftOp::ShrU, Lanes::I64x2) => Some(VexShiftImmOp::Vpsrlq),
        (VectorShiftOp::ShrS, Lanes::I16x8) => Some(VexShiftImmOp::Vpsraw),
        (VectorShiftOp::ShrS, Lanes::I32x4) => Some(VexShiftImmOp::Vpsrad),
        _ => None,
    }
}

fn map_shift_reg_op(op: VectorShiftOp, lanes: Lanes) -> Option<VexPackedOp> {
    match (op, lanes) {
        (VectorShiftOp::Shl, Lanes::I16x8) => Some(VexPackedOp::Vpsllw),
        (VectorShiftOp::Shl, Lanes::I32x4) => Some(VexPackedOp::Vpslld),
        (VectorShiftOp::Shl, Lanes::I64x2) => Some(VexPackedOp::Vpsllq),
        (VectorShiftOp::ShrU, Lanes::I16x8) => Some(VexPackedOp::Vpsrlw),
        (VectorShiftOp::ShrU, Lanes::I32x4) => Some(VexPackedOp::Vpsrld),
        (VectorShiftOp::ShrU, Lanes::I64x2) => Some(VexPackedOp::Vpsrlq),
        (VectorShiftOp::ShrS, Lanes::I16x8) => Some(VexPackedOp::Vpsraw),
        (VectorShiftOp::ShrS, Lanes::I32x4) => Some(VexPackedOp::Vpsrad),
        _ => None,
    }
}

fn movemask_op(lanes: Lanes) -> Option<(MovmskOp, u32)> {
    match lanes {
        Lanes::I8x16 => Some((MovmskOp::Pmovmskb, 16)),
        Lanes::F32x4 => Some((MovmskOp::Movmskps, 4)),
        Lanes::F64x2 => Some((MovmskOp::Movmskpd, 2)),
        _ => None,
    }
}

#[derive(Clone, Copy)]
enum ShufflePlan {
    Palignr { first_is_b: bool, imm: u8 },
    Psrldq { from_b: bool, imm: u8 },
    Pslldq { from_b: bool, imm: u8 },
    Pshufd { from_b: bool, imm: u8 },
    Pshuflw { from_b: bool, imm: u8 },
    Pshufhw { from_b: bool, imm: u8 },
    Unpack { op: VexPackedOp, swap: bool },
    Pblendw { imm: u8 },
    Pshufb { from_b: bool, mask: u128 },
}

fn decode_qword_lanes_from_pair(bytes: &[u8; 16], a: Value, b: Value, p_lo: Value, p_hi: Value) -> Option<(u8, u8)> {
    let mut qs = [0u8; 2];
    for (qi, qslot) in qs.iter_mut().enumerate() {
        let first = bytes[qi * 8];
        let (src_val, local) = if first < 16 { (a, first) } else { (b, first - 16) };
        if local != 0 && local != 8 {
            return None;
        }
        let base_in_pair = if src_val == p_lo {
            0u8
        } else if src_val == p_hi {
            2u8
        } else {
            return None;
        };
        for k in 1..8u8 {
            if bytes[qi * 8 + k as usize] != first + k {
                return None;
            }
        }
        *qslot = base_in_pair + (local / 8);
    }
    Some((qs[0], qs[1]))
}

fn decode_qword_lanes_from_inst(body: &Body, data: InstData, p_lo: Value, p_hi: Value) -> Option<(u8, u8)> {
    match data {
        InstData::Shuffle { args, mask } => {
            let a = body.resolve(args[0]);
            let b = body.resolve(args[1]);
            if (a == p_lo || a == p_hi) && (b == p_lo || b == p_hi) {
                decode_qword_lanes_from_pair(&body.shuffles[mask as usize], a, b, p_lo, p_hi)
            } else {
                None
            }
        }
        InstData::Vector {
            op: op @ (VectorOp::UnpackLo | VectorOp::UnpackHi),
            lanes: Lanes::I64x2 | Lanes::F64x2,
            args,
        } => {
            let a = body.resolve(args[0]);
            let b = body.resolve(args[1]);
            let q_off = if matches!(op, VectorOp::UnpackHi) { 1u8 } else { 0u8 };
            let q0 = if a == p_lo {
                q_off
            } else if a == p_hi {
                2 + q_off
            } else {
                return None;
            };
            let q1 = if b == p_lo {
                q_off
            } else if b == p_hi {
                2 + q_off
            } else {
                return None;
            };
            Some((q0, q1))
        }
        _ => None,
    }
}

fn classify_shuffle(bytes: &[u8; 16], a_is_zero: bool, b_is_zero: bool) -> Option<ShufflePlan> {
    let all_a = bytes.iter().all(|&s| s < 16);
    let all_b = bytes.iter().all(|&s| s >= 16);
    if all_a || all_b {
        let base = if all_a { 0u8 } else { 16u8 };
        let from_b = all_b;
        let mut dwords_ok = true;
        let mut imm = 0u8;
        for lane in 0..4usize {
            let start = bytes[lane * 4] - base;
            if start % 4 != 0
                || bytes[lane * 4 + 1] - base != start + 1
                || bytes[lane * 4 + 2] - base != start + 2
                || bytes[lane * 4 + 3] - base != start + 3
            {
                dwords_ok = false;
                break;
            }
            imm |= (start / 4) << (lane * 2);
        }
        if dwords_ok {
            return Some(ShufflePlan::Pshufd { from_b, imm });
        }
        let hi_id = (8..16usize).all(|i| bytes[i] - base == i as u8);
        if hi_id {
            let mut lw_ok = true;
            let mut lw_imm = 0u8;
            for lane in 0..4usize {
                let s0 = bytes[lane * 2] - base;
                let s1 = bytes[lane * 2 + 1] - base;
                if s0 >= 8 || s0 % 2 != 0 || s1 != s0 + 1 {
                    lw_ok = false;
                    break;
                }
                lw_imm |= (s0 / 2) << (lane * 2);
            }
            if lw_ok {
                return Some(ShufflePlan::Pshuflw { from_b, imm: lw_imm });
            }
        }
        let lo_id = (0..8usize).all(|i| bytes[i] - base == i as u8);
        if lo_id {
            let mut hw_ok = true;
            let mut hw_imm = 0u8;
            for lane in 0..4usize {
                let s0 = bytes[8 + lane * 2] - base;
                let s1 = bytes[8 + lane * 2 + 1] - base;
                if s0 < 8 || s0 % 2 != 0 || s1 != s0 + 1 {
                    hw_ok = false;
                    break;
                }
                hw_imm |= ((s0 - 8) / 2) << (lane * 2);
            }
            if hw_ok {
                return Some(ShufflePlan::Pshufhw { from_b, imm: hw_imm });
            }
        }
        let mut mask_bytes = [0u8; 16];
        for i in 0..16 {
            mask_bytes[i] = bytes[i] - base;
        }
        return Some(ShufflePlan::Pshufb {
            from_b,
            mask: u128::from_le_bytes(mask_bytes),
        });
    }
    if b_is_zero {
        let k = bytes[0];
        if k > 0
            && k < 16
            && (0..16usize).all(|i| {
                if i < (16 - k as usize) {
                    bytes[i] == k + i as u8
                } else {
                    bytes[i] >= 16
                }
            })
        {
            return Some(ShufflePlan::Psrldq { from_b: false, imm: k });
        }
        let mut zeros = 0usize;
        while zeros < 16 && bytes[zeros] >= 16 {
            zeros += 1;
        }
        if zeros > 0 && zeros < 16 && (zeros..16).all(|i| bytes[i] == (i - zeros) as u8) {
            return Some(ShufflePlan::Pslldq {
                from_b: false,
                imm: zeros as u8,
            });
        }
    }
    if a_is_zero {
        let k = bytes[0].saturating_sub(16);
        if bytes[0] >= 16
            && k > 0
            && k < 16
            && (0..16usize).all(|i| {
                if i < (16 - k as usize) {
                    bytes[i] == 16 + k + i as u8
                } else {
                    bytes[i] < 16
                }
            })
        {
            return Some(ShufflePlan::Psrldq { from_b: true, imm: k });
        }
        let mut zeros = 0usize;
        while zeros < 16 && bytes[zeros] < 16 {
            zeros += 1;
        }
        if zeros > 0 && zeros < 16 && (zeros..16).all(|i| bytes[i] == 16 + (i - zeros) as u8) {
            return Some(ShufflePlan::Pslldq {
                from_b: true,
                imm: zeros as u8,
            });
        }
    }
    if bytes == &[0, 16, 1, 17, 2, 18, 3, 19, 4, 20, 5, 21, 6, 22, 7, 23] {
        return Some(ShufflePlan::Unpack {
            op: VexPackedOp::Vpunpcklbw,
            swap: false,
        });
    }
    if bytes == &[16, 0, 17, 1, 18, 2, 19, 3, 20, 4, 21, 5, 22, 6, 23, 7] {
        return Some(ShufflePlan::Unpack {
            op: VexPackedOp::Vpunpcklbw,
            swap: true,
        });
    }
    if bytes == &[8, 24, 9, 25, 10, 26, 11, 27, 12, 28, 13, 29, 14, 30, 15, 31] {
        return Some(ShufflePlan::Unpack {
            op: VexPackedOp::Vpunpckhbw,
            swap: false,
        });
    }
    if bytes == &[24, 8, 25, 9, 26, 10, 27, 11, 28, 12, 29, 13, 30, 14, 31, 15] {
        return Some(ShufflePlan::Unpack {
            op: VexPackedOp::Vpunpckhbw,
            swap: true,
        });
    }
    if bytes == &[0, 1, 16, 17, 2, 3, 18, 19, 4, 5, 20, 21, 6, 7, 22, 23] {
        return Some(ShufflePlan::Unpack {
            op: VexPackedOp::Vpunpcklwd,
            swap: false,
        });
    }
    if bytes == &[16, 17, 0, 1, 18, 19, 2, 3, 20, 21, 4, 5, 22, 23, 6, 7] {
        return Some(ShufflePlan::Unpack {
            op: VexPackedOp::Vpunpcklwd,
            swap: true,
        });
    }
    if bytes == &[8, 9, 24, 25, 10, 11, 26, 27, 12, 13, 28, 29, 14, 15, 30, 31] {
        return Some(ShufflePlan::Unpack {
            op: VexPackedOp::Vpunpckhwd,
            swap: false,
        });
    }
    if bytes == &[24, 25, 8, 9, 26, 27, 10, 11, 28, 29, 12, 13, 30, 31, 14, 15] {
        return Some(ShufflePlan::Unpack {
            op: VexPackedOp::Vpunpckhwd,
            swap: true,
        });
    }
    if bytes == &[0, 1, 2, 3, 16, 17, 18, 19, 4, 5, 6, 7, 20, 21, 22, 23] {
        return Some(ShufflePlan::Unpack {
            op: VexPackedOp::Vpunpckldq,
            swap: false,
        });
    }
    if bytes == &[16, 17, 18, 19, 0, 1, 2, 3, 20, 21, 22, 23, 4, 5, 6, 7] {
        return Some(ShufflePlan::Unpack {
            op: VexPackedOp::Vpunpckldq,
            swap: true,
        });
    }
    if bytes == &[8, 9, 10, 11, 24, 25, 26, 27, 12, 13, 14, 15, 28, 29, 30, 31] {
        return Some(ShufflePlan::Unpack {
            op: VexPackedOp::Vpunpckhdq,
            swap: false,
        });
    }
    if bytes == &[24, 25, 26, 27, 8, 9, 10, 11, 28, 29, 30, 31, 12, 13, 14, 15] {
        return Some(ShufflePlan::Unpack {
            op: VexPackedOp::Vpunpckhdq,
            swap: true,
        });
    }
    if bytes == &[0, 1, 2, 3, 4, 5, 6, 7, 16, 17, 18, 19, 20, 21, 22, 23] {
        return Some(ShufflePlan::Unpack {
            op: VexPackedOp::Vpunpcklqdq,
            swap: false,
        });
    }
    if bytes == &[16, 17, 18, 19, 20, 21, 22, 23, 0, 1, 2, 3, 4, 5, 6, 7] {
        return Some(ShufflePlan::Unpack {
            op: VexPackedOp::Vpunpcklqdq,
            swap: true,
        });
    }
    if bytes == &[8, 9, 10, 11, 12, 13, 14, 15, 24, 25, 26, 27, 28, 29, 30, 31] {
        return Some(ShufflePlan::Unpack {
            op: VexPackedOp::Vpunpckhqdq,
            swap: false,
        });
    }
    if bytes == &[24, 25, 26, 27, 28, 29, 30, 31, 8, 9, 10, 11, 12, 13, 14, 15] {
        return Some(ShufflePlan::Unpack {
            op: VexPackedOp::Vpunpckhqdq,
            swap: true,
        });
    }
    let start = bytes[0];
    if start > 0 && start < 16 && bytes.iter().enumerate().all(|(i, &s)| s == start + i as u8) {
        return Some(ShufflePlan::Palignr {
            first_is_b: true,
            imm: start,
        });
    }
    if start > 16
        && start < 32
        && bytes.iter().enumerate().all(|(i, &s)| {
            let off = (start - 16) + i as u8;
            s == if off < 16 { 16 + off } else { off - 16 }
        })
    {
        return Some(ShufflePlan::Palignr {
            first_is_b: false,
            imm: start - 16,
        });
    }
    let mut blend_mask = 0u8;
    let mut words_ok = true;
    for word in 0..8usize {
        let lo = bytes[word * 2];
        let hi = bytes[word * 2 + 1];
        if lo == (word * 2) as u8 && hi == (word * 2 + 1) as u8 {
            continue;
        }
        if lo == 16 + (word * 2) as u8 && hi == 16 + (word * 2 + 1) as u8 {
            blend_mask |= 1 << word;
            continue;
        }
        words_ok = false;
        break;
    }
    if words_ok {
        return Some(ShufflePlan::Pblendw { imm: blend_mask });
    }
    None
}

fn load_pair_info(kind: PairKind) -> Option<(Value, i32, Inst)> {
    match kind {
        PairKind::Load32 { addr, offset, lo_inst, .. } => Some((addr, offset, lo_inst)),
        PairKind::Load32I64x4 { addr, offset, emit_at } => Some((addr, offset, emit_at)),
        _ => None,
    }
}

impl Lower<'_> {
    fn const_v128_of(&self, v: Value, depth: u32) -> Option<u128> {
        if depth >= CONST_EVAL_DEPTH_MAX {
            return None;
        }
        let v = self.body.resolve(v);
        match self.defining(v) {
            Some(InstData::Iconst { ty: Type::V128, imm }) => Some(*imm),
            Some(InstData::Splat { lanes, arg }) => {
                let c = self.const_of(*arg)?;
                Some(Self::avx2_lane_pattern(*lanes, c))
            }
            Some(InstData::InsertLane { lanes, lane, args }) => {
                let base = self.const_v128_of(args[0], depth + 1)?;
                let c = self.const_of(args[1])?;
                Some(lanes.set(base, u32::from(*lane), c))
            }
            _ => None,
        }
    }

    fn const_shift_count_of(&self, v: Value, depth: u32) -> Option<u128> {
        if depth >= CONST_EVAL_DEPTH_MAX {
            return None;
        }
        let v = self.body.resolve(v);
        if let Some(c) = self.const_of(v) {
            return Some(c);
        }
        match self.defining(v) {
            Some(InstData::ExtractLane { lanes, lane, arg }) => {
                let bits = self.const_v128_of(*arg, depth + 1)?;
                Some(lanes.get(bits, u32::from(*lane)))
            }
            Some(InstData::Binary { op: BinaryOp::Band, args }) => {
                let a = self.const_shift_count_of(args[0], depth + 1)?;
                let b = self.const_shift_count_of(args[1], depth + 1)?;
                Some(a & b)
            }
            _ => None,
        }
    }

    fn is_zero_v128(&self, v: Value) -> bool {
        self.const_v128_of(v, 0) == Some(0)
    }

    fn is_all_ones_v128(&self, v: Value) -> bool {
        self.const_v128_of(v, 0) == Some(u128::MAX)
    }

    fn canonical_base_offset(&self, addr: Value, offset: i32) -> (Value, i64) {
        let addr = self.body.resolve(addr);
        if let Some(InstData::Binary { op: BinaryOp::Iadd, args }) = self.defining(addr) {
            if let Some(c) = self.imm32_of(args[1]) {
                return (self.body.resolve(args[0]), i64::from(offset) + i64::from(c));
            }
            if let Some(c) = self.imm32_of(args[0]) {
                return (self.body.resolve(args[1]), i64::from(offset) + i64::from(c));
            }
        }
        (addr, i64::from(offset))
    }

    fn value_depends_on_1step(&self, v: Value, target: Value) -> bool {
        let v = self.body.resolve(v);
        let target = self.body.resolve(target);
        if v == target {
            return true;
        }
        let ValueDef::Result(inst, _) = self.body.values[v.index()].def else {
            return false;
        };
        let mut found = false;
        self.body.for_each_arg(inst, |arg| {
            if self.body.resolve(arg) == target {
                found = true;
            }
        });
        found
    }

    fn skip_const_v128_chain(&self, v: Value, inst_action: &mut [InstAction], depth: u32) {
        if depth >= CONST_EVAL_DEPTH_MAX {
            return;
        }
        let v = self.body.resolve(v);
        if let ValueDef::Result(def_inst, 0) = self.body.values[v.index()].def
            && let InstData::InsertLane { args, .. } = self.body.insts[def_inst.index()]
        {
            let prev = self.body.resolve(args[0]);
            if self.s.use_counts[prev.index()] == 1
                && let ValueDef::Result(prev_inst, 0) = self.body.values[prev.index()].def
                && inst_action[prev_inst.index()] == InstAction::Normal
            {
                inst_action[prev_inst.index()] = InstAction::Skip;
                self.skip_const_v128_chain(prev, inst_action, depth + 1);
            }
        }
    }

    fn skip_dead_shift_count_chain(&self, v: Value, folded_uses: u32, inst_action: &mut [InstAction], depth: u32) {
        if depth >= CONST_EVAL_DEPTH_MAX {
            return;
        }
        let v = self.body.resolve(v);
        if self.s.use_counts[v.index()] != folded_uses {
            return;
        }
        let ValueDef::Result(def_inst, 0) = self.body.values[v.index()].def else {
            return;
        };
        if inst_action[def_inst.index()] != InstAction::Normal {
            return;
        }
        match self.body.insts[def_inst.index()] {
            InstData::Binary { op: BinaryOp::Band, args } => {
                inst_action[def_inst.index()] = InstAction::Skip;
                self.skip_dead_shift_count_chain(args[0], 1, inst_action, depth + 1);
                self.skip_dead_shift_count_chain(args[1], 1, inst_action, depth + 1);
            }
            InstData::ExtractLane { arg, .. } => {
                inst_action[def_inst.index()] = InstAction::Skip;
                self.skip_dead_shift_count_chain(arg, 1, inst_action, depth + 1);
            }
            InstData::Iconst { ty: Type::V128, .. } => {
                inst_action[def_inst.index()] = InstAction::Skip;
            }
            _ => {}
        }
    }

    fn decode_i64x2_build(&self, inst: Inst) -> Option<(Inst, Value, Value)> {
        let InstData::InsertLane {
            lanes: Lanes::I64x2,
            lane: 1,
            args,
        } = self.body.insts[inst.index()]
        else {
            return None;
        };
        let splat_val = self.body.resolve(args[0]);
        let hi_val = self.body.resolve(args[1]);
        let ValueDef::Result(splat_inst, 0) = self.body.values[splat_val.index()].def else {
            return None;
        };
        let InstData::Splat {
            lanes: Lanes::I64x2,
            arg: lo_arg,
        } = self.body.insts[splat_inst.index()]
        else {
            return None;
        };
        Some((splat_inst, self.body.resolve(lo_arg), hi_val))
    }

    fn decode_load_i64(&self, val: Value) -> Option<(Inst, Value, i32)> {
        let val = self.body.resolve(val);
        let ValueDef::Result(inst, 0) = self.body.values[val.index()].def else {
            return None;
        };
        let InstData::Load {
            ty: Type::I64,
            flags: MemFlags { volatile: false, .. },
            offset,
            addr,
        } = self.body.insts[inst.index()]
        else {
            return None;
        };
        Some((inst, self.body.resolve(addr), offset))
    }

    fn decode_extract_i64(&self, val: Value, want_lane: u8) -> Option<(Inst, Value)> {
        let val = self.body.resolve(val);
        let ValueDef::Result(inst, 0) = self.body.values[val.index()].def else {
            return None;
        };
        let InstData::ExtractLane {
            lanes: Lanes::I64x2,
            lane,
            arg,
        } = self.body.insts[inst.index()]
        else {
            return None;
        };
        if lane != want_lane {
            return None;
        }
        Some((inst, self.body.resolve(arg)))
    }

    pub fn build_avx2_plan(&mut self) {
        self.s.avx2.clear();
        if (self.features & features::AVX2) != features::AVX2 {
            return;
        }
        let body = self.body;
        let has_v128 = body.values.iter().any(|v| v.ty == Type::V128);
        if !has_v128 {
            return;
        }

        let num_values = body.values.len();
        let num_insts = body.insts.len();
        let num_blocks = body.blocks.len();

        let mut plan = std::mem::take(&mut self.s.avx2);
        plan.inst_block.clear();
        plan.inst_block.resize(num_insts, u32::MAX);
        plan.inst_pos.clear();
        plan.inst_pos.resize(num_insts, 0);
        for &block in &body.layout {
            let bi = block.index() as u32;
            for (pos, &inst) in body.blocks[block.index()].insts.iter().enumerate() {
                plan.inst_block[inst.index()] = bi;
                plan.inst_pos[inst.index()] = pos as u32;
            }
        }

        plan.value_pair.resize(num_values, (PAIR_NONE, 0));
        plan.value_hi_lane_param.resize(num_values, PAIR_NONE);
        plan.inst_action.resize(num_insts, InstAction::Normal);
        plan.block_skip.resize(num_blocks, false);
        plan.i64_pair_ranges.resize(num_blocks, (0, 0));
        plan.v128_pair_ranges.resize(num_blocks, (0, 0));
        plan.param_skip_ranges.resize(num_blocks, (0, 0));

        if !self.fast {
            plan.incoming_counts.clear();
            plan.incoming_counts.resize(num_blocks, 0);
            let mut total_incoming = 0usize;
            for &block in &body.layout {
                if let Some(term) = body.terminator(block) {
                    body.for_each_successor(term, |call| {
                        let target = body.block_call(call).block;
                        plan.incoming_counts[target.index()] += 1;
                        total_incoming += 1;
                    });
                }
            }
            plan.incoming_starts.clear();
            plan.incoming_starts.reserve(num_blocks + 1);
            let mut acc = 0u32;
            for &cnt in &plan.incoming_counts {
                plan.incoming_starts.push(acc);
                acc += cnt;
            }
            plan.incoming_starts.push(acc);
            plan.incoming_calls.clear();
            plan.incoming_calls.resize(total_incoming, BlockCall(0));
            plan.incoming_counts.copy_from_slice(&plan.incoming_starts[..num_blocks]);
            for &block in &body.layout {
                if let Some(term) = body.terminator(block) {
                    body.for_each_successor(term, |call| {
                        let ti = body.block_call(call).block.index();
                        let pos = plan.incoming_counts[ti] as usize;
                        plan.incoming_calls[pos] = call;
                        plan.incoming_counts[ti] += 1;
                    });
                }
            }

            plan.extract_edge_uses.clear();
            plan.extract_edge_uses.resize(num_values, 0);
            plan.extract_insts.clear();

            for &block in &body.layout {
                let bi = block.index();
                let params = body.block_params(block);
                if params.len() < 2 || self.s.incoming[bi] <= 1 {
                    continue;
                }
                let skip_start = plan.param_skip.len() as u32;
                plan.param_skip.resize(skip_start as usize + params.len(), false);
                let pair_start = plan.i64_pair_params.len() as u32;
                plan.used_param.clear();
                plan.used_param.resize(params.len(), false);
                let call_start = plan.incoming_starts[bi] as usize;
                let call_end = plan.incoming_starts[bi + 1] as usize;
                let mut p_idx = 0usize;
                while p_idx + 1 < params.len() {
                    let p0 = body.resolve(params[p_idx]);
                    let p1 = body.resolve(params[p_idx + 1]);
                    if plan.used_param[p_idx]
                        || plan.used_param[p_idx + 1]
                        || body.value_type(p0) != Type::I64
                        || body.value_type(p1) != Type::I64
                        || self.s.use_counts[p0.index()] != 1
                        || self.s.use_counts[p1.index()] != 1
                    {
                        p_idx += 1;
                        continue;
                    }
                    let mut found_build: Option<(Inst, Inst, Value)> = None;
                    for &b_scan in &body.layout {
                        for &inst in &body.blocks[b_scan.index()].insts {
                            if let Some((splat_inst, lo_v, hi_v)) = self.decode_i64x2_build(inst)
                                && lo_v == p0
                                && hi_v == p1
                            {
                                let splat_val = body.inst_results(splat_inst)[0];
                                if self.s.use_counts[splat_val.index()] == 1 {
                                    found_build = Some((splat_inst, inst, body.inst_results(inst)[0]));
                                }
                            }
                        }
                    }
                    let Some((splat_inst, insert_inst, vec_val)) = found_build else {
                        p_idx += 1;
                        continue;
                    };
                    if call_start == call_end {
                        p_idx += 1;
                        continue;
                    }
                    plan.edge_vecs.clear();
                    let mut all_ok = true;
                    for ci in call_start..call_end {
                        let call = plan.incoming_calls[ci];
                        let args = body.block_call_args(call);
                        if p_idx + 1 >= args.len() {
                            all_ok = false;
                            break;
                        }
                        if let (Some((e0_inst, v0)), Some((e1_inst, v1))) =
                            (self.decode_extract_i64(args[p_idx], 0), self.decode_extract_i64(args[p_idx + 1], 1))
                            && v0 == v1
                        {
                            plan.edge_vecs.push((call, e0_inst, e1_inst, v0));
                        } else {
                            all_ok = false;
                            break;
                        }
                    }
                    if !all_ok {
                        p_idx += 1;
                        continue;
                    }
                    let global_slot = plan.i64_pair_params.len() as u32;
                    let vreg = self.s.func.vreg(RegClass::Float);
                    plan.i64_pair_params.push(I64PairParam {
                        p0_idx: p_idx as u32,
                        p1_idx: (p_idx + 1) as u32,
                        vec_val,
                        vreg,
                        hi_lane: false,
                        merged_into_v256: false,
                    });
                    plan.param_skip[skip_start as usize + p_idx + 1] = true;
                    plan.used_param[p_idx] = true;
                    plan.used_param[p_idx + 1] = true;
                    plan.inst_action[splat_inst.index()] = InstAction::Skip;
                    plan.inst_action[insert_inst.index()] = InstAction::EmitI64PairBind { slot_idx: global_slot };
                    for k in 0..plan.edge_vecs.len() {
                        let (call, e0_inst, e1_inst, src_v) = plan.edge_vecs[k];
                        plan.edge_entries.push(EdgeArgEntry {
                            call_id: call.0,
                            param_idx: p_idx as u32,
                            src: I64EdgeSource::ScalarVec(src_v),
                        });
                        let e0_val = body.inst_results(e0_inst)[0];
                        let e1_val = body.inst_results(e1_inst)[0];
                        if plan.extract_edge_uses[e0_val.index()] == 0 {
                            plan.extract_insts.push(e0_inst);
                        }
                        plan.extract_edge_uses[e0_val.index()] += 1;
                        if plan.extract_edge_uses[e1_val.index()] == 0 {
                            plan.extract_insts.push(e1_inst);
                        }
                        plan.extract_edge_uses[e1_val.index()] += 1;
                    }
                    p_idx += 2;
                }
                let pair_len = plan.i64_pair_params.len() as u32 - pair_start;
                if pair_len > 0 {
                    plan.i64_pair_ranges[bi] = (pair_start, pair_len);
                    plan.param_skip_ranges[bi] = (skip_start, params.len() as u32);
                } else {
                    plan.param_skip.truncate(skip_start as usize);
                }
            }

            for i in 0..plan.extract_insts.len() {
                let e_inst = plan.extract_insts[i];
                let ev = body.inst_results(e_inst)[0];
                if plan.extract_edge_uses[ev.index()] == self.s.use_counts[ev.index()] {
                    plan.inst_action[e_inst.index()] = InstAction::Skip;
                }
            }
        }

        plan.broadcast_needed.clear();
        let register_pair = |plan: &mut Avx2Plan, lo: Value, hi: Value, kind: PairKind| -> u32 {
            let lo = body.resolve(lo);
            let hi = body.resolve(hi);
            let idx = plan.pairs.len() as u32;
            plan.pairs.push(YmmPair {
                lo,
                hi,
                kind,
                hi_needs_extract: false,
                hi_extract_block: crate::lower::BLOCK_NONE,
                folded_away: false,
                reg: None,
            });
            plan.pair_lookup.insert((lo.0, hi.0), idx);
            if lo != hi {
                if plan.value_pair[lo.index()].0 == PAIR_NONE {
                    plan.value_pair[lo.index()] = (idx, 0);
                }
                if plan.value_pair[hi.index()].0 == PAIR_NONE {
                    plan.value_pair[hi.index()] = (idx, 1);
                }
            }
            idx
        };

        let resolve_operand = |plan: &mut Avx2Plan, a: Value, b: Value| -> PairOperand {
            let a = body.resolve(a);
            let b = body.resolve(b);
            if let Some(idx) = plan.lookup_pair(a, b) {
                return PairOperand::Pair(idx);
            }
            if a == b {
                if !plan.broadcast_needed.contains(&a) {
                    plan.broadcast_needed.push(a);
                }
                return PairOperand::Broadcast(a);
            }
            PairOperand::Assemble(a, b)
        };

        let scan_blocks: Vec<Block> = if self.s.dom_valid {
            self.s.dom_rpo.iter().map(|&b| Block(b)).collect()
        } else {
            body.layout.clone()
        };
        for &block in &scan_blocks {
            let insts = &body.blocks[block.index()].insts;
            let len = insts.len();
            let mut idx = 0usize;
            while idx < len {
                let i_lo = insts[idx];
                if plan.inst_action[i_lo.index()] != InstAction::Normal {
                    idx += 1;
                    continue;
                }
                let d_lo = body.insts[i_lo.index()];

                if let InstData::Load {
                    ty: Type::V128,
                    flags: MemFlags { volatile: false, .. },
                    offset: off_lo,
                    addr: addr_lo,
                } = d_lo
                {
                    let base_lo = body.resolve(addr_lo);
                    let (canon_lo, c_off_lo) = self.canonical_base_offset(base_lo, off_lo);
                    let v_lo = body.inst_results(i_lo)[0];
                    let limit = (idx + LOOKAHEAD_MAX).min(len);
                    let mut matched = None;
                    for (j, &i_hi) in insts.iter().enumerate().take(limit).skip(idx + 1) {
                        if plan.inst_action[i_hi.index()] != InstAction::Normal {
                            continue;
                        }
                        let d_hi = body.insts[i_hi.index()];
                        if let InstData::Load {
                            ty: Type::V128,
                            flags: MemFlags { volatile: false, .. },
                            offset: off_hi,
                            addr: addr_hi,
                        } = d_hi
                        {
                            let base_hi = body.resolve(addr_hi);
                            let same_direct = base_hi == base_lo && off_lo.checked_add(16) == Some(off_hi);
                            let same_canon = !same_direct && {
                                let (canon_hi, c_off_hi) = self.canonical_base_offset(base_hi, off_hi);
                                canon_hi == canon_lo && c_off_lo.checked_add(16) == Some(c_off_hi)
                            };
                            if same_direct || same_canon {
                                matched = Some((j, i_hi));
                                break;
                            }
                        }
                        if has_mem_barrier(self.module, &d_hi) {
                            let safe_store = if let InstData::Store {
                                flags: MemFlags { volatile: false, .. },
                                offset: s_off,
                                args: s_args,
                            } = d_hi
                            {
                                let s_len = i64::from(body.value_type(s_args[0]).bytes());
                                let (sc, so) = self.canonical_base_offset(body.resolve(s_args[1]), s_off);
                                mem_ranges_disjoint(body, canon_lo, c_off_lo, 32, sc, so, s_len)
                            } else {
                                false
                            };
                            if !safe_store {
                                break;
                            }
                        }
                    }
                    if let Some((_j, i_hi)) = matched {
                        let v_hi = body.inst_results(i_hi)[0];
                        let pair_idx = register_pair(
                            &mut plan,
                            v_lo,
                            v_hi,
                            PairKind::Load32 {
                                addr: base_lo,
                                offset: off_lo,
                                lo_inst: i_lo,
                                hi_inst: i_hi,
                            },
                        );
                        plan.inst_action[i_lo.index()] = InstAction::EmitPair(pair_idx);
                        plan.inst_action[i_hi.index()] = InstAction::Skip;
                        idx += 1;
                        continue;
                    }
                }

                if let Some((s_lo, l0_v, l1_v)) = self.decode_i64x2_build(i_lo)
                    && let (Some((ld0, b0, o0)), Some((ld1, b1, o1))) = (self.decode_load_i64(l0_v), self.decode_load_i64(l1_v))
                    && b0 == b1
                    && o0.checked_add(8) == Some(o1)
                    && plan.inst_block[ld0.index()] == plan.inst_block[ld1.index()]
                    && plan.inst_action[s_lo.index()] == InstAction::Normal
                {
                    let limit = (idx + LOOKAHEAD_MAX).min(len);
                    let mut matched = None;
                    for &i_hi in &insts[(idx + 1)..limit] {
                        if plan.inst_action[i_hi.index()] != InstAction::Normal {
                            continue;
                        }
                        if let Some((s_hi, l2_v, l3_v)) = self.decode_i64x2_build(i_hi)
                            && let (Some((ld2, b2, o2)), Some((ld3, b3, o3))) = (self.decode_load_i64(l2_v), self.decode_load_i64(l3_v))
                            && b2 == b0
                            && b3 == b0
                            && o0.checked_add(16) == Some(o2)
                            && o0.checked_add(24) == Some(o3)
                            && plan.inst_block[ld2.index()] == plan.inst_block[ld0.index()]
                            && plan.inst_block[ld3.index()] == plan.inst_block[ld0.index()]
                            && plan.inst_action[s_hi.index()] == InstAction::Normal
                            && plan.inst_action[ld0.index()] == InstAction::Normal
                            && plan.inst_action[ld1.index()] == InstAction::Normal
                            && plan.inst_action[ld2.index()] == InstAction::Normal
                            && plan.inst_action[ld3.index()] == InstAction::Normal
                        {
                            let lb = plan.inst_block[ld0.index()] as usize;
                            let p0 = plan.inst_pos[ld0.index()] as usize;
                            let p1 = plan.inst_pos[ld1.index()] as usize;
                            let p2 = plan.inst_pos[ld2.index()] as usize;
                            let p3 = plan.inst_pos[ld3.index()] as usize;
                            let min_p = p0.min(p1).min(p2).min(p3);
                            let max_p = p0.max(p1).max(p2).max(p3);
                            let lb_insts = &body.blocks[lb].insts;
                            let clean = (min_p..=max_p).all(|k| !has_mem_barrier(self.module, &body.insts[lb_insts[k].index()]));
                            if clean {
                                let emit_at = lb_insts[min_p];
                                matched = Some((i_hi, s_hi, [ld0, ld1, ld2, ld3], emit_at));
                                break;
                            }
                        }
                    }
                    if let Some((i_hi, s_hi, lds, emit_at)) = matched {
                        let v_lo = body.inst_results(i_lo)[0];
                        let v_hi = body.inst_results(i_hi)[0];
                        let pair_idx = register_pair(
                            &mut plan,
                            v_lo,
                            v_hi,
                            PairKind::Load32I64x4 {
                                addr: b0,
                                offset: o0,
                                emit_at,
                            },
                        );
                        plan.inst_action[i_lo.index()] = InstAction::Skip;
                        plan.inst_action[i_hi.index()] = InstAction::Skip;
                        let sl_val = body.inst_results(s_lo)[0];
                        let sh_val = body.inst_results(s_hi)[0];
                        if self.s.use_counts[sl_val.index()] == 1 {
                            plan.inst_action[s_lo.index()] = InstAction::Skip;
                        }
                        if self.s.use_counts[sh_val.index()] == 1 {
                            plan.inst_action[s_hi.index()] = InstAction::Skip;
                        }
                        let mut any_ld_used_elsewhere = false;
                        for ld in lds {
                            let lv = body.inst_results(ld)[0];
                            if self.s.use_counts[lv.index()] > 1 {
                                any_ld_used_elsewhere = true;
                            }
                        }
                        if !any_ld_used_elsewhere {
                            for ld in lds {
                                plan.inst_action[ld.index()] = InstAction::Skip;
                            }
                            plan.inst_action[emit_at.index()] = InstAction::EmitPair(pair_idx);
                        } else {
                            plan.pairs[pair_idx as usize].kind = PairKind::Load32I64x4 {
                                addr: b0,
                                offset: o0,
                                emit_at: i_lo,
                            };
                            plan.inst_action[i_lo.index()] = InstAction::EmitPair(pair_idx);
                        }
                        idx += 1;
                        continue;
                    }
                }

                if let Some(a0_raw) = match d_lo {
                    InstData::Shuffle { args, .. } => Some(args[0]),
                    InstData::Vector {
                        op: VectorOp::UnpackLo | VectorOp::UnpackHi,
                        lanes: Lanes::I64x2 | Lanes::F64x2,
                        args,
                    } => Some(args[0]),
                    _ => None,
                } {
                    let a0_res = body.resolve(a0_raw);
                    let (pa, _) = plan.value_pair[a0_res.index()];
                    if pa != PAIR_NONE {
                        let p = plan.pairs[pa as usize];
                        if p.lo != p.hi
                            && let Some((q0, q1)) = decode_qword_lanes_from_inst(body, d_lo, p.lo, p.hi)
                        {
                            let v_lo = body.inst_results(i_lo)[0];
                            let limit = (idx + LOOKAHEAD_MAX).min(len);
                            let mut matched_permq: Option<(Inst, u8)> = None;
                            let mut intervening_uses_lo = false;
                            for &i_hi in &insts[(idx + 1)..limit] {
                                if plan.inst_action[i_hi.index()] == InstAction::Skip {
                                    continue;
                                }
                                if plan.inst_action[i_hi.index()] == InstAction::Normal
                                    && !intervening_uses_lo
                                    && let Some((q2, q3)) = decode_qword_lanes_from_inst(body, body.insts[i_hi.index()], p.lo, p.hi)
                                {
                                    let imm = q0 | (q1 << 2) | (q2 << 4) | (q3 << 6);
                                    matched_permq = Some((i_hi, imm));
                                    break;
                                }
                                body.for_each_arg(i_hi, |arg| {
                                    if body.resolve(arg) == v_lo {
                                        intervening_uses_lo = true;
                                    }
                                });
                            }
                            if let Some((i_hi, imm)) = matched_permq {
                                let v_hi = body.inst_results(i_hi)[0];
                                let kind = PairKind::ShuffleImm {
                                    op: VexShuffleImmOp::Vpermq,
                                    src: PairOperand::Pair(pa),
                                    imm,
                                    folded_load: None,
                                };
                                let pair_idx = register_pair(&mut plan, v_lo, v_hi, kind);
                                plan.inst_action[i_lo.index()] = InstAction::Skip;
                                plan.inst_action[i_hi.index()] = InstAction::EmitPair(pair_idx);
                                idx += 1;
                                continue;
                            }
                        }
                    }
                }

                let bi = plan.inst_block[i_lo.index()];
                let ready_before_lo = |plan: &Avx2Plan, v: Value| -> bool {
                    let rv = body.resolve(v);
                    let (pi, _) = plan.value_pair[rv.index()];
                    if pi != PAIR_NONE {
                        let p = plan.pairs[pi as usize];
                        let mut found_emit = false;
                        for sv in [p.lo, p.hi] {
                            match body.values[sv.index()].def {
                                ValueDef::Result(di, _) => {
                                    if plan.inst_action[di.index()] == InstAction::EmitPair(pi) {
                                        found_emit = true;
                                        if plan.inst_block[di.index()] == bi && plan.inst_pos[di.index()] >= idx as u32 {
                                            return false;
                                        }
                                    }
                                }
                                ValueDef::Param(..) => {
                                    found_emit = true;
                                }
                                ValueDef::Alias(_) | ValueDef::Unused => return false,
                            }
                        }
                        return found_emit;
                    }
                    match body.values[rv.index()].def {
                        ValueDef::Result(def_i, _) => plan.inst_block[def_i.index()] != bi || plan.inst_pos[def_i.index()] < idx as u32,
                        ValueDef::Param(..) => true,
                        ValueDef::Alias(_) | ValueDef::Unused => false,
                    }
                };

                if let InstData::Vector { op, lanes, args: args_lo } = d_lo
                    && let Some((vex_op, commutative)) = map_vector_op(op, lanes)
                {
                    let v_lo = body.inst_results(i_lo)[0];
                    let limit = (idx + LOOKAHEAD_MAX).min(len);
                    let mut matched = None;
                    let mut intervening_uses_lo = false;
                    for &i_hi in &insts[(idx + 1)..limit] {
                        if plan.inst_action[i_hi.index()] == InstAction::Skip {
                            continue;
                        }
                        if plan.inst_action[i_hi.index()] == InstAction::Normal
                            && let InstData::Vector {
                                op: op2,
                                lanes: l2,
                                args: args_hi,
                            } = body.insts[i_hi.index()]
                            && op2 == op
                            && l2 == lanes
                            && body.resolve(args_hi[0]) != v_lo
                            && body.resolve(args_hi[1]) != v_lo
                        {
                            let a0 = body.resolve(args_lo[0]);
                            let a1 = body.resolve(args_hi[0]);
                            let b0 = body.resolve(args_lo[1]);
                            let b1 = body.resolve(args_hi[1]);
                            let adj_params = |x: Value, y: Value| -> bool {
                                matches!(
                                    (body.values[x.index()].def, body.values[y.index()].def),
                                    (ValueDef::Param(bx, ix), ValueDef::Param(by, iy)) if bx == by && iy == ix + 1
                                )
                            };
                            let lhs_pair = plan.lookup_pair(a0, a1).is_some() || adj_params(a0, a1);
                            let rhs_pair = plan.lookup_pair(b0, b1).is_some() || adj_params(b0, b1);
                            let lhs_rel = lhs_pair || a0 == a1;
                            let rhs_rel = rhs_pair || b0 == b1;
                            let spurious_dep = !lhs_pair
                                && !rhs_pair
                                && ((a0 != a1 && self.value_depends_on_1step(a1, a0)) || (b0 != b1 && self.value_depends_on_1step(b1, b0)));
                            let (a1_ok, b1_ok) = if (lhs_rel || rhs_rel) && !spurious_dep {
                                (true, true)
                            } else if commutative && (plan.lookup_pair(a0, b1).is_some() || plan.lookup_pair(b0, a1).is_some()) {
                                (true, false)
                            } else {
                                (false, false)
                            };
                            if a1_ok {
                                let (fa_hi, fb_hi) = if b1_ok { (a1, b1) } else { (b1, a1) };
                                if !intervening_uses_lo || (ready_before_lo(&plan, fa_hi) && ready_before_lo(&plan, fb_hi)) {
                                    matched = Some((i_hi, fa_hi, fb_hi, intervening_uses_lo));
                                    break;
                                }
                            }
                        }
                        body.for_each_arg(i_hi, |arg| {
                            if body.resolve(arg) == v_lo {
                                intervening_uses_lo = true;
                            }
                        });
                    }
                    if let Some((i_hi, fa_hi, fb_hi, emit_at_lo)) = matched {
                        let v_hi = body.inst_results(i_hi)[0];
                        let lhs = resolve_operand(&mut plan, args_lo[0], fa_hi);
                        let rhs = resolve_operand(&mut plan, args_lo[1], fb_hi);
                        let pair_idx = register_pair(
                            &mut plan,
                            v_lo,
                            v_hi,
                            PairKind::Binary {
                                op: vex_op,
                                lhs,
                                rhs,
                                commutative,
                                folded_load: None,
                            },
                        );
                        if emit_at_lo {
                            plan.inst_action[i_lo.index()] = InstAction::EmitPair(pair_idx);
                            plan.inst_action[i_hi.index()] = InstAction::Skip;
                        } else {
                            plan.inst_action[i_lo.index()] = InstAction::Skip;
                            plan.inst_action[i_hi.index()] = InstAction::EmitPair(pair_idx);
                        }
                        idx += 1;
                        continue;
                    }
                }

                if let InstData::VectorShift { op, lanes, args: args_lo } = d_lo {
                    let imm_op = map_shift_imm_op(op, lanes);
                    let reg_op = map_shift_reg_op(op, lanes);
                    if imm_op.is_some() || reg_op.is_some() {
                        let v_lo = body.inst_results(i_lo)[0];
                        let cnt_lo = body.resolve(args_lo[1]);
                        let const_cnt = self.const_shift_count_of(cnt_lo, 0);
                        let limit = (idx + LOOKAHEAD_MAX).min(len);
                        let mut matched = None;
                        let mut intervening_uses_lo = false;
                        for &i_hi in &insts[(idx + 1)..limit] {
                            if plan.inst_action[i_hi.index()] == InstAction::Skip {
                                continue;
                            }
                            if plan.inst_action[i_hi.index()] == InstAction::Normal
                                && let InstData::VectorShift {
                                    op: op2,
                                    lanes: l2,
                                    args: args_hi,
                                } = body.insts[i_hi.index()]
                                && op2 == op
                                && l2 == lanes
                                && body.resolve(args_hi[0]) != v_lo
                            {
                                let cnt_hi = body.resolve(args_hi[1]);
                                let same_cnt =
                                    cnt_lo == cnt_hi || (const_cnt.is_some() && const_cnt == self.const_shift_count_of(cnt_hi, 0));
                                let a0 = body.resolve(args_lo[0]);
                                let a1 = body.resolve(args_hi[0]);
                                let adj_param = matches!(
                                    (body.values[a0.index()].def, body.values[a1.index()].def),
                                    (ValueDef::Param(bx, ix), ValueDef::Param(by, iy)) if bx == by && iy == ix + 1
                                );
                                if same_cnt
                                    && (plan.lookup_pair(a0, a1).is_some() || a0 == a1 || adj_param)
                                    && (!intervening_uses_lo || ready_before_lo(&plan, a1))
                                {
                                    matched = Some((i_hi, a1, intervening_uses_lo));
                                    break;
                                }
                            }
                            body.for_each_arg(i_hi, |arg| {
                                if body.resolve(arg) == v_lo {
                                    intervening_uses_lo = true;
                                }
                            });
                        }
                        if let Some((i_hi, a_hi, emit_at_lo)) = matched {
                            let v_hi = body.inst_results(i_hi)[0];
                            let cnt_hi = match body.insts[i_hi.index()] {
                                InstData::VectorShift { args, .. } => body.resolve(args[1]),
                                _ => cnt_lo,
                            };
                            let src = resolve_operand(&mut plan, args_lo[0], a_hi);
                            let kind = if let (Some(sop), Some(c)) = (imm_op, const_cnt) {
                                if cnt_lo == cnt_hi {
                                    self.skip_dead_shift_count_chain(cnt_lo, 2, &mut plan.inst_action, 0);
                                } else {
                                    self.skip_dead_shift_count_chain(cnt_lo, 1, &mut plan.inst_action, 0);
                                    self.skip_dead_shift_count_chain(cnt_hi, 1, &mut plan.inst_action, 0);
                                }
                                PairKind::ShiftImm {
                                    op: sop,
                                    src,
                                    imm: c.min(255) as u8,
                                }
                            } else {
                                PairKind::ShiftReg {
                                    op: reg_op.expect("checked"),
                                    src,
                                    count: cnt_lo,
                                }
                            };
                            let pair_idx = register_pair(&mut plan, v_lo, v_hi, kind);
                            if emit_at_lo {
                                plan.inst_action[i_lo.index()] = InstAction::EmitPair(pair_idx);
                                plan.inst_action[i_hi.index()] = InstAction::Skip;
                            } else {
                                plan.inst_action[i_lo.index()] = InstAction::Skip;
                                plan.inst_action[i_hi.index()] = InstAction::EmitPair(pair_idx);
                            }
                            idx += 1;
                            continue;
                        }
                    }
                }

                if let InstData::Arm { op, args: list_lo } = d_lo
                    && matches!(op, nanorust_ir::ArmOp::Fmla32 | nanorust_ir::ArmOp::Fmla64)
                    && (self.features & features::FMA) != 0
                {
                    let v_lo = body.inst_results(i_lo)[0];
                    let limit = (idx + LOOKAHEAD_MAX).min(len);
                    let mut matched = None;
                    let mut intervening_uses_lo = false;
                    for &i_hi in &insts[(idx + 1)..limit] {
                        if plan.inst_action[i_hi.index()] == InstAction::Skip {
                            continue;
                        }
                        if plan.inst_action[i_hi.index()] == InstAction::Normal
                            && let InstData::Arm { op: op2, args: list_hi } = body.insts[i_hi.index()]
                            && op2 == op
                            && !intervening_uses_lo
                        {
                            let a_hi = body.list(list_hi);
                            if a_hi.len() == 3 && a_hi.iter().all(|&x| body.resolve(x) != v_lo) {
                                matched = Some((i_hi, list_hi));
                                break;
                            }
                        }
                        body.for_each_arg(i_hi, |arg| {
                            if body.resolve(arg) == v_lo {
                                intervening_uses_lo = true;
                            }
                        });
                    }
                    if let Some((i_hi, list_hi)) = matched {
                        let a_lo = body.list(list_lo);
                        let a_hi = body.list(list_hi);
                        let v_hi = body.inst_results(i_hi)[0];
                        let precision = if op == nanorust_ir::ArmOp::Fmla64 {
                            crate::regs::Precision::F64
                        } else {
                            crate::regs::Precision::F32
                        };
                        let kind = PairKind::Fma {
                            precision,
                            a: resolve_operand(&mut plan, a_lo[0], a_hi[0]),
                            b: resolve_operand(&mut plan, a_lo[1], a_hi[1]),
                            c: resolve_operand(&mut plan, a_lo[2], a_hi[2]),
                            folded_load: None,
                        };
                        let pair_idx = register_pair(&mut plan, v_lo, v_hi, kind);
                        plan.inst_action[i_lo.index()] = InstAction::Skip;
                        plan.inst_action[i_hi.index()] = InstAction::EmitPair(pair_idx);
                        idx += 1;
                        continue;
                    }
                }

                if let InstData::X86 { op, imm, args: list_lo } = d_lo
                    && matches!(
                        op,
                        X86Op::Pshufb | X86Op::Palignr | X86Op::Pblendw | X86Op::Pblendvb | X86Op::Pmaddwd | X86Op::Psadbw
                    )
                {
                    let v_lo = body.inst_results(i_lo)[0];
                    let a_lo = body.list(list_lo);
                    let limit = (idx + LOOKAHEAD_MAX).min(len);
                    let mut matched = None;
                    let mut intervening_uses_lo = false;
                    for &i_hi in &insts[(idx + 1)..limit] {
                        if plan.inst_action[i_hi.index()] == InstAction::Skip {
                            continue;
                        }
                        if plan.inst_action[i_hi.index()] == InstAction::Normal
                            && let InstData::X86 {
                                op: op2,
                                imm: imm2,
                                args: list_hi,
                            } = body.insts[i_hi.index()]
                            && op2 == op
                            && imm2 == imm
                            && !intervening_uses_lo
                        {
                            let a_hi = body.list(list_hi);
                            if a_hi.len() == a_lo.len() && a_hi.iter().all(|&x| body.resolve(x) != v_lo) {
                                matched = Some((i_hi, list_hi));
                                break;
                            }
                        }
                        body.for_each_arg(i_hi, |arg| {
                            if body.resolve(arg) == v_lo {
                                intervening_uses_lo = true;
                            }
                        });
                    }
                    if let Some((i_hi, list_hi)) = matched {
                        let a_lo = body.list(list_lo);
                        let a_hi = body.list(list_hi);
                        let v_hi = body.inst_results(i_hi)[0];
                        let kind = match op {
                            X86Op::Pshufb => PairKind::Binary {
                                op: VexPackedOp::Vpshufb,
                                lhs: resolve_operand(&mut plan, a_lo[0], a_hi[0]),
                                rhs: resolve_operand(&mut plan, a_lo[1], a_hi[1]),
                                commutative: false,
                                folded_load: None,
                            },
                            X86Op::Pmaddwd => PairKind::Binary {
                                op: VexPackedOp::Vpmaddwd,
                                lhs: resolve_operand(&mut plan, a_lo[0], a_hi[0]),
                                rhs: resolve_operand(&mut plan, a_lo[1], a_hi[1]),
                                commutative: true,
                                folded_load: None,
                            },
                            X86Op::Psadbw => PairKind::Binary {
                                op: VexPackedOp::Vpsadbw,
                                lhs: resolve_operand(&mut plan, a_lo[0], a_hi[0]),
                                rhs: resolve_operand(&mut plan, a_lo[1], a_hi[1]),
                                commutative: true,
                                folded_load: None,
                            },
                            X86Op::Palignr => PairKind::PackedImm {
                                op: VexPackedImmOp::Vpalignr,
                                lhs: resolve_operand(&mut plan, a_lo[0], a_hi[0]),
                                rhs: resolve_operand(&mut plan, a_lo[1], a_hi[1]),
                                imm,
                                folded_load: None,
                            },
                            X86Op::Pblendw => PairKind::PackedImm {
                                op: VexPackedImmOp::Vpblendw,
                                lhs: resolve_operand(&mut plan, a_lo[0], a_hi[0]),
                                rhs: resolve_operand(&mut plan, a_lo[1], a_hi[1]),
                                imm,
                                folded_load: None,
                            },
                            X86Op::Pblendvb => PairKind::Pblendvb {
                                a: resolve_operand(&mut plan, a_lo[0], a_hi[0]),
                                b: resolve_operand(&mut plan, a_lo[1], a_hi[1]),
                                mask: resolve_operand(&mut plan, a_lo[2], a_hi[2]),
                            },
                            _ => unreachable!(),
                        };
                        let pair_idx = register_pair(&mut plan, v_lo, v_hi, kind);
                        plan.inst_action[i_lo.index()] = InstAction::Skip;
                        plan.inst_action[i_hi.index()] = InstAction::EmitPair(pair_idx);
                        idx += 1;
                        continue;
                    }
                }

                if let InstData::Call {
                    callee: nanorust_ir::Callee::Direct(f_lo),
                    args: list_lo,
                } = d_lo
                    && self.module.func(f_lo).name == "__nanorust_x86_pmaddubsw"
                {
                    let v_lo = body.inst_results(i_lo)[0];
                    let a_lo = body.list(list_lo);
                    let limit = (idx + LOOKAHEAD_MAX).min(len);
                    let mut matched = None;
                    let mut intervening_uses_lo = false;
                    for &i_hi in &insts[(idx + 1)..limit] {
                        if plan.inst_action[i_hi.index()] == InstAction::Skip {
                            continue;
                        }
                        if plan.inst_action[i_hi.index()] == InstAction::Normal
                            && let InstData::Call {
                                callee: nanorust_ir::Callee::Direct(f_hi),
                                args: list_hi,
                            } = body.insts[i_hi.index()]
                            && f_hi == f_lo
                            && !intervening_uses_lo
                        {
                            let a_hi = body.list(list_hi);
                            if a_hi.len() == 2 && body.resolve(a_hi[0]) != v_lo && body.resolve(a_hi[1]) != v_lo {
                                matched = Some((i_hi, list_hi));
                                break;
                            }
                        }
                        body.for_each_arg(i_hi, |arg| {
                            if body.resolve(arg) == v_lo {
                                intervening_uses_lo = true;
                            }
                        });
                    }
                    if let Some((i_hi, list_hi)) = matched {
                        let a_hi = body.list(list_hi);
                        let v_hi = body.inst_results(i_hi)[0];
                        let kind = PairKind::Binary {
                            op: VexPackedOp::Vpmaddubsw,
                            lhs: resolve_operand(&mut plan, a_lo[0], a_hi[0]),
                            rhs: resolve_operand(&mut plan, a_lo[1], a_hi[1]),
                            commutative: false,
                            folded_load: None,
                        };
                        let pair_idx = register_pair(&mut plan, v_lo, v_hi, kind);
                        plan.inst_action[i_lo.index()] = InstAction::Skip;
                        plan.inst_action[i_hi.index()] = InstAction::EmitPair(pair_idx);
                        idx += 1;
                        continue;
                    }
                }

                if let InstData::Shuffle { args: args_lo, mask } = d_lo {
                    let bytes = &body.shuffles[mask as usize];
                    let a0_res = body.resolve(args_lo[0]);
                    let b0_res = body.resolve(args_lo[1]);
                    let a0_zero = self.is_zero_v128(a0_res);
                    let b0_zero = self.is_zero_v128(b0_res);
                    let v_lo = body.inst_results(i_lo)[0];
                    let limit = (idx + LOOKAHEAD_MAX).min(len);

                    let cand_permq_pair = {
                        let (pa, _) = plan.value_pair[a0_res.index()];
                        if pa != PAIR_NONE {
                            let p = plan.pairs[pa as usize];
                            if p.lo != p.hi && (b0_res == p.lo || b0_res == p.hi) {
                                decode_qword_lanes_from_pair(bytes, a0_res, b0_res, p.lo, p.hi).map(|qs| (pa, p.lo, p.hi, qs))
                            } else {
                                None
                            }
                        } else {
                            None
                        }
                    };

                    let mut matched_permq: Option<(Inst, u32, u8)> = None;
                    let mut matched = None;
                    let mut intervening_uses_lo = false;
                    for &i_hi in &insts[(idx + 1)..limit] {
                        if plan.inst_action[i_hi.index()] == InstAction::Skip {
                            continue;
                        }
                        if plan.inst_action[i_hi.index()] == InstAction::Normal
                            && let InstData::Shuffle {
                                args: args_hi,
                                mask: mask2,
                            } = body.insts[i_hi.index()]
                            && !intervening_uses_lo
                            && body.resolve(args_hi[0]) != v_lo
                            && body.resolve(args_hi[1]) != v_lo
                        {
                            if let Some((src_pair, p_lo, p_hi, (q0, q1))) = cand_permq_pair {
                                let a1_res = body.resolve(args_hi[0]);
                                let b1_res = body.resolve(args_hi[1]);
                                let bytes2 = &body.shuffles[mask2 as usize];
                                if (a1_res == p_lo || a1_res == p_hi)
                                    && (b1_res == p_lo || b1_res == p_hi)
                                    && let Some((q2, q3)) = decode_qword_lanes_from_pair(bytes2, a1_res, b1_res, p_lo, p_hi)
                                {
                                    let imm = q0 | (q1 << 2) | (q2 << 4) | (q3 << 6);
                                    matched_permq = Some((i_hi, src_pair, imm));
                                    break;
                                }
                            }
                            if mask2 == mask {
                                let a_zero = a0_zero && self.is_zero_v128(args_hi[0]);
                                let b_zero = b0_zero && self.is_zero_v128(args_hi[1]);
                                if let Some(shuf) = classify_shuffle(bytes, a_zero, b_zero) {
                                    matched = Some((i_hi, args_hi, shuf));
                                    break;
                                }
                            }
                        }
                        body.for_each_arg(i_hi, |arg| {
                            if body.resolve(arg) == v_lo {
                                intervening_uses_lo = true;
                            }
                        });
                    }
                    if let Some((i_hi, src_pair, imm)) = matched_permq {
                        let v_hi = body.inst_results(i_hi)[0];
                        let kind = PairKind::ShuffleImm {
                            op: VexShuffleImmOp::Vpermq,
                            src: PairOperand::Pair(src_pair),
                            imm,
                            folded_load: None,
                        };
                        let pair_idx = register_pair(&mut plan, v_lo, v_hi, kind);
                        plan.inst_action[i_lo.index()] = InstAction::Skip;
                        plan.inst_action[i_hi.index()] = InstAction::EmitPair(pair_idx);
                        idx += 1;
                        continue;
                    }
                    if let Some((i_hi, args_hi, shuf)) = matched {
                        let v_hi = body.inst_results(i_hi)[0];
                        let kind = match shuf {
                            ShufflePlan::Palignr { first_is_b, imm } => {
                                let (lhs, rhs) = if first_is_b {
                                    (
                                        resolve_operand(&mut plan, args_lo[1], args_hi[1]),
                                        resolve_operand(&mut plan, args_lo[0], args_hi[0]),
                                    )
                                } else {
                                    (
                                        resolve_operand(&mut plan, args_lo[0], args_hi[0]),
                                        resolve_operand(&mut plan, args_lo[1], args_hi[1]),
                                    )
                                };
                                PairKind::PackedImm {
                                    op: VexPackedImmOp::Vpalignr,
                                    lhs,
                                    rhs,
                                    imm,
                                    folded_load: None,
                                }
                            }
                            ShufflePlan::Psrldq { from_b, imm } => {
                                let src = if from_b {
                                    resolve_operand(&mut plan, args_lo[1], args_hi[1])
                                } else {
                                    resolve_operand(&mut plan, args_lo[0], args_hi[0])
                                };
                                PairKind::ShiftImm {
                                    op: VexShiftImmOp::Vpsrldq,
                                    src,
                                    imm,
                                }
                            }
                            ShufflePlan::Pslldq { from_b, imm } => {
                                let src = if from_b {
                                    resolve_operand(&mut plan, args_lo[1], args_hi[1])
                                } else {
                                    resolve_operand(&mut plan, args_lo[0], args_hi[0])
                                };
                                PairKind::ShiftImm {
                                    op: VexShiftImmOp::Vpslldq,
                                    src,
                                    imm,
                                }
                            }
                            ShufflePlan::Pshufd { from_b, imm } => {
                                let src = if from_b {
                                    resolve_operand(&mut plan, args_lo[1], args_hi[1])
                                } else {
                                    resolve_operand(&mut plan, args_lo[0], args_hi[0])
                                };
                                PairKind::ShuffleImm {
                                    op: VexShuffleImmOp::Vpshufd,
                                    src,
                                    imm,
                                    folded_load: None,
                                }
                            }
                            ShufflePlan::Pshuflw { from_b, imm } => {
                                let src = if from_b {
                                    resolve_operand(&mut plan, args_lo[1], args_hi[1])
                                } else {
                                    resolve_operand(&mut plan, args_lo[0], args_hi[0])
                                };
                                PairKind::ShuffleImm {
                                    op: VexShuffleImmOp::Vpshuflw,
                                    src,
                                    imm,
                                    folded_load: None,
                                }
                            }
                            ShufflePlan::Pshufhw { from_b, imm } => {
                                let src = if from_b {
                                    resolve_operand(&mut plan, args_lo[1], args_hi[1])
                                } else {
                                    resolve_operand(&mut plan, args_lo[0], args_hi[0])
                                };
                                PairKind::ShuffleImm {
                                    op: VexShuffleImmOp::Vpshufhw,
                                    src,
                                    imm,
                                    folded_load: None,
                                }
                            }
                            ShufflePlan::Unpack { op, swap } => {
                                let (lhs, rhs) = if swap {
                                    (
                                        resolve_operand(&mut plan, args_lo[1], args_hi[1]),
                                        resolve_operand(&mut plan, args_lo[0], args_hi[0]),
                                    )
                                } else {
                                    (
                                        resolve_operand(&mut plan, args_lo[0], args_hi[0]),
                                        resolve_operand(&mut plan, args_lo[1], args_hi[1]),
                                    )
                                };
                                PairKind::Binary {
                                    op,
                                    lhs,
                                    rhs,
                                    commutative: false,
                                    folded_load: None,
                                }
                            }
                            ShufflePlan::Pblendw { imm } => PairKind::PackedImm {
                                op: VexPackedImmOp::Vpblendw,
                                lhs: resolve_operand(&mut plan, args_lo[0], args_hi[0]),
                                rhs: resolve_operand(&mut plan, args_lo[1], args_hi[1]),
                                imm,
                                folded_load: None,
                            },
                            ShufflePlan::Pshufb { from_b, mask } => {
                                let src = if from_b {
                                    resolve_operand(&mut plan, args_lo[1], args_hi[1])
                                } else {
                                    resolve_operand(&mut plan, args_lo[0], args_hi[0])
                                };
                                PairKind::ShuffleBytes { src, mask }
                            }
                        };
                        let pair_idx = register_pair(&mut plan, v_lo, v_hi, kind);
                        plan.inst_action[i_lo.index()] = InstAction::Skip;
                        plan.inst_action[i_hi.index()] = InstAction::EmitPair(pair_idx);
                        idx += 1;
                        continue;
                    }
                }

                if let InstData::Store {
                    flags: MemFlags { volatile: false, .. },
                    offset: off_lo,
                    args: sargs_lo,
                } = d_lo
                    && body.value_type(sargs_lo[0]) == Type::V128
                {
                    let val_lo = body.resolve(sargs_lo[0]);
                    let base_lo = body.resolve(sargs_lo[1]);
                    let (canon_lo, c_off_lo) = self.canonical_base_offset(base_lo, off_lo);
                    let limit = (idx + LOOKAHEAD_MAX).min(len);
                    let mut matched = None;
                    for &i_hi in &insts[(idx + 1)..limit] {
                        if plan.inst_action[i_hi.index()] != InstAction::Normal {
                            continue;
                        }
                        let d_hi = body.insts[i_hi.index()];
                        if let InstData::Store {
                            flags: MemFlags { volatile: false, .. },
                            offset: off_hi,
                            args: sargs_hi,
                        } = d_hi
                            && body.value_type(sargs_hi[0]) == Type::V128
                        {
                            let base_hi = body.resolve(sargs_hi[1]);
                            let same_direct = base_hi == base_lo && off_lo.checked_add(16) == Some(off_hi);
                            let same_canon = !same_direct && {
                                let (canon_hi, c_off_hi) = self.canonical_base_offset(base_hi, off_hi);
                                canon_hi == canon_lo && c_off_lo.checked_add(16) == Some(c_off_hi)
                            };
                            if same_direct || same_canon {
                                let val_hi = body.resolve(sargs_hi[0]);
                                if plan.lookup_pair(val_lo, val_hi).is_some() || val_lo == val_hi {
                                    matched = Some((i_hi, val_hi));
                                    break;
                                }
                            }
                        }
                        if has_mem_barrier(self.module, &d_hi) {
                            let safe_store = if let InstData::Store {
                                flags: MemFlags { volatile: false, .. },
                                offset: s_off,
                                args: s_args,
                            } = d_hi
                            {
                                let s_len = i64::from(body.value_type(s_args[0]).bytes());
                                let (sc, so) = self.canonical_base_offset(body.resolve(s_args[1]), s_off);
                                mem_ranges_disjoint(body, canon_lo, c_off_lo, 32, sc, so, s_len)
                            } else {
                                false
                            };
                            if !safe_store {
                                break;
                            }
                        }
                        if let InstData::Load {
                            ty: l_ty,
                            flags: MemFlags { volatile: false, .. },
                            offset: l_off,
                            addr: l_addr,
                        } = d_hi
                        {
                            let l_len = i64::from(l_ty.bytes());
                            let (lc, lo) = self.canonical_base_offset(body.resolve(l_addr), l_off);
                            if !mem_ranges_disjoint(body, canon_lo, c_off_lo, 16, lc, lo, l_len) {
                                break;
                            }
                        } else if matches!(d_hi, InstData::Load { .. }) {
                            break;
                        }
                    }
                    if let Some((i_hi, val_hi)) = matched {
                        let src = resolve_operand(&mut plan, val_lo, val_hi);
                        plan.inst_action[i_lo.index()] = InstAction::Skip;
                        plan.inst_action[i_hi.index()] = InstAction::EmitStore32 {
                            addr: base_lo,
                            offset: off_lo,
                            src,
                        };
                        idx += 1;
                        continue;
                    }
                }

                idx += 1;
            }
        }

        for &block in &body.layout {
            let insts = &body.blocks[block.index()].insts;
            for &inst in insts {
                if plan.inst_action[inst.index()] != InstAction::Normal {
                    continue;
                }
                if let InstData::Binary { op: BinaryOp::Bor, args } = body.insts[inst.index()] {
                    let a = body.resolve(args[0]);
                    let b = body.resolve(args[1]);
                    let try_match = |lo_v: Value, sh_v: Value| -> Option<(Inst, Inst, Inst, MovmskOp, u32)> {
                        let ValueDef::Result(lo_inst, 0) = body.values[lo_v.index()].def else {
                            return None;
                        };
                        let ValueDef::Result(sh_inst, 0) = body.values[sh_v.index()].def else {
                            return None;
                        };
                        let InstData::Movemask {
                            lanes: lo_lanes,
                            arg: v_lo,
                        } = body.insts[lo_inst.index()]
                        else {
                            return None;
                        };
                        let InstData::Binary {
                            op: BinaryOp::Ishl,
                            args: sh_args,
                        } = body.insts[sh_inst.index()]
                        else {
                            return None;
                        };
                        let (mop, shift_bits) = movemask_op(lo_lanes)?;
                        if self.const_of(sh_args[1]) != Some(u128::from(shift_bits)) {
                            return None;
                        }
                        let hi_v = body.resolve(sh_args[0]);
                        let ValueDef::Result(hi_inst, 0) = body.values[hi_v.index()].def else {
                            return None;
                        };
                        let InstData::Movemask {
                            lanes: hi_lanes,
                            arg: v_hi,
                        } = body.insts[hi_inst.index()]
                        else {
                            return None;
                        };
                        if hi_lanes != lo_lanes {
                            return None;
                        }
                        let pair_idx = plan.lookup_pair(body.resolve(v_lo), body.resolve(v_hi))?;
                        Some((lo_inst, hi_inst, sh_inst, mop, pair_idx))
                    };
                    if let Some((lo_inst, hi_inst, sh_inst, mop, pair_idx)) = try_match(a, b).or_else(|| try_match(b, a)) {
                        plan.inst_action[inst.index()] = InstAction::EmitMovemask { op: mop, pair_idx };
                        let lo_v = body.inst_results(lo_inst)[0];
                        let hi_v = body.inst_results(hi_inst)[0];
                        let sh_v = body.inst_results(sh_inst)[0];
                        if self.s.use_counts[lo_v.index()] == 1 {
                            plan.inst_action[lo_inst.index()] = InstAction::Skip;
                        }
                        if self.s.use_counts[hi_v.index()] == 1 {
                            plan.inst_action[hi_inst.index()] = InstAction::Skip;
                        }
                        if self.s.use_counts[sh_v.index()] == 1 {
                            plan.inst_action[sh_inst.index()] = InstAction::Skip;
                        }
                    }
                }
            }

            if let Some(term) = body.terminator(block)
                && plan.inst_action[term.index()] == InstAction::Normal
                && let InstData::Brif {
                    cond,
                    then_dest,
                    else_dest,
                } = body.insts[term.index()]
            {
                let cond_v = body.resolve(cond);
                let else_call = body.block_call(else_dest);
                let else_blk = else_call.block;
                if self.s.use_counts[cond_v.index()] == 1
                    && self.s.incoming[else_blk.index()] == 1
                    && body.block_params(else_blk).is_empty()
                    && !body.blocks[else_blk.index()].catch
                    && !(self.has_invoke && self.s.cleanup_targets[else_blk.index()])
                    && let ValueDef::Result(lo_inst, 0) = body.values[cond_v.index()].def
                    && plan.inst_block[lo_inst.index()] == block.index() as u32
                    && let InstData::Movemask {
                        lanes: lo_lanes,
                        arg: v_lo,
                    } = body.insts[lo_inst.index()]
                    && let Some((mop, shift_bits)) = movemask_op(lo_lanes)
                {
                    let eb_insts = &body.blocks[else_blk.index()].insts;
                    let matched_split = match eb_insts.len() {
                        2 => {
                            if let (
                                InstData::Movemask {
                                    lanes: hi_lanes,
                                    arg: v_hi,
                                },
                                InstData::Brif {
                                    cond: c2,
                                    then_dest: hit2,
                                    else_dest: miss2,
                                },
                            ) = (body.insts[eb_insts[0].index()], body.insts[eb_insts[1].index()])
                                && hi_lanes == lo_lanes
                                && body.resolve(c2) == body.inst_results(eb_insts[0])[0]
                                && self.same_block_call(then_dest, hit2)
                            {
                                plan.lookup_pair(body.resolve(v_lo), body.resolve(v_hi)).map(|p| (p, miss2))
                            } else {
                                None
                            }
                        }
                        3 => {
                            if let (
                                InstData::Movemask {
                                    lanes: hi_lanes,
                                    arg: v_hi,
                                },
                                InstData::Binary {
                                    op: BinaryOp::Ishl,
                                    args: sh_args,
                                },
                                InstData::Brif {
                                    cond: c2,
                                    then_dest: hit2,
                                    else_dest: miss2,
                                },
                            ) = (
                                body.insts[eb_insts[0].index()],
                                body.insts[eb_insts[1].index()],
                                body.insts[eb_insts[2].index()],
                            ) && hi_lanes == lo_lanes
                                && body.resolve(sh_args[0]) == body.inst_results(eb_insts[0])[0]
                                && self.const_of(sh_args[1]) == Some(u128::from(shift_bits))
                                && body.resolve(c2) == body.inst_results(eb_insts[1])[0]
                                && self.same_block_call(then_dest, hit2)
                            {
                                plan.lookup_pair(body.resolve(v_lo), body.resolve(v_hi)).map(|p| (p, miss2))
                            } else {
                                None
                            }
                        }
                        _ => None,
                    };
                    if let Some((pair_idx, miss_dest)) = matched_split {
                        plan.inst_action[lo_inst.index()] = InstAction::Skip;
                        plan.inst_action[term.index()] = InstAction::EmitSplitBrif {
                            op: mop,
                            pair_idx,
                            hit_dest: then_dest,
                            miss_dest,
                        };
                        plan.block_skip[else_blk.index()] = true;
                        for &ei in eb_insts {
                            plan.inst_action[ei.index()] = InstAction::Skip;
                        }
                    }
                }
            }
        }

        if plan.pairs.is_empty() && plan.i64_pair_params.is_empty() {
            if crate::lower::has_avx512(self.features) {
                let mut folded = self.fold_128_evex_rotates(&mut plan);
                folded |= self.fold_128_evex_ternlog(&mut plan);
                if folded {
                    plan.active = true;
                }
            }
            self.s.avx2 = plan;
            return;
        }

        if !self.fast {
            for &block in &body.layout {
                let bi = block.index();
                let (p_start, p_len) = plan.i64_pair_ranges[bi];
                if p_len < 2 {
                    continue;
                }
                let call_start = plan.incoming_starts[bi] as usize;
                let call_end = plan.incoming_starts[bi + 1] as usize;
                let (skip_start, _) = plan.param_skip_ranges[bi];
                let v128_start = plan.v128_pair_params.len() as u32;
                let mut k = 0usize;
                while k + 1 < p_len as usize {
                    let s0 = p_start as usize + k;
                    let s1 = s0 + 1;
                    let pp0 = plan.i64_pair_params[s0];
                    let pp1 = plan.i64_pair_params[s1];
                    if pp0.merged_into_v256 || pp1.merged_into_v256 || pp0.p1_idx + 1 != pp1.p0_idx {
                        k += 1;
                        continue;
                    }
                    let mut all_pairable = true;
                    let mut any_pair = false;
                    for ci in call_start..call_end {
                        let call = plan.incoming_calls[ci];
                        let Some(I64EdgeSource::ScalarVec(v0)) = plan.find_edge_entry(call.0, pp0.p0_idx) else {
                            all_pairable = false;
                            break;
                        };
                        let Some(I64EdgeSource::ScalarVec(v1)) = plan.find_edge_entry(call.0, pp1.p0_idx) else {
                            all_pairable = false;
                            break;
                        };
                        if plan.lookup_pair(v0, v1).is_some() {
                            any_pair = true;
                        } else if v0 != v1 {
                            all_pairable = false;
                            break;
                        }
                    }
                    if !all_pairable || !any_pair {
                        k += 1;
                        continue;
                    }
                    let pair_idx = register_pair(&mut plan, pp0.vec_val, pp1.vec_val, PairKind::BlockParam { vreg: pp0.vreg });
                    plan.pairs[pair_idx as usize].reg = Some(pp0.vreg);
                    plan.i64_pair_params[s0].merged_into_v256 = true;
                    plan.i64_pair_params[s1].merged_into_v256 = true;
                    plan.param_skip[skip_start as usize + pp1.p0_idx as usize] = true;
                    plan.param_skip[skip_start as usize + pp1.p1_idx as usize] = true;
                    if let ValueDef::Result(i0, 0) = body.values[pp0.vec_val.index()].def {
                        plan.inst_action[i0.index()] = InstAction::EmitPair(pair_idx);
                    }
                    if let ValueDef::Result(i1, 0) = body.values[pp1.vec_val.index()].def {
                        plan.inst_action[i1.index()] = InstAction::Skip;
                    }
                    plan.v128_pair_params.push(V128PairParam {
                        p0_idx: pp0.p0_idx,
                        pair_idx,
                        vreg: pp0.vreg,
                    });
                    for ci in call_start..call_end {
                        let call = plan.incoming_calls[ci];
                        let Some(I64EdgeSource::ScalarVec(v0)) = plan.find_edge_entry(call.0, pp0.p0_idx) else {
                            unreachable!();
                        };
                        let Some(I64EdgeSource::ScalarVec(v1)) = plan.find_edge_entry(call.0, pp1.p0_idx) else {
                            unreachable!();
                        };
                        let op = resolve_operand(&mut plan, v0, v1);
                        for e in &mut plan.edge_entries {
                            if e.call_id == call.0 && e.param_idx == pp0.p0_idx {
                                e.src = I64EdgeSource::YmmOperand(op);
                            }
                        }
                        plan.edge_entries.retain(|e| !(e.call_id == call.0 && e.param_idx == pp1.p0_idx));
                    }
                    k += 2;
                }
                let v128_len = plan.v128_pair_params.len() as u32 - v128_start;
                if v128_len > 0 {
                    plan.v128_pair_ranges[bi] = (v128_start, v128_len);
                }
            }
            if !plan.pairs.is_empty() {
                let mut assembled_v128_pairs: Vec<(Value, Value)> = Vec::new();
                let mut record_op = |op: PairOperand| {
                    if let PairOperand::Assemble(a, b) = op
                        && !assembled_v128_pairs.contains(&(a, b))
                    {
                        assembled_v128_pairs.push((a, b));
                    }
                };
                for p in &plan.pairs {
                    match p.kind {
                        PairKind::Binary { lhs, rhs, .. } | PairKind::PackedImm { lhs, rhs, .. } => {
                            record_op(lhs);
                            record_op(rhs);
                        }
                        PairKind::BinaryConst { src, .. }
                        | PairKind::ShiftImm { src, .. }
                        | PairKind::ShiftReg { src, .. }
                        | PairKind::ShuffleImm { src, .. }
                        | PairKind::ShuffleBytes { src, .. } => {
                            record_op(src);
                        }
                        PairKind::Pblendvb { a, b, mask } => {
                            record_op(a);
                            record_op(b);
                            record_op(mask);
                        }
                        PairKind::Fma { a, b, c, .. } => {
                            record_op(a);
                            record_op(b);
                            record_op(c);
                        }
                        _ => {}
                    }
                }
                for act in &plan.inst_action {
                    if let InstAction::EmitStore32 { src, .. } = *act {
                        record_op(src);
                    }
                }
                if !assembled_v128_pairs.is_empty() {
                    for &block in &body.layout {
                        let bi = block.index();
                        if block == body.entry()
                            || self.s.incoming[bi] == 0
                            || body.blocks[bi].catch
                            || (self.has_invoke && self.s.cleanup_targets[bi])
                        {
                            continue;
                        }
                        let params = body.block_params(block);
                        if params.len() < 2 || plan.v128_pair_ranges[bi].1 != 0 {
                            continue;
                        }
                        let call_start = plan.incoming_starts[bi] as usize;
                        let call_end = plan.incoming_starts[bi + 1] as usize;
                        if call_start == call_end {
                            continue;
                        }
                        let v128_start = plan.v128_pair_params.len() as u32;
                        let had_skip = plan.param_skip_ranges[bi].1 != 0;
                        let mut skip_start = plan.param_skip_ranges[bi].0;
                        let mut k = 0usize;
                        while k + 1 < params.len() {
                            let p0 = body.resolve(params[k]);
                            let p1 = body.resolve(params[k + 1]);
                            if body.value_type(p0) != Type::V128
                                || body.value_type(p1) != Type::V128
                                || plan.value_pair[p0.index()].0 != PAIR_NONE
                                || plan.value_pair[p1.index()].0 != PAIR_NONE
                                || !assembled_v128_pairs.contains(&(p0, p1))
                            {
                                k += 1;
                                continue;
                            }
                            if had_skip && (plan.param_skip[skip_start as usize + k] || plan.param_skip[skip_start as usize + k + 1]) {
                                k += 1;
                                continue;
                            }
                            let mut all_pairable = true;
                            let mut any_pair = false;
                            for ci in call_start..call_end {
                                let call = plan.incoming_calls[ci];
                                let args = body.block_call_args(call);
                                if k + 1 >= args.len() {
                                    all_pairable = false;
                                    break;
                                }
                                let v0 = body.resolve(args[k]);
                                let v1 = body.resolve(args[k + 1]);
                                if plan.lookup_pair(v0, v1).is_some() {
                                    any_pair = true;
                                } else if v0 == v1 {
                                } else if let (Some(c0), Some(c1)) = (self.const_v128_of(v0, 0), self.const_v128_of(v1, 0))
                                    && c0 == c1
                                {
                                } else {
                                    all_pairable = false;
                                    break;
                                }
                            }
                            if !all_pairable || !any_pair {
                                k += 1;
                                continue;
                            }
                            if plan.param_skip_ranges[bi].1 == 0 {
                                skip_start = plan.param_skip.len() as u32;
                                plan.param_skip.resize(skip_start as usize + params.len(), false);
                                plan.param_skip_ranges[bi] = (skip_start, params.len() as u32);
                            }
                            let vreg = self.s.func.vreg(RegClass::Float);
                            let pair_idx = register_pair(&mut plan, p0, p1, PairKind::BlockParam { vreg });
                            plan.pairs[pair_idx as usize].reg = Some(vreg);
                            plan.param_skip[skip_start as usize + k + 1] = true;
                            plan.v128_pair_params.push(V128PairParam {
                                p0_idx: k as u32,
                                pair_idx,
                                vreg,
                            });
                            for ci in call_start..call_end {
                                let call = plan.incoming_calls[ci];
                                let args = body.block_call_args(call);
                                let v0 = body.resolve(args[k]);
                                let v1 = body.resolve(args[k + 1]);
                                let op = if plan.lookup_pair(v0, v1).is_some() || v0 == v1 {
                                    resolve_operand(&mut plan, v0, v1)
                                } else {
                                    resolve_operand(&mut plan, v0, v0)
                                };
                                plan.edge_entries.push(EdgeArgEntry {
                                    call_id: call.0,
                                    param_idx: k as u32,
                                    src: I64EdgeSource::YmmOperand(op),
                                });
                            }
                            k += 2;
                        }
                        let v128_len = plan.v128_pair_params.len() as u32 - v128_start;
                        if v128_len > 0 {
                            plan.v128_pair_ranges[bi] = (v128_start, v128_len);
                        }
                    }
                }
            }
            if !plan.v128_pair_params.is_empty() {
                let rewrite_op = |op: &mut PairOperand, plan_lookup: &PairLookupTable| {
                    if let PairOperand::Assemble(a, b) = *op
                        && let Some(pidx) = plan_lookup.get((a.0, b.0))
                    {
                        *op = PairOperand::Pair(pidx);
                    }
                };
                for i in 0..plan.pairs.len() {
                    match plan.pairs[i].kind {
                        PairKind::Binary {
                            mut lhs,
                            mut rhs,
                            op,
                            commutative,
                            folded_load,
                        } => {
                            rewrite_op(&mut lhs, &plan.pair_lookup);
                            rewrite_op(&mut rhs, &plan.pair_lookup);
                            plan.pairs[i].kind = PairKind::Binary {
                                op,
                                lhs,
                                rhs,
                                commutative,
                                folded_load,
                            };
                        }
                        PairKind::PackedImm {
                            mut lhs,
                            mut rhs,
                            op,
                            imm,
                            folded_load,
                        } => {
                            rewrite_op(&mut lhs, &plan.pair_lookup);
                            rewrite_op(&mut rhs, &plan.pair_lookup);
                            plan.pairs[i].kind = PairKind::PackedImm {
                                op,
                                lhs,
                                rhs,
                                imm,
                                folded_load,
                            };
                        }
                        PairKind::ShiftImm { mut src, op, imm } => {
                            rewrite_op(&mut src, &plan.pair_lookup);
                            plan.pairs[i].kind = PairKind::ShiftImm { op, src, imm };
                        }
                        PairKind::ShiftReg { mut src, op, count } => {
                            rewrite_op(&mut src, &plan.pair_lookup);
                            plan.pairs[i].kind = PairKind::ShiftReg { op, src, count };
                        }
                        PairKind::ShuffleImm {
                            mut src,
                            op,
                            imm,
                            folded_load,
                        } => {
                            rewrite_op(&mut src, &plan.pair_lookup);
                            plan.pairs[i].kind = PairKind::ShuffleImm { op, src, imm, folded_load };
                        }
                        PairKind::ShuffleBytes { mut src, mask } => {
                            rewrite_op(&mut src, &plan.pair_lookup);
                            plan.pairs[i].kind = PairKind::ShuffleBytes { src, mask };
                        }
                        PairKind::Pblendvb { mut a, mut b, mut mask } => {
                            rewrite_op(&mut a, &plan.pair_lookup);
                            rewrite_op(&mut b, &plan.pair_lookup);
                            rewrite_op(&mut mask, &plan.pair_lookup);
                            plan.pairs[i].kind = PairKind::Pblendvb { a, b, mask };
                        }
                        PairKind::BinaryConst { op, mut src, imm } => {
                            rewrite_op(&mut src, &plan.pair_lookup);
                            plan.pairs[i].kind = PairKind::BinaryConst { op, src, imm };
                        }
                        PairKind::Fma {
                            precision,
                            mut a,
                            mut b,
                            mut c,
                            folded_load,
                        } => {
                            rewrite_op(&mut a, &plan.pair_lookup);
                            rewrite_op(&mut b, &plan.pair_lookup);
                            rewrite_op(&mut c, &plan.pair_lookup);
                            plan.pairs[i].kind = PairKind::Fma {
                                precision,
                                a,
                                b,
                                c,
                                folded_load,
                            };
                        }
                        _ => {}
                    }
                }
                for act in &mut plan.inst_action {
                    if let InstAction::EmitStore32 { src, .. } = act {
                        rewrite_op(src, &plan.pair_lookup);
                    }
                }
                for e in &mut plan.edge_entries {
                    if let I64EdgeSource::YmmOperand(op) = &mut e.src {
                        rewrite_op(op, &plan.pair_lookup);
                    }
                }
            }
        }

        plan.pair_uses.clear();
        plan.pair_uses.resize(plan.pairs.len(), 0);
        plan.scalar_uses.clear();
        plan.scalar_uses.resize(num_values, 0);
        plan.non_assemble_uses.clear();
        plan.non_assemble_uses.resize(num_values, 0);

        let count_op = |op: PairOperand, pu: &mut [u32], su: &mut [u32], vp: &[(u32, u8)]| match op {
            PairOperand::Pair(p) => pu[p as usize] += 1,
            PairOperand::Broadcast(v) => {
                let (p, _) = vp[v.index()];
                if p != PAIR_NONE {
                    pu[p as usize] += 1;
                }
            }
            PairOperand::Assemble(lo, hi) => {
                su[lo.index()] += 1;
                su[hi.index()] += 1;
            }
        };

        for p_idx in 0..plan.pairs.len() {
            let kind = plan.pairs[p_idx].kind;
            match kind {
                PairKind::Binary { lhs, rhs, .. } | PairKind::PackedImm { lhs, rhs, .. } => {
                    count_op(lhs, &mut plan.pair_uses, &mut plan.scalar_uses, &plan.value_pair);
                    count_op(rhs, &mut plan.pair_uses, &mut plan.scalar_uses, &plan.value_pair);
                }
                PairKind::BinaryConst { src, .. }
                | PairKind::ShiftImm { src, .. }
                | PairKind::ShiftReg { src, .. }
                | PairKind::ShuffleImm { src, .. }
                | PairKind::ShuffleBytes { src, .. } => {
                    count_op(src, &mut plan.pair_uses, &mut plan.scalar_uses, &plan.value_pair);
                }
                PairKind::Pblendvb { a, b, mask } => {
                    count_op(a, &mut plan.pair_uses, &mut plan.scalar_uses, &plan.value_pair);
                    count_op(b, &mut plan.pair_uses, &mut plan.scalar_uses, &plan.value_pair);
                    count_op(mask, &mut plan.pair_uses, &mut plan.scalar_uses, &plan.value_pair);
                }
                PairKind::Fma { a, b, c, .. } => {
                    count_op(a, &mut plan.pair_uses, &mut plan.scalar_uses, &plan.value_pair);
                    count_op(b, &mut plan.pair_uses, &mut plan.scalar_uses, &plan.value_pair);
                    count_op(c, &mut plan.pair_uses, &mut plan.scalar_uses, &plan.value_pair);
                }
                PairKind::Alias(base) => {
                    plan.pair_uses[base as usize] += 1;
                }
                _ => {}
            }
        }
        for i in 0..plan.inst_action.len() {
            match plan.inst_action[i] {
                InstAction::EmitMovemask { pair_idx, .. } | InstAction::EmitSplitBrif { pair_idx, .. } => {
                    plan.pair_uses[pair_idx as usize] += 1;
                }
                InstAction::EmitStore32 { src, .. } => {
                    count_op(src, &mut plan.pair_uses, &mut plan.scalar_uses, &plan.value_pair);
                }
                _ => {}
            }
        }

        for &block in &body.layout {
            if plan.block_skip[block.index()] {
                continue;
            }
            for &inst in &body.blocks[block.index()].insts {
                match plan.inst_action[inst.index()] {
                    InstAction::Normal => {
                        let data = body.insts[inst.index()];
                        if let InstData::Call {
                            callee: nanorust_ir::Callee::Direct(func),
                            args,
                        } = data
                            && matches!(
                                self.module.func(func).name.as_str(),
                                "__nanorust_x86_vptestz256" | "__nanorust_x86_vptestc256" | "__nanorust_x86_vptestnzc256"
                            )
                        {
                            let list = body.list(args);
                            if list.len() == 4 {
                                let a0 = body.resolve(list[0]);
                                let a1 = body.resolve(list[1]);
                                let b0 = body.resolve(list[2]);
                                let b1 = body.resolve(list[3]);
                                if let Some(p) = plan.lookup_pair(a0, a1) {
                                    plan.pair_uses[p as usize] += 1;
                                } else if a0 == a1 {
                                    if !plan.broadcast_needed.contains(&a0) {
                                        plan.broadcast_needed.push(a0);
                                    }
                                    let (p, _) = plan.value_pair[a0.index()];
                                    if p != PAIR_NONE {
                                        plan.pair_uses[p as usize] += 1;
                                    }
                                } else {
                                    plan.scalar_uses[a0.index()] += 1;
                                    plan.scalar_uses[a1.index()] += 1;
                                }
                                if let Some(p) = plan.lookup_pair(b0, b1) {
                                    plan.pair_uses[p as usize] += 1;
                                } else if b0 == b1 {
                                    if !plan.broadcast_needed.contains(&b0) {
                                        plan.broadcast_needed.push(b0);
                                    }
                                    let (p, _) = plan.value_pair[b0.index()];
                                    if p != PAIR_NONE {
                                        plan.pair_uses[p as usize] += 1;
                                    }
                                } else {
                                    plan.scalar_uses[b0.index()] += 1;
                                    plan.scalar_uses[b1.index()] += 1;
                                }
                            }
                            continue;
                        }
                        let visit_call = |plan: &mut Avx2Plan, call: BlockCall| {
                            let ti = body.block_call(call).block.index();
                            let (s_start, s_len) = plan.param_skip_ranges[ti];
                            for (ai, &arg) in body.block_call_args(call).iter().enumerate() {
                                if s_len > 0 && plan.param_skip[s_start as usize + ai] {
                                    continue;
                                }
                                if plan.find_edge_entry(call.0, ai as u32).is_some() {
                                    continue;
                                }
                                let v = body.resolve(arg);
                                plan.scalar_uses[v.index()] += 1;
                                plan.non_assemble_uses[v.index()] += 1;
                            }
                        };
                        match data {
                            InstData::Jump { dest } => visit_call(&mut plan, dest),
                            InstData::Brif {
                                cond,
                                then_dest,
                                else_dest,
                            } => {
                                let v = body.resolve(cond);
                                plan.scalar_uses[v.index()] += 1;
                                plan.non_assemble_uses[v.index()] += 1;
                                visit_call(&mut plan, then_dest);
                                visit_call(&mut plan, else_dest);
                            }
                            InstData::Switch { arg, table } => {
                                let v = body.resolve(arg);
                                plan.scalar_uses[v.index()] += 1;
                                plan.non_assemble_uses[v.index()] += 1;
                                let jt = &body.jump_tables[table.index()];
                                for &(_, call) in &jt.cases {
                                    visit_call(&mut plan, call);
                                }
                                visit_call(&mut plan, jt.default);
                            }
                            InstData::Invoke { args, normal, cleanup, .. } => {
                                for &arg in body.list(args) {
                                    let v = body.resolve(arg);
                                    plan.scalar_uses[v.index()] += 1;
                                    plan.non_assemble_uses[v.index()] += 1;
                                }
                                visit_call(&mut plan, normal);
                                visit_call(&mut plan, cleanup);
                            }
                            _ => {
                                body.for_each_arg(inst, |arg| {
                                    let v = body.resolve(arg);
                                    plan.scalar_uses[v.index()] += 1;
                                    plan.non_assemble_uses[v.index()] += 1;
                                });
                            }
                        }
                    }
                    InstAction::EmitSplitBrif { hit_dest, miss_dest, .. } => {
                        for &arg in body.block_call_args(hit_dest) {
                            let v = body.resolve(arg);
                            plan.scalar_uses[v.index()] += 1;
                            plan.non_assemble_uses[v.index()] += 1;
                        }
                        for &arg in body.block_call_args(miss_dest) {
                            let v = body.resolve(arg);
                            plan.scalar_uses[v.index()] += 1;
                            plan.non_assemble_uses[v.index()] += 1;
                        }
                    }
                    _ => {}
                }
            }
        }
        for i in 0..plan.edge_entries.len() {
            match plan.edge_entries[i].src {
                I64EdgeSource::ScalarVec(src_v) => {
                    plan.scalar_uses[src_v.index()] += 1;
                    plan.non_assemble_uses[src_v.index()] += 1;
                }
                I64EdgeSource::YmmOperand(op) => {
                    count_op(op, &mut plan.pair_uses, &mut plan.scalar_uses, &plan.value_pair);
                }
                _ => {}
            }
        }

        if !self.fast && !plan.i64_pair_params.is_empty() {
            for &block in &body.layout {
                let bi = block.index();
                let (p_start, p_len) = plan.i64_pair_ranges[bi];
                if p_len == 0 {
                    continue;
                }
                let call_start = plan.incoming_starts[bi] as usize;
                let call_end = plan.incoming_starts[bi + 1] as usize;
                for slot in p_start..(p_start + p_len) {
                    let pp = plan.i64_pair_params[slot as usize];
                    if pp.merged_into_v256 {
                        continue;
                    }
                    if plan.non_assemble_uses[pp.vec_val.index()] != 0 {
                        continue;
                    }
                    let mut all_ok = true;
                    let mut any_hi_pair = false;
                    for ci in call_start..call_end {
                        let call = plan.incoming_calls[ci];
                        let Some(I64EdgeSource::ScalarVec(src_v)) = plan.find_edge_entry(call.0, pp.p0_idx) else {
                            all_ok = false;
                            break;
                        };
                        let (p, half) = plan.value_pair[src_v.index()];
                        if p != PAIR_NONE && half == 1 {
                            any_hi_pair = true;
                        } else if self.const_v128_of(src_v, 0).is_some() {
                        } else {
                            all_ok = false;
                            break;
                        }
                    }
                    if !all_ok || !any_hi_pair {
                        continue;
                    }
                    plan.i64_pair_params[slot as usize].hi_lane = true;
                    plan.value_hi_lane_param[pp.vec_val.index()] = slot;
                    for ci in call_start..call_end {
                        let call = plan.incoming_calls[ci];
                        let Some(I64EdgeSource::ScalarVec(src_v)) = plan.find_edge_entry(call.0, pp.p0_idx) else {
                            unreachable!();
                        };
                        plan.scalar_uses[src_v.index()] = plan.scalar_uses[src_v.index()].saturating_sub(1);
                        let (p, half) = plan.value_pair[src_v.index()];
                        let new_src = if p != PAIR_NONE && half == 1 {
                            plan.pair_uses[p as usize] += 1;
                            I64EdgeSource::HiLanePair(p)
                        } else {
                            if !plan.broadcast_needed.contains(&src_v) {
                                plan.broadcast_needed.push(src_v);
                            }
                            I64EdgeSource::HiLaneConst(src_v)
                        };
                        for e in &mut plan.edge_entries {
                            if e.call_id == call.0 && e.param_idx == pp.p0_idx {
                                e.src = new_src;
                            }
                        }
                    }
                }
            }
        }

        if !self.fast && !plan.broadcast_needed.is_empty() {
            let epoch = plan.bump_bcast_epoch(num_values);
            let mut any_seed = false;
            for i in 0..plan.broadcast_needed.len() {
                let v = body.resolve(plan.broadcast_needed[i]);
                if plan.lookup_pair(v, v).is_some()
                    || plan.scalar_uses[v.index()] != 0
                    || plan.value_pair[v.index()].0 != PAIR_NONE
                    || self.const_v128_of(v, 0).is_some()
                {
                    continue;
                }
                if let ValueDef::Result(def_inst, 0) = body.values[v.index()].def
                    && plan.inst_action[def_inst.index()] == InstAction::Normal
                {
                    let promotable = match body.insts[def_inst.index()] {
                        InstData::Load {
                            ty: Type::V128,
                            flags: MemFlags { volatile: false, .. },
                            ..
                        } => true,
                        InstData::Vector { op, lanes, .. } => map_vector_op(op, lanes).is_some(),
                        InstData::VectorShift { op, lanes, args } => {
                            map_shift_imm_op(op, lanes).is_some() && self.const_shift_count_of(args[1], 0).is_some()
                        }
                        _ => false,
                    };
                    if promotable {
                        plan.bcast_mark[v.index()] = epoch;
                        any_seed = true;
                    }
                }
            }
            if any_seed {
                for _ in 0..BCAST_PROMOTE_ROUNDS_MAX {
                    plan.bcast_user_count[..num_values].fill(0);
                    for &block in &body.layout {
                        if plan.block_skip[block.index()] {
                            continue;
                        }
                        for &inst in &body.blocks[block.index()].insts {
                            let results = body.inst_results(inst);
                            if results.len() != 1 || plan.bcast_mark[results[0].index()] != epoch {
                                continue;
                            }
                            match body.insts[inst.index()] {
                                InstData::Vector { args, .. } => {
                                    let a0 = body.resolve(args[0]);
                                    let a1 = body.resolve(args[1]);
                                    plan.bcast_user_count[a0.index()] += 1;
                                    if a1 != a0 {
                                        plan.bcast_user_count[a1.index()] += 1;
                                    } else {
                                        plan.bcast_user_count[a0.index()] += 1;
                                    }
                                }
                                InstData::VectorShift { args, .. } => {
                                    let a0 = body.resolve(args[0]);
                                    plan.bcast_user_count[a0.index()] += 1;
                                }
                                _ => {}
                            }
                        }
                    }
                    let mut grew = false;
                    for &block in &body.layout {
                        if plan.block_skip[block.index()] {
                            continue;
                        }
                        for &inst in &body.blocks[block.index()].insts {
                            if plan.inst_action[inst.index()] != InstAction::Normal {
                                continue;
                            }
                            let results = body.inst_results(inst);
                            if results.len() != 1 {
                                continue;
                            }
                            let v = results[0];
                            if plan.bcast_mark[v.index()] == epoch
                                || plan.bcast_user_count[v.index()] == 0
                                || plan.bcast_user_count[v.index()] != self.s.use_counts[v.index()]
                                || plan.value_pair[v.index()].0 != PAIR_NONE
                                || self.const_v128_of(v, 0).is_some()
                            {
                                continue;
                            }
                            let promotable = match body.insts[inst.index()] {
                                InstData::Load {
                                    ty: Type::V128,
                                    flags: MemFlags { volatile: false, .. },
                                    ..
                                } => true,
                                InstData::Vector { op, lanes, .. } => map_vector_op(op, lanes).is_some(),
                                InstData::VectorShift { op, lanes, args } => {
                                    map_shift_imm_op(op, lanes).is_some() && self.const_shift_count_of(args[1], 0).is_some()
                                }
                                _ => false,
                            };
                            if promotable {
                                plan.bcast_mark[v.index()] = epoch;
                                grew = true;
                            }
                        }
                    }
                    if !grew {
                        break;
                    }
                }

                plan.bcast_order.clear();
                let mut has_load_root = false;
                for &block in &body.layout {
                    if plan.block_skip[block.index()] {
                        continue;
                    }
                    for &inst in &body.blocks[block.index()].insts {
                        let results = body.inst_results(inst);
                        if results.len() == 1 && plan.bcast_mark[results[0].index()] == epoch {
                            if matches!(
                                body.insts[inst.index()],
                                InstData::Load {
                                    ty: Type::V128,
                                    flags: MemFlags { volatile: false, .. },
                                    ..
                                }
                            ) {
                                has_load_root = true;
                            }
                            plan.bcast_order.push((block.index() as u32, results[0], inst));
                        }
                    }
                }
                if has_load_root {
                    for k in 0..plan.bcast_order.len() {
                        let (_bi, v, inst) = plan.bcast_order[k];
                        let kind = match body.insts[inst.index()] {
                            InstData::Load { addr, offset, .. } => PairKind::BroadcastLoad16 {
                                addr: body.resolve(addr),
                                offset,
                            },
                            InstData::Vector { op, lanes, args } => {
                                let (vex_op, commutative) = map_vector_op(op, lanes).expect("checked");
                                let lhs = resolve_operand(&mut plan, args[0], args[0]);
                                let rhs = resolve_operand(&mut plan, args[1], args[1]);
                                PairKind::Binary {
                                    op: vex_op,
                                    lhs,
                                    rhs,
                                    commutative,
                                    folded_load: None,
                                }
                            }
                            InstData::VectorShift { op, lanes, args } => {
                                let sop = map_shift_imm_op(op, lanes).expect("checked");
                                let c = self.const_shift_count_of(args[1], 0).expect("checked");
                                let src = resolve_operand(&mut plan, args[0], args[0]);
                                PairKind::ShiftImm {
                                    op: sop,
                                    src,
                                    imm: c.min(255) as u8,
                                }
                            }
                            _ => unreachable!(),
                        };
                        let pair_idx = register_pair(&mut plan, v, v, kind);
                        plan.pair_uses.push(1);
                        plan.inst_action[inst.index()] = InstAction::EmitPair(pair_idx);
                    }
                }
            }
        }

        let const_pair_op = |plan_ref: &Avx2Plan, op: PairOperand| -> Option<u128> {
            match op {
                PairOperand::Broadcast(v) => self.const_v128_of(v, 0),
                PairOperand::Pair(idx) => {
                    let p = plan_ref.pairs[idx as usize];
                    match p.kind {
                        PairKind::Broadcast { v } => self.const_v128_of(v, 0),
                        _ => None,
                    }
                }
                PairOperand::Assemble(_, _) => None,
            }
        };

        if !self.fast {
            for i in 0..plan.pairs.len() {
                if plan.pairs[i].folded_away {
                    continue;
                }
                let PairKind::Binary {
                    op: op @ (VexPackedOp::Vpand | VexPackedOp::Vpor),
                    lhs,
                    rhs,
                    folded_load: None,
                    ..
                } = plan.pairs[i].kind
                else {
                    continue;
                };
                if lhs == rhs
                    && let PairOperand::Pair(base) = lhs
                {
                    plan.pairs[i].kind = PairKind::Alias(base);
                    plan.pair_uses[base as usize] = plan.pair_uses[base as usize].saturating_sub(1);
                    continue;
                }
                let try_idem = |cand: PairOperand, other: PairOperand| -> Option<u32> {
                    let PairOperand::Pair(inner_idx) = cand else {
                        return None;
                    };
                    let c2 = const_pair_op(&plan, other)?;
                    let PairKind::Binary {
                        op: inner_op,
                        lhs: il,
                        rhs: ir,
                        folded_load: None,
                        ..
                    } = plan.pairs[inner_idx as usize].kind
                    else {
                        return None;
                    };
                    if inner_op != op {
                        return None;
                    }
                    let c1 = const_pair_op(&plan, ir).or_else(|| const_pair_op(&plan, il))?;
                    let ok = match op {
                        VexPackedOp::Vpand => (c1 & c2) == c1,
                        VexPackedOp::Vpor => (c1 | c2) == c1,
                        _ => false,
                    };
                    if ok { Some(inner_idx) } else { None }
                };
                if let Some(inner_idx) = try_idem(lhs, rhs).or_else(|| try_idem(rhs, lhs)) {
                    plan.pairs[i].kind = PairKind::Alias(inner_idx);
                }
            }

            let effective_block = |inst: Inst, ib: &[u32]| -> u32 {
                if !self.s.sunk_to_block.is_empty() {
                    let s = self.s.sunk_to_block[inst.index()];
                    if s != crate::lower::BLOCK_NONE {
                        return s;
                    }
                }
                ib[inst.index()]
            };

            let all_scalar_uses_in = |plan_ref: &Avx2Plan, vals: &[Value], def_blk: u32, target_blk: u32, term_inst: Inst| -> bool {
                for &v in vals {
                    if plan_ref.scalar_uses[v.index()] == 0 {
                        continue;
                    }
                    for &blk in &body.layout {
                        if plan_ref.block_skip[blk.index()] {
                            continue;
                        }
                        for &inst in &body.blocks[blk.index()].insts {
                            if inst == term_inst {
                                let mut used_in_term = false;
                                body.for_each_arg(inst, |arg| {
                                    if body.resolve(arg) == v {
                                        used_in_term = true;
                                    }
                                });
                                if used_in_term {
                                    return false;
                                }
                                continue;
                            }
                            if !matches!(plan_ref.inst_action[inst.index()], InstAction::Normal) {
                                continue;
                            }
                            let mut used = false;
                            body.for_each_arg(inst, |arg| {
                                if body.resolve(arg) == v {
                                    used = true;
                                }
                            });
                            if used {
                                let eb = effective_block(inst, &plan_ref.inst_block);
                                if eb == def_blk || !self.dominates_block(target_blk, eb) {
                                    return false;
                                }
                            }
                        }
                    }
                    for e in &plan_ref.edge_entries {
                        if let I64EdgeSource::ScalarVec(sv) = e.src
                            && body.resolve(sv) == v
                        {
                            return false;
                        }
                    }
                }
                true
            };

            let mut defer_pairs: Vec<(u32, u32)> = Vec::new();
            for &block in &body.layout {
                if plan.block_skip[block.index()] {
                    continue;
                }
                let bi = block.index() as u32;
                let Some(term) = body.terminator(block) else {
                    continue;
                };
                if plan.inst_action[term.index()] != InstAction::Normal {
                    continue;
                }
                let InstData::Brif {
                    cond,
                    then_dest,
                    else_dest,
                } = body.insts[term.index()]
                else {
                    continue;
                };
                let cond_v = body.resolve(cond);
                if self.s.use_counts[cond_v.index()] != 1 {
                    continue;
                }
                let ValueDef::Result(cmp_inst, 0) = body.values[cond_v.index()].def else {
                    continue;
                };
                if plan.inst_block[cmp_inst.index()] != bi || plan.inst_action[cmp_inst.index()] != InstAction::Normal {
                    continue;
                }
                let InstData::Icmp {
                    cond: icc @ (nanorust_ir::IntCC::Eq | nanorust_ir::IntCC::Ne),
                    args: cmp_args,
                } = body.insts[cmp_inst.index()]
                else {
                    continue;
                };
                let ca0 = body.resolve(cmp_args[0]);
                let ca1 = body.resolve(cmp_args[1]);
                let mm_v = if body.value_type(ca0) == Type::I32 && self.const_of(ca1).is_some_and(|c| (c & 0xffff_ffff) == 0xffff_ffff) {
                    ca0
                } else if body.value_type(ca1) == Type::I32 && self.const_of(ca0).is_some_and(|c| (c & 0xffff_ffff) == 0xffff_ffff) {
                    ca1
                } else {
                    continue;
                };
                if self.s.use_counts[mm_v.index()] != 1 {
                    continue;
                }
                let ValueDef::Result(mm_inst, 0) = body.values[mm_v.index()].def else {
                    continue;
                };
                if plan.inst_block[mm_inst.index()] != bi {
                    continue;
                }
                let InstAction::EmitMovemask {
                    op: MovmskOp::Pmovmskb,
                    pair_idx: cmp_pair,
                } = plan.inst_action[mm_inst.index()]
                else {
                    continue;
                };
                let cp = plan.pairs[cmp_pair as usize];
                if cp.folded_away
                    || plan.pair_uses[cmp_pair as usize] != 1
                    || plan.scalar_uses[cp.lo.index()] != 0
                    || plan.scalar_uses[cp.hi.index()] != 0
                {
                    continue;
                }
                let PairKind::Binary {
                    op: VexPackedOp::Vpcmpeqb | VexPackedOp::Vpcmpeqw | VexPackedOp::Vpcmpeqd | VexPackedOp::Vpcmpeqq,
                    lhs,
                    rhs,
                    folded_load: None,
                    ..
                } = cp.kind
                else {
                    continue;
                };
                let x_op = if const_pair_op(&plan, rhs) == Some(0) {
                    lhs
                } else if const_pair_op(&plan, lhs) == Some(0) {
                    rhs
                } else {
                    continue;
                };
                let (zero_dest, nonzero_dest) = if icc == nanorust_ir::IntCC::Eq {
                    (then_dest, else_dest)
                } else {
                    (else_dest, then_dest)
                };
                plan.pairs[cmp_pair as usize].folded_away = true;
                if let ValueDef::Result(def_i, 0) = body.values[cp.hi.index()].def
                    && plan.inst_action[def_i.index()] == InstAction::EmitPair(cmp_pair)
                {
                    plan.inst_action[def_i.index()] = InstAction::Skip;
                }
                plan.inst_action[mm_inst.index()] = InstAction::Skip;
                plan.inst_action[cmp_inst.index()] = InstAction::Skip;
                if let PairOperand::Pair(xi) = x_op {
                    plan.pair_uses[xi as usize] = plan.pair_uses[xi as usize].saturating_sub(1);
                }

                let mut pt_a = x_op;
                let mut pt_b = x_op;
                let mut defer_and_pair = PAIR_NONE;
                if let PairOperand::Pair(x_idx) = x_op {
                    let xp = plan.pairs[x_idx as usize];
                    if !xp.folded_away
                        && plan.pair_uses[x_idx as usize] == 0
                        && let PairKind::Binary {
                            op: VexPackedOp::Vpand,
                            lhs: xa @ PairOperand::Pair(pa),
                            rhs: xb @ PairOperand::Pair(pb),
                            folded_load: None,
                            ..
                        } = xp.kind
                        && !plan.pairs[pa as usize].folded_away
                        && !plan.pairs[pb as usize].folded_away
                        && let ValueDef::Result(x_def, 0) = body.values[xp.hi.index()].def
                        && plan.inst_block[x_def.index()] == bi
                    {
                        if plan.scalar_uses[xp.lo.index()] == 0 && plan.scalar_uses[xp.hi.index()] == 0 {
                            plan.pairs[x_idx as usize].folded_away = true;
                            plan.inst_action[x_def.index()] = InstAction::Skip;
                            pt_a = xa;
                            pt_b = xb;
                        } else if self.s.dom_valid {
                            let nz_blk = body.block_call(nonzero_dest).block.index() as u32;
                            if nz_blk != bi
                                && self.s.incoming[nz_blk as usize] == 1
                                && self.s.layout_pos[bi as usize] < self.s.layout_pos[nz_blk as usize]
                                && !body.blocks[nz_blk as usize].catch
                                && !(self.has_invoke && self.s.cleanup_targets[nz_blk as usize])
                                && all_scalar_uses_in(&plan, &[xp.lo, xp.hi], bi, nz_blk, term)
                            {
                                plan.pairs[x_idx as usize].folded_away = true;
                                plan.inst_action[x_def.index()] = InstAction::Skip;
                                pt_a = xa;
                                pt_b = xb;
                                defer_and_pair = x_idx;
                                defer_pairs.push((nz_blk, x_idx));
                            }
                        }
                    }
                    if defer_and_pair == PAIR_NONE && pt_a == x_op {
                        plan.pair_uses[x_idx as usize] += 1;
                    }
                }
                plan.inst_action[term.index()] = InstAction::EmitPtestBrif {
                    a: pt_a,
                    b: pt_b,
                    zero_dest,
                    nonzero_dest,
                    defer_and_pair,
                };
            }

            if !defer_pairs.is_empty() {
                plan.defer_pair_start.clear();
                plan.defer_pair_start.resize(num_blocks + 1, 0);
                for &(blk, _) in &defer_pairs {
                    plan.defer_pair_start[blk as usize + 1] += 1;
                }
                for b in 0..num_blocks {
                    plan.defer_pair_start[b + 1] += plan.defer_pair_start[b];
                }
                plan.defer_pair_list.clear();
                plan.defer_pair_list.resize(defer_pairs.len(), 0);
                for &(blk, pidx) in &defer_pairs {
                    let slot = &mut plan.defer_pair_start[blk as usize];
                    plan.defer_pair_list[*slot as usize] = pidx;
                    *slot += 1;
                }
                for b in (1..=num_blocks).rev() {
                    plan.defer_pair_start[b] = plan.defer_pair_start[b - 1];
                }
                plan.defer_pair_start[0] = 0;
            }

            for i in 0..plan.pairs.len() {
                if plan.pairs[i].folded_away {
                    continue;
                }
                let PairKind::Binary {
                    op: op @ (VexPackedOp::Vpand | VexPackedOp::Vpor | VexPackedOp::Vpxor),
                    lhs,
                    rhs,
                    commutative: true,
                    folded_load: None,
                } = plan.pairs[i].kind
                else {
                    continue;
                };
                if let Some(imm) = const_pair_op(&plan, rhs)
                    && imm != 0
                    && imm != u128::MAX
                {
                    plan.pairs[i].kind = PairKind::BinaryConst { op, src: lhs, imm };
                } else if let Some(imm) = const_pair_op(&plan, lhs)
                    && imm != 0
                    && imm != u128::MAX
                {
                    plan.pairs[i].kind = PairKind::BinaryConst { op, src: rhs, imm };
                }
            }
        }

        let mut hi_extracts: Vec<(u32, u32)> = Vec::new();
        for p_idx in 0..plan.pairs.len() {
            let p = plan.pairs[p_idx];
            if p.lo != p.hi && plan.scalar_uses[p.hi.index()] > 0 {
                plan.pairs[p_idx].hi_needs_extract = true;
                if !self.fast && self.s.dom_valid {
                    let def_blk = match body.values[p.hi.index()].def {
                        ValueDef::Result(def_i, 0) => plan.inst_block[def_i.index()],
                        ValueDef::Param(def_b, _) => def_b.index() as u32,
                        _ => crate::lower::BLOCK_NONE,
                    };
                    if def_blk != crate::lower::BLOCK_NONE
                        && let Some(term) = body.terminator(Block(def_blk))
                        && let InstData::Brif { then_dest, else_dest, .. } = body.insts[term.index()]
                    {
                        let t0 = body.block_call(then_dest).block.index() as u32;
                        let t1 = body.block_call(else_dest).block.index() as u32;
                        if t0 != t1 {
                            let mut chosen = crate::lower::BLOCK_NONE;
                            let mut rejected = false;
                            let v_hi = p.hi;
                            for &blk in &body.layout {
                                if plan.block_skip[blk.index()] {
                                    continue;
                                }
                                for &inst in &body.blocks[blk.index()].insts {
                                    let is_use_inst = match plan.inst_action[inst.index()] {
                                        InstAction::Normal => true,
                                        InstAction::EmitSplitBrif { .. } | InstAction::EmitPtestBrif { .. } => inst == term,
                                        _ => false,
                                    };
                                    if !is_use_inst {
                                        continue;
                                    }
                                    let check_call = |call: BlockCall| -> bool {
                                        let ti = body.block_call(call).block.index();
                                        let (s_start, s_len) = plan.param_skip_ranges[ti];
                                        for (ai, &arg) in body.block_call_args(call).iter().enumerate() {
                                            if s_len > 0 && plan.param_skip[s_start as usize + ai] {
                                                continue;
                                            }
                                            if plan.find_edge_entry(call.0, ai as u32).is_some() {
                                                continue;
                                            }
                                            if body.resolve(arg) == v_hi {
                                                return true;
                                            }
                                        }
                                        false
                                    };
                                    let mut used = false;
                                    match body.insts[inst.index()] {
                                        InstData::Jump { dest } => used = check_call(dest),
                                        InstData::Brif {
                                            cond,
                                            then_dest,
                                            else_dest,
                                        } => {
                                            used = body.resolve(cond) == v_hi || check_call(then_dest) || check_call(else_dest);
                                        }
                                        InstData::Switch { arg, table } => {
                                            let jt = &body.jump_tables[table.index()];
                                            used = body.resolve(arg) == v_hi
                                                || check_call(jt.default)
                                                || jt.cases.iter().any(|&(_, call)| check_call(call));
                                        }
                                        InstData::Invoke { args, normal, cleanup, .. } => {
                                            used = body.list(args).iter().any(|&arg| body.resolve(arg) == v_hi)
                                                || check_call(normal)
                                                || check_call(cleanup);
                                        }
                                        _ => {
                                            body.for_each_arg(inst, |arg| {
                                                if body.resolve(arg) == v_hi {
                                                    used = true;
                                                }
                                            });
                                        }
                                    }
                                    if !used {
                                        continue;
                                    }
                                    let eb = if !self.s.sunk_to_block.is_empty()
                                        && self.s.sunk_to_block[inst.index()] != crate::lower::BLOCK_NONE
                                    {
                                        self.s.sunk_to_block[inst.index()]
                                    } else {
                                        plan.inst_block[inst.index()]
                                    };
                                    if eb == def_blk {
                                        rejected = true;
                                        break;
                                    }
                                    let hit = if t0 != def_blk && self.dominates_block(t0, eb) {
                                        t0
                                    } else if t1 != def_blk && self.dominates_block(t1, eb) {
                                        t1
                                    } else {
                                        rejected = true;
                                        break;
                                    };
                                    if chosen == crate::lower::BLOCK_NONE {
                                        chosen = hit;
                                    } else if chosen != hit {
                                        rejected = true;
                                        break;
                                    }
                                }
                                if rejected {
                                    break;
                                }
                            }
                            if !rejected && chosen != crate::lower::BLOCK_NONE {
                                for e in &plan.edge_entries {
                                    if let I64EdgeSource::ScalarVec(sv) = e.src
                                        && body.resolve(sv) == v_hi
                                    {
                                        rejected = true;
                                        break;
                                    }
                                }
                            }
                            if !rejected
                                && chosen != crate::lower::BLOCK_NONE
                                && chosen != def_blk
                                && self.s.incoming[chosen as usize] == 1
                                && self.s.layout_pos[def_blk as usize] < self.s.layout_pos[chosen as usize]
                                && !body.blocks[chosen as usize].catch
                                && !(self.has_invoke && self.s.cleanup_targets[chosen as usize])
                            {
                                plan.pairs[p_idx].hi_extract_block = chosen;
                                hi_extracts.push((chosen, p_idx as u32));
                            }
                        }
                    }
                }
            }
        }
        if !hi_extracts.is_empty() {
            plan.hi_extract_start.clear();
            plan.hi_extract_start.resize(num_blocks + 1, 0);
            for &(blk, _) in &hi_extracts {
                plan.hi_extract_start[blk as usize + 1] += 1;
            }
            for b in 0..num_blocks {
                plan.hi_extract_start[b + 1] += plan.hi_extract_start[b];
            }
            plan.hi_extract_pairs.clear();
            plan.hi_extract_pairs.resize(hi_extracts.len(), 0);
            for &(blk, pidx) in &hi_extracts {
                let slot = &mut plan.hi_extract_start[blk as usize];
                plan.hi_extract_pairs[*slot as usize] = pidx;
                *slot += 1;
            }
            for b in (1..=num_blocks).rev() {
                plan.hi_extract_start[b] = plan.hi_extract_start[b - 1];
            }
            plan.hi_extract_start[0] = 0;
        }

        plan.bcast_still_used.clear();
        plan.bcast_still_used.resize(num_values, false);
        let mark_bcast_op = |op: PairOperand, used: &mut [bool]| {
            if let PairOperand::Broadcast(v) = op {
                used[body.resolve(v).index()] = true;
            }
        };
        for p_idx in 0..plan.pairs.len() {
            let p = plan.pairs[p_idx];
            if p.folded_away && !plan.defer_pair_list.contains(&(p_idx as u32)) {
                continue;
            }
            match p.kind {
                PairKind::Binary { lhs, rhs, .. } | PairKind::PackedImm { lhs, rhs, .. } => {
                    mark_bcast_op(lhs, &mut plan.bcast_still_used);
                    mark_bcast_op(rhs, &mut plan.bcast_still_used);
                }
                PairKind::BinaryConst { src, .. }
                | PairKind::ShiftImm { src, .. }
                | PairKind::ShiftReg { src, .. }
                | PairKind::ShuffleImm { src, .. }
                | PairKind::ShuffleBytes { src, .. } => {
                    mark_bcast_op(src, &mut plan.bcast_still_used);
                }
                PairKind::Pblendvb { a, b, mask } => {
                    mark_bcast_op(a, &mut plan.bcast_still_used);
                    mark_bcast_op(b, &mut plan.bcast_still_used);
                    mark_bcast_op(mask, &mut plan.bcast_still_used);
                }
                PairKind::Fma { a, b, c, .. } => {
                    mark_bcast_op(a, &mut plan.bcast_still_used);
                    mark_bcast_op(b, &mut plan.bcast_still_used);
                    mark_bcast_op(c, &mut plan.bcast_still_used);
                }
                _ => {}
            }
        }
        for i in 0..plan.inst_action.len() {
            match plan.inst_action[i] {
                InstAction::EmitStore32 { src, .. } => mark_bcast_op(src, &mut plan.bcast_still_used),
                InstAction::EmitPtestBrif { a, b, .. } => {
                    mark_bcast_op(a, &mut plan.bcast_still_used);
                    mark_bcast_op(b, &mut plan.bcast_still_used);
                }
                InstAction::Normal => {
                    if let InstData::Call {
                        callee: nanorust_ir::Callee::Direct(func),
                        args,
                    } = body.insts[i]
                        && matches!(
                            self.module.func(func).name.as_str(),
                            "__nanorust_x86_vptestz256" | "__nanorust_x86_vptestc256" | "__nanorust_x86_vptestnzc256"
                        )
                    {
                        let list = body.list(args);
                        if list.len() == 4 {
                            let a0 = body.resolve(list[0]);
                            let a1 = body.resolve(list[1]);
                            let b0 = body.resolve(list[2]);
                            let b1 = body.resolve(list[3]);
                            if a0 == a1 {
                                plan.bcast_still_used[a0.index()] = true;
                            }
                            if b0 == b1 {
                                plan.bcast_still_used[b0.index()] = true;
                            }
                        }
                    }
                }
                _ => {}
            }
        }
        for e in &plan.edge_entries {
            match e.src {
                I64EdgeSource::HiLaneConst(v) => plan.bcast_still_used[body.resolve(v).index()] = true,
                I64EdgeSource::YmmOperand(op) => mark_bcast_op(op, &mut plan.bcast_still_used),
                _ => {}
            }
        }

        plan.const_bcasts.clear();
        let bcast_count = plan.broadcast_needed.len();
        for bi in 0..bcast_count {
            let v = plan.broadcast_needed[bi];
            if plan.lookup_pair(v, v).is_some() {
                continue;
            }
            let const_imm = self.const_v128_of(v, 0);
            let is_const_v128 = const_imm.is_some();
            if !plan.bcast_still_used[v.index()] {
                if is_const_v128
                    && plan.scalar_uses[v.index()] == 0
                    && let ValueDef::Result(def_inst, 0) = body.values[v.index()].def
                    && plan.inst_action[def_inst.index()] == InstAction::Normal
                {
                    plan.inst_action[def_inst.index()] = InstAction::Skip;
                    self.skip_const_v128_chain(v, &mut plan.inst_action, 0);
                }
                continue;
            }
            let (vp, _) = plan.value_pair[v.index()];
            if vp != PAIR_NONE && !is_const_v128 {
                continue;
            }
            if !self.fast
                && let Some(imm) = const_imm
                && let ValueDef::Result(def_inst, 0) = body.values[v.index()].def
                && plan.inst_action[def_inst.index()] == InstAction::Normal
            {
                let def_blk = plan.inst_block[def_inst.index()];
                if let Some(&(_, _, existing_pair)) = plan
                    .const_bcasts
                    .iter()
                    .find(|&&(cb, ci, _)| ci == imm && (cb == def_blk || (self.s.dom_valid && self.dominates_block(cb, def_blk))))
                {
                    plan.pair_lookup.insert((v.0, v.0), existing_pair);
                    if plan.scalar_uses[v.index()] == 0 {
                        plan.inst_action[def_inst.index()] = InstAction::Skip;
                        self.skip_const_v128_chain(v, &mut plan.inst_action, 0);
                    }
                    continue;
                }
            }
            let pair_idx = plan.pairs.len() as u32;
            plan.pairs.push(YmmPair {
                lo: v,
                hi: v,
                kind: PairKind::Broadcast { v },
                hi_needs_extract: false,
                hi_extract_block: crate::lower::BLOCK_NONE,
                folded_away: false,
                reg: None,
            });
            plan.pair_uses.push(1);
            plan.pair_lookup.insert((v.0, v.0), pair_idx);
            if let ValueDef::Result(def_inst, 0) = body.values[v.index()].def
                && plan.inst_action[def_inst.index()] == InstAction::Normal
            {
                let is_splat = matches!(body.insts[def_inst.index()], InstData::Splat { .. });
                let is_load16 = matches!(
                    body.insts[def_inst.index()],
                    InstData::Load {
                        ty: Type::V128,
                        flags: MemFlags { volatile: false, .. },
                        ..
                    }
                );
                if is_const_v128 || is_splat {
                    self.s.val_flags[v.index()] |= crate::lower::VAL_HOISTED;
                    plan.inst_action[def_inst.index()] = InstAction::EmitBroadcast {
                        pair_idx,
                        skip_scalar_def: true,
                    };
                    if let Some(imm) = const_imm {
                        plan.const_bcasts.push((plan.inst_block[def_inst.index()], imm, pair_idx));
                        self.skip_const_v128_chain(v, &mut plan.inst_action, 0);
                    }
                } else if is_load16 && plan.scalar_uses[v.index()] == 0 {
                    let InstData::Load { addr, offset, .. } = body.insts[def_inst.index()] else {
                        unreachable!();
                    };
                    plan.pairs[pair_idx as usize].kind = PairKind::BroadcastLoad16 {
                        addr: body.resolve(addr),
                        offset,
                    };
                    plan.inst_action[def_inst.index()] = InstAction::EmitPair(pair_idx);
                } else {
                    plan.inst_action[def_inst.index()] = InstAction::EmitBroadcast {
                        pair_idx,
                        skip_scalar_def: false,
                    };
                }
            }
        }

        if !self.fast {
            for i in 0..plan.pairs.len() {
                let Some((addr_a, off_a, emit_a)) = load_pair_info(plan.pairs[i].kind) else {
                    continue;
                };
                if plan.inst_action[emit_a.index()] != InstAction::EmitPair(i as u32) {
                    continue;
                }
                let blk_a = plan.inst_block[emit_a.index()];
                let pos_a = plan.inst_pos[emit_a.index()] as usize;
                let (canon_a, coff_a) = self.canonical_base_offset(addr_a, off_a);
                for j in (i + 1)..plan.pairs.len() {
                    let Some((addr_b, off_b, emit_b)) = load_pair_info(plan.pairs[j].kind) else {
                        continue;
                    };
                    if plan.inst_action[emit_b.index()] != InstAction::EmitPair(j as u32) {
                        continue;
                    }
                    if plan.inst_block[emit_b.index()] != blk_a {
                        continue;
                    }
                    let (canon_b, coff_b) = self.canonical_base_offset(addr_b, off_b);
                    if canon_a != canon_b || coff_a != coff_b {
                        continue;
                    }
                    let pos_b = plan.inst_pos[emit_b.index()] as usize;
                    let (earlier, later, p_lo, p_hi) = if pos_a < pos_b {
                        (i, j, pos_a, pos_b)
                    } else if pos_b < pos_a {
                        (j, i, pos_b, pos_a)
                    } else {
                        continue;
                    };
                    let blk_insts = &body.blocks[blk_a as usize].insts;
                    let clean = ((p_lo + 1)..p_hi).all(|k| !has_mem_barrier(self.module, &body.insts[blk_insts[k].index()]));
                    if clean {
                        plan.pairs[later].kind = PairKind::Alias(earlier as u32);
                        plan.pair_uses[earlier] += 2;
                        if later == i {
                            break;
                        }
                    }
                }
            }
        }

        for i in 0..plan.pairs.len() {
            let PairKind::Binary {
                op: VexPackedOp::Vpand,
                lhs,
                rhs,
                folded_load: None,
                ..
            } = plan.pairs[i].kind
            else {
                continue;
            };
            let try_fold_not = |cand: PairOperand, other: PairOperand| -> Option<(u32, PairOperand, PairOperand)> {
                let PairOperand::Pair(xor_idx) = cand else {
                    return None;
                };
                if xor_idx as usize >= plan.pair_uses.len() || plan.pair_uses[xor_idx as usize] != 1 {
                    return None;
                }
                let xp = plan.pairs[xor_idx as usize];
                if plan.scalar_uses[xp.lo.index()] != 0 || plan.scalar_uses[xp.hi.index()] != 0 {
                    return None;
                }
                let PairKind::Binary {
                    op: VexPackedOp::Vpxor,
                    lhs: xl,
                    rhs: xr,
                    folded_load: None,
                    ..
                } = xp.kind
                else {
                    return None;
                };
                if let PairOperand::Broadcast(v) = xr
                    && self.is_all_ones_v128(v)
                {
                    return Some((xor_idx, xl, other));
                }
                if let PairOperand::Broadcast(v) = xl
                    && self.is_all_ones_v128(v)
                {
                    return Some((xor_idx, xr, other));
                }
                None
            };
            if let Some((xor_idx, not_op, other_op)) = try_fold_not(lhs, rhs).or_else(|| try_fold_not(rhs, lhs)) {
                plan.pairs[xor_idx as usize].folded_away = true;
                plan.pairs[i].kind = PairKind::Binary {
                    op: VexPackedOp::Vpandn,
                    lhs: not_op,
                    rhs: other_op,
                    commutative: false,
                    folded_load: None,
                };
            }
        }

        for i in 0..plan.pairs.len() {
            let user_inst = match body.values[plan.pairs[i].hi.index()].def {
                ValueDef::Result(inst, 0) => inst,
                _ => continue,
            };
            let user_blk = plan.inst_block[user_inst.index()];
            let user_pos = plan.inst_pos[user_inst.index()] as usize;
            let try_fold_load = |plan_ref: &Avx2Plan, cand: PairOperand| -> Option<(u32, Inst)> {
                let PairOperand::Pair(load_idx) = cand else {
                    return None;
                };
                if load_idx as usize >= plan_ref.pair_uses.len() || plan_ref.pair_uses[load_idx as usize] != 1 {
                    return None;
                }
                let lp = plan_ref.pairs[load_idx as usize];
                if lp.folded_away || plan_ref.scalar_uses[lp.lo.index()] != 0 || plan_ref.scalar_uses[lp.hi.index()] != 0 {
                    return None;
                }
                let (_, _, load_emit_inst) = load_pair_info(lp.kind)?;
                if plan_ref.inst_action[load_emit_inst.index()] != InstAction::EmitPair(load_idx) {
                    return None;
                }
                if plan_ref.inst_block[load_emit_inst.index()] != user_blk {
                    return None;
                }
                let load_pos = plan_ref.inst_pos[load_emit_inst.index()] as usize;
                if load_pos >= user_pos {
                    return None;
                }
                let blk_insts = &body.blocks[user_blk as usize].insts;
                for k in (load_pos + 1)..user_pos {
                    if has_mem_barrier(self.module, &body.insts[blk_insts[k].index()]) {
                        return None;
                    }
                }
                Some((load_idx, load_emit_inst))
            };

            match plan.pairs[i].kind {
                PairKind::Binary {
                    op,
                    lhs,
                    rhs,
                    commutative,
                    folded_load: None,
                } if !op.is_xmm_count() => {
                    let chosen = try_fold_load(&plan, rhs).map(|(li, ei)| (li, ei, lhs)).or_else(|| {
                        if commutative {
                            try_fold_load(&plan, lhs).map(|(li, ei)| (li, ei, rhs))
                        } else {
                            None
                        }
                    });
                    if let Some((load_idx, emit_inst, reg_op)) = chosen {
                        plan.pairs[load_idx as usize].folded_away = true;
                        plan.inst_action[emit_inst.index()] = InstAction::Skip;
                        plan.pairs[i].kind = PairKind::Binary {
                            op,
                            lhs: reg_op,
                            rhs: PairOperand::Pair(load_idx),
                            commutative,
                            folded_load: Some(load_idx),
                        };
                    }
                }
                PairKind::ShuffleImm {
                    op,
                    src,
                    imm,
                    folded_load: None,
                } => {
                    if let Some((load_idx, emit_inst)) = try_fold_load(&plan, src) {
                        plan.pairs[load_idx as usize].folded_away = true;
                        plan.inst_action[emit_inst.index()] = InstAction::Skip;
                        plan.pairs[i].kind = PairKind::ShuffleImm {
                            op,
                            src,
                            imm,
                            folded_load: Some(load_idx),
                        };
                    }
                }
                PairKind::PackedImm {
                    op,
                    lhs,
                    rhs,
                    imm,
                    folded_load: None,
                } => {
                    if let Some((load_idx, emit_inst)) = try_fold_load(&plan, rhs) {
                        plan.pairs[load_idx as usize].folded_away = true;
                        plan.inst_action[emit_inst.index()] = InstAction::Skip;
                        plan.pairs[i].kind = PairKind::PackedImm {
                            op,
                            lhs,
                            rhs,
                            imm,
                            folded_load: Some(load_idx),
                        };
                    }
                }
                PairKind::Fma {
                    precision,
                    a,
                    b,
                    c,
                    folded_load: None,
                } => {
                    let chosen = try_fold_load(&plan, b)
                        .map(|(li, ei)| (li, ei, a))
                        .or_else(|| try_fold_load(&plan, a).map(|(li, ei)| (li, ei, b)));
                    if let Some((load_idx, emit_inst, reg_op)) = chosen {
                        plan.pairs[load_idx as usize].folded_away = true;
                        plan.inst_action[emit_inst.index()] = InstAction::Skip;
                        plan.pairs[i].kind = PairKind::Fma {
                            precision,
                            a: reg_op,
                            b: PairOperand::Pair(load_idx),
                            c,
                            folded_load: Some(load_idx),
                        };
                    }
                }
                _ => {}
            }
        }

        if crate::lower::has_avx512(self.features) {
            self.fold_ymm_rotates(&mut plan);
            self.fold_ymm_ternlog(&mut plan);
            self.fold_128_evex_rotates(&mut plan);
            self.fold_128_evex_ternlog(&mut plan);
            self.build_zmm_quads(&mut plan);
        }

        let num_pairs = plan.pairs.len();
        let mut emitted_pair = vec![false; num_pairs];
        let mut binds_lo = vec![false; num_pairs];
        for &act in &plan.inst_action {
            match act {
                InstAction::EmitPair(pair_idx) => {
                    let pi = pair_idx as usize;
                    if pi < num_pairs && !plan.pairs[pi].folded_away {
                        emitted_pair[pi] = true;
                        binds_lo[pi] = true;
                    }
                }
                InstAction::EmitBroadcast { pair_idx, skip_scalar_def } => {
                    let pi = pair_idx as usize;
                    if pi < num_pairs {
                        emitted_pair[pi] = true;
                        if skip_scalar_def {
                            binds_lo[pi] = true;
                        }
                    }
                }
                InstAction::EmitI64PairBind { slot_idx } => {
                    let pp = plan.i64_pair_params[slot_idx as usize];
                    if self.s.vals[pp.vec_val.index()].is_none() {
                        self.s.vals[pp.vec_val.index()] = Some(Vals::One(pp.vreg));
                    }
                }
                _ => {}
            }
        }
        for &pair_idx in &plan.defer_pair_list {
            let pi = pair_idx as usize;
            if pi < num_pairs && !plan.pairs[pi].folded_away {
                emitted_pair[pi] = true;
                binds_lo[pi] = true;
            }
        }
        for &vp in &plan.v128_pair_params {
            let pi = vp.pair_idx as usize;
            if pi < num_pairs {
                emitted_pair[pi] = true;
                if body.value_type(plan.pairs[pi].lo) == Type::V128 {
                    binds_lo[pi] = true;
                }
            }
        }
        for i in 0..num_pairs {
            if emitted_pair[i]
                && !plan.pairs[i].folded_away
                && !matches!(plan.pairs[i].kind, PairKind::Alias(_))
                && plan.pairs[i].reg.is_none()
            {
                plan.pairs[i].reg = Some(self.s.func.vreg(RegClass::Float));
            }
        }
        for i in 0..num_pairs {
            if let PairKind::Alias(mut cur) = plan.pairs[i].kind {
                for _ in 0..num_pairs {
                    if let PairKind::Alias(next) = plan.pairs[cur as usize].kind {
                        cur = next;
                    } else {
                        break;
                    }
                }
                if let Some(r) = plan.pairs[cur as usize].reg {
                    plan.pairs[i].reg = Some(r);
                }
            }
        }
        for i in 0..num_pairs {
            if binds_lo[i]
                && let Some(r) = plan.pairs[i].reg
                && self.s.vals[plan.pairs[i].lo.index()].is_none()
            {
                self.s.vals[plan.pairs[i].lo.index()] = Some(Vals::One(r));
            }
        }
        for quad in &mut plan.quads {
            if let ZmmKind::BlockParam { vreg } = quad.kind {
                quad.reg = Some(vreg);
            } else if quad.reg.is_none() {
                quad.reg = Some(self.s.func.vreg(RegClass::Float));
            }
        }

        plan.active = true;
        self.s.avx2 = plan;
    }

    fn fold_ymm_rotates(&self, plan: &mut Avx2Plan) {
        let body = self.body;
        for i in 0..plan.pairs.len() {
            let PairKind::Binary {
                op: VexPackedOp::Vpor,
                lhs: PairOperand::Pair(pl),
                rhs: PairOperand::Pair(pr),
                folded_load: None,
                ..
            } = plan.pairs[i].kind
            else {
                continue;
            };
            if pl == pr || pl as usize >= plan.pair_uses.len() || pr as usize >= plan.pair_uses.len() {
                continue;
            }
            if plan.pair_uses[pl as usize] != 1 || plan.pair_uses[pr as usize] != 1 {
                continue;
            }
            let p_l = plan.pairs[pl as usize];
            let p_r = plan.pairs[pr as usize];
            if p_l.folded_away
                || p_r.folded_away
                || plan.scalar_uses[p_l.lo.index()] != 0
                || plan.scalar_uses[p_l.hi.index()] != 0
                || plan.scalar_uses[p_r.lo.index()] != 0
                || plan.scalar_uses[p_r.hi.index()] != 0
            {
                continue;
            }
            let (
                PairKind::ShiftImm {
                    op: op_l,
                    src: src_l,
                    imm: imm_l,
                },
                PairKind::ShiftImm {
                    op: op_r,
                    src: src_r,
                    imm: imm_r,
                },
            ) = (p_l.kind, p_r.kind)
            else {
                continue;
            };
            if src_l != src_r {
                continue;
            }
            let matched = match (op_l, op_r) {
                (VexShiftImmOp::Vpslld, VexShiftImmOp::Vpsrld) if imm_l > 0 && imm_l < 32 && imm_l + imm_r == 32 => Some((false, imm_l)),
                (VexShiftImmOp::Vpsrld, VexShiftImmOp::Vpslld) if imm_r > 0 && imm_r < 32 && imm_l + imm_r == 32 => Some((false, imm_r)),
                (VexShiftImmOp::Vpsllq, VexShiftImmOp::Vpsrlq) if imm_l > 0 && imm_l < 64 && imm_l + imm_r == 64 => Some((true, imm_l)),
                (VexShiftImmOp::Vpsrlq, VexShiftImmOp::Vpsllq) if imm_r > 0 && imm_r < 64 && imm_l + imm_r == 64 => Some((true, imm_r)),
                _ => None,
            };
            let Some((qword, imm)) = matched else {
                continue;
            };
            let ValueDef::Result(il, 0) = body.values[p_l.hi.index()].def else {
                continue;
            };
            let ValueDef::Result(ir, 0) = body.values[p_r.hi.index()].def else {
                continue;
            };
            let ValueDef::Result(io, 0) = body.values[plan.pairs[i].hi.index()].def else {
                continue;
            };
            let bi = plan.inst_block[io.index()];
            if plan.inst_block[il.index()] != bi || plan.inst_block[ir.index()] != bi {
                continue;
            }
            plan.pairs[pl as usize].folded_away = true;
            plan.pairs[pr as usize].folded_away = true;
            if plan.inst_action[il.index()] == InstAction::EmitPair(pl) {
                plan.inst_action[il.index()] = InstAction::Skip;
            }
            if let ValueDef::Result(il_lo, 0) = body.values[p_l.lo.index()].def
                && plan.inst_action[il_lo.index()] == InstAction::EmitPair(pl)
            {
                plan.inst_action[il_lo.index()] = InstAction::Skip;
            }
            if plan.inst_action[ir.index()] == InstAction::EmitPair(pr) {
                plan.inst_action[ir.index()] = InstAction::Skip;
            }
            if let ValueDef::Result(ir_lo, 0) = body.values[p_r.lo.index()].def
                && plan.inst_action[ir_lo.index()] == InstAction::EmitPair(pr)
            {
                plan.inst_action[ir_lo.index()] = InstAction::Skip;
            }
            plan.pairs[i].kind = PairKind::RotateImm {
                right: false,
                qword,
                src: src_l,
                imm,
            };
            if let PairOperand::Pair(base) = src_l
                && (base as usize) < plan.pair_uses.len()
                && plan.pair_uses[base as usize] >= 2
            {
                plan.pair_uses[base as usize] -= 1;
            }
        }
    }

    fn fold_128_evex_rotates(&self, plan: &mut Avx2Plan) -> bool {
        let body = self.body;
        let mut any = false;
        for &block in &body.layout {
            let bi = block.index() as u32;
            for &inst in &body.blocks[block.index()].insts {
                if plan.inst_action[inst.index()] != InstAction::Normal {
                    continue;
                }
                let InstData::Vector {
                    op: VectorOp::Or,
                    lanes: lanes @ (Lanes::I32x4 | Lanes::I64x2),
                    args: [a, b],
                } = body.insts[inst.index()]
                else {
                    continue;
                };
                let ra = body.resolve(a);
                let rb = body.resolve(b);
                if ra == rb || self.s.use_counts[ra.index()] != 1 || self.s.use_counts[rb.index()] != 1 {
                    continue;
                }
                let (ValueDef::Result(ia, 0), ValueDef::Result(ib, 0)) = (body.values[ra.index()].def, body.values[rb.index()].def) else {
                    continue;
                };
                if plan.inst_block[ia.index()] != bi
                    || plan.inst_block[ib.index()] != bi
                    || plan.inst_action[ia.index()] != InstAction::Normal
                    || plan.inst_action[ib.index()] != InstAction::Normal
                {
                    continue;
                }
                let (
                    InstData::VectorShift {
                        op: op_a,
                        lanes: la,
                        args: [xa, ca],
                    },
                    InstData::VectorShift {
                        op: op_b,
                        lanes: lb,
                        args: [xb, cb],
                    },
                ) = (body.insts[ia.index()], body.insts[ib.index()])
                else {
                    continue;
                };
                if la != lanes || lb != lanes {
                    continue;
                }
                let rxa = body.resolve(xa);
                let rxb = body.resolve(xb);
                if rxa != rxb {
                    continue;
                }
                let (Some(ka), Some(kb)) = (self.const_shift_count_of(ca, 0), self.const_shift_count_of(cb, 0)) else {
                    continue;
                };
                let bits = u128::from(lanes.lane_bits());
                let imm = match (op_a, op_b) {
                    (VectorShiftOp::Shl, VectorShiftOp::ShrU) if ka > 0 && ka < bits && ka + kb == bits => Some(ka as u8),
                    (VectorShiftOp::ShrU, VectorShiftOp::Shl) if kb > 0 && kb < bits && ka + kb == bits => Some(kb as u8),
                    _ => None,
                };
                let Some(imm) = imm else {
                    continue;
                };
                plan.inst_action[ia.index()] = InstAction::Skip;
                plan.inst_action[ib.index()] = InstAction::Skip;
                plan.inst_action[inst.index()] = InstAction::EmitEvexRotate {
                    src: rxa,
                    imm,
                    right: false,
                    qword: lanes == Lanes::I64x2,
                };
                any = true;
            }
        }
        any
    }

    fn eval_vex_bitop(op: VexPackedOp, x: u8, y: u8) -> Option<u8> {
        match op {
            VexPackedOp::Vpand => Some(x & y),
            VexPackedOp::Vpor => Some(x | y),
            VexPackedOp::Vpxor => Some(x ^ y),
            VexPackedOp::Vpandn => Some((!x) & y),
            _ => None,
        }
    }

    fn eval_ir_bitop(op: VectorOp, x: u8, y: u8) -> Option<u8> {
        match op {
            VectorOp::And => Some(x & y),
            VectorOp::Or => Some(x | y),
            VectorOp::Xor => Some(x ^ y),
            VectorOp::AndNot => Some((!x) & y),
            _ => None,
        }
    }

    fn fold_ymm_ternlog(&self, plan: &mut Avx2Plan) {
        let body = self.body;
        const TA: u8 = 0xf0;
        const TB: u8 = 0xcc;
        const TC: u8 = 0xaa;
        for i in 0..plan.pairs.len() {
            if plan.pairs[i].folded_away {
                continue;
            }
            let PairKind::Binary {
                op: outer_op,
                lhs,
                rhs,
                folded_load: None,
                ..
            } = plan.pairs[i].kind
            else {
                continue;
            };
            if Self::eval_vex_bitop(outer_op, TA, TB).is_none() {
                continue;
            }
            let ValueDef::Result(io, 0) = body.values[plan.pairs[i].hi.index()].def else {
                continue;
            };
            let bi = plan.inst_block[io.index()];
            let try_side = |plan: &Avx2Plan,
                            cand: PairOperand,
                            other: PairOperand,
                            inner_is_rhs: bool|
             -> Option<(u32, PairOperand, PairOperand, PairOperand, u8)> {
                let PairOperand::Pair(pi) = cand else {
                    return None;
                };
                if (pi as usize) >= plan.pair_uses.len() || plan.pair_uses[pi as usize] != 1 {
                    return None;
                }
                let inner = plan.pairs[pi as usize];
                if inner.folded_away || plan.scalar_uses[inner.lo.index()] != 0 || plan.scalar_uses[inner.hi.index()] != 0 {
                    return None;
                }
                let PairKind::Binary {
                    op: inner_op,
                    lhs: il,
                    rhs: ir,
                    folded_load: None,
                    ..
                } = inner.kind
                else {
                    return None;
                };
                let ValueDef::Result(ii, 0) = body.values[inner.hi.index()].def else {
                    return None;
                };
                if plan.inst_block[ii.index()] != bi {
                    return None;
                }
                let (a, b, c, imm) = if inner_is_rhs {
                    let mid = Self::eval_vex_bitop(inner_op, TB, TC)?;
                    let imm = Self::eval_vex_bitop(outer_op, TA, mid)?;
                    (other, il, ir, imm)
                } else {
                    let mid = Self::eval_vex_bitop(inner_op, TA, TB)?;
                    let imm = Self::eval_vex_bitop(outer_op, mid, TC)?;
                    (il, ir, other, imm)
                };
                Some((pi, a, b, c, imm))
            };
            let matched = try_side(plan, rhs, lhs, true).or_else(|| try_side(plan, lhs, rhs, false));
            let Some((pi, a, b, c, imm)) = matched else {
                continue;
            };
            let inner = plan.pairs[pi as usize];
            let ValueDef::Result(ii, 0) = body.values[inner.hi.index()].def else {
                continue;
            };
            plan.pairs[pi as usize].folded_away = true;
            if plan.inst_action[ii.index()] == InstAction::EmitPair(pi) {
                plan.inst_action[ii.index()] = InstAction::Skip;
            }
            if let ValueDef::Result(ii_lo, 0) = body.values[inner.lo.index()].def
                && plan.inst_action[ii_lo.index()] == InstAction::EmitPair(pi)
            {
                plan.inst_action[ii_lo.index()] = InstAction::Skip;
            }
            plan.pairs[i].kind = PairKind::Ternlog { qword: true, a, b, c, imm };
        }
    }

    fn fold_128_evex_ternlog(&self, plan: &mut Avx2Plan) -> bool {
        let body = self.body;
        const TA: u8 = 0xf0;
        const TB: u8 = 0xcc;
        const TC: u8 = 0xaa;
        let mut any = false;
        for &block in &body.layout {
            let bi = block.index() as u32;
            for &inst in &body.blocks[block.index()].insts {
                if plan.inst_action[inst.index()] != InstAction::Normal {
                    continue;
                }
                let InstData::Vector {
                    op: outer_op,
                    lanes,
                    args: [oa, ob],
                } = body.insts[inst.index()]
                else {
                    continue;
                };
                if Self::eval_ir_bitop(outer_op, TA, TB).is_none() {
                    continue;
                }
                let ra = body.resolve(oa);
                let rb = body.resolve(ob);
                let check_inner =
                    |plan: &Avx2Plan, cand: Value, other: Value, inner_is_rhs: bool| -> Option<(Inst, Value, Value, Value, u8)> {
                        if self.s.use_counts[cand.index()] != 1 {
                            return None;
                        }
                        let ValueDef::Result(ii, 0) = body.values[cand.index()].def else {
                            return None;
                        };
                        if plan.inst_block[ii.index()] != bi || plan.inst_action[ii.index()] != InstAction::Normal {
                            return None;
                        }
                        let InstData::Vector {
                            op: inner_op,
                            args: [ia, ib],
                            ..
                        } = body.insts[ii.index()]
                        else {
                            return None;
                        };
                        let ia = body.resolve(ia);
                        let ib = body.resolve(ib);
                        let (a, b, c, imm) = if inner_is_rhs {
                            let mid = Self::eval_ir_bitop(inner_op, TB, TC)?;
                            let imm = Self::eval_ir_bitop(outer_op, TA, mid)?;
                            (other, ia, ib, imm)
                        } else {
                            let mid = Self::eval_ir_bitop(inner_op, TA, TB)?;
                            let imm = Self::eval_ir_bitop(outer_op, mid, TC)?;
                            (ia, ib, other, imm)
                        };
                        Some((ii, a, b, c, imm))
                    };
                let matched = check_inner(plan, rb, ra, true).or_else(|| check_inner(plan, ra, rb, false));
                let Some((ii, a, b, c, imm)) = matched else {
                    continue;
                };
                plan.inst_action[ii.index()] = InstAction::Skip;
                plan.inst_action[inst.index()] = InstAction::EmitEvexTernlog {
                    a,
                    b,
                    c,
                    imm,
                    qword: matches!(lanes, Lanes::I64x2 | Lanes::F64x2),
                };
                any = true;
            }
        }
        any
    }

    fn build_zmm_quads(&self, plan: &mut Avx2Plan) {
        let body = self.body;
        let num_pairs = plan.pairs.len();
        if num_pairs < 2 {
            return;
        }
        let mut pair_emit_inst: Vec<Option<Inst>> = vec![None; num_pairs];
        for (ii, &act) in plan.inst_action.iter().enumerate() {
            if let InstAction::EmitPair(pi) = act
                && (pi as usize) < num_pairs
                && !plan.pairs[pi as usize].folded_away
            {
                pair_emit_inst[pi as usize] = Some(Inst(ii as u32));
            }
        }
        let mut pair_deferred = vec![false; num_pairs];
        for &pi in &plan.defer_pair_list {
            if (pi as usize) < num_pairs {
                pair_deferred[pi as usize] = true;
            }
        }
        for &pi in &plan.hi_extract_pairs {
            if (pi as usize) < num_pairs {
                pair_deferred[pi as usize] = true;
            }
        }

        let is_pair_eligible = |plan_ref: &Avx2Plan, pi: u32, bi: u32| -> Option<(Inst, usize)> {
            let idx = pi as usize;
            if idx >= num_pairs || pair_deferred[idx] {
                return None;
            }
            let p = plan_ref.pairs[idx];
            if p.folded_away || p.hi_needs_extract {
                return None;
            }
            if matches!(
                p.kind,
                PairKind::BlockParam { .. } | PairKind::Alias(_) | PairKind::Broadcast { .. }
            ) {
                return None;
            }
            if plan_ref.scalar_uses[p.lo.index()] != 0 || plan_ref.scalar_uses[p.hi.index()] != 0 {
                return None;
            }
            let inst = pair_emit_inst[idx]?;
            if plan_ref.inst_block[inst.index()] != bi {
                return None;
            }
            Some((inst, plan_ref.inst_pos[inst.index()] as usize))
        };

        let mut pair_to_quad: Vec<(u32, u8)> = vec![(PAIR_NONE, 0); num_pairs];

        struct CandQuad {
            lo_pair: u32,
            hi_pair: u32,
            kind: ZmmKind,
            block: u32,
            is_param: bool,
            emit_inst: Inst,
            skip_inst: Inst,
            emit_pos: usize,
            deps: [Option<u32>; 3],
            alive: bool,
        }

        struct CandParam {
            qid: u32,
            block: u32,
            p0_idx: u32,
            p1_idx: u32,
            edges: Vec<(u32, ZmmOperand, Option<u32>, Option<u32>)>,
        }

        struct CandStore64 {
            lo_inst: Inst,
            hi_inst: Inst,
            emit_inst: Inst,
            addr: Value,
            offset: i32,
            src: ZmmOperand,
            lo_src_pair: Option<u32>,
            hi_src_pair: Option<u32>,
            fp: bool,
            alive: bool,
        }

        struct CandByteCount {
            op: EvexCmpMaskOp,
            lhs: ZmmOperand,
            rhs: ZmmOperand,
            acc: Value,
            acc_ty: Type,
            emit_inst: Inst,
            skip_insts: Vec<Inst>,
            consumed_pairs: Vec<u32>,
            dep_quads: [Option<u32>; 2],
            alive: bool,
        }

        struct CandByteMask {
            expr: EvexMaskExpr,
            emit_inst: Inst,
            skip_insts: Vec<Inst>,
            consumed_pairs: Vec<u32>,
            dep_quads: Vec<u32>,
            alive: bool,
        }

        let num_blocks = body.blocks.len();
        let mut layout_pos: Vec<u32> = vec![u32::MAX; num_blocks];
        for (pos, &blk) in body.layout.iter().enumerate() {
            layout_pos[blk.index()] = pos as u32;
        }
        let mut preds_of: Vec<Vec<u32>> = vec![Vec::new(); num_blocks];
        let mut call_block: Vec<u32> = vec![u32::MAX; body.block_calls.len()];
        for &blk in &body.layout {
            let bi = blk.index() as u32;
            if let Some(term) = body.terminator(blk) {
                match body.insts[term.index()] {
                    InstData::Jump { dest } => call_block[dest.index()] = bi,
                    InstData::Brif { then_dest, else_dest, .. } => {
                        call_block[then_dest.index()] = bi;
                        call_block[else_dest.index()] = bi;
                    }
                    InstData::Invoke { normal, cleanup, .. } => {
                        call_block[normal.index()] = bi;
                        call_block[cleanup.index()] = bi;
                    }
                    InstData::Switch { table, .. } => {
                        let jt = &body.jump_tables[table.index()];
                        for &(_, c) in &jt.cases {
                            call_block[c.index()] = bi;
                        }
                        call_block[jt.default.index()] = bi;
                    }
                    _ => {}
                }
            }
        }
        for (cid, &pb) in call_block.iter().enumerate() {
            if pb != u32::MAX {
                let tb = body.block_calls[cid].block.index();
                if !preds_of[tb].contains(&pb) {
                    preds_of[tb].push(pb);
                }
            }
        }
        let entry_bi = body.entry().index() as u32;
        let mut idom: Vec<u32> = vec![u32::MAX; num_blocks];
        idom[entry_bi as usize] = entry_bi;
        loop {
            let mut changed = false;
            for &blk in &body.layout {
                let b = blk.index();
                if b as u32 == entry_bi {
                    continue;
                }
                let mut new_idom = u32::MAX;
                for &p in &preds_of[b] {
                    if idom[p as usize] == u32::MAX {
                        continue;
                    }
                    if new_idom == u32::MAX {
                        new_idom = p;
                    } else {
                        let mut f1 = p;
                        let mut f2 = new_idom;
                        while f1 != f2 {
                            while layout_pos[f1 as usize] > layout_pos[f2 as usize] {
                                f1 = idom[f1 as usize];
                            }
                            while layout_pos[f2 as usize] > layout_pos[f1 as usize] {
                                f2 = idom[f2 as usize];
                            }
                        }
                        new_idom = f1;
                    }
                }
                if new_idom != u32::MAX && idom[b] != new_idom {
                    idom[b] = new_idom;
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }
        let dom_before = |a: u32, b: u32| -> bool {
            if a == b || layout_pos[a as usize] >= layout_pos[b as usize] {
                return false;
            }
            let mut cur = b;
            while cur != u32::MAX && cur != entry_bi {
                if cur == a {
                    return true;
                }
                let next = idom[cur as usize];
                if next == cur {
                    break;
                }
                cur = next;
            }
            cur == a
        };

        let resolve_bcast = |plan_ref: &Avx2Plan, op: PairOperand| -> Option<ZmmOperand> {
            match op {
                PairOperand::Broadcast(v) => {
                    let rv = body.resolve(v);
                    if let Some(imm) = self.const_v128_of(rv, 0) {
                        Some(ZmmOperand::BroadcastConst(imm))
                    } else {
                        Some(ZmmOperand::BroadcastVal(rv))
                    }
                }
                PairOperand::Pair(pi) => {
                    if let PairKind::Broadcast { v } = plan_ref.pairs[pi as usize].kind {
                        let rv = body.resolve(v);
                        if let Some(imm) = self.const_v128_of(rv, 0) {
                            Some(ZmmOperand::BroadcastConst(imm))
                        } else {
                            Some(ZmmOperand::BroadcastVal(rv))
                        }
                    } else {
                        None
                    }
                }
                _ => None,
            }
        };

        let resolve_zop = |plan_ref: &Avx2Plan, p2q: &[(u32, u8)], lo: PairOperand, hi: PairOperand| -> Option<ZmmOperand> {
            if let (PairOperand::Pair(a), PairOperand::Pair(b)) = (lo, hi)
                && a != b
            {
                let (qa, ha) = p2q[a as usize];
                let (qb, hb) = p2q[b as usize];
                if qa != PAIR_NONE && qa == qb && ha == 0 && hb == 1 {
                    return Some(ZmmOperand::Quad(qa));
                }
            }
            if let (Some(ba), Some(bb)) = (resolve_bcast(plan_ref, lo), resolve_bcast(plan_ref, hi))
                && ba == bb
            {
                return Some(ba);
            }
            None
        };

        let mut cands: Vec<CandQuad> = Vec::new();
        let mut param_cands: Vec<CandParam> = Vec::new();
        let mut stores64: Vec<CandStore64> = Vec::new();
        let mut bcounts: Vec<CandByteCount> = Vec::new();
        let mut bmasks: Vec<CandByteMask> = Vec::new();

        for &block in &body.layout {
            let bi = block.index();
            let (v_start, v_len) = plan.v128_pair_ranges[bi];
            if v_len < 2 {
                continue;
            }
            let mut vi = v_start;
            while vi + 1 < v_start + v_len {
                let vp0 = plan.v128_pair_params[vi as usize];
                let vp1 = plan.v128_pair_params[(vi + 1) as usize];
                let p0i = vp0.pair_idx as usize;
                let p1i = vp1.pair_idx as usize;
                let ok_pair = vp1.p0_idx == vp0.p0_idx + 2
                    && p0i < num_pairs
                    && p1i < num_pairs
                    && !pair_deferred[p0i]
                    && !pair_deferred[p1i]
                    && pair_to_quad[p0i].0 == PAIR_NONE
                    && pair_to_quad[p1i].0 == PAIR_NONE
                    && !plan.pairs[p0i].folded_away
                    && !plan.pairs[p1i].folded_away
                    && !plan.pairs[p0i].hi_needs_extract
                    && !plan.pairs[p1i].hi_needs_extract
                    && plan.scalar_uses[plan.pairs[p0i].lo.index()] == 0
                    && plan.scalar_uses[plan.pairs[p0i].hi.index()] == 0
                    && plan.scalar_uses[plan.pairs[p1i].lo.index()] == 0
                    && plan.scalar_uses[plan.pairs[p1i].hi.index()] == 0;
                if ok_pair {
                    let qid = cands.len() as u32;
                    pair_to_quad[p0i] = (qid, 0);
                    pair_to_quad[p1i] = (qid, 1);
                    cands.push(CandQuad {
                        lo_pair: vp0.pair_idx,
                        hi_pair: vp1.pair_idx,
                        kind: ZmmKind::BlockParam { vreg: vp0.vreg },
                        block: bi as u32,
                        is_param: true,
                        emit_inst: Inst(0),
                        skip_inst: Inst(0),
                        emit_pos: 0,
                        deps: [None, None, None],
                        alive: true,
                    });
                    param_cands.push(CandParam {
                        qid,
                        block: bi as u32,
                        p0_idx: vp0.p0_idx,
                        p1_idx: vp1.p0_idx,
                        edges: Vec::new(),
                    });
                    vi += 2;
                } else {
                    vi += 1;
                }
            }
        }

        for &block in &body.layout {
            let bi = block.index() as u32;
            let blk_insts = &body.blocks[block.index()].insts;
            if blk_insts.len() < 2 {
                continue;
            }

            let mut block_pairs: Vec<(u32, Inst, usize)> = Vec::new();
            for (pos, &inst) in blk_insts.iter().enumerate() {
                if let InstAction::EmitPair(pi) = plan.inst_action[inst.index()]
                    && is_pair_eligible(plan, pi, bi).is_some()
                {
                    block_pairs.push((pi, inst, pos));
                }
            }

            let no_barrier = |p0: usize, p1: usize, l_canon: Value, l_off: i64| -> bool {
                let (lo, hi) = if p0 < p1 { (p0, p1) } else { (p1, p0) };
                for k in (lo + 1)..hi {
                    let d = body.insts[blk_insts[k].index()];
                    if has_mem_barrier(self.module, &d) {
                        let safe_store = if let InstData::Store {
                            flags: MemFlags { volatile: false, .. },
                            offset: s_off,
                            args: s_args,
                        } = d
                        {
                            let s_len = i64::from(body.value_type(s_args[0]).bytes());
                            let (sc, so) = self.canonical_base_offset(body.resolve(s_args[1]), s_off);
                            mem_ranges_disjoint(body, l_canon, l_off, 64, sc, so, s_len)
                        } else {
                            false
                        };
                        if !safe_store {
                            return false;
                        }
                    }
                }
                true
            };

            for i in 0..block_pairs.len() {
                let (p0, inst0, pos0) = block_pairs[i];
                if pair_to_quad[p0 as usize].0 != PAIR_NONE {
                    continue;
                }
                let PairKind::Load32 { addr: a0, offset: o0, .. } = plan.pairs[p0 as usize].kind else {
                    continue;
                };
                let (ca0, co0) = self.canonical_base_offset(a0, o0);
                for &(p1, inst1, pos1) in &block_pairs[(i + 1)..] {
                    if pair_to_quad[p1 as usize].0 != PAIR_NONE {
                        continue;
                    }
                    let PairKind::Load32 { addr: a1, offset: o1, .. } = plan.pairs[p1 as usize].kind else {
                        continue;
                    };
                    let (ca1, co1) = self.canonical_base_offset(a1, o1);
                    if ca0 == ca1 && co1 == co0 + 32 && no_barrier(pos0, pos1, ca0, co0) {
                        let qid = cands.len() as u32;
                        let (emit_inst, skip_inst, emit_pos) = if pos0 <= pos1 { (inst0, inst1, pos0) } else { (inst1, inst0, pos1) };
                        pair_to_quad[p0 as usize] = (qid, 0);
                        pair_to_quad[p1 as usize] = (qid, 1);
                        cands.push(CandQuad {
                            lo_pair: p0,
                            hi_pair: p1,
                            kind: ZmmKind::Load64 {
                                addr: a0,
                                offset: o0,
                                fp: false,
                            },
                            block: bi,
                            is_param: false,
                            emit_inst,
                            skip_inst,
                            emit_pos,
                            deps: [None, None, None],
                            alive: true,
                        });
                        break;
                    }
                }
            }

            loop {
                let mut progress = false;
                for i in 0..block_pairs.len() {
                    let (p0, inst0, pos0) = block_pairs[i];
                    if pair_to_quad[p0 as usize].0 != PAIR_NONE {
                        continue;
                    }
                    let k0 = plan.pairs[p0 as usize].kind;
                    for &(p1, inst1, pos1) in &block_pairs[(i + 1)..] {
                        if pair_to_quad[p1 as usize].0 != PAIR_NONE {
                            continue;
                        }
                        let k1 = plan.pairs[p1 as usize].kind;
                        let matched: Option<(ZmmKind, [Option<u32>; 3])> = match (k0, k1) {
                            (
                                PairKind::Binary {
                                    op: op0,
                                    lhs: l0,
                                    rhs: r0,
                                    commutative,
                                    folded_load: fl0,
                                },
                                PairKind::Binary {
                                    op: op1,
                                    lhs: l1,
                                    rhs: r1,
                                    folded_load: fl1,
                                    ..
                                },
                            ) if op0 == op1 => {
                                if let Some(eop) = EvexPackedOp::from_vex(op0) {
                                    match (fl0, fl1) {
                                        (None, None) => {
                                            let pair_ops = resolve_zop(plan, &pair_to_quad, l0, l1)
                                                .and_then(|zl| resolve_zop(plan, &pair_to_quad, r0, r1).map(|zr| (zl, zr)))
                                                .or_else(|| {
                                                    if commutative {
                                                        resolve_zop(plan, &pair_to_quad, l0, r1)
                                                            .and_then(|zl| resolve_zop(plan, &pair_to_quad, r0, l1).map(|zr| (zl, zr)))
                                                    } else {
                                                        None
                                                    }
                                                });
                                            pair_ops.map(|(zl, zr)| {
                                                let d0 = if let ZmmOperand::Quad(q) = zl { Some(q) } else { None };
                                                let d1 = if let ZmmOperand::Quad(q) = zr { Some(q) } else { None };
                                                (
                                                    ZmmKind::Binary {
                                                        op: eop,
                                                        lhs: zl,
                                                        rhs: zr,
                                                        folded_load: None,
                                                    },
                                                    [d0, d1, None],
                                                )
                                            })
                                        }
                                        (Some(li0), Some(li1)) => {
                                            if let (Some((fa0, fo0, _)), Some((fa1, fo1, _)), Some(zl)) = (
                                                load_pair_info(plan.pairs[li0 as usize].kind),
                                                load_pair_info(plan.pairs[li1 as usize].kind),
                                                resolve_zop(plan, &pair_to_quad, l0, l1),
                                            ) {
                                                let (cfa0, cfo0) = self.canonical_base_offset(fa0, fo0);
                                                let (cfa1, cfo1) = self.canonical_base_offset(fa1, fo1);
                                                if cfa0 == cfa1 && cfo1 == cfo0 + 32 && no_barrier(pos0, pos1, cfa0, cfo0) {
                                                    let d0 = if let ZmmOperand::Quad(q) = zl { Some(q) } else { None };
                                                    Some((
                                                        ZmmKind::Binary {
                                                            op: eop,
                                                            lhs: zl,
                                                            rhs: zl,
                                                            folded_load: Some((fa0, fo0)),
                                                        },
                                                        [d0, None, None],
                                                    ))
                                                } else {
                                                    None
                                                }
                                            } else {
                                                None
                                            }
                                        }
                                        _ => None,
                                    }
                                } else {
                                    None
                                }
                            }
                            (
                                PairKind::BinaryConst {
                                    op: op0,
                                    src: s0,
                                    imm: imm0,
                                },
                                PairKind::BinaryConst {
                                    op: op1,
                                    src: s1,
                                    imm: imm1,
                                },
                            ) if op0 == op1 && imm0 == imm1 => {
                                if let (Some(eop), Some(zs)) = (EvexPackedOp::from_vex(op0), resolve_zop(plan, &pair_to_quad, s0, s1)) {
                                    let d0 = if let ZmmOperand::Quad(q) = zs { Some(q) } else { None };
                                    Some((
                                        ZmmKind::Binary {
                                            op: eop,
                                            lhs: zs,
                                            rhs: ZmmOperand::BroadcastConst(imm0),
                                            folded_load: None,
                                        },
                                        [d0, None, None],
                                    ))
                                } else {
                                    None
                                }
                            }
                            (
                                PairKind::ShiftImm {
                                    op: op0,
                                    src: s0,
                                    imm: imm0,
                                },
                                PairKind::ShiftImm {
                                    op: op1,
                                    src: s1,
                                    imm: imm1,
                                },
                            ) if op0 == op1 && imm0 == imm1 => resolve_zop(plan, &pair_to_quad, s0, s1).map(|zs| {
                                let d0 = if let ZmmOperand::Quad(q) = zs { Some(q) } else { None };
                                (
                                    ZmmKind::ShiftImm {
                                        op: op0,
                                        src: zs,
                                        imm: imm0,
                                    },
                                    [d0, None, None],
                                )
                            }),
                            (
                                PairKind::RotateImm {
                                    right: r0,
                                    qword: q0,
                                    src: s0,
                                    imm: imm0,
                                },
                                PairKind::RotateImm {
                                    right: r1,
                                    qword: q1,
                                    src: s1,
                                    imm: imm1,
                                },
                            ) if r0 == r1 && q0 == q1 && imm0 == imm1 => resolve_zop(plan, &pair_to_quad, s0, s1).map(|zs| {
                                let d0 = if let ZmmOperand::Quad(q) = zs { Some(q) } else { None };
                                (
                                    ZmmKind::RotateImm {
                                        right: r0,
                                        qword: q0,
                                        src: zs,
                                        imm: imm0,
                                    },
                                    [d0, None, None],
                                )
                            }),
                            (
                                PairKind::ShuffleImm {
                                    op: op0,
                                    src: s0,
                                    imm: imm0,
                                    folded_load: None,
                                },
                                PairKind::ShuffleImm {
                                    op: op1,
                                    src: s1,
                                    imm: imm1,
                                    folded_load: None,
                                },
                            ) if op0 == op1 && imm0 == imm1 => resolve_zop(plan, &pair_to_quad, s0, s1).map(|zs| {
                                let d0 = if let ZmmOperand::Quad(q) = zs { Some(q) } else { None };
                                (
                                    ZmmKind::ShuffleImm {
                                        op: op0,
                                        src: zs,
                                        imm: imm0,
                                    },
                                    [d0, None, None],
                                )
                            }),
                            (
                                PairKind::Ternlog {
                                    qword: q0,
                                    a: a0,
                                    b: b0,
                                    c: c0,
                                    imm: imm0,
                                },
                                PairKind::Ternlog {
                                    qword: q1,
                                    a: a1,
                                    b: b1,
                                    c: c1,
                                    imm: imm1,
                                },
                            ) if q0 == q1 && imm0 == imm1 => {
                                if let (Some(za), Some(zb), Some(zc)) = (
                                    resolve_zop(plan, &pair_to_quad, a0, a1),
                                    resolve_zop(plan, &pair_to_quad, b0, b1),
                                    resolve_zop(plan, &pair_to_quad, c0, c1),
                                ) {
                                    let d0 = if let ZmmOperand::Quad(q) = za { Some(q) } else { None };
                                    let d1 = if let ZmmOperand::Quad(q) = zb { Some(q) } else { None };
                                    let d2 = if let ZmmOperand::Quad(q) = zc { Some(q) } else { None };
                                    Some((
                                        ZmmKind::Ternlog {
                                            qword: q0,
                                            a: za,
                                            b: zb,
                                            c: zc,
                                            imm: imm0,
                                        },
                                        [d0, d1, d2],
                                    ))
                                } else {
                                    None
                                }
                            }
                            (
                                PairKind::Fma {
                                    precision: pr0,
                                    a: a0,
                                    b: b0,
                                    c: c0,
                                    folded_load: fl0,
                                },
                                PairKind::Fma {
                                    precision: pr1,
                                    a: a1,
                                    b: b1,
                                    c: c1,
                                    folded_load: fl1,
                                },
                            ) if pr0 == pr1 => match (fl0, fl1) {
                                (None, None) => resolve_zop(plan, &pair_to_quad, c0, c1).and_then(|zc| {
                                    let ab = resolve_zop(plan, &pair_to_quad, a0, a1)
                                        .and_then(|za| resolve_zop(plan, &pair_to_quad, b0, b1).map(|zb| (za, zb)))
                                        .or_else(|| {
                                            resolve_zop(plan, &pair_to_quad, a0, b1)
                                                .and_then(|za| resolve_zop(plan, &pair_to_quad, b0, a1).map(|zb| (za, zb)))
                                        });
                                    ab.map(|(za, zb)| {
                                        let d0 = if let ZmmOperand::Quad(q) = za { Some(q) } else { None };
                                        let d1 = if let ZmmOperand::Quad(q) = zb { Some(q) } else { None };
                                        let d2 = if let ZmmOperand::Quad(q) = zc { Some(q) } else { None };
                                        (
                                            ZmmKind::Fma {
                                                precision: pr0,
                                                a: za,
                                                b: zb,
                                                c: zc,
                                                folded_load: None,
                                            },
                                            [d0, d1, d2],
                                        )
                                    })
                                }),
                                (Some(li0), Some(li1)) => {
                                    if let (Some((fa0, fo0, _)), Some((fa1, fo1, _)), Some(za), Some(zc)) = (
                                        load_pair_info(plan.pairs[li0 as usize].kind),
                                        load_pair_info(plan.pairs[li1 as usize].kind),
                                        resolve_zop(plan, &pair_to_quad, a0, a1),
                                        resolve_zop(plan, &pair_to_quad, c0, c1),
                                    ) {
                                        let (cfa0, cfo0) = self.canonical_base_offset(fa0, fo0);
                                        let (cfa1, cfo1) = self.canonical_base_offset(fa1, fo1);
                                        if cfa0 == cfa1 && cfo1 == cfo0 + 32 && no_barrier(pos0, pos1, cfa0, cfo0) {
                                            let d0 = if let ZmmOperand::Quad(q) = za { Some(q) } else { None };
                                            let d2 = if let ZmmOperand::Quad(q) = zc { Some(q) } else { None };
                                            Some((
                                                ZmmKind::Fma {
                                                    precision: pr0,
                                                    a: za,
                                                    b: za,
                                                    c: zc,
                                                    folded_load: Some((fa0, fo0)),
                                                },
                                                [d0, d2, None],
                                            ))
                                        } else {
                                            None
                                        }
                                    } else {
                                        None
                                    }
                                }
                                _ => None,
                            },
                            _ => None,
                        };
                        if let Some((zkind, deps)) = matched {
                            let (emit_inst, skip_inst, emit_pos) = if pos0 >= pos1 { (inst0, inst1, pos0) } else { (inst1, inst0, pos1) };
                            let deps_ok = deps.iter().all(|d| match d {
                                Some(dq) => {
                                    let dc = &cands[*dq as usize];
                                    (dc.block == bi && (dc.is_param || dc.emit_pos < emit_pos)) || dom_before(dc.block, bi)
                                }
                                None => true,
                            });
                            if deps_ok {
                                let qid = cands.len() as u32;
                                pair_to_quad[p0 as usize] = (qid, 0);
                                pair_to_quad[p1 as usize] = (qid, 1);
                                cands.push(CandQuad {
                                    lo_pair: p0,
                                    hi_pair: p1,
                                    kind: zkind,
                                    block: bi,
                                    is_param: false,
                                    emit_inst,
                                    skip_inst,
                                    emit_pos,
                                    deps,
                                    alive: true,
                                });
                                progress = true;
                                break;
                            }
                        }
                    }
                }
                if !progress {
                    break;
                }
            }

            if cands.is_empty() {
                continue;
            }

            let mut store32s: Vec<(Inst, usize, Value, i32, PairOperand)> = Vec::new();
            for (pos, &inst) in blk_insts.iter().enumerate() {
                if let InstAction::EmitStore32 { addr, offset, src } = plan.inst_action[inst.index()] {
                    store32s.push((inst, pos, addr, offset, src));
                }
            }
            let mut store_used = vec![false; store32s.len()];
            for i in 0..store32s.len() {
                if store_used[i] {
                    continue;
                }
                let (si0, sp0, sa0, so0, ssrc0) = store32s[i];
                let (csa0, cso0) = self.canonical_base_offset(sa0, so0);
                for j in (i + 1)..store32s.len() {
                    if store_used[j] {
                        continue;
                    }
                    let (si1, sp1, sa1, so1, ssrc1) = store32s[j];
                    let (csa1, cso1) = self.canonical_base_offset(sa1, so1);
                    if csa0 != csa1 || cso1 != cso0 + 32 {
                        continue;
                    }
                    let Some(zsrc) = resolve_zop(plan, &pair_to_quad, ssrc0, ssrc1) else {
                        continue;
                    };
                    let emit_pos = sp0.max(sp1);
                    let emit_inst = if sp0 >= sp1 { si0 } else { si1 };
                    if let ZmmOperand::Quad(dq) = zsrc {
                        let dc = &cands[dq as usize];
                        let ok_def = (dc.block == bi && (dc.is_param || dc.emit_pos < emit_pos)) || dom_before(dc.block, bi);
                        if !ok_def {
                            continue;
                        }
                    }
                    let mut clean = true;
                    for k in (sp0.min(sp1) + 1)..emit_pos {
                        let d = body.insts[blk_insts[k].index()];
                        if has_memory_effect(&d) && !matches!(d, InstData::Store { .. }) {
                            clean = false;
                            break;
                        }
                        if let InstData::Store {
                            flags: MemFlags { volatile: false, .. },
                            offset: s_off,
                            args: s_args,
                        } = d
                        {
                            let store_range = match plan.inst_action[blk_insts[k].index()] {
                                InstAction::Skip => None,
                                InstAction::EmitStore32 { addr: ea, offset: eo, .. } => Some((body.resolve(ea), eo, 32i64)),
                                _ => Some((body.resolve(s_args[1]), s_off, i64::from(body.value_type(s_args[0]).bytes()))),
                            };
                            if let Some((sa, so_raw, s_len)) = store_range {
                                let (sc, so) = self.canonical_base_offset(sa, so_raw);
                                if !mem_ranges_disjoint(body, csa0, cso0, 64, sc, so, s_len) {
                                    clean = false;
                                    break;
                                }
                            }
                        } else if matches!(d, InstData::Store { .. }) {
                            clean = false;
                            break;
                        }
                        if let InstData::Load {
                            ty: l_ty,
                            flags: MemFlags { volatile: false, .. },
                            offset: l_off,
                            addr: l_addr,
                        } = d
                        {
                            let l_len = match plan.inst_action[blk_insts[k].index()] {
                                InstAction::Skip => 0,
                                InstAction::EmitPair(_) => 32,
                                _ => i64::from(l_ty.bytes()),
                            };
                            if l_len > 0 {
                                let (lc, lo) = self.canonical_base_offset(body.resolve(l_addr), l_off);
                                if !mem_ranges_disjoint(body, csa0, cso0, 32, lc, lo, l_len) {
                                    clean = false;
                                    break;
                                }
                            }
                        } else if matches!(d, InstData::Load { .. }) {
                            clean = false;
                            break;
                        }
                    }
                    if !clean {
                        continue;
                    }
                    let fp = matches!(
                        zsrc,
                        ZmmOperand::Quad(dq)
                            if matches!(
                                cands[dq as usize].kind,
                                ZmmKind::Binary {
                                    op: EvexPackedOp::Vaddps
                                        | EvexPackedOp::Vsubps
                                        | EvexPackedOp::Vmulps
                                        | EvexPackedOp::Vdivps
                                        | EvexPackedOp::Vminps
                                        | EvexPackedOp::Vmaxps
                                        | EvexPackedOp::Vaddpd
                                        | EvexPackedOp::Vsubpd
                                        | EvexPackedOp::Vmulpd
                                        | EvexPackedOp::Vdivpd
                                        | EvexPackedOp::Vminpd
                                        | EvexPackedOp::Vmaxpd,
                                    ..
                                } | ZmmKind::Fma { .. }
                            )
                    );
                    let lo_src_pair = if let PairOperand::Pair(p) = ssrc0 { Some(p) } else { None };
                    let hi_src_pair = if let PairOperand::Pair(p) = ssrc1 { Some(p) } else { None };
                    store_used[i] = true;
                    store_used[j] = true;
                    stores64.push(CandStore64 {
                        lo_inst: si0,
                        hi_inst: si1,
                        emit_inst,
                        addr: sa0,
                        offset: so0,
                        src: zsrc,
                        lo_src_pair,
                        hi_src_pair,
                        fp,
                        alive: true,
                    });
                    break;
                }
            }

            struct MmChain {
                mm_inst: Inst,
                pair_idx: u32,
                inverted: bool,
                add_inst: Inst,
                add_pos: usize,
                acc_in: Value,
                acc_out: Value,
                acc_ty: Type,
                chain_insts: Vec<Inst>,
            }
            let mut mm_chains: Vec<MmChain> = Vec::new();
            let mut single_user: Vec<Option<Inst>> = vec![None; body.values.len()];
            for &inst in blk_insts {
                body.for_each_arg(inst, |u| {
                    let ru = body.resolve(u);
                    if self.s.use_counts[ru.index()] == 1 {
                        single_user[ru.index()] = Some(inst);
                    }
                });
            }
            for &inst in blk_insts {
                let InstAction::EmitMovemask {
                    op: MovmskOp::Pmovmskb,
                    pair_idx,
                } = plan.inst_action[inst.index()]
                else {
                    continue;
                };
                let mm_val = body.inst_results(inst)[0];
                if self.s.use_counts[mm_val.index()] != 1 {
                    continue;
                }
                let Some(mut cur_inst) = single_user[mm_val.index()] else {
                    continue;
                };
                let mut cur_val = mm_val;
                let mut chain_insts = vec![inst];
                let mut inverted = false;
                if let InstData::Unary {
                    op: nanorust_ir::UnaryOp::Bnot,
                    arg,
                } = body.insts[cur_inst.index()]
                    && body.resolve(arg) == cur_val
                {
                    inverted = true;
                    chain_insts.push(cur_inst);
                    cur_val = body.inst_results(cur_inst)[0];
                    if self.s.use_counts[cur_val.index()] != 1 {
                        continue;
                    }
                    let Some(nxt) = single_user[cur_val.index()] else {
                        continue;
                    };
                    cur_inst = nxt;
                }
                let InstData::Unary {
                    op: nanorust_ir::UnaryOp::Popcnt,
                    arg,
                } = body.insts[cur_inst.index()]
                else {
                    continue;
                };
                if body.resolve(arg) != cur_val {
                    continue;
                }
                chain_insts.push(cur_inst);
                cur_val = body.inst_results(cur_inst)[0];
                if self.s.use_counts[cur_val.index()] != 1 {
                    continue;
                }
                let Some(mut nxt) = single_user[cur_val.index()] else {
                    continue;
                };
                if let InstData::Cast {
                    op: nanorust_ir::CastOp::Zext,
                    to: Type::I64,
                    arg,
                } = body.insts[nxt.index()]
                    && body.resolve(arg) == cur_val
                {
                    chain_insts.push(nxt);
                    cur_val = body.inst_results(nxt)[0];
                    if self.s.use_counts[cur_val.index()] != 1 {
                        continue;
                    }
                    let Some(nxt2) = single_user[cur_val.index()] else {
                        continue;
                    };
                    nxt = nxt2;
                }
                if self.is_absorbed(nxt) {
                    continue;
                }
                let InstData::Binary {
                    op: nanorust_ir::BinaryOp::Iadd,
                    args: [aa, ab],
                } = body.insts[nxt.index()]
                else {
                    continue;
                };
                let raa = body.resolve(aa);
                let rab = body.resolve(ab);
                let acc_in = if raa == cur_val {
                    rab
                } else if rab == cur_val {
                    raa
                } else {
                    continue;
                };
                let acc_out = body.inst_results(nxt)[0];
                let acc_ty = body.value_type(acc_out);
                if !matches!(acc_ty, Type::I32 | Type::I64) {
                    continue;
                }
                mm_chains.push(MmChain {
                    mm_inst: inst,
                    pair_idx,
                    inverted,
                    add_inst: nxt,
                    add_pos: plan.inst_pos[nxt.index()] as usize,
                    acc_in,
                    acc_out,
                    acc_ty,
                    chain_insts,
                });
            }

            let match_cmp_zero = |plan_ref: &Avx2Plan, eq_pi: u32| -> Option<(u32, PairOperand, PairOperand)> {
                let ep = plan_ref.pairs[eq_pi as usize];
                if plan_ref.pair_uses[eq_pi as usize] != 1
                    || plan_ref.scalar_uses[ep.lo.index()] != 0
                    || plan_ref.scalar_uses[ep.hi.index()] != 0
                {
                    return None;
                }
                let and_pi = match ep.kind {
                    PairKind::Binary {
                        op: VexPackedOp::Vpcmpeqb,
                        lhs: PairOperand::Pair(a),
                        rhs,
                        folded_load: None,
                        ..
                    } if matches!(resolve_bcast(plan_ref, rhs), Some(ZmmOperand::BroadcastConst(0))) => a,
                    PairKind::Binary {
                        op: VexPackedOp::Vpcmpeqb,
                        lhs,
                        rhs: PairOperand::Pair(a),
                        folded_load: None,
                        ..
                    } if matches!(resolve_bcast(plan_ref, lhs), Some(ZmmOperand::BroadcastConst(0))) => a,
                    PairKind::BinaryConst {
                        op: VexPackedOp::Vpcmpeqb,
                        src: PairOperand::Pair(a),
                        imm: 0,
                    } => a,
                    _ => return None,
                };
                let ap = plan_ref.pairs[and_pi as usize];
                if plan_ref.pair_uses[and_pi as usize] != 1
                    || plan_ref.scalar_uses[ap.lo.index()] != 0
                    || plan_ref.scalar_uses[ap.hi.index()] != 0
                {
                    return None;
                }
                let PairKind::Binary {
                    op: VexPackedOp::Vpand,
                    lhs,
                    rhs,
                    folded_load: None,
                    ..
                } = ap.kind
                else {
                    return None;
                };
                Some((and_pi, lhs, rhs))
            };

            let match_cmp_eq = |plan_ref: &Avx2Plan, eq_pi: u32| -> Option<(PairOperand, PairOperand)> {
                let ep = plan_ref.pairs[eq_pi as usize];
                if plan_ref.pair_uses[eq_pi as usize] != 1
                    || plan_ref.scalar_uses[ep.lo.index()] != 0
                    || plan_ref.scalar_uses[ep.hi.index()] != 0
                {
                    return None;
                }
                match ep.kind {
                    PairKind::Binary {
                        op: VexPackedOp::Vpcmpeqb,
                        lhs,
                        rhs,
                        folded_load: None,
                        ..
                    } => Some((lhs, rhs)),
                    _ => None,
                }
            };

            let mut mm_used = vec![false; mm_chains.len()];
            for i in 0..mm_chains.len() {
                if mm_used[i] || self.s.use_counts[mm_chains[i].acc_out.index()] != 1 {
                    continue;
                }
                for j in (i + 1)..mm_chains.len() {
                    if mm_used[j]
                        || mm_chains[j].acc_in != mm_chains[i].acc_out
                        || mm_chains[j].inverted != mm_chains[i].inverted
                        || mm_chains[j].acc_ty != mm_chains[i].acc_ty
                    {
                        continue;
                    }
                    let c0 = &mm_chains[i];
                    let c1 = &mm_chains[j];
                    let (eop, zu, zv, mut skip_insts, mut consumed_pairs) = if c0.inverted {
                        let (Some((and0, u0, v0)), Some((and1, u1, v1))) =
                            (match_cmp_zero(plan, c0.pair_idx), match_cmp_zero(plan, c1.pair_idx))
                        else {
                            continue;
                        };
                        let pair_ops = resolve_zop(plan, &pair_to_quad, u0, u1)
                            .and_then(|zu| resolve_zop(plan, &pair_to_quad, v0, v1).map(|zv| (zu, zv)))
                            .or_else(|| {
                                resolve_zop(plan, &pair_to_quad, u0, v1)
                                    .and_then(|zu| resolve_zop(plan, &pair_to_quad, v0, u1).map(|zv| (zu, zv)))
                            });
                        let Some((zu, zv)) = pair_ops else {
                            continue;
                        };
                        let mut skips = Vec::new();
                        if let Some(ei) = pair_emit_inst[and0 as usize] {
                            skips.push(ei);
                        }
                        if let Some(ei) = pair_emit_inst[and1 as usize] {
                            skips.push(ei);
                        }
                        if let Some(ei) = pair_emit_inst[c0.pair_idx as usize] {
                            skips.push(ei);
                        }
                        if let Some(ei) = pair_emit_inst[c1.pair_idx as usize] {
                            skips.push(ei);
                        }
                        let mut cp = vec![and0, and1, c0.pair_idx, c1.pair_idx];
                        for op in [u0, v0, u1, v1] {
                            if let PairOperand::Pair(p) = op {
                                cp.push(p);
                            }
                        }
                        (EvexCmpMaskOp::Vptestmb, zu, zv, skips, cp)
                    } else {
                        let (Some((u0, v0)), Some((u1, v1))) = (match_cmp_eq(plan, c0.pair_idx), match_cmp_eq(plan, c1.pair_idx)) else {
                            continue;
                        };
                        let pair_ops = resolve_zop(plan, &pair_to_quad, u0, u1)
                            .and_then(|zu| resolve_zop(plan, &pair_to_quad, v0, v1).map(|zv| (zu, zv)))
                            .or_else(|| {
                                resolve_zop(plan, &pair_to_quad, u0, v1)
                                    .and_then(|zu| resolve_zop(plan, &pair_to_quad, v0, u1).map(|zv| (zu, zv)))
                            });
                        let Some((zu, zv)) = pair_ops else {
                            continue;
                        };
                        let mut skips = Vec::new();
                        if let Some(ei) = pair_emit_inst[c0.pair_idx as usize] {
                            skips.push(ei);
                        }
                        if let Some(ei) = pair_emit_inst[c1.pair_idx as usize] {
                            skips.push(ei);
                        }
                        let mut cp = vec![c0.pair_idx, c1.pair_idx];
                        for op in [u0, v0, u1, v1] {
                            if let PairOperand::Pair(p) = op {
                                cp.push(p);
                            }
                        }
                        (EvexCmpMaskOp::Vpcmpeqb, zu, zv, skips, cp)
                    };
                    let d0 = if let ZmmOperand::Quad(q) = zu { Some(q) } else { None };
                    let d1 = if let ZmmOperand::Quad(q) = zv { Some(q) } else { None };
                    let deps_ok = [d0, d1].iter().all(|d| match d {
                        Some(dq) => {
                            let dc = &cands[*dq as usize];
                            dc.block == bi && (dc.is_param || dc.emit_pos < c1.add_pos)
                        }
                        None => true,
                    });
                    if !deps_ok {
                        continue;
                    }
                    skip_insts.extend_from_slice(&c0.chain_insts);
                    skip_insts.push(c0.add_inst);
                    skip_insts.extend_from_slice(&c1.chain_insts);
                    let _ = c0.mm_inst;
                    consumed_pairs.retain(|&p| (p as usize) < num_pairs);
                    mm_used[i] = true;
                    mm_used[j] = true;
                    bcounts.push(CandByteCount {
                        op: eop,
                        lhs: zu,
                        rhs: zv,
                        acc: c0.acc_in,
                        acc_ty: c0.acc_ty,
                        emit_inst: c1.add_inst,
                        skip_insts,
                        consumed_pairs,
                        dep_quads: [d0, d1],
                        alive: true,
                    });
                    break;
                }
            }

            type ResolveBcastFn<'a> = &'a dyn Fn(&Avx2Plan, PairOperand) -> Option<ZmmOperand>;
            type ResolveZopFn<'a> = &'a dyn Fn(&Avx2Plan, &[(u32, u8)], PairOperand, PairOperand) -> Option<ZmmOperand>;

            #[allow(clippy::too_many_arguments)]
            fn match_mask_tree(
                plan_ref: &Avx2Plan,
                pair_to_quad: &[(u32, u8)],
                pair_emit_inst: &[Option<Inst>],
                cands: &[CandQuad],
                resolve_bcast: ResolveBcastFn<'_>,
                resolve_zop: ResolveZopFn<'_>,
                bi: u32,
                emit_pos: usize,
                p0: u32,
                p1: u32,
                skips: &mut Vec<Inst>,
                consumed_pairs: &mut Vec<u32>,
                dep_quads: &mut Vec<u32>,
                depth: u8,
            ) -> Option<EvexMaskExpr> {
                if depth > 8 || p0 == p1 {
                    return None;
                }
                let a = plan_ref.pairs[p0 as usize];
                let b = plan_ref.pairs[p1 as usize];
                if plan_ref.pair_uses[p0 as usize] != 1
                    || plan_ref.pair_uses[p1 as usize] != 1
                    || plan_ref.scalar_uses[a.lo.index()] != 0
                    || plan_ref.scalar_uses[a.hi.index()] != 0
                    || plan_ref.scalar_uses[b.lo.index()] != 0
                    || plan_ref.scalar_uses[b.hi.index()] != 0
                {
                    return None;
                }
                let check_quad = |op: ZmmOperand, deps: &mut Vec<u32>, cp: &mut Vec<u32>| -> bool {
                    if let ZmmOperand::Quad(dq) = op {
                        let dc = &cands[dq as usize];
                        if !(dc.block == bi && (dc.is_param || dc.emit_pos < emit_pos)) {
                            return false;
                        }
                        if !deps.contains(&dq) {
                            deps.push(dq);
                        }
                        cp.push(dc.lo_pair);
                        cp.push(dc.hi_pair);
                    }
                    true
                };
                if let Some(ei) = pair_emit_inst[p0 as usize] {
                    skips.push(ei);
                }
                if let Some(ei) = pair_emit_inst[p1 as usize] {
                    skips.push(ei);
                }
                consumed_pairs.push(p0);
                consumed_pairs.push(p1);
                match (a.kind, b.kind) {
                    (
                        PairKind::Binary {
                            op: VexPackedOp::Vpor,
                            lhs: l0,
                            rhs: r0,
                            folded_load: None,
                            ..
                        },
                        PairKind::Binary {
                            op: VexPackedOp::Vpor,
                            lhs: l1,
                            rhs: r1,
                            folded_load: None,
                            ..
                        },
                    ) => {
                        if let (PairOperand::Pair(lp0), PairOperand::Pair(lp1), PairOperand::Pair(rp0), PairOperand::Pair(rp1)) =
                            (l0, l1, r0, r1)
                        {
                            let left = match_mask_tree(
                                plan_ref,
                                pair_to_quad,
                                pair_emit_inst,
                                cands,
                                resolve_bcast,
                                resolve_zop,
                                bi,
                                emit_pos,
                                lp0,
                                lp1,
                                skips,
                                consumed_pairs,
                                dep_quads,
                                depth + 1,
                            )?;
                            let right = match_mask_tree(
                                plan_ref,
                                pair_to_quad,
                                pair_emit_inst,
                                cands,
                                resolve_bcast,
                                resolve_zop,
                                bi,
                                emit_pos,
                                rp0,
                                rp1,
                                skips,
                                consumed_pairs,
                                dep_quads,
                                depth + 1,
                            )?;
                            return Some(EvexMaskExpr::Or(Box::new(left), Box::new(right)));
                        }
                        None
                    }
                    (
                        PairKind::Binary {
                            op: VexPackedOp::Vpand,
                            lhs: l0,
                            rhs: r0,
                            folded_load: None,
                            ..
                        },
                        PairKind::Binary {
                            op: VexPackedOp::Vpand,
                            lhs: l1,
                            rhs: r1,
                            folded_load: None,
                            ..
                        },
                    ) => {
                        if let (PairOperand::Pair(lp0), PairOperand::Pair(lp1), PairOperand::Pair(rp0), PairOperand::Pair(rp1)) =
                            (l0, l1, r0, r1)
                        {
                            let left = match_mask_tree(
                                plan_ref,
                                pair_to_quad,
                                pair_emit_inst,
                                cands,
                                resolve_bcast,
                                resolve_zop,
                                bi,
                                emit_pos,
                                lp0,
                                lp1,
                                skips,
                                consumed_pairs,
                                dep_quads,
                                depth + 1,
                            )?;
                            let right = match_mask_tree(
                                plan_ref,
                                pair_to_quad,
                                pair_emit_inst,
                                cands,
                                resolve_bcast,
                                resolve_zop,
                                bi,
                                emit_pos,
                                rp0,
                                rp1,
                                skips,
                                consumed_pairs,
                                dep_quads,
                                depth + 1,
                            )?;
                            return Some(EvexMaskExpr::And(Box::new(left), Box::new(right)));
                        }
                        None
                    }
                    (
                        PairKind::Ternlog {
                            a: a0,
                            b: b0,
                            c: c0,
                            imm: imm0,
                            ..
                        },
                        PairKind::Ternlog {
                            a: a1,
                            b: b1,
                            c: c1,
                            imm: imm1,
                            ..
                        },
                    ) if imm0 == imm1 && matches!(imm0, 0xfe | 0x80 | 0x01 | 0x7f) => {
                        if let (
                            PairOperand::Pair(ap0),
                            PairOperand::Pair(ap1),
                            PairOperand::Pair(bp0),
                            PairOperand::Pair(bp1),
                            PairOperand::Pair(cp0),
                            PairOperand::Pair(cp1),
                        ) = (a0, a1, b0, b1, c0, c1)
                        {
                            let ma = match_mask_tree(
                                plan_ref,
                                pair_to_quad,
                                pair_emit_inst,
                                cands,
                                resolve_bcast,
                                resolve_zop,
                                bi,
                                emit_pos,
                                ap0,
                                ap1,
                                skips,
                                consumed_pairs,
                                dep_quads,
                                depth + 1,
                            )?;
                            let mb = match_mask_tree(
                                plan_ref,
                                pair_to_quad,
                                pair_emit_inst,
                                cands,
                                resolve_bcast,
                                resolve_zop,
                                bi,
                                emit_pos,
                                bp0,
                                bp1,
                                skips,
                                consumed_pairs,
                                dep_quads,
                                depth + 1,
                            )?;
                            let mc = match_mask_tree(
                                plan_ref,
                                pair_to_quad,
                                pair_emit_inst,
                                cands,
                                resolve_bcast,
                                resolve_zop,
                                bi,
                                emit_pos,
                                cp0,
                                cp1,
                                skips,
                                consumed_pairs,
                                dep_quads,
                                depth + 1,
                            )?;
                            let comb = match imm0 {
                                0xfe => EvexMaskExpr::Or(Box::new(EvexMaskExpr::Or(Box::new(ma), Box::new(mb))), Box::new(mc)),
                                0x80 => EvexMaskExpr::And(Box::new(EvexMaskExpr::And(Box::new(ma), Box::new(mb))), Box::new(mc)),
                                0x01 => EvexMaskExpr::Not(Box::new(EvexMaskExpr::Or(
                                    Box::new(EvexMaskExpr::Or(Box::new(ma), Box::new(mb))),
                                    Box::new(mc),
                                ))),
                                _ => EvexMaskExpr::Not(Box::new(EvexMaskExpr::And(
                                    Box::new(EvexMaskExpr::And(Box::new(ma), Box::new(mb))),
                                    Box::new(mc),
                                ))),
                            };
                            return Some(comb);
                        }
                        None
                    }
                    (
                        PairKind::Binary {
                            op: VexPackedOp::Vpxor,
                            lhs: l0,
                            rhs: r0,
                            folded_load: None,
                            ..
                        },
                        PairKind::Binary {
                            op: VexPackedOp::Vpxor,
                            lhs: l1,
                            rhs: r1,
                            folded_load: None,
                            ..
                        },
                    ) => {
                        let inner = if matches!(resolve_bcast(plan_ref, r0), Some(ZmmOperand::BroadcastConst(u128::MAX)))
                            && matches!(resolve_bcast(plan_ref, r1), Some(ZmmOperand::BroadcastConst(u128::MAX)))
                        {
                            match (l0, l1) {
                                (PairOperand::Pair(ip0), PairOperand::Pair(ip1)) => Some((ip0, ip1)),
                                _ => None,
                            }
                        } else if matches!(resolve_bcast(plan_ref, l0), Some(ZmmOperand::BroadcastConst(u128::MAX)))
                            && matches!(resolve_bcast(plan_ref, l1), Some(ZmmOperand::BroadcastConst(u128::MAX)))
                        {
                            match (r0, r1) {
                                (PairOperand::Pair(ip0), PairOperand::Pair(ip1)) => Some((ip0, ip1)),
                                _ => None,
                            }
                        } else {
                            None
                        };
                        let (ip0, ip1) = inner?;
                        let sub = match_mask_tree(
                            plan_ref,
                            pair_to_quad,
                            pair_emit_inst,
                            cands,
                            resolve_bcast,
                            resolve_zop,
                            bi,
                            emit_pos,
                            ip0,
                            ip1,
                            skips,
                            consumed_pairs,
                            dep_quads,
                            depth + 1,
                        )?;
                        match sub {
                            EvexMaskExpr::CmpEq { lhs, rhs } => Some(EvexMaskExpr::CmpImm {
                                unsigned: false,
                                lhs,
                                rhs,
                                imm: 4,
                            }),
                            other => Some(EvexMaskExpr::Not(Box::new(other))),
                        }
                    }
                    (
                        PairKind::BinaryConst {
                            op: VexPackedOp::Vpxor,
                            src: PairOperand::Pair(ip0),
                            imm: u128::MAX,
                        },
                        PairKind::BinaryConst {
                            op: VexPackedOp::Vpxor,
                            src: PairOperand::Pair(ip1),
                            imm: u128::MAX,
                        },
                    ) => {
                        let sub = match_mask_tree(
                            plan_ref,
                            pair_to_quad,
                            pair_emit_inst,
                            cands,
                            resolve_bcast,
                            resolve_zop,
                            bi,
                            emit_pos,
                            ip0,
                            ip1,
                            skips,
                            consumed_pairs,
                            dep_quads,
                            depth + 1,
                        )?;
                        match sub {
                            EvexMaskExpr::CmpEq { lhs, rhs } => Some(EvexMaskExpr::CmpImm {
                                unsigned: false,
                                lhs,
                                rhs,
                                imm: 4,
                            }),
                            other => Some(EvexMaskExpr::Not(Box::new(other))),
                        }
                    }
                    (
                        PairKind::Binary {
                            op: VexPackedOp::Vpcmpeqb,
                            lhs: l0,
                            rhs: _,
                            folded_load: Some(ld0),
                            ..
                        },
                        PairKind::Binary {
                            op: VexPackedOp::Vpcmpeqb,
                            lhs: l1,
                            rhs: _,
                            folded_load: Some(ld1),
                            ..
                        },
                    ) => {
                        let (
                            PairKind::Load32 {
                                addr: fa0, offset: fo0, ..
                            },
                            PairKind::Load32 {
                                addr: fa1, offset: fo1, ..
                            },
                        ) = (plan_ref.pairs[ld0 as usize].kind, plan_ref.pairs[ld1 as usize].kind)
                        else {
                            return None;
                        };
                        if fa0 != fa1 || fo1 != fo0.wrapping_add(32) {
                            return None;
                        }
                        let zu = resolve_zop(plan_ref, pair_to_quad, l0, l1)?;
                        if !check_quad(zu, dep_quads, consumed_pairs) {
                            return None;
                        }
                        consumed_pairs.push(ld0);
                        consumed_pairs.push(ld1);
                        Some(EvexMaskExpr::CmpEqMem {
                            lhs: zu,
                            addr: fa0,
                            offset: fo0,
                        })
                    }
                    (
                        PairKind::Binary {
                            op: VexPackedOp::Vpcmpeqb,
                            lhs: l0,
                            rhs: r0,
                            folded_load: None,
                            ..
                        },
                        PairKind::Binary {
                            op: VexPackedOp::Vpcmpeqb,
                            lhs: l1,
                            rhs: r1,
                            folded_load: None,
                            ..
                        },
                    ) => {
                        let check_minmax = |mp0: PairOperand,
                                            mp1: PairOperand,
                                            kp0: PairOperand,
                                            kp1: PairOperand|
                         -> Option<(u8, ZmmOperand, ZmmOperand, u32, u32)> {
                            let (PairOperand::Pair(m0), PairOperand::Pair(m1)) = (mp0, mp1) else {
                                return None;
                            };
                            let zk = resolve_zop(plan_ref, pair_to_quad, kp0, kp1)?;
                            let ZmmOperand::BroadcastConst(kc) = zk else {
                                return None;
                            };
                            let pm0 = plan_ref.pairs[m0 as usize];
                            let pm1 = plan_ref.pairs[m1 as usize];
                            if plan_ref.pair_uses[m0 as usize] != 1
                                || plan_ref.pair_uses[m1 as usize] != 1
                                || plan_ref.scalar_uses[pm0.lo.index()] != 0
                                || plan_ref.scalar_uses[pm0.hi.index()] != 0
                                || plan_ref.scalar_uses[pm1.lo.index()] != 0
                                || plan_ref.scalar_uses[pm1.hi.index()] != 0
                            {
                                return None;
                            }
                            let extract_mm = |pk: PairKind| -> Option<(VexPackedOp, PairOperand, u128)> {
                                match pk {
                                    PairKind::Binary {
                                        op: mop @ (VexPackedOp::Vpmaxub | VexPackedOp::Vpminub),
                                        lhs,
                                        rhs,
                                        folded_load: None,
                                        ..
                                    } => {
                                        if let Some(ZmmOperand::BroadcastConst(c)) = resolve_bcast(plan_ref, rhs) {
                                            Some((mop, lhs, c))
                                        } else if let Some(ZmmOperand::BroadcastConst(c)) = resolve_bcast(plan_ref, lhs) {
                                            Some((mop, rhs, c))
                                        } else {
                                            None
                                        }
                                    }
                                    PairKind::BinaryConst {
                                        op: mop @ (VexPackedOp::Vpmaxub | VexPackedOp::Vpminub),
                                        src,
                                        imm,
                                    } => Some((mop, src, imm)),
                                    _ => None,
                                }
                            };
                            let (op0, v0, c0) = extract_mm(pm0.kind)?;
                            let (op1, v1, c1) = extract_mm(pm1.kind)?;
                            if op0 != op1 || c0 != kc || c1 != kc {
                                return None;
                            }
                            let zv = resolve_zop(plan_ref, pair_to_quad, v0, v1)?;
                            let imm = if op0 == VexPackedOp::Vpmaxub { 2 } else { 5 };
                            Some((imm, zv, zk, m0, m1))
                        };
                        if let Some((imm, zv, zk, m0, m1)) = check_minmax(l0, l1, r0, r1).or_else(|| check_minmax(r0, r1, l0, l1)) {
                            if !check_quad(zv, dep_quads, consumed_pairs) {
                                return None;
                            }
                            if let Some(ei) = pair_emit_inst[m0 as usize] {
                                skips.push(ei);
                            }
                            if let Some(ei) = pair_emit_inst[m1 as usize] {
                                skips.push(ei);
                            }
                            consumed_pairs.push(m0);
                            consumed_pairs.push(m1);
                            return Some(EvexMaskExpr::CmpImm {
                                unsigned: true,
                                lhs: zv,
                                rhs: zk,
                                imm,
                            });
                        }
                        let pair_ops = resolve_zop(plan_ref, pair_to_quad, l0, l1)
                            .and_then(|zu| resolve_zop(plan_ref, pair_to_quad, r0, r1).map(|zv| (zu, zv)))
                            .or_else(|| {
                                resolve_zop(plan_ref, pair_to_quad, l0, r1)
                                    .and_then(|zu| resolve_zop(plan_ref, pair_to_quad, r0, l1).map(|zv| (zu, zv)))
                            });
                        let (zu, zv) = pair_ops?;
                        if !check_quad(zu, dep_quads, consumed_pairs) || !check_quad(zv, dep_quads, consumed_pairs) {
                            return None;
                        }
                        Some(EvexMaskExpr::CmpEq { lhs: zu, rhs: zv })
                    }
                    (
                        PairKind::BinaryConst {
                            op: VexPackedOp::Vpcmpeqb,
                            src: s0,
                            imm: c0,
                        },
                        PairKind::BinaryConst {
                            op: VexPackedOp::Vpcmpeqb,
                            src: s1,
                            imm: c1,
                        },
                    ) if c0 == c1 => {
                        let zk = ZmmOperand::BroadcastConst(c0);
                        if let (PairOperand::Pair(m0), PairOperand::Pair(m1)) = (s0, s1) {
                            let pm0 = plan_ref.pairs[m0 as usize];
                            let pm1 = plan_ref.pairs[m1 as usize];
                            if plan_ref.pair_uses[m0 as usize] == 1
                                && plan_ref.pair_uses[m1 as usize] == 1
                                && plan_ref.scalar_uses[pm0.lo.index()] == 0
                                && plan_ref.scalar_uses[pm0.hi.index()] == 0
                                && plan_ref.scalar_uses[pm1.lo.index()] == 0
                                && plan_ref.scalar_uses[pm1.hi.index()] == 0
                                && let (
                                    PairKind::BinaryConst {
                                        op: op0 @ (VexPackedOp::Vpmaxub | VexPackedOp::Vpminub),
                                        src: v0,
                                        imm: mc0,
                                    },
                                    PairKind::BinaryConst {
                                        op: op1 @ (VexPackedOp::Vpmaxub | VexPackedOp::Vpminub),
                                        src: v1,
                                        imm: mc1,
                                    },
                                ) = (pm0.kind, pm1.kind)
                                && op0 == op1
                                && mc0 == c0
                                && mc1 == c0
                                && let Some(zv) = resolve_zop(plan_ref, pair_to_quad, v0, v1)
                            {
                                if !check_quad(zv, dep_quads, consumed_pairs) {
                                    return None;
                                }
                                if let Some(ei) = pair_emit_inst[m0 as usize] {
                                    skips.push(ei);
                                }
                                if let Some(ei) = pair_emit_inst[m1 as usize] {
                                    skips.push(ei);
                                }
                                consumed_pairs.push(m0);
                                consumed_pairs.push(m1);
                                let imm = if op0 == VexPackedOp::Vpmaxub { 2 } else { 5 };
                                return Some(EvexMaskExpr::CmpImm {
                                    unsigned: true,
                                    lhs: zv,
                                    rhs: zk,
                                    imm,
                                });
                            }
                        }
                        let zs = resolve_zop(plan_ref, pair_to_quad, s0, s1)?;
                        if !check_quad(zs, dep_quads, consumed_pairs) {
                            return None;
                        }
                        Some(EvexMaskExpr::CmpEq { lhs: zs, rhs: zk })
                    }
                    (
                        PairKind::Binary {
                            op: VexPackedOp::Vpcmpgtb,
                            lhs: l0,
                            rhs: r0,
                            folded_load: None,
                            ..
                        },
                        PairKind::Binary {
                            op: VexPackedOp::Vpcmpgtb,
                            lhs: l1,
                            rhs: r1,
                            folded_load: None,
                            ..
                        },
                    ) => {
                        let zu = resolve_zop(plan_ref, pair_to_quad, l0, l1)?;
                        let zv = resolve_zop(plan_ref, pair_to_quad, r0, r1)?;
                        if !check_quad(zu, dep_quads, consumed_pairs) || !check_quad(zv, dep_quads, consumed_pairs) {
                            return None;
                        }
                        Some(EvexMaskExpr::CmpImm {
                            unsigned: false,
                            lhs: zu,
                            rhs: zv,
                            imm: 6,
                        })
                    }
                    _ => None,
                }
            }

            let match_zext_mm = |val: Value| -> Option<(Inst, Inst, u32)> {
                let rv = body.resolve(val);
                if self.s.use_counts[rv.index()] != 1 {
                    return None;
                }
                let ValueDef::Result(zi, 0) = body.values[rv.index()].def else {
                    return None;
                };
                if plan.inst_block[zi.index()] != bi {
                    return None;
                }
                let InstData::Cast {
                    op: nanorust_ir::CastOp::Zext,
                    to: Type::I64,
                    arg,
                } = body.insts[zi.index()]
                else {
                    return None;
                };
                let ra = body.resolve(arg);
                if self.s.use_counts[ra.index()] != 1 {
                    return None;
                }
                let ValueDef::Result(mi, 0) = body.values[ra.index()].def else {
                    return None;
                };
                if plan.inst_block[mi.index()] != bi {
                    return None;
                }
                let InstAction::EmitMovemask {
                    op: MovmskOp::Pmovmskb,
                    pair_idx,
                } = plan.inst_action[mi.index()]
                else {
                    return None;
                };
                Some((zi, mi, pair_idx))
            };

            let match_shl32_mm = |val: Value| -> Option<(Inst, Inst, Inst, u32)> {
                let rv = body.resolve(val);
                if self.s.use_counts[rv.index()] != 1 {
                    return None;
                }
                let ValueDef::Result(si, 0) = body.values[rv.index()].def else {
                    return None;
                };
                if plan.inst_block[si.index()] != bi {
                    return None;
                }
                let InstData::Binary {
                    op: nanorust_ir::BinaryOp::Ishl,
                    args: [src, sh],
                } = body.insts[si.index()]
                else {
                    return None;
                };
                if self.const_of(sh) != Some(32) {
                    return None;
                }
                let (zi, mi, pi) = match_zext_mm(src)?;
                Some((si, zi, mi, pi))
            };

            for &inst in blk_insts {
                let InstData::Binary {
                    op: nanorust_ir::BinaryOp::Bor,
                    args: [oa, ob],
                } = body.insts[inst.index()]
                else {
                    continue;
                };
                let bor_v = body.inst_results(inst)[0];
                if body.value_type(bor_v) != Type::I64 {
                    continue;
                }
                let matched = match_zext_mm(oa)
                    .and_then(|(z0, m0, p0)| match_shl32_mm(ob).map(|(s1, z1, m1, p1)| (z0, m0, p0, s1, z1, m1, p1)))
                    .or_else(|| {
                        match_zext_mm(ob).and_then(|(z0, m0, p0)| match_shl32_mm(oa).map(|(s1, z1, m1, p1)| (z0, m0, p0, s1, z1, m1, p1)))
                    });
                let Some((z0, m0, p0, s1, z1, m1, p1)) = matched else {
                    continue;
                };
                let mut emit_inst = inst;
                let mut invert_top = false;
                let mut extra_skips = vec![z0, m0, s1, z1, m1];
                if self.s.use_counts[bor_v.index()] == 1
                    && let Some(u_inst) = single_user[bor_v.index()]
                    && let InstData::Unary {
                        op: nanorust_ir::UnaryOp::Bnot,
                        arg,
                    } = body.insts[u_inst.index()]
                    && body.resolve(arg) == bor_v
                {
                    extra_skips.push(inst);
                    emit_inst = u_inst;
                    invert_top = true;
                }
                let emit_pos = plan.inst_pos[emit_inst.index()] as usize;
                let mut skips = extra_skips;
                let mut consumed_pairs = Vec::new();
                let mut dep_quads = Vec::new();
                let Some(mut expr) = match_mask_tree(
                    plan,
                    &pair_to_quad,
                    &pair_emit_inst,
                    &cands,
                    &resolve_bcast,
                    &resolve_zop,
                    bi,
                    emit_pos,
                    p0,
                    p1,
                    &mut skips,
                    &mut consumed_pairs,
                    &mut dep_quads,
                    0,
                ) else {
                    continue;
                };
                if invert_top {
                    expr = match expr {
                        EvexMaskExpr::CmpEq { lhs, rhs } => EvexMaskExpr::CmpImm {
                            unsigned: false,
                            lhs,
                            rhs,
                            imm: 4,
                        },
                        EvexMaskExpr::CmpEqMem { lhs, addr, offset } => EvexMaskExpr::CmpImmMem {
                            unsigned: false,
                            lhs,
                            addr,
                            offset,
                            imm: 4,
                        },
                        other => EvexMaskExpr::Not(Box::new(other)),
                    };
                }
                consumed_pairs.retain(|&p| (p as usize) < num_pairs);
                bmasks.push(CandByteMask {
                    expr,
                    emit_inst,
                    skip_insts: skips,
                    consumed_pairs,
                    dep_quads,
                    alive: true,
                });
            }
        }

        if cands.is_empty() {
            return;
        }

        for cp in &mut param_cands {
            if !cands[cp.qid as usize].alive {
                continue;
            }
            let bi = cp.block as usize;
            let call_start = plan.incoming_starts[bi] as usize;
            let call_end = plan.incoming_starts[bi + 1] as usize;
            if call_start == call_end {
                cands[cp.qid as usize].alive = false;
                continue;
            }
            let mut ok = true;
            for ci in call_start..call_end {
                let call = plan.incoming_calls[ci];
                let pred_bi = call_block[call.index()];
                let (Some(I64EdgeSource::YmmOperand(op0)), Some(I64EdgeSource::YmmOperand(op1))) =
                    (plan.find_edge_entry(call.0, cp.p0_idx), plan.find_edge_entry(call.0, cp.p1_idx))
                else {
                    ok = false;
                    break;
                };
                let Some(zop) = resolve_zop(plan, &pair_to_quad, op0, op1) else {
                    ok = false;
                    break;
                };
                if let ZmmOperand::Quad(dq) = zop {
                    let db = cands[dq as usize].block;
                    if db != pred_bi && !dom_before(db, pred_bi) {
                        ok = false;
                        break;
                    }
                }
                let lp = if let PairOperand::Pair(p) = op0 { Some(p) } else { None };
                let hp = if let PairOperand::Pair(p) = op1 { Some(p) } else { None };
                cp.edges.push((call.0, zop, lp, hp));
            }
            if !ok {
                cands[cp.qid as usize].alive = false;
            }
        }

        let mut consumed: Vec<u32> = vec![0; num_pairs];
        loop {
            consumed.fill(0);
            for cq in &cands {
                if !cq.alive {
                    continue;
                }
                for d in cq.deps.into_iter().flatten() {
                    let dep_q = &cands[d as usize];
                    consumed[dep_q.lo_pair as usize] += 1;
                    consumed[dep_q.hi_pair as usize] += 1;
                }
            }
            for cp in &param_cands {
                if !cands[cp.qid as usize].alive {
                    continue;
                }
                for &(_, _, lp, hp) in &cp.edges {
                    if let Some(p) = lp {
                        consumed[p as usize] += 1;
                    }
                    if let Some(p) = hp {
                        consumed[p as usize] += 1;
                    }
                }
            }
            for st in &stores64 {
                if !st.alive {
                    continue;
                }
                if let Some(p) = st.lo_src_pair {
                    consumed[p as usize] += 1;
                }
                if let Some(p) = st.hi_src_pair {
                    consumed[p as usize] += 1;
                }
            }
            for bc in &bcounts {
                if !bc.alive {
                    continue;
                }
                for &p in &bc.consumed_pairs {
                    consumed[p as usize] += 1;
                }
            }
            for bm in &bmasks {
                if !bm.alive {
                    continue;
                }
                for &p in &bm.consumed_pairs {
                    consumed[p as usize] += 1;
                }
            }
            let mut changed = false;
            for cp in &param_cands {
                if !cands[cp.qid as usize].alive {
                    continue;
                }
                let edge_dead = cp.edges.iter().any(|&(_, zop, _, _)| match zop {
                    ZmmOperand::Quad(dq) => !cands[dq as usize].alive,
                    _ => false,
                });
                if edge_dead {
                    cands[cp.qid as usize].alive = false;
                    changed = true;
                }
            }
            for i in 0..cands.len() {
                if !cands[i].alive {
                    continue;
                }
                let dep_dead = cands[i].deps.iter().flatten().any(|&d| !cands[d as usize].alive);
                let lp = cands[i].lo_pair as usize;
                let hp = cands[i].hi_pair as usize;
                let uncovered = consumed[lp] < plan.pair_uses[lp] || consumed[hp] < plan.pair_uses[hp];
                if dep_dead || uncovered {
                    cands[i].alive = false;
                    changed = true;
                }
            }
            for st in &mut stores64 {
                if !st.alive {
                    continue;
                }
                if let ZmmOperand::Quad(dq) = st.src
                    && !cands[dq as usize].alive
                {
                    st.alive = false;
                    changed = true;
                }
            }
            for bc in &mut bcounts {
                if !bc.alive {
                    continue;
                }
                if bc.dep_quads.iter().flatten().any(|&dq| !cands[dq as usize].alive) {
                    bc.alive = false;
                    changed = true;
                }
            }
            for bm in &mut bmasks {
                if !bm.alive {
                    continue;
                }
                if bm.dep_quads.iter().any(|&dq| !cands[dq as usize].alive) {
                    bm.alive = false;
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }

        let mut remap: Vec<u32> = vec![PAIR_NONE; cands.len()];
        for i in 0..cands.len() {
            if !cands[i].alive {
                continue;
            }
            let mut fp = false;
            if matches!(cands[i].kind, ZmmKind::Load64 { .. }) {
                let mut any_fp = false;
                let mut any_int = false;
                for other in &cands {
                    if other.alive && other.deps.contains(&Some(i as u32)) {
                        if let ZmmKind::Binary { op, .. } = other.kind {
                            if matches!(
                                op,
                                EvexPackedOp::Vaddps
                                    | EvexPackedOp::Vsubps
                                    | EvexPackedOp::Vmulps
                                    | EvexPackedOp::Vdivps
                                    | EvexPackedOp::Vminps
                                    | EvexPackedOp::Vmaxps
                                    | EvexPackedOp::Vaddpd
                                    | EvexPackedOp::Vsubpd
                                    | EvexPackedOp::Vmulpd
                                    | EvexPackedOp::Vdivpd
                                    | EvexPackedOp::Vminpd
                                    | EvexPackedOp::Vmaxpd
                            ) {
                                any_fp = true;
                            } else {
                                any_int = true;
                            }
                        } else {
                            any_int = true;
                        }
                    }
                }
                fp = any_fp && !any_int;
            }
            let final_id = plan.quads.len() as u32;
            remap[i] = final_id;
            let remap_op = |op: ZmmOperand| -> ZmmOperand {
                match op {
                    ZmmOperand::Quad(q) => ZmmOperand::Quad(remap[q as usize]),
                    other => other,
                }
            };
            let (kind, init_reg) = match cands[i].kind {
                ZmmKind::Load64 { addr, offset, .. } => (ZmmKind::Load64 { addr, offset, fp }, None),
                ZmmKind::Binary { op, lhs, rhs, folded_load } => (
                    ZmmKind::Binary {
                        op,
                        lhs: remap_op(lhs),
                        rhs: remap_op(rhs),
                        folded_load,
                    },
                    None,
                ),
                ZmmKind::ShiftImm { op, src, imm } => (
                    ZmmKind::ShiftImm {
                        op,
                        src: remap_op(src),
                        imm,
                    },
                    None,
                ),
                ZmmKind::RotateImm { right, qword, src, imm } => (
                    ZmmKind::RotateImm {
                        right,
                        qword,
                        src: remap_op(src),
                        imm,
                    },
                    None,
                ),
                ZmmKind::ShuffleImm { op, src, imm } => (
                    ZmmKind::ShuffleImm {
                        op,
                        src: remap_op(src),
                        imm,
                    },
                    None,
                ),
                ZmmKind::Fma {
                    precision,
                    a,
                    b,
                    c,
                    folded_load,
                } => (
                    ZmmKind::Fma {
                        precision,
                        a: remap_op(a),
                        b: remap_op(b),
                        c: remap_op(c),
                        folded_load,
                    },
                    None,
                ),
                ZmmKind::Ternlog { qword, a, b, c, imm } => (
                    ZmmKind::Ternlog {
                        qword,
                        a: remap_op(a),
                        b: remap_op(b),
                        c: remap_op(c),
                        imm,
                    },
                    None,
                ),
                ZmmKind::BlockParam { vreg } => (ZmmKind::BlockParam { vreg }, Some(vreg)),
            };
            plan.quads.push(ZmmQuad {
                lo_pair: cands[i].lo_pair,
                hi_pair: cands[i].hi_pair,
                kind,
                reg: init_reg,
            });
            plan.pairs[cands[i].lo_pair as usize].folded_away = true;
            plan.pairs[cands[i].hi_pair as usize].folded_away = true;
            if !cands[i].is_param {
                plan.inst_action[cands[i].skip_inst.index()] = InstAction::Skip;
                plan.inst_action[cands[i].emit_inst.index()] = InstAction::EmitZmmQuad(final_id);
            }
        }

        let remap_op = |op: ZmmOperand| -> ZmmOperand {
            match op {
                ZmmOperand::Quad(q) => ZmmOperand::Quad(remap[q as usize]),
                other => other,
            }
        };
        for cp in &param_cands {
            if !cands[cp.qid as usize].alive {
                continue;
            }
            let s_start = plan.param_skip_ranges[cp.block as usize].0 as usize;
            plan.param_skip[s_start + cp.p1_idx as usize] = true;
            for &(call_id, zop, _, _) in &cp.edges {
                let rz = remap_op(zop);
                for e in &mut plan.edge_entries {
                    if e.call_id == call_id && e.param_idx == cp.p0_idx {
                        e.src = I64EdgeSource::ZmmOperand(rz);
                        break;
                    }
                }
            }
        }
        for st in &stores64 {
            if !st.alive {
                continue;
            }
            let skip_inst = if st.emit_inst == st.lo_inst { st.hi_inst } else { st.lo_inst };
            plan.inst_action[skip_inst.index()] = InstAction::Skip;
            plan.inst_action[st.emit_inst.index()] = InstAction::EmitStore64 {
                addr: st.addr,
                offset: st.offset,
                src: remap_op(st.src),
                fp: st.fp,
            };
        }
        for bc in &bcounts {
            if !bc.alive {
                continue;
            }
            for &si in &bc.skip_insts {
                plan.inst_action[si.index()] = InstAction::Skip;
            }
            plan.inst_action[bc.emit_inst.index()] = InstAction::EmitEvexByteCount {
                op: bc.op,
                lhs: remap_op(bc.lhs),
                rhs: remap_op(bc.rhs),
                acc: bc.acc,
                acc_ty: bc.acc_ty,
            };
        }
        fn remap_mask_expr(expr: &EvexMaskExpr, remap: &[u32]) -> EvexMaskExpr {
            let rm = |op: ZmmOperand| match op {
                ZmmOperand::Quad(q) => ZmmOperand::Quad(remap[q as usize]),
                other => other,
            };
            match expr {
                EvexMaskExpr::CmpEq { lhs, rhs } => EvexMaskExpr::CmpEq {
                    lhs: rm(*lhs),
                    rhs: rm(*rhs),
                },
                EvexMaskExpr::CmpEqMem { lhs, addr, offset } => EvexMaskExpr::CmpEqMem {
                    lhs: rm(*lhs),
                    addr: *addr,
                    offset: *offset,
                },
                EvexMaskExpr::CmpImm { unsigned, lhs, rhs, imm } => EvexMaskExpr::CmpImm {
                    unsigned: *unsigned,
                    lhs: rm(*lhs),
                    rhs: rm(*rhs),
                    imm: *imm,
                },
                EvexMaskExpr::CmpImmMem {
                    unsigned,
                    lhs,
                    addr,
                    offset,
                    imm,
                } => EvexMaskExpr::CmpImmMem {
                    unsigned: *unsigned,
                    lhs: rm(*lhs),
                    addr: *addr,
                    offset: *offset,
                    imm: *imm,
                },
                EvexMaskExpr::Or(a, b) => EvexMaskExpr::Or(Box::new(remap_mask_expr(a, remap)), Box::new(remap_mask_expr(b, remap))),
                EvexMaskExpr::And(a, b) => EvexMaskExpr::And(Box::new(remap_mask_expr(a, remap)), Box::new(remap_mask_expr(b, remap))),
                EvexMaskExpr::Not(a) => EvexMaskExpr::Not(Box::new(remap_mask_expr(a, remap))),
            }
        }
        for bm in &bmasks {
            if !bm.alive {
                continue;
            }
            for &si in &bm.skip_insts {
                plan.inst_action[si.index()] = InstAction::Skip;
            }
            let mid = plan.evex_masks.len() as u32;
            plan.evex_masks.push(remap_mask_expr(&bm.expr, &remap));
            plan.inst_action[bm.emit_inst.index()] = InstAction::EmitEvexByteMask(mid);
        }
        if !plan.quads.is_empty() {
            let mut bcast_pair_used = vec![false; plan.pairs.len()];
            let mut bcast_val_used = vec![false; body.values.len()];
            let mut mark_po = |op: PairOperand| match op {
                PairOperand::Pair(pi) if (pi as usize) < bcast_pair_used.len() => bcast_pair_used[pi as usize] = true,
                PairOperand::Broadcast(v) => bcast_val_used[body.resolve(v).index()] = true,
                PairOperand::Assemble(a, b) => {
                    bcast_val_used[body.resolve(a).index()] = true;
                    bcast_val_used[body.resolve(b).index()] = true;
                }
                _ => {}
            };
            for p in &plan.pairs {
                if p.folded_away {
                    continue;
                }
                match p.kind {
                    PairKind::Binary { lhs, rhs, .. } | PairKind::PackedImm { lhs, rhs, .. } => {
                        mark_po(lhs);
                        mark_po(rhs);
                    }
                    PairKind::BinaryConst { src, .. }
                    | PairKind::ShiftImm { src, .. }
                    | PairKind::ShiftReg { src, .. }
                    | PairKind::RotateImm { src, .. }
                    | PairKind::ShuffleImm { src, .. }
                    | PairKind::ShuffleBytes { src, .. } => mark_po(src),
                    PairKind::Pblendvb { a, b, mask } => {
                        mark_po(a);
                        mark_po(b);
                        mark_po(mask);
                    }
                    PairKind::Fma { a, b, c, .. } | PairKind::Ternlog { a, b, c, .. } => {
                        mark_po(a);
                        mark_po(b);
                        mark_po(c);
                    }
                    _ => {}
                }
            }
            for &act in &plan.inst_action {
                match act {
                    InstAction::EmitStore32 { src, .. } => mark_po(src),
                    InstAction::EmitMovemask { pair_idx, .. } | InstAction::EmitSplitBrif { pair_idx, .. } => {
                        mark_po(PairOperand::Pair(pair_idx));
                    }
                    InstAction::EmitPtestBrif { a, b, .. } => {
                        mark_po(a);
                        mark_po(b);
                    }
                    _ => {}
                }
            }
            for e in &plan.edge_entries {
                if let I64EdgeSource::YmmOperand(op) = e.src {
                    mark_po(op);
                }
            }
            for ii in 0..plan.inst_action.len() {
                if let InstAction::EmitBroadcast {
                    pair_idx,
                    skip_scalar_def: true,
                } = plan.inst_action[ii]
                    && (pair_idx as usize) < plan.pairs.len()
                    && !bcast_pair_used[pair_idx as usize]
                    && let PairKind::Broadcast { v } = plan.pairs[pair_idx as usize].kind
                {
                    let rv = body.resolve(v);
                    if !bcast_val_used[rv.index()]
                        && plan.scalar_uses[rv.index()] == 0
                        && matches!(self.defining(rv), Some(InstData::Splat { lanes: Lanes::I64x2, .. }))
                    {
                        plan.pairs[pair_idx as usize].folded_away = true;
                        plan.inst_action[ii] = InstAction::Skip;
                    }
                }
            }
        }
    }

    fn same_block_call(&self, a: BlockCall, b: BlockCall) -> bool {
        let ca = self.body.block_call(a);
        let cb = self.body.block_call(b);
        if ca.block != cb.block {
            return false;
        }
        let la = self.body.list(ca.args);
        let lb = self.body.list(cb.args);
        if la.len() != lb.len() {
            return false;
        }
        la.iter()
            .zip(lb.iter())
            .all(|(&x, &y)| self.body.resolve(x) == self.body.resolve(y))
    }

    pub fn avx2_push_block_params(&mut self, block: Block, out: &mut Vec<VReg>) {
        let bi = block.index();
        let params = self.body.block_params(block);
        if !self.s.avx2.active || (self.s.avx2.i64_pair_ranges[bi].1 == 0 && self.s.avx2.v128_pair_ranges[bi].1 == 0) {
            for &param in params {
                let vals = self.result_vals(param);
                vals.push_into(out);
            }
            return;
        }
        let (p_start, p_len) = self.s.avx2.i64_pair_ranges[bi];
        let (v_start, v_len) = self.s.avx2.v128_pair_ranges[bi];
        let (s_start, _) = self.s.avx2.param_skip_ranges[bi];
        for (idx, &param) in params.iter().enumerate() {
            if self.s.avx2.param_skip[s_start as usize + idx] {
                continue;
            }
            let mut handled = false;
            for vi in v_start..(v_start + v_len) {
                let vp = self.s.avx2.v128_pair_params[vi as usize];
                if vp.p0_idx as usize == idx {
                    if self.body.value_type(param) == Type::V128 {
                        self.s.vals[param.index()] = Some(Vals::One(vp.vreg));
                    }
                    out.push(vp.vreg);
                    handled = true;
                    break;
                }
            }
            if handled {
                continue;
            }
            for pi in p_start..(p_start + p_len) {
                let pp = self.s.avx2.i64_pair_params[pi as usize];
                if !pp.merged_into_v256 && pp.p0_idx as usize == idx {
                    out.push(pp.vreg);
                    handled = true;
                    break;
                }
            }
            if handled {
                continue;
            }
            let vals = self.result_vals(param);
            vals.push_into(out);
        }
    }

    pub fn avx2_push_edge_args(&mut self, call: BlockCall, out: &mut Vec<VReg>) -> Lowered<()> {
        let data = self.body.block_call(call);
        let bi = data.block.index();
        let args = self.body.list(data.args);
        if !self.s.avx2.active || (self.s.avx2.i64_pair_ranges[bi].1 == 0 && self.s.avx2.v128_pair_ranges[bi].1 == 0) {
            for &arg in args {
                let vals = self.get(arg)?;
                vals.push_into(out);
            }
            return Ok(());
        }
        let (s_start, _) = self.s.avx2.param_skip_ranges[bi];
        for (idx, &arg) in args.iter().enumerate() {
            if self.s.avx2.param_skip[s_start as usize + idx] {
                continue;
            }
            if let Some(src) = self.s.avx2.find_edge_entry(call.0, idx as u32) {
                match src {
                    I64EdgeSource::ScalarVec(src_v) => {
                        let r = self.get_one(src_v)?;
                        out.push(r);
                    }
                    I64EdgeSource::HiLanePair(pair_idx) => {
                        let r = self.get_ymm_operand(PairOperand::Pair(pair_idx))?;
                        out.push(r);
                    }
                    I64EdgeSource::HiLaneConst(src_v) => {
                        let r = self.get_ymm_operand(PairOperand::Broadcast(src_v))?;
                        out.push(r);
                    }
                    I64EdgeSource::YmmOperand(op) => {
                        let r = self.get_ymm_operand(op)?;
                        out.push(r);
                    }
                    I64EdgeSource::ZmmOperand(zop) => {
                        let r = self.get_zmm_operand(zop)?;
                        out.push(r);
                    }
                }
                continue;
            }
            let vals = self.get(arg)?;
            vals.push_into(out);
        }
        Ok(())
    }

    fn const256_label(&mut self, imm: u128) -> crate::inst::Label {
        let index = match self.s.constants256.iter().position(|c| *c == imm) {
            Some(index) => index,
            None => {
                self.s.constants256.push(imm);
                self.s.constants256.len() - 1
            }
        };
        crate::inst::Label(crate::lower_inst::VECTOR_CONSTANT256_LABEL_BASE + index as u32)
    }

    pub fn lower_avx2_block_prefix(&mut self, block: Block) -> Lowered<()> {
        if !self.s.avx2.active {
            return Ok(());
        }
        let bi = block.index();
        let (v_start, v_len) = self.s.avx2.v128_pair_ranges[bi];
        for vi in v_start..(v_start + v_len) {
            let vp = self.s.avx2.v128_pair_params[vi as usize];
            let p = self.s.avx2.pairs[vp.pair_idx as usize];
            if p.hi_needs_extract
                && p.hi_extract_block == crate::lower::BLOCK_NONE
                && matches!(self.body.values[p.hi.index()].def, ValueDef::Param(_, _))
            {
                let hi_reg = self.result_vals(p.hi).one();
                self.push(MInst::VexExtractI128 {
                    dst: virt(hi_reg),
                    src: virt(vp.vreg),
                    imm: 1,
                });
            }
        }
        if !self.s.avx2.defer_pair_start.is_empty() {
            let d0 = self.s.avx2.defer_pair_start[bi] as usize;
            let d1 = self.s.avx2.defer_pair_start[bi + 1] as usize;
            for k in d0..d1 {
                let pair_idx = self.s.avx2.defer_pair_list[k];
                let p = self.s.avx2.pairs[pair_idx as usize];
                let dst = p.reg.unwrap_or_else(|| self.float());
                self.emit_pair_into(pair_idx, p.kind, dst)?;
            }
        }
        if !self.s.avx2.hi_extract_start.is_empty() {
            let h0 = self.s.avx2.hi_extract_start[bi] as usize;
            let h1 = self.s.avx2.hi_extract_start[bi + 1] as usize;
            for k in h0..h1 {
                let pair_idx = self.s.avx2.hi_extract_pairs[k];
                let p = self.s.avx2.pairs[pair_idx as usize];
                let src_reg = self.get_ymm_operand(PairOperand::Pair(pair_idx))?;
                let hi_reg = self.result_vals(p.hi).one();
                self.push(MInst::VexExtractI128 {
                    dst: virt(hi_reg),
                    src: virt(src_reg),
                    imm: 1,
                });
            }
        }
        Ok(())
    }

    fn emit_ymm_const_broadcast(&mut self, dst: VReg, imm: u128) {
        if imm == 0 {
            self.push(MInst::FloatZero { dst: virt(dst) });
            return;
        }
        if imm == u128::MAX {
            self.push(MInst::VexOnesYmm { dst: virt(dst) });
            return;
        }
        let index = match self.s.constants.iter().position(|c| *c == imm) {
            Some(index) => index,
            None => {
                self.s.constants.push(imm);
                self.s.constants.len() - 1
            }
        };
        let label = crate::inst::Label(crate::lower_inst::VECTOR_CONSTANT_LABEL_BASE + index as u32);
        self.push(MInst::VexBroadcastI128 {
            dst: virt(dst),
            src: Amode::Label { label, addend: 0 },
        });
    }

    fn emit_broadcast_value(&mut self, v: Value, dst: VReg) -> Lowered<()> {
        let v = self.body.resolve(v);
        if let Some(imm) = self.const_v128_of(v, 0) {
            self.emit_ymm_const_broadcast(dst, imm);
            return Ok(());
        }
        let (vp, half) = self.s.avx2.value_pair[v.index()];
        if vp != PAIR_NONE
            && let Some(r) = self.s.avx2.pairs[vp as usize].reg
        {
            let imm = if half == 0 { 0x00 } else { 0x11 };
            self.push(MInst::VexPackedImmRR {
                op: VexPackedImmOp::Vperm2i128,
                wide: true,
                dst: virt(dst),
                src1: virt(r),
                src2: virt(r),
                imm,
            });
            return Ok(());
        }
        let hi_slot = self.s.avx2.value_hi_lane_param[v.index()];
        if hi_slot != PAIR_NONE {
            let r = self.s.avx2.i64_pair_params[hi_slot as usize].vreg;
            self.push(MInst::VexPackedImmRR {
                op: VexPackedImmOp::Vperm2i128,
                wide: true,
                dst: virt(dst),
                src1: virt(r),
                src2: virt(r),
                imm: 0x11,
            });
            return Ok(());
        }
        match self.defining(v).copied() {
            Some(InstData::Splat { lanes, arg }) => {
                let scalar = self.get_one(arg)?;
                match lanes {
                    Lanes::I8x16 => {
                        let tmp = self.float();
                        self.push(MInst::VexMovToXmm {
                            width: Width::W32,
                            dst: virt(tmp),
                            src: virt(scalar),
                        });
                        self.push(MInst::VexBroadcast {
                            op: VexBroadcastOp::B,
                            wide: true,
                            dst: virt(dst),
                            src: virt(tmp),
                        });
                    }
                    Lanes::I16x8 => {
                        let tmp = self.float();
                        self.push(MInst::VexMovToXmm {
                            width: Width::W32,
                            dst: virt(tmp),
                            src: virt(scalar),
                        });
                        self.push(MInst::VexBroadcast {
                            op: VexBroadcastOp::W,
                            wide: true,
                            dst: virt(dst),
                            src: virt(tmp),
                        });
                    }
                    Lanes::I32x4 => {
                        let tmp = self.float();
                        self.push(MInst::VexMovToXmm {
                            width: Width::W32,
                            dst: virt(tmp),
                            src: virt(scalar),
                        });
                        self.push(MInst::VexBroadcast {
                            op: VexBroadcastOp::D,
                            wide: true,
                            dst: virt(dst),
                            src: virt(tmp),
                        });
                    }
                    Lanes::I64x2 => {
                        let tmp = self.float();
                        self.push(MInst::VexMovToXmm {
                            width: Width::W64,
                            dst: virt(tmp),
                            src: virt(scalar),
                        });
                        self.push(MInst::VexBroadcast {
                            op: VexBroadcastOp::Q,
                            wide: true,
                            dst: virt(dst),
                            src: virt(tmp),
                        });
                    }
                    Lanes::F32x4 => {
                        self.push(MInst::VexBroadcast {
                            op: VexBroadcastOp::D,
                            wide: true,
                            dst: virt(dst),
                            src: virt(scalar),
                        });
                    }
                    Lanes::F64x2 => {
                        self.push(MInst::VexBroadcast {
                            op: VexBroadcastOp::Q,
                            wide: true,
                            dst: virt(dst),
                            src: virt(scalar),
                        });
                    }
                }
                Ok(())
            }
            _ => {
                let src = self.get_one(v)?;
                self.push(MInst::VexInsertI128 {
                    dst: virt(dst),
                    src1: virt(src),
                    src2: virt(src),
                    imm: 1,
                });
                Ok(())
            }
        }
    }

    fn avx2_lane_pattern(lanes: Lanes, lane: u128) -> u128 {
        let bits = lanes.lane_bits();
        let masked = lane & lanes.lane().mask();
        let mut out = 0u128;
        for index in 0..lanes.count() {
            out |= masked << (index * bits);
        }
        out
    }

    pub fn get_ymm_operand(&mut self, op: PairOperand) -> Lowered<VReg> {
        match op {
            PairOperand::Pair(idx) => {
                if let Some(reg) = self.s.avx2.pairs[idx as usize].reg {
                    return Ok(reg);
                }
                let p = self.s.avx2.pairs[idx as usize];
                if let PairKind::Alias(base) = p.kind {
                    let r = self.get_ymm_operand(PairOperand::Pair(base))?;
                    self.s.avx2.pairs[idx as usize].reg = Some(r);
                    return Ok(r);
                }
                let dst = self.float();
                self.emit_pair_into(idx, p.kind, dst)?;
                self.s.avx2.pairs[idx as usize].reg = Some(dst);
                Ok(dst)
            }
            PairOperand::Broadcast(v) => {
                let v = self.body.resolve(v);
                if let Some(idx) = self.s.avx2.lookup_pair(v, v)
                    && let Some(reg) = self.s.avx2.pairs[idx as usize].reg
                {
                    return Ok(reg);
                }
                let dst = self.float();
                self.emit_broadcast_value(v, dst)?;
                Ok(dst)
            }
            PairOperand::Assemble(lo, hi) => self.get_ymm_pair(lo, hi),
        }
    }

    fn resolve_ymm_half(&self, v: Value) -> Option<(VReg, u8)> {
        let hi_slot = self.s.avx2.value_hi_lane_param[v.index()];
        if hi_slot != PAIR_NONE {
            return Some((self.s.avx2.i64_pair_params[hi_slot as usize].vreg, 1));
        }
        let (p, half) = self.s.avx2.value_pair[v.index()];
        if p != PAIR_NONE
            && let Some(r) = self.s.avx2.pairs[p as usize].reg
        {
            return Some((r, half));
        }
        None
    }

    pub fn get_ymm_pair(&mut self, lo: Value, hi: Value) -> Lowered<VReg> {
        let lo = self.body.resolve(lo);
        let hi = self.body.resolve(hi);
        if let Some(idx) = self.s.avx2.lookup_pair(lo, hi)
            && let Some(reg) = self.s.avx2.pairs[idx as usize].reg
        {
            return Ok(reg);
        }
        if lo == hi {
            let dst = self.float();
            self.emit_broadcast_value(lo, dst)?;
            return Ok(dst);
        }
        let h_lo = self.resolve_ymm_half(lo);
        let h_hi = self.resolve_ymm_half(hi);
        if let (Some((r_lo, half_lo)), Some((r_hi, half_hi))) = (h_lo, h_hi)
            && (half_lo == 1 || half_hi == 1)
        {
            let imm = half_lo | ((2 + half_hi) << 4);
            let dst = self.float();
            self.push(MInst::VexPackedImmRR {
                op: VexPackedImmOp::Vperm2i128,
                wide: true,
                dst: virt(dst),
                src1: virt(r_lo),
                src2: virt(r_hi),
                imm,
            });
            return Ok(dst);
        }
        if let Some((r_lo, 1)) = h_lo {
            let hi_reg = self.get_one(hi)?;
            let dst = self.float();
            self.push(MInst::VexPackedImmRR {
                op: VexPackedImmOp::Vperm2i128,
                wide: true,
                dst: virt(dst),
                src1: virt(r_lo),
                src2: virt(hi_reg),
                imm: 0x21,
            });
            return Ok(dst);
        }
        if let Some((r_hi, 1)) = h_hi {
            let lo_reg = self.get_one(lo)?;
            let dst = self.float();
            self.push(MInst::VexPackedImmRR {
                op: VexPackedImmOp::Vperm2i128,
                wide: true,
                dst: virt(dst),
                src1: virt(lo_reg),
                src2: virt(r_hi),
                imm: 0x30,
            });
            return Ok(dst);
        }
        let lo_reg = self.get_one(lo)?;
        let hi_reg = self.get_one(hi)?;
        let dst = self.float();
        self.push(MInst::VexInsertI128 {
            dst: virt(dst),
            src1: virt(lo_reg),
            src2: virt(hi_reg),
            imm: 1,
        });
        Ok(dst)
    }

    fn emit_pair_into(&mut self, pair_idx: u32, kind: PairKind, dst: VReg) -> Lowered<()> {
        let mut final_dst = dst;
        match kind {
            PairKind::Load32 { addr, offset, .. } | PairKind::Load32I64x4 { addr, offset, .. } => {
                let src = self.amode(addr, offset)?;
                self.push(MInst::VexLoadDquYmm { dst: virt(dst), src });
            }
            PairKind::BroadcastLoad16 { addr, offset } => {
                let src = self.amode(addr, offset)?;
                self.push(MInst::VexBroadcastI128 { dst: virt(dst), src });
            }
            PairKind::Alias(base) => {
                final_dst = self.get_ymm_operand(PairOperand::Pair(base))?;
            }
            PairKind::BlockParam { vreg } => {
                final_dst = vreg;
            }
            PairKind::Broadcast { v } => {
                self.emit_broadcast_value(v, dst)?;
            }
            PairKind::Binary {
                op, lhs, rhs, folded_load, ..
            } => {
                let a = self.get_ymm_operand(lhs)?;
                if let Some(load_idx) = folded_load {
                    let (addr, offset, _) = load_pair_info(self.s.avx2.pairs[load_idx as usize].kind).expect("folded load");
                    let src2 = self.amode(addr, offset)?;
                    self.push(MInst::VexPackedRM {
                        op,
                        wide: true,
                        dst: virt(dst),
                        src1: virt(a),
                        src2,
                    });
                } else {
                    let b = self.get_ymm_operand(rhs)?;
                    self.push(MInst::VexPackedRR {
                        op,
                        wide: true,
                        dst: virt(dst),
                        src1: virt(a),
                        src2: virt(b),
                    });
                }
            }
            PairKind::BinaryConst { op, src, imm } => {
                let a = self.get_ymm_operand(src)?;
                let label = self.const256_label(imm);
                self.push(MInst::VexPackedRM {
                    op,
                    wide: true,
                    dst: virt(dst),
                    src1: virt(a),
                    src2: Amode::Label { label, addend: 0 },
                });
            }
            PairKind::ShiftImm { op, src, imm } => {
                let a = self.get_ymm_operand(src)?;
                self.push(MInst::VexShiftImm {
                    op,
                    wide: true,
                    dst: virt(dst),
                    src: virt(a),
                    imm,
                });
            }
            PairKind::RotateImm { right, qword, src, imm } => {
                let a = self.get_ymm_operand(src)?;
                self.push(MInst::EvexRotateImm {
                    right,
                    qword,
                    width: EvexWidth::W256,
                    dst: virt(dst),
                    src: virt(a),
                    imm,
                });
            }
            PairKind::ShiftReg { op, src, count } => {
                let a = self.get_ymm_operand(src)?;
                let cnt_gpr = self.get_one(count)?;
                let cnt_ty = self.body.value_type(count);
                let cnt_w = if cnt_ty == Type::I64 { Width::W64 } else { Width::W32 };
                let cnt_xmm = self.float();
                self.push(MInst::VexMovToXmm {
                    width: cnt_w,
                    dst: virt(cnt_xmm),
                    src: virt(cnt_gpr),
                });
                self.push(MInst::VexPackedRR {
                    op,
                    wide: true,
                    dst: virt(dst),
                    src1: virt(a),
                    src2: virt(cnt_xmm),
                });
            }
            PairKind::PackedImm {
                op,
                lhs,
                rhs,
                imm,
                folded_load,
            } => {
                let a = self.get_ymm_operand(lhs)?;
                if let Some(load_idx) = folded_load {
                    let (addr, offset, _) = load_pair_info(self.s.avx2.pairs[load_idx as usize].kind).expect("folded load");
                    let src2 = self.amode(addr, offset)?;
                    self.push(MInst::VexPackedImmRM {
                        op,
                        wide: true,
                        dst: virt(dst),
                        src1: virt(a),
                        src2,
                        imm,
                    });
                } else {
                    let b = self.get_ymm_operand(rhs)?;
                    self.push(MInst::VexPackedImmRR {
                        op,
                        wide: true,
                        dst: virt(dst),
                        src1: virt(a),
                        src2: virt(b),
                        imm,
                    });
                }
            }
            PairKind::ShuffleImm { op, src, imm, folded_load } => {
                if let Some(load_idx) = folded_load {
                    let (addr, offset, _) = load_pair_info(self.s.avx2.pairs[load_idx as usize].kind).expect("folded load");
                    let mem = self.amode(addr, offset)?;
                    self.push(MInst::VexShuffleImmRM {
                        op,
                        wide: true,
                        dst: virt(dst),
                        src: mem,
                        imm,
                    });
                } else {
                    let a = self.get_ymm_operand(src)?;
                    self.push(MInst::VexShuffleImm {
                        op,
                        wide: true,
                        dst: virt(dst),
                        src: virt(a),
                        imm,
                    });
                }
            }
            PairKind::ShuffleBytes { src, mask } => {
                let a = self.get_ymm_operand(src)?;
                let m = self.float();
                self.emit_ymm_const_broadcast(m, mask);
                self.push(MInst::VexPackedRR {
                    op: VexPackedOp::Vpshufb,
                    wide: true,
                    dst: virt(dst),
                    src1: virt(a),
                    src2: virt(m),
                });
            }
            PairKind::Pblendvb { a, b, mask } => {
                let ra = self.get_ymm_operand(a)?;
                let rb = self.get_ymm_operand(b)?;
                let rm = self.get_ymm_operand(mask)?;
                self.push(MInst::VexPblendvb {
                    wide: true,
                    dst: virt(dst),
                    src1: virt(ra),
                    src2: virt(rb),
                    mask: virt(rm),
                });
            }
            PairKind::Ternlog { qword, a, b, c, imm } => {
                let ra = self.get_ymm_operand(a)?;
                let rb = self.get_ymm_operand(b)?;
                let rc = self.get_ymm_operand(c)?;
                self.push(MInst::VexMovYmm {
                    dst: virt(dst),
                    src: virt(ra),
                });
                self.push(MInst::EvexTernlog {
                    qword,
                    width: EvexWidth::W256,
                    dst: virt(dst),
                    src1: virt(rb),
                    src2: virt(rc),
                    imm,
                });
            }
            PairKind::Fma {
                precision,
                a,
                b,
                c,
                folded_load,
            } => {
                let ra = self.get_ymm_operand(a)?;
                let rc = self.get_ymm_operand(c)?;
                if let Some(load_idx) = folded_load {
                    let (addr, offset, _) = load_pair_info(self.s.avx2.pairs[load_idx as usize].kind).expect("folded fma load");
                    let src2 = self.amode(addr, offset)?;
                    self.push(MInst::VexMovYmm {
                        dst: virt(dst),
                        src: virt(rc),
                    });
                    self.push(MInst::VexFmaMem {
                        kind: crate::inst::VexFmaKind::Fmadd231,
                        wide: true,
                        precision,
                        scalar: false,
                        dst: virt(dst),
                        src1: virt(ra),
                        src2,
                    });
                } else {
                    let rb = self.get_ymm_operand(b)?;
                    self.push(MInst::VexMovYmm {
                        dst: virt(dst),
                        src: virt(rc),
                    });
                    self.push(MInst::VexFma {
                        kind: crate::inst::VexFmaKind::Fmadd231,
                        wide: true,
                        precision,
                        scalar: false,
                        dst: virt(dst),
                        src1: virt(ra),
                        src2: virt(rb),
                    });
                }
            }
        }
        let p = self.s.avx2.pairs[pair_idx as usize];
        self.s.avx2.pairs[pair_idx as usize].reg = Some(final_dst);
        match self.s.vals[p.lo.index()] {
            Some(Vals::One(existing)) if existing != final_dst => {
                self.copy(RegClass::Float, existing, final_dst);
            }
            None => {
                self.s.vals[p.lo.index()] = Some(Vals::One(final_dst));
            }
            _ => {}
        }
        if p.lo != p.hi && p.hi_needs_extract && p.hi_extract_block == crate::lower::BLOCK_NONE {
            let hi_reg = self.result_vals(p.hi).one();
            self.push(MInst::VexExtractI128 {
                dst: virt(hi_reg),
                src: virt(final_dst),
                imm: 1,
            });
        }
        Ok(())
    }

    pub fn try_lower_avx2_inst(&mut self, inst: Inst) -> Lowered<bool> {
        if !self.s.avx2.active {
            return Ok(false);
        }
        let action = self.s.avx2.inst_action[inst.index()];
        match action {
            InstAction::Normal => Ok(false),
            InstAction::Skip => Ok(true),
            InstAction::EmitPair(pair_idx) => {
                let p = self.s.avx2.pairs[pair_idx as usize];
                if p.folded_away {
                    return Ok(true);
                }
                let dst = if let Some(reg) = p.reg {
                    reg
                } else {
                    match p.kind {
                        PairKind::BlockParam { vreg } => vreg,
                        PairKind::Alias(_) => self.get_ymm_operand(PairOperand::Pair(pair_idx))?,
                        _ => self.float(),
                    }
                };
                self.emit_pair_into(pair_idx, p.kind, dst)?;
                Ok(true)
            }
            InstAction::EmitBroadcast { pair_idx, skip_scalar_def } => {
                let p = self.s.avx2.pairs[pair_idx as usize];
                if skip_scalar_def {
                    let dst = p.reg.unwrap_or_else(|| self.float());
                    self.emit_broadcast_value(p.lo, dst)?;
                    self.s.avx2.pairs[pair_idx as usize].reg = Some(dst);
                    match self.s.vals[p.lo.index()] {
                        Some(Vals::One(existing)) if existing != dst => {
                            self.copy(RegClass::Float, existing, dst);
                        }
                        None => {
                            self.s.vals[p.lo.index()] = Some(Vals::One(dst));
                        }
                        _ => {}
                    }
                    Ok(true)
                } else {
                    self.s.avx2.inst_action[inst.index()] = InstAction::Normal;
                    self.lower_inst(inst)?;
                    self.s.avx2.inst_action[inst.index()] = action;
                    let src = self.get_one(p.lo)?;
                    let dst = p.reg.unwrap_or_else(|| self.float());
                    self.push(MInst::VexInsertI128 {
                        dst: virt(dst),
                        src1: virt(src),
                        src2: virt(src),
                        imm: 1,
                    });
                    self.s.avx2.pairs[pair_idx as usize].reg = Some(dst);
                    Ok(true)
                }
            }
            InstAction::EmitMovemask { op, pair_idx } => {
                let src = self.get_ymm_operand(PairOperand::Pair(pair_idx))?;
                let dst = self.result(inst, 0).one();
                self.push(MInst::VexMovmsk {
                    op,
                    wide: true,
                    dst: virt(dst),
                    src: virt(src),
                });
                Ok(true)
            }
            InstAction::EmitStore32 { addr, offset, src } => {
                let ymm = self.get_ymm_operand(src)?;
                let dst = self.amode(addr, offset)?;
                self.push(MInst::VexStoreDquYmm { src: virt(ymm), dst });
                self.s.recent_stores.clear();
                Ok(true)
            }
            InstAction::EmitSplitBrif {
                op,
                pair_idx,
                hit_dest,
                miss_dest,
            } => {
                let ymm = self.get_ymm_operand(PairOperand::Pair(pair_idx))?;
                let tmp = self.int();
                self.push(MInst::VexMovmsk {
                    op,
                    wide: true,
                    dst: virt(tmp),
                    src: virt(ymm),
                });
                let taken = self.block_target(hit_dest, false)?;
                let not_taken = self.block_target(miss_dest, false)?;
                let deferred = std::mem::take(&mut self.s.deferred_sunk);
                self.push(MInst::Test {
                    width: Width::W32,
                    left: virt(tmp),
                    right: virt(tmp),
                });
                for &sunk_inst in &deferred {
                    self.lower_sunk_add(sunk_inst)?;
                }
                self.s.deferred_sunk = deferred;
                self.s.deferred_sunk.clear();
                self.push(MInst::Jcc {
                    cond: Cond::Ne,
                    taken,
                    not_taken,
                });
                self.end();
                Ok(true)
            }
            InstAction::EmitPtestBrif {
                a,
                b,
                zero_dest,
                nonzero_dest,
                ..
            } => {
                let ra = self.get_ymm_operand(a)?;
                let rb = if a == b { ra } else { self.get_ymm_operand(b)? };
                let taken = self.block_target(zero_dest, false)?;
                let not_taken = self.block_target(nonzero_dest, false)?;
                let deferred = std::mem::take(&mut self.s.deferred_sunk);
                self.push(MInst::VexPtest {
                    wide: true,
                    a: virt(ra),
                    b: virt(rb),
                });
                for &sunk_inst in &deferred {
                    self.lower_sunk_add(sunk_inst)?;
                }
                self.s.deferred_sunk = deferred;
                self.s.deferred_sunk.clear();
                self.push(MInst::Jcc {
                    cond: Cond::E,
                    taken,
                    not_taken,
                });
                self.end();
                Ok(true)
            }
            InstAction::EmitI64PairBind { slot_idx } => {
                let pp = self.s.avx2.i64_pair_params[slot_idx as usize];
                match self.s.vals[pp.vec_val.index()] {
                    Some(Vals::One(existing)) if existing != pp.vreg => {
                        self.copy(RegClass::Float, existing, pp.vreg);
                    }
                    None => {
                        self.s.vals[pp.vec_val.index()] = Some(Vals::One(pp.vreg));
                    }
                    _ => {}
                }
                Ok(true)
            }
            InstAction::EmitZmmQuad(quad_idx) => {
                let q = self.s.avx2.quads[quad_idx as usize];
                let dst = q.reg.unwrap_or_else(|| self.float());
                self.emit_zmm_quad(quad_idx, q.kind, dst)?;
                Ok(true)
            }
            InstAction::EmitStore64 { addr, offset, src, fp } => {
                let zmm = self.get_zmm_operand(src)?;
                let dst = self.amode(addr, offset)?;
                self.push(MInst::EvexStoreZmm { src: virt(zmm), dst, fp });
                self.s.recent_stores.clear();
                Ok(true)
            }
            InstAction::EmitEvexRotate { src, imm, right, qword } => {
                let s = self.get_one(src)?;
                let dst = self.result(inst, 0).one();
                self.push(MInst::EvexRotateImm {
                    right,
                    qword,
                    width: EvexWidth::W128,
                    dst: virt(dst),
                    src: virt(s),
                    imm,
                });
                Ok(true)
            }
            InstAction::EmitEvexTernlog { a, b, c, imm, qword } => {
                let ra = self.get_one(a)?;
                let rb = self.get_one(b)?;
                let rc = self.get_one(c)?;
                let dst = self.result(inst, 0).one();
                self.copy(RegClass::Float, dst, ra);
                self.push(MInst::EvexTernlog {
                    qword,
                    width: EvexWidth::W128,
                    dst: virt(dst),
                    src1: virt(rb),
                    src2: virt(rc),
                    imm,
                });
                Ok(true)
            }
            InstAction::EmitEvexByteCount { op, lhs, rhs, acc, acc_ty } => {
                let a = self.get_zmm_operand(lhs)?;
                let b = self.get_zmm_operand(rhs)?;
                let mask_reg = self.int();
                self.push(MInst::EvexCmpMaskToGpr {
                    op,
                    width: EvexWidth::W512,
                    dst: virt(mask_reg),
                    src1: virt(a),
                    src2: virt(b),
                });
                let cnt_reg = self.int();
                self.push(MInst::BitScan {
                    op: crate::inst::BitCountOp::Popcnt,
                    width: Width::W64,
                    dst: virt(cnt_reg),
                    src: virt(mask_reg),
                });
                let acc_reg = self.get_one(acc)?;
                let dst = self.result(inst, 0).one();
                self.copy(RegClass::Int, dst, acc_reg);
                self.push(MInst::Alu {
                    op: crate::inst::AluOp::Add,
                    width: if acc_ty == Type::I64 { Width::W64 } else { Width::W32 },
                    dst: virt(dst),
                    src: virt(cnt_reg),
                });
                Ok(true)
            }
            InstAction::EmitEvexByteMask(mid) => {
                let expr = self.s.avx2.evex_masks[mid as usize].clone();
                let dst = self.result(inst, 0).one();
                self.emit_evex_mask_expr(&expr, dst)?;
                Ok(true)
            }
        }
    }

    fn emit_evex_mask_expr(&mut self, expr: &EvexMaskExpr, dst: VReg) -> Lowered<()> {
        match expr {
            EvexMaskExpr::CmpEq { lhs, rhs } => {
                let a = self.get_zmm_operand(*lhs)?;
                let b = self.get_zmm_operand(*rhs)?;
                self.push(MInst::EvexCmpMaskToGpr {
                    op: EvexCmpMaskOp::Vpcmpeqb,
                    width: EvexWidth::W512,
                    dst: virt(dst),
                    src1: virt(a),
                    src2: virt(b),
                });
                Ok(())
            }
            EvexMaskExpr::CmpEqMem { lhs, addr, offset } => {
                let a = self.get_zmm_operand(*lhs)?;
                let amode = self.amode(*addr, *offset)?;
                self.push(MInst::EvexCmpMaskMemToGpr {
                    op: EvexCmpMaskOp::Vpcmpeqb,
                    width: EvexWidth::W512,
                    dst: virt(dst),
                    src1: virt(a),
                    src2: amode,
                });
                Ok(())
            }
            EvexMaskExpr::CmpImm { unsigned, lhs, rhs, imm } => {
                let a = self.get_zmm_operand(*lhs)?;
                let b = self.get_zmm_operand(*rhs)?;
                self.push(MInst::EvexCmpImmToGpr {
                    unsigned: *unsigned,
                    width: EvexWidth::W512,
                    dst: virt(dst),
                    src1: virt(a),
                    src2: virt(b),
                    imm: *imm,
                });
                Ok(())
            }
            EvexMaskExpr::CmpImmMem {
                unsigned,
                lhs,
                addr,
                offset,
                imm,
            } => {
                let a = self.get_zmm_operand(*lhs)?;
                let amode = self.amode(*addr, *offset)?;
                self.push(MInst::EvexCmpImmMemToGpr {
                    unsigned: *unsigned,
                    width: EvexWidth::W512,
                    dst: virt(dst),
                    src1: virt(a),
                    src2: amode,
                    imm: *imm,
                });
                Ok(())
            }
            EvexMaskExpr::Or(x, y) => {
                self.emit_evex_mask_expr(x, dst)?;
                let tmp = self.int();
                self.emit_evex_mask_expr(y, tmp)?;
                self.push(MInst::Alu {
                    op: crate::inst::AluOp::Or,
                    width: Width::W64,
                    dst: virt(dst),
                    src: virt(tmp),
                });
                Ok(())
            }
            EvexMaskExpr::And(x, y) => {
                self.emit_evex_mask_expr(x, dst)?;
                let tmp = self.int();
                self.emit_evex_mask_expr(y, tmp)?;
                self.push(MInst::Alu {
                    op: crate::inst::AluOp::And,
                    width: Width::W64,
                    dst: virt(dst),
                    src: virt(tmp),
                });
                Ok(())
            }
            EvexMaskExpr::Not(x) => {
                self.emit_evex_mask_expr(x, dst)?;
                self.push(MInst::Unary {
                    op: crate::inst::UnaryOp::Not,
                    width: Width::W64,
                    dst: virt(dst),
                });
                Ok(())
            }
        }
    }

    fn emit_zmm_const_broadcast(&mut self, imm: u128) -> VReg {
        let cur_blk = self.current_block;
        for &(b, c, reg) in &self.s.avx2.zmm_const_cache {
            if b == cur_blk && c == imm {
                return reg;
            }
        }
        let dst = self.float();
        if imm == 0 {
            self.push(MInst::FloatZero { dst: virt(dst) });
        } else {
            let index = match self.s.constants.iter().position(|c| *c == imm) {
                Some(index) => index,
                None => {
                    self.s.constants.push(imm);
                    self.s.constants.len() - 1
                }
            };
            let label = crate::inst::Label(crate::lower_inst::VECTOR_CONSTANT_LABEL_BASE + index as u32);
            self.push(MInst::EvexBroadcastI32x4 {
                dst: virt(dst),
                src: Amode::Label { label, addend: 0 },
            });
        }
        self.s.avx2.zmm_const_cache.push((cur_blk, imm, dst));
        dst
    }

    fn get_zmm_operand(&mut self, op: ZmmOperand) -> Lowered<VReg> {
        match op {
            ZmmOperand::Quad(idx) => Ok(self.s.avx2.quads[idx as usize].reg.expect("zmm quad emitted")),
            ZmmOperand::BroadcastConst(imm) => Ok(self.emit_zmm_const_broadcast(imm)),
            ZmmOperand::BroadcastVal(v) => {
                let rv = self.body.resolve(v);
                if let Some(imm) = self.const_v128_of(rv, 0) {
                    return Ok(self.emit_zmm_const_broadcast(imm));
                }
                if let Some(InstData::Splat { lanes: Lanes::I64x2, arg }) = self.defining(rv) {
                    let scalar = self.get_one(*arg)?;
                    let z = self.float();
                    self.push(MInst::EvexBroadcastQFromGpr {
                        dst: virt(z),
                        src: virt(scalar),
                    });
                    return Ok(z);
                }
                let x = self.get_one(rv)?;
                let y = self.float();
                self.push(MInst::VexInsertI128 {
                    dst: virt(y),
                    src1: virt(x),
                    src2: virt(x),
                    imm: 1,
                });
                let z = self.float();
                self.push(MInst::EvexInsertI64x4 {
                    dst: virt(z),
                    src1: virt(y),
                    src2: virt(y),
                    imm: 1,
                });
                Ok(z)
            }
        }
    }

    fn emit_zmm_quad(&mut self, quad_idx: u32, kind: ZmmKind, dst: VReg) -> Lowered<()> {
        match kind {
            ZmmKind::Load64 { addr, offset, fp } => {
                let src = self.amode(addr, offset)?;
                self.push(MInst::EvexLoadZmm { dst: virt(dst), src, fp });
            }
            ZmmKind::Binary { op, lhs, rhs, folded_load } => {
                let a = self.get_zmm_operand(lhs)?;
                if let Some((addr, offset)) = folded_load {
                    let src2 = self.amode(addr, offset)?;
                    self.push(MInst::EvexPackedRM {
                        op,
                        width: EvexWidth::W512,
                        dst: virt(dst),
                        src1: virt(a),
                        src2,
                    });
                } else {
                    let b = self.get_zmm_operand(rhs)?;
                    self.push(MInst::EvexPackedRR {
                        op,
                        width: EvexWidth::W512,
                        dst: virt(dst),
                        src1: virt(a),
                        src2: virt(b),
                    });
                }
            }
            ZmmKind::ShiftImm { op, src, imm } => {
                let a = self.get_zmm_operand(src)?;
                self.push(MInst::EvexShiftImm {
                    op,
                    width: EvexWidth::W512,
                    dst: virt(dst),
                    src: virt(a),
                    imm,
                });
            }
            ZmmKind::RotateImm { right, qword, src, imm } => {
                let a = self.get_zmm_operand(src)?;
                self.push(MInst::EvexRotateImm {
                    right,
                    qword,
                    width: EvexWidth::W512,
                    dst: virt(dst),
                    src: virt(a),
                    imm,
                });
            }
            ZmmKind::ShuffleImm { op, src, imm } => {
                let a = self.get_zmm_operand(src)?;
                self.push(MInst::EvexShuffleImm {
                    op,
                    width: EvexWidth::W512,
                    dst: virt(dst),
                    src: virt(a),
                    imm,
                });
            }
            ZmmKind::Ternlog { qword, a, b, c, imm } => {
                let ra = self.get_zmm_operand(a)?;
                let rb = self.get_zmm_operand(b)?;
                let rc = self.get_zmm_operand(c)?;
                self.copy(RegClass::Float, dst, ra);
                self.push(MInst::EvexTernlog {
                    qword,
                    width: EvexWidth::W512,
                    dst: virt(dst),
                    src1: virt(rb),
                    src2: virt(rc),
                    imm,
                });
            }
            ZmmKind::Fma {
                precision,
                a,
                b,
                c,
                folded_load,
            } => {
                let ra = self.get_zmm_operand(a)?;
                let rc = self.get_zmm_operand(c)?;
                self.copy(RegClass::Float, dst, rc);
                if let Some((addr, offset)) = folded_load {
                    let src2 = self.amode(addr, offset)?;
                    self.push(MInst::EvexFmaMem {
                        kind: crate::inst::VexFmaKind::Fmadd231,
                        width: EvexWidth::W512,
                        precision,
                        dst: virt(dst),
                        src1: virt(ra),
                        src2,
                    });
                } else {
                    let rb = self.get_zmm_operand(b)?;
                    self.push(MInst::EvexFma {
                        kind: crate::inst::VexFmaKind::Fmadd231,
                        width: EvexWidth::W512,
                        precision,
                        dst: virt(dst),
                        src1: virt(ra),
                        src2: virt(rb),
                    });
                }
            }
            ZmmKind::BlockParam { vreg } => {
                self.s.avx2.quads[quad_idx as usize].reg = Some(vreg);
                return Ok(());
            }
        }
        self.s.avx2.quads[quad_idx as usize].reg = Some(dst);
        Ok(())
    }
}
