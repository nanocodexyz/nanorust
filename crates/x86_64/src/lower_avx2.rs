use crate::inst::{VexBroadcastOp, VexPackedImmOp, VexPackedOp, VexShiftImmOp, VexShuffleImmOp};
use crate::lower::{Lower, Lowered, Vals};
use crate::minst::{Amode, MInst};
use crate::packed::MovmskOp;
use crate::regs::{Cond, Width};
use nanorust_codegen::{Reg, RegClass, VReg};
use nanorust_ir::{
    BinaryOp, Block, BlockCall, Body, Inst, InstData, Lanes, MemFlags, Type, Value, ValueDef, VectorOp, VectorShiftOp, X86Op, features,
};

pub const PAIR_NONE: u32 = u32::MAX;
const LOOKAHEAD_MAX: usize = 96;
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
        let ValueDef::Result(inst, _) = self.body.values[v].def else {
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
        if let ValueDef::Result(def_inst, 0) = self.body.values[v].def
            && let InstData::InsertLane { args, .. } = self.body.insts[def_inst]
        {
            let prev = self.body.resolve(args[0]);
            if self.s.use_counts[prev] == 1
                && let ValueDef::Result(prev_inst, 0) = self.body.values[prev].def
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
        if self.s.use_counts[v] != folded_uses {
            return;
        }
        let ValueDef::Result(def_inst, 0) = self.body.values[v].def else {
            return;
        };
        if inst_action[def_inst.index()] != InstAction::Normal {
            return;
        }
        match self.body.insts[def_inst] {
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
        } = self.body.insts[inst]
        else {
            return None;
        };
        let splat_val = self.body.resolve(args[0]);
        let hi_val = self.body.resolve(args[1]);
        let ValueDef::Result(splat_inst, 0) = self.body.values[splat_val].def else {
            return None;
        };
        let InstData::Splat {
            lanes: Lanes::I64x2,
            arg: lo_arg,
        } = self.body.insts[splat_inst]
        else {
            return None;
        };
        Some((splat_inst, self.body.resolve(lo_arg), hi_val))
    }

    fn decode_load_i64(&self, val: Value) -> Option<(Inst, Value, i32)> {
        let val = self.body.resolve(val);
        let ValueDef::Result(inst, 0) = self.body.values[val].def else {
            return None;
        };
        let InstData::Load {
            ty: Type::I64,
            flags: MemFlags { volatile: false, .. },
            offset,
            addr,
        } = self.body.insts[inst]
        else {
            return None;
        };
        Some((inst, self.body.resolve(addr), offset))
    }

    fn decode_extract_i64(&self, val: Value, want_lane: u8) -> Option<(Inst, Value)> {
        let val = self.body.resolve(val);
        let ValueDef::Result(inst, 0) = self.body.values[val].def else {
            return None;
        };
        let InstData::ExtractLane {
            lanes: Lanes::I64x2,
            lane,
            arg,
        } = self.body.insts[inst]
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
            for (pos, &inst) in body.blocks[block].insts.iter().enumerate() {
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
                if params.len() < 2 || self.s.incoming[Block::new(bi)] <= 1 {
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
                        || self.s.use_counts[p0] != 1
                        || self.s.use_counts[p1] != 1
                    {
                        p_idx += 1;
                        continue;
                    }
                    let mut found_build: Option<(Inst, Inst, Value)> = None;
                    for &b_scan in &body.layout {
                        for &inst in &body.blocks[b_scan].insts {
                            if let Some((splat_inst, lo_v, hi_v)) = self.decode_i64x2_build(inst)
                                && lo_v == p0
                                && hi_v == p1
                            {
                                let splat_val = body.inst_results(splat_inst)[0];
                                if self.s.use_counts[splat_val] == 1 {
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
                if plan.extract_edge_uses[ev.index()] == self.s.use_counts[ev] {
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

        for &block in &body.layout {
            let insts = &body.blocks[block].insts;
            let len = insts.len();
            let mut idx = 0usize;
            while idx < len {
                let i_lo = insts[idx];
                if plan.inst_action[i_lo.index()] != InstAction::Normal {
                    idx += 1;
                    continue;
                }
                let d_lo = body.insts[i_lo];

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
                        let d_hi = body.insts[i_hi];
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
                            break;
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
                            let lb_insts = &body.blocks[Block::new(lb)].insts;
                            let clean = (min_p..=max_p).all(|k| !has_mem_barrier(self.module, &body.insts[lb_insts[k]]));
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
                        if self.s.use_counts[sl_val] == 1 {
                            plan.inst_action[s_lo.index()] = InstAction::Skip;
                        }
                        if self.s.use_counts[sh_val] == 1 {
                            plan.inst_action[s_hi.index()] = InstAction::Skip;
                        }
                        let mut any_ld_used_elsewhere = false;
                        for ld in lds {
                            let lv = body.inst_results(ld)[0];
                            if self.s.use_counts[lv] > 1 {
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
                                    && let Some((q2, q3)) = decode_qword_lanes_from_inst(body, body.insts[i_hi], p.lo, p.hi)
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
                            } = body.insts[i_hi]
                            && op2 == op
                            && l2 == lanes
                            && body.resolve(args_hi[0]) != v_lo
                            && body.resolve(args_hi[1]) != v_lo
                            && !intervening_uses_lo
                        {
                            let a0 = body.resolve(args_lo[0]);
                            let a1 = body.resolve(args_hi[0]);
                            let b0 = body.resolve(args_lo[1]);
                            let b1 = body.resolve(args_hi[1]);
                            let lhs_pair = plan.lookup_pair(a0, a1).is_some();
                            let rhs_pair = plan.lookup_pair(b0, b1).is_some();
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
                                matched = Some((i_hi, fa_hi, fb_hi));
                                break;
                            }
                        }
                        body.for_each_arg(i_hi, |arg| {
                            if body.resolve(arg) == v_lo {
                                intervening_uses_lo = true;
                            }
                        });
                    }
                    if let Some((i_hi, fa_hi, fb_hi)) = matched {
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
                        plan.inst_action[i_lo.index()] = InstAction::Skip;
                        plan.inst_action[i_hi.index()] = InstAction::EmitPair(pair_idx);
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
                                } = body.insts[i_hi]
                                && op2 == op
                                && l2 == lanes
                                && body.resolve(args_hi[0]) != v_lo
                                && !intervening_uses_lo
                            {
                                let cnt_hi = body.resolve(args_hi[1]);
                                let same_cnt =
                                    cnt_lo == cnt_hi || (const_cnt.is_some() && const_cnt == self.const_shift_count_of(cnt_hi, 0));
                                let a0 = body.resolve(args_lo[0]);
                                let a1 = body.resolve(args_hi[0]);
                                if same_cnt && (plan.lookup_pair(a0, a1).is_some() || a0 == a1) {
                                    matched = Some((i_hi, a1));
                                    break;
                                }
                            }
                            body.for_each_arg(i_hi, |arg| {
                                if body.resolve(arg) == v_lo {
                                    intervening_uses_lo = true;
                                }
                            });
                        }
                        if let Some((i_hi, a_hi)) = matched {
                            let v_hi = body.inst_results(i_hi)[0];
                            let cnt_hi = match body.insts[i_hi] {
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
                            plan.inst_action[i_lo.index()] = InstAction::Skip;
                            plan.inst_action[i_hi.index()] = InstAction::EmitPair(pair_idx);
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
                            && let InstData::Arm { op: op2, args: list_hi } = body.insts[i_hi]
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
                            } = body.insts[i_hi]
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
                            } = body.insts[i_hi]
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
                            } = body.insts[i_hi]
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
                        let d_hi = body.insts[i_hi];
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
                            break;
                        }
                        if matches!(d_hi, InstData::Load { .. }) {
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
            let insts = &body.blocks[block].insts;
            for &inst in insts {
                if plan.inst_action[inst.index()] != InstAction::Normal {
                    continue;
                }
                if let InstData::Binary { op: BinaryOp::Bor, args } = body.insts[inst] {
                    let a = body.resolve(args[0]);
                    let b = body.resolve(args[1]);
                    let try_match = |lo_v: Value, sh_v: Value| -> Option<(Inst, Inst, Inst, MovmskOp, u32)> {
                        let ValueDef::Result(lo_inst, 0) = body.values[lo_v].def else {
                            return None;
                        };
                        let ValueDef::Result(sh_inst, 0) = body.values[sh_v].def else {
                            return None;
                        };
                        let InstData::Movemask {
                            lanes: lo_lanes,
                            arg: v_lo,
                        } = body.insts[lo_inst]
                        else {
                            return None;
                        };
                        let InstData::Binary {
                            op: BinaryOp::Ishl,
                            args: sh_args,
                        } = body.insts[sh_inst]
                        else {
                            return None;
                        };
                        let (mop, shift_bits) = movemask_op(lo_lanes)?;
                        if self.const_of(sh_args[1]) != Some(u128::from(shift_bits)) {
                            return None;
                        }
                        let hi_v = body.resolve(sh_args[0]);
                        let ValueDef::Result(hi_inst, 0) = body.values[hi_v].def else {
                            return None;
                        };
                        let InstData::Movemask {
                            lanes: hi_lanes,
                            arg: v_hi,
                        } = body.insts[hi_inst]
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
                        if self.s.use_counts[lo_v] == 1 {
                            plan.inst_action[lo_inst.index()] = InstAction::Skip;
                        }
                        if self.s.use_counts[hi_v] == 1 {
                            plan.inst_action[hi_inst.index()] = InstAction::Skip;
                        }
                        if self.s.use_counts[sh_v] == 1 {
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
                } = body.insts[term]
            {
                let cond_v = body.resolve(cond);
                let else_call = body.block_call(else_dest);
                let else_blk = else_call.block;
                if self.s.use_counts[cond_v] == 1
                    && self.s.incoming[else_blk] == 1
                    && body.block_params(else_blk).is_empty()
                    && !body.blocks[else_blk].catch
                    && !(self.has_invoke && self.s.cleanup_targets.contains(else_blk))
                    && let ValueDef::Result(lo_inst, 0) = body.values[cond_v].def
                    && plan.inst_block[lo_inst.index()] == block.index() as u32
                    && let InstData::Movemask {
                        lanes: lo_lanes,
                        arg: v_lo,
                    } = body.insts[lo_inst]
                    && let Some((mop, shift_bits)) = movemask_op(lo_lanes)
                {
                    let eb_insts = &body.blocks[else_blk].insts;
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
                            ) = (body.insts[eb_insts[0]], body.insts[eb_insts[1]])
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
                            ) = (body.insts[eb_insts[0]], body.insts[eb_insts[1]], body.insts[eb_insts[2]])
                                && hi_lanes == lo_lanes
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
            self.s.avx2 = plan;
            return;
        }

        if !self.fast && !plan.i64_pair_params.is_empty() {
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
                    if let ValueDef::Result(i0, 0) = body.values[pp0.vec_val].def {
                        plan.inst_action[i0.index()] = InstAction::EmitPair(pair_idx);
                    }
                    if let ValueDef::Result(i1, 0) = body.values[pp1.vec_val].def {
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
            for &inst in &body.blocks[block].insts {
                match plan.inst_action[inst.index()] {
                    InstAction::Normal => {
                        let data = body.insts[inst];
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
                        body.for_each_arg(inst, |arg| {
                            let v = body.resolve(arg);
                            plan.scalar_uses[v.index()] += 1;
                            plan.non_assemble_uses[v.index()] += 1;
                        });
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
                if let ValueDef::Result(def_inst, 0) = body.values[v].def
                    && plan.inst_action[def_inst.index()] == InstAction::Normal
                {
                    let promotable = match body.insts[def_inst] {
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
                        for &inst in &body.blocks[block].insts {
                            let results = body.inst_results(inst);
                            if results.len() != 1 || plan.bcast_mark[results[0].index()] != epoch {
                                continue;
                            }
                            match body.insts[inst] {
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
                        for &inst in &body.blocks[block].insts {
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
                                || plan.bcast_user_count[v.index()] != self.s.use_counts[v]
                                || plan.value_pair[v.index()].0 != PAIR_NONE
                                || self.const_v128_of(v, 0).is_some()
                            {
                                continue;
                            }
                            let promotable = match body.insts[inst] {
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
                    for &inst in &body.blocks[block].insts {
                        let results = body.inst_results(inst);
                        if results.len() == 1 && plan.bcast_mark[results[0].index()] == epoch {
                            if matches!(
                                body.insts[inst],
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
                        let kind = match body.insts[inst] {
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
                        for &inst in &body.blocks[blk].insts {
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
                } = body.insts[term]
                else {
                    continue;
                };
                let cond_v = body.resolve(cond);
                if self.s.use_counts[cond_v] != 1 {
                    continue;
                }
                let ValueDef::Result(cmp_inst, 0) = body.values[cond_v].def else {
                    continue;
                };
                if plan.inst_block[cmp_inst.index()] != bi || plan.inst_action[cmp_inst.index()] != InstAction::Normal {
                    continue;
                }
                let InstData::Icmp {
                    cond: icc @ (nanorust_ir::IntCC::Eq | nanorust_ir::IntCC::Ne),
                    args: cmp_args,
                } = body.insts[cmp_inst]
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
                if self.s.use_counts[mm_v] != 1 {
                    continue;
                }
                let ValueDef::Result(mm_inst, 0) = body.values[mm_v].def else {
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
                if let ValueDef::Result(def_i, 0) = body.values[cp.hi].def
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
                        && let ValueDef::Result(x_def, 0) = body.values[xp.hi].def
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
                                && self.s.incoming[Block::new(nz_blk as usize)] == 1
                                && self.s.layout_pos[bi as usize] < self.s.layout_pos[nz_blk as usize]
                                && !body.blocks[Block::new(nz_blk as usize)].catch
                                && !(self.has_invoke && self.s.cleanup_targets.contains(Block(nz_blk)))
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
                    let def_blk = if let ValueDef::Result(def_i, 0) = body.values[p.hi].def {
                        plan.inst_block[def_i.index()]
                    } else {
                        crate::lower::BLOCK_NONE
                    };
                    if def_blk != crate::lower::BLOCK_NONE
                        && let Some(term) = body.terminator(Block(def_blk))
                        && let InstData::Brif { then_dest, else_dest, .. } = body.insts[term]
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
                                for &inst in &body.blocks[blk].insts {
                                    let is_use_inst = match plan.inst_action[inst.index()] {
                                        InstAction::Normal => true,
                                        InstAction::EmitSplitBrif { .. } | InstAction::EmitPtestBrif { .. } => inst == term,
                                        _ => false,
                                    };
                                    if !is_use_inst {
                                        continue;
                                    }
                                    let mut used = false;
                                    body.for_each_arg(inst, |arg| {
                                        if body.resolve(arg) == v_hi {
                                            used = true;
                                        }
                                    });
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
                                    let hit = if self.dominates_block(t0, eb) {
                                        t0
                                    } else if self.dominates_block(t1, eb) {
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
                                && self.s.incoming[Block::new(chosen as usize)] == 1
                                && self.s.layout_pos[def_blk as usize] < self.s.layout_pos[chosen as usize]
                                && !body.blocks[Block::new(chosen as usize)].catch
                                && !(self.has_invoke && self.s.cleanup_targets.contains(Block(chosen)))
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
                    } = body.insts[Inst::new(i)]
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
                    && let ValueDef::Result(def_inst, 0) = body.values[v].def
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
                && let ValueDef::Result(def_inst, 0) = body.values[v].def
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
            if let ValueDef::Result(def_inst, 0) = body.values[v].def
                && plan.inst_action[def_inst.index()] == InstAction::Normal
            {
                let is_splat = matches!(body.insts[def_inst], InstData::Splat { .. });
                let is_load16 = matches!(
                    body.insts[def_inst],
                    InstData::Load {
                        ty: Type::V128,
                        flags: MemFlags { volatile: false, .. },
                        ..
                    }
                );
                if is_const_v128 || is_splat {
                    self.s.val_flags[v] |= crate::lower::VAL_HOISTED;
                    plan.inst_action[def_inst.index()] = InstAction::EmitBroadcast {
                        pair_idx,
                        skip_scalar_def: true,
                    };
                    if let Some(imm) = const_imm {
                        plan.const_bcasts.push((plan.inst_block[def_inst.index()], imm, pair_idx));
                        self.skip_const_v128_chain(v, &mut plan.inst_action, 0);
                    }
                } else if is_load16 && plan.scalar_uses[v.index()] == 0 {
                    let InstData::Load { addr, offset, .. } = body.insts[def_inst] else {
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
                    let blk_insts = &body.blocks[Block::new(blk_a as usize)].insts;
                    let clean = ((p_lo + 1)..p_hi).all(|k| !has_mem_barrier(self.module, &body.insts[blk_insts[k]]));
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
            let user_inst = match body.values[plan.pairs[i].hi].def {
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
                let blk_insts = &body.blocks[Block::new(user_blk as usize)].insts;
                for k in (load_pos + 1)..user_pos {
                    if has_mem_barrier(self.module, &body.insts[blk_insts[k]]) {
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

        plan.active = true;
        self.s.avx2 = plan;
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
        if !self.s.avx2.active || self.s.avx2.i64_pair_ranges[bi].1 == 0 {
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
        if !self.s.avx2.active || self.s.avx2.i64_pair_ranges[bi].1 == 0 {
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
        if !self.s.avx2.defer_pair_start.is_empty() {
            let d0 = self.s.avx2.defer_pair_start[bi] as usize;
            let d1 = self.s.avx2.defer_pair_start[bi + 1] as usize;
            for k in d0..d1 {
                let pair_idx = self.s.avx2.defer_pair_list[k];
                let kind = self.s.avx2.pairs[pair_idx as usize].kind;
                let dst = self.float();
                self.emit_pair_into(pair_idx, kind, dst)?;
            }
        }
        if !self.s.avx2.hi_extract_start.is_empty() {
            let h0 = self.s.avx2.hi_extract_start[bi] as usize;
            let h1 = self.s.avx2.hi_extract_start[bi + 1] as usize;
            for k in h0..h1 {
                let pair_idx = self.s.avx2.hi_extract_pairs[k];
                let p = self.s.avx2.pairs[pair_idx as usize];
                let src_reg = self.get_ymm_operand(PairOperand::Pair(pair_idx))?;
                let hi_reg = self.float();
                self.push(MInst::VexExtractI128 {
                    dst: virt(hi_reg),
                    src: virt(src_reg),
                    imm: 1,
                });
                self.s.vals[p.hi] = Some(Vals::One(hi_reg));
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
        if p.lo != p.hi {
            self.s.vals[p.lo] = Some(Vals::One(final_dst));
            if p.hi_needs_extract && p.hi_extract_block == crate::lower::BLOCK_NONE {
                let hi_reg = self.float();
                self.push(MInst::VexExtractI128 {
                    dst: virt(hi_reg),
                    src: virt(final_dst),
                    imm: 1,
                });
                self.s.vals[p.hi] = Some(Vals::One(hi_reg));
            }
        } else {
            self.s.vals[p.lo] = Some(Vals::One(final_dst));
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
                let dst = match p.kind {
                    PairKind::BlockParam { vreg } => vreg,
                    PairKind::Alias(_) => self.get_ymm_operand(PairOperand::Pair(pair_idx))?,
                    _ => self.float(),
                };
                self.emit_pair_into(pair_idx, p.kind, dst)?;
                Ok(true)
            }
            InstAction::EmitBroadcast { pair_idx, skip_scalar_def } => {
                let p = self.s.avx2.pairs[pair_idx as usize];
                if skip_scalar_def {
                    let dst = self.float();
                    self.emit_broadcast_value(p.lo, dst)?;
                    self.s.avx2.pairs[pair_idx as usize].reg = Some(dst);
                    self.s.vals[p.lo] = Some(Vals::One(dst));
                    Ok(true)
                } else {
                    self.s.avx2.inst_action[inst.index()] = InstAction::Normal;
                    self.lower_inst(inst)?;
                    self.s.avx2.inst_action[inst.index()] = action;
                    let src = self.get_one(p.lo)?;
                    let dst = self.float();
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
                self.s.vals[pp.vec_val] = Some(Vals::One(pp.vreg));
                Ok(true)
            }
        }
    }
}
