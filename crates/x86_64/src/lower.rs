use crate::inst::{AluOp, Scale, ShiftOp, Symbol, SymbolAccess, UnaryOp as XUnary};
use crate::lower_inst::INLINE_UNROLL_BYTES_MAX;
use crate::minst::{Amode, CallTarget, Extend, MInst, gpr_preg, gpr_reg, xmm_preg, xmm_reg};
use crate::regs::{Cond, Gpr, Precision, Width};
use nanorust_abi::x86_64 as abi;
use nanorust_codegen::{MachFunction, PRegSet, Reg, RegClass, SmallList, VReg};
use nanorust_index::{DenseBitSet, Idx, IndexSlice, IndexVec};
use nanorust_ir::{
    AbiParam, Block, Body, CallConv, Callee, DataId, FuncId, Inst, InstData, IntCC, Linkage, Module, Signature, SymbolRef, Type, Value,
    ValueDef, Visibility,
};
use nanorust_sim_core::{Canary, armed};
use std::hash::{Hash, Hasher};

pub use nanorust_abi::x86_64::XMM_COUNT;
pub use nanorust_abi::{Lowered, Unsupported, unsupported};

struct ScaledAddMatch {
    base: Value,
    index: Value,
    pre_scale: Option<Scale>,
    scale: Scale,
    disp: i32,
    absorb_a: Option<Inst>,
    absorb_b: Option<Inst>,
}

pub(crate) fn mul_scale_split(c: u128) -> Option<(Scale, Scale)> {
    match c {
        6 => Some((Scale::S2, Scale::S2)),
        10 => Some((Scale::S4, Scale::S2)),
        12 => Some((Scale::S2, Scale::S4)),
        18 => Some((Scale::S8, Scale::S2)),
        20 => Some((Scale::S4, Scale::S4)),
        24 => Some((Scale::S2, Scale::S8)),
        36 => Some((Scale::S8, Scale::S4)),
        40 => Some((Scale::S4, Scale::S8)),
        72 => Some((Scale::S8, Scale::S8)),
        _ => None,
    }
}

pub(crate) fn is_cheap_imul(imm: i32) -> bool {
    imm == 0 || imm == 1 || imm == -1 || (imm > 0 && (imm as u32).is_power_of_two()) || matches!(imm, 3 | 5 | 9)
}

#[derive(Default)]
struct FxHasher(u64);

impl Hasher for FxHasher {
    #[inline]
    fn write(&mut self, bytes: &[u8]) {
        for &b in bytes {
            self.0 = (self.0.rotate_left(5) ^ u64::from(b)).wrapping_mul(0x517c_c1b7_2722_0a95);
        }
    }

    #[inline]
    fn write_u32(&mut self, i: u32) {
        self.0 = (self.0.rotate_left(5) ^ u64::from(i)).wrapping_mul(0x517c_c1b7_2722_0a95);
    }

    #[inline]
    fn write_u64(&mut self, i: u64) {
        self.0 = (self.0.rotate_left(5) ^ i).wrapping_mul(0x517c_c1b7_2722_0a95);
    }

    #[inline]
    fn write_usize(&mut self, i: usize) {
        self.0 = (self.0.rotate_left(5) ^ (i as u64)).wrapping_mul(0x517c_c1b7_2722_0a95);
    }

    #[inline]
    fn finish(&self) -> u64 {
        self.0
    }
}

pub fn has_avx512(features: u64) -> bool {
    const REQ: u64 = nanorust_ir::features::AVX2
        | nanorust_ir::features::FMA
        | nanorust_ir::features::BMI1
        | nanorust_ir::features::BMI2
        | nanorust_ir::features::LZCNT
        | nanorust_ir::features::POPCNT;
    if (features & REQ) != REQ {
        return false;
    }
    #[cfg(target_arch = "x86_64")]
    {
        std::arch::is_x86_feature_detected!("avx512f")
            && std::arch::is_x86_feature_detected!("avx512dq")
            && std::arch::is_x86_feature_detected!("avx512bw")
            && std::arch::is_x86_feature_detected!("avx512vl")
    }
    #[cfg(not(target_arch = "x86_64"))]
    {
        false
    }
}

pub fn has_avx512_ifma(features: u64) -> bool {
    if !has_avx512(features) {
        return false;
    }
    #[cfg(target_arch = "x86_64")]
    {
        std::arch::is_x86_feature_detected!("avx512ifma")
    }
    #[cfg(not(target_arch = "x86_64"))]
    {
        false
    }
}

pub fn has_adx(features: u64) -> bool {
    const REQ: u64 = nanorust_ir::features::BMI2 | nanorust_ir::features::AVX2;
    if (features & REQ) != REQ {
        return false;
    }
    #[cfg(target_arch = "x86_64")]
    {
        std::arch::is_x86_feature_detected!("adx")
    }
    #[cfg(not(target_arch = "x86_64"))]
    {
        false
    }
}
pub const BLOCK_NONE: u32 = u32::MAX;
pub(crate) const INST_ABSORBED: u8 = 1 << 0;
const INST_FOLDED_LOAD: u8 = 1 << 1;
const INST_SCALED_ADD: u8 = 1 << 2;
const VAL_PLAN_OPERAND: u8 = 1 << 0;
const VAL_ADDR_OVERFLOW: u8 = 1 << 1;
pub(crate) const VAL_HOISTED: u8 = 1 << 2;
pub const FRAME_ALIGN_BYTES_MAX: u32 = nanorust_abi::x86_64::FRAME_ALIGN_MAX_BYTES;

pub fn is_x86_intrinsic_name(name: &str) -> bool {
    name.starts_with("__nanorust_x86_")
}
pub const ADDRESS_FOLD_DEPTH_MAX: u32 = 4;
pub const LOAD_FOLD_DISTANCE_MAX: usize = 16;
pub const BLOCK_FORWARD_STEPS_MAX: u32 = 64;
pub const ADDRESS_ABSORBED_MAX: usize = ADDRESS_FOLD_DEPTH_MAX as usize + 2;

pub struct AddressPlan {
    pub base: Value,
    pub index: Option<(Value, Scale)>,
    pub pre_scale: Option<Scale>,
    pub disp: i32,
    pub absorbed: [Option<Inst>; ADDRESS_ABSORBED_MAX],
    pub overflowed: bool,
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum RelocTarget {
    Symbol(SymbolRef),
    Extern(&'static str),
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Vals {
    One(VReg),
    Two(VReg, VReg),
}

impl Vals {
    pub fn one(self) -> VReg {
        match self {
            Vals::One(reg) => reg,
            Vals::Two(..) => panic!("a 128-bit value used as one register"),
        }
    }

    pub fn two(self) -> (VReg, VReg) {
        match self {
            Vals::Two(lo, hi) => (lo, hi),
            Vals::One(_) => panic!("a scalar used as a register pair"),
        }
    }

    pub fn push_into(self, out: &mut Vec<VReg>) {
        match self {
            Vals::One(reg) => out.push(reg),
            Vals::Two(lo, hi) => {
                out.push(lo);
                out.push(hi);
            }
        }
    }
}

pub type ArgLoc = nanorust_abi::x86_64::ArgLoc<Gpr>;

pub const ABI_LOCS_INLINE: usize = 16;
pub type ArgLocs = SmallList<ArgLoc, ABI_LOCS_INLINE>;

pub struct AbiLayout {
    pub locs: ArgLocs,
    pub stack_bytes: u32,
}

pub fn classify_params_into(call_conv: CallConv, params: &[AbiParam], locs: &mut Vec<ArgLoc>) -> Lowered<u32> {
    locs.clear();
    abi::classify_params(call_conv, params, Gpr::from_number, |loc| locs.push(loc))
}

pub fn classify_params(call_conv: CallConv, params: &[AbiParam]) -> Lowered<AbiLayout> {
    let mut locs = ArgLocs::new(ArgLoc::Stack { offset: 0 });
    let stack_bytes = abi::classify_params(call_conv, params, Gpr::from_number, |loc| locs.push(loc))?;
    Ok(AbiLayout { locs, stack_bytes })
}

pub fn classify_returns(returns: &[AbiParam]) -> Lowered<ArgLocs> {
    let mut locs = ArgLocs::new(ArgLoc::Stack { offset: 0 });
    abi::classify_returns(returns, Gpr::from_number, |loc| locs.push(loc))?;
    Ok(locs)
}

pub fn int_width(ty: Type) -> Width {
    match ty {
        Type::I8 => Width::W8,
        Type::I16 => Width::W16,
        Type::I32 | Type::F32 => Width::W32,
        Type::I64 | Type::Ptr | Type::F64 => Width::W64,
        Type::I128 | Type::V128 => panic!("128-bit values are split before selecting a width"),
    }
}

pub fn op_width(ty: Type) -> Width {
    match ty {
        Type::I64 | Type::Ptr => Width::W64,
        _ => Width::W32,
    }
}

pub fn precision(ty: Type) -> Precision {
    match ty {
        Type::F32 => Precision::F32,
        Type::F64 => Precision::F64,
        other => panic!("{other} is not a float type"),
    }
}

pub fn int_cond(cond: IntCC) -> Cond {
    match cond {
        IntCC::Eq => Cond::E,
        IntCC::Ne => Cond::Ne,
        IntCC::Slt => Cond::L,
        IntCC::Sle => Cond::Le,
        IntCC::Sgt => Cond::G,
        IntCC::Sge => Cond::Ge,
        IntCC::Ult => Cond::B,
        IntCC::Ule => Cond::Be,
        IntCC::Ugt => Cond::A,
        IntCC::Uge => Cond::Ae,
    }
}

pub fn swap_int_cond(cond: IntCC) -> IntCC {
    match cond {
        IntCC::Eq => IntCC::Eq,
        IntCC::Ne => IntCC::Ne,
        IntCC::Slt => IntCC::Sgt,
        IntCC::Sle => IntCC::Sge,
        IntCC::Sgt => IntCC::Slt,
        IntCC::Sge => IntCC::Sle,
        IntCC::Ult => IntCC::Ugt,
        IntCC::Ule => IntCC::Uge,
        IntCC::Ugt => IntCC::Ult,
        IntCC::Uge => IntCC::Ule,
    }
}

pub fn caller_saved() -> PRegSet {
    call_clobbers(CallConv::C)
}

pub fn call_clobbers(call_conv: CallConv) -> PRegSet {
    let mut set = PRegSet::EMPTY;
    for number in abi::clobbered_gprs(call_conv) {
        set.insert(gpr_preg(Gpr::from_number(number)));
    }
    for number in 0..crate::regs::ZMM_COUNT as u8 {
        set.insert(xmm_preg(number));
    }
    set
}

pub fn callee_saved_for(sig: &Signature) -> &'static [u8] {
    if sig.call_conv == CallConv::PreserveMost && armed(Canary::PreserveMostSaves) {
        return abi::callee_saved_gprs(CallConv::C);
    }
    let int_returns = if armed(Canary::X86PreserveMostReturnSaved) {
        0
    } else {
        classify_returns(&sig.returns).map_or(2, |locs| {
            locs.iter()
                .map(|loc| match loc {
                    ArgLoc::Int(_) => 1,
                    ArgLoc::IntPair(..) => 2,
                    _ => 0,
                })
                .sum()
        })
    };
    abi::defined_callee_saved_gprs(sig.call_conv, int_returns)
}

#[derive(Clone, Copy)]
pub struct CoalescedCopy {
    pub trigger_inst: u32,
    pub src_addr: Value,
    pub src_off: i32,
    pub dst_addr: Value,
    pub dst_off: i32,
    pub len: u32,
    pub disjoint: bool,
}

#[derive(Clone, Copy)]
pub struct CoalescedZeroFill {
    pub trigger_inst: u32,
    pub dst_addr: Value,
    pub dst_off: i32,
    pub len: u32,
}

#[derive(Clone, Copy)]
struct PendingCopyLoad {
    pos: usize,
    inst: Inst,
    res: Value,
    src_off: i64,
    src_addr: Value,
    raw_src_off: i32,
    size: u32,
    matched: bool,
}

#[derive(Clone, Copy)]
struct CopyPair {
    load_pos: usize,
    store_pos: usize,
    load_inst: Inst,
    store_inst: Inst,
    src_off: i64,
    dst_off: i64,
    src_addr: Value,
    raw_src_off: i32,
    dst_addr: Value,
    raw_dst_off: i32,
    size: u32,
}

const SYMBOL_TABLE_MIN_CAP: usize = 64;

#[derive(Default)]
struct SymbolLookupTable {
    keys: Vec<RelocTarget>,
    vals: Vec<u32>,
    stamps: Vec<u32>,
    epoch: u32,
    len: usize,
}

impl SymbolLookupTable {
    fn reset(&mut self) {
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

    fn is_empty(&self) -> bool {
        self.len == 0
    }

    #[inline]
    fn hash_target(target: RelocTarget) -> usize {
        let mut h = FxHasher::default();
        target.hash(&mut h);
        h.finish() as usize
    }

    fn grow(&mut self) {
        let old_cap = self.stamps.len();
        let new_cap = (old_cap * 2).max(SYMBOL_TABLE_MIN_CAP);
        assert!(new_cap.is_power_of_two());
        let old_epoch = self.epoch;
        let old_keys = std::mem::replace(&mut self.keys, vec![RelocTarget::Extern(""); new_cap]);
        let old_vals = std::mem::replace(&mut self.vals, vec![0; new_cap]);
        let old_stamps = std::mem::replace(&mut self.stamps, vec![0; new_cap]);
        self.epoch = 1;
        let mask = new_cap - 1;
        for i in 0..old_cap {
            if old_stamps[i] == old_epoch {
                let key = old_keys[i];
                let mut slot = Self::hash_target(key) & mask;
                while self.stamps[slot] == 1 {
                    slot = (slot + 1) & mask;
                }
                self.keys[slot] = key;
                self.vals[slot] = old_vals[i];
                self.stamps[slot] = 1;
            }
        }
    }

    fn insert(&mut self, key: RelocTarget, val: u32) {
        if self.stamps.is_empty() || (self.len + 1) * 2 > self.stamps.len() {
            self.grow();
        }
        let epoch = self.epoch;
        let mask = self.stamps.len() - 1;
        let mut slot = Self::hash_target(key) & mask;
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
    fn get(&self, key: RelocTarget) -> Option<u32> {
        if self.len == 0 {
            return None;
        }
        let epoch = self.epoch;
        let mask = self.stamps.len() - 1;
        let mut slot = Self::hash_target(key) & mask;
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

#[derive(Default)]
pub struct LowerScratch {
    pub func: MachFunction<MInst>,
    pub symbols: IndexVec<Symbol, RelocTarget>,
    symbol_ids: SymbolLookupTable,
    pub slots: Vec<(u32, u32)>,
    pub tables: Vec<Vec<u32>>,
    pub(crate) table_pool: Vec<Vec<u32>>,
    pub(crate) switch_targets: Vec<(u32, u32)>,
    pub(crate) rmw_stores: Vec<(u32, crate::inst::AluOp, Value)>,
    pub(crate) dual_select_skip: Option<Inst>,

    pub(crate) coalesced_stores: Vec<(u32, i32, u8, i32)>,
    pub constants: Vec<u128>,
    pub constants256: Vec<u128>,
    pub byte_luts: Vec<[u8; 256]>,
    pub block_lowered: Vec<bool>,
    pub lut_skipped: Vec<bool>,
    pub param_sret: Option<VReg>,
    pub param_noalias: Vec<(VReg, u32)>,
    pub(crate) dom_valid: bool,
    pub(crate) layout_pos: Vec<u32>,
    pub(crate) dom_rpo: Vec<u32>,
    dom_rpo_pos: Vec<u32>,
    dom_idom: Vec<u32>,
    dom_preds_start: Vec<u32>,
    dom_preds: Vec<u32>,
    dom_succs_start: Vec<u32>,
    dom_succs: Vec<u32>,
    dom_stack: Vec<(u32, u32)>,
    dom_visited: Vec<u8>,
    pub(crate) sunk_to_block: Vec<u32>,
    pub(crate) sunk_prefix_start: Vec<u32>,
    pub(crate) sunk_prefix_insts: Vec<Inst>,
    sink_cand_blk: Vec<u32>,
    sink_cand_target: Vec<u32>,
    sink_brif_targets: Vec<(u32, u32)>,
    pub(crate) vals: IndexVec<Value, Option<Vals>>,
    pub(crate) use_counts: IndexVec<Value, u32>,
    pub(crate) incoming: IndexVec<Block, u32>,
    pub(crate) block_ids: IndexVec<Block, u32>,
    forwarded: DenseBitSet<Block>,
    pub block_positions: Vec<u32>,
    pending_edges: Vec<(u32, u32, nanorust_ir::BlockCall)>,
    pub(crate) regs: Vec<VReg>,
    pub(crate) allow_tail_calls: bool,
    pub(crate) arg_locs: Vec<ArgLoc>,
    pub(crate) caller_locs: Vec<ArgLoc>,
    pub(crate) call_moves: Vec<(Reg, VReg, RegClass)>,
    pub chunks: Vec<(u32, u32, VReg)>,
    sunk: Vec<Inst>,
    pub deferred_sunk: Vec<Inst>,
    pending_pads: Vec<(u32, nanorust_ir::BlockCall)>,
    empty_cleanup_pads: IndexVec<Block, u32>,
    keyed_cleanup_pads: Vec<(Block, u32, u32, u32)>,
    keyed_cleanup_args: Vec<Value>,
    pub(crate) cleanup_targets: DenseBitSet<Block>,
    catch_pads: Vec<u32>,
    incoming_call: IndexVec<Block, Option<nanorust_ir::BlockCall>>,
    pub(crate) inst_flags: IndexVec<Inst, u8>,
    pub(crate) val_flags: IndexVec<Value, u8>,
    scaled_adds: Vec<(u32, Value, Value, Option<Scale>, Scale, i32)>,
    dead_shift_uses: Vec<(u32, u32)>,
    block_insts: Vec<Inst>,
    address_uses: IndexVec<Value, u32>,
    addresses: Vec<(Value, i32)>,
    stack_addrs: Vec<(Inst, nanorust_ir::StackSlot)>,
    cand_insts: Vec<Inst>,
    pub(crate) cold_blocks: DenseBitSet<usize>,
    pub(crate) coalesced_copies: Vec<CoalescedCopy>,
    pub(crate) coalesced_zero_fills: Vec<CoalescedZeroFill>,
    pub(crate) muladd_rows: Vec<MulAddRow>,
    pub(crate) ifma_batches: Vec<IfmaGroup>,
    copy_pending: Vec<PendingCopyLoad>,
    copy_pairs: Vec<CopyPair>,
    zero_stores: Vec<(usize, Inst, i64, Value, i32, u32)>,
    pub(crate) slot_escapes: DenseBitSet<nanorust_ir::StackSlot>,
    pub recent_stores: Vec<(StoreBase, i32, Type, Value)>,
    hc_succs_start: Vec<u32>,
    hc_succs: Vec<Block>,
    hc_preds_start: Vec<u32>,
    hc_preds: Vec<Block>,
    hc_state: IndexVec<Block, u8>,
    hc_stack: Vec<(Block, u32)>,
    hc_backedges: Vec<(Block, Block)>,
    hc_has_call: DenseBitSet<Block>,
    hc_loop_depth: IndexVec<Block, u16>,
    hc_leaf_loop: DenseBitSet<Block>,
    hc_seen: IndexVec<Block, u32>,
    hc_bfs: Vec<Block>,
    hc_def_block: IndexVec<Value, Block>,
    pub(crate) avx2: crate::lower_avx2::Avx2Plan,
    pub(crate) xmm64_vals: Vec<bool>,
    pub(crate) xmm64_ternlog: Vec<(u32, Value, Value, Value, u8)>,
    pub(crate) xmm64_pair2: Option<Xmm64Pair2Loop>,
}

#[derive(Clone)]
pub(crate) struct Xmm64Pair2Loop {
    pub(crate) hdr: Block,
    pub(crate) exit_blk: Block,
    pub(crate) entry_call: nanorust_ir::BlockCall,
    pub(crate) back_call: nanorust_ir::BlockCall,
    pub(crate) is_state_param: Vec<bool>,
    pub(crate) param_idx_at: [[usize; 5]; 5],
    pub(crate) prev_col: [usize; 5],
    pub(crate) next_col: [usize; 5],
    pub(crate) rot_at: [[u8; 5]; 5],
    pub(crate) src_rc_for_dst: [[(usize, usize); 5]; 5],
    pub(crate) out_val_at: [[Value; 5]; 5],
    pub(crate) iotas: Vec<(usize, usize, Value)>,
    pub(crate) hdr_packed: [VReg; 15],
    pub(crate) out_packed: [VReg; 15],
}

#[derive(Clone, Copy)]
pub(crate) struct MulAddStep {
    pub(crate) b_val: Value,
    pub(crate) b_mem: Option<(Value, i32)>,
    pub(crate) acc_val: Option<Value>,
    pub(crate) out_lo: Option<Value>,
}

#[derive(Clone, Copy)]
pub(crate) struct IfmaTerm {
    pub(crate) op: crate::inst::EvexIfmaOp,
    pub(crate) a_addr: Value,
    pub(crate) a_off: i32,
    pub(crate) b_addr: Value,
    pub(crate) b_off: i32,
}

#[derive(Clone)]
pub(crate) struct IfmaBatch {
    pub(crate) width: crate::inst::EvexWidth,
    pub(crate) dst_addr: Value,
    pub(crate) dst_off: i32,
    pub(crate) acc_src: Option<(Value, i32)>,
    pub(crate) terms: Vec<IfmaTerm>,
}

#[derive(Clone)]
pub(crate) struct IfmaGroup {
    pub(crate) emit_at: Inst,
    pub(crate) batches: Vec<IfmaBatch>,
}

#[derive(Clone)]
pub(crate) struct MulAddRow {
    pub(crate) trigger_inst: u32,
    pub(crate) multiplier: Value,
    pub(crate) steps: Vec<MulAddStep>,
    pub(crate) final_carry_i128: Option<Value>,
    pub(crate) final_carry_i64: Option<Value>,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum StoreBase {
    Slot(u32),
    Val(Value),
}

impl LowerScratch {
    pub fn reclaim(&mut self, lowered: LoweredFunction) {
        self.func = lowered.func;
        self.symbols = lowered.symbols;
        self.slots = lowered.slots;
        let mut tables = lowered.tables;
        for mut entry in tables.drain(..) {
            entry.clear();
            self.table_pool.push(entry);
        }
        self.tables = tables;
        self.constants = lowered.constants;
        self.constants256 = lowered.constants256;
        self.byte_luts = lowered.byte_luts;
        self.param_noalias = lowered.param_noalias;
        self.catch_pads = lowered.catch_pads;
        self.cold_blocks = lowered.cold_blocks;
    }
}

fn refill<T: Clone>(vector: &mut Vec<T>, len: usize, value: T) {
    vector.clear();
    vector.resize(len, value);
}

fn refill_indexed<I: Idx, T: Clone>(vector: &mut IndexVec<I, T>, len: usize, value: T) {
    vector.clear();
    vector.resize(len, value);
}

pub struct Lower<'a> {
    pub module: &'a Module,
    pub body: &'a Body,
    pub sig: &'a Signature,
    pub s: &'a mut LowerScratch,
    pub outgoing_bytes: u32,
    pub outgoing_align: u32,
    pub has_landing_pads: bool,
    pub has_volatile: bool,
    pub stack_addr_escapes: bool,
    pub features: u64,
    pub(crate) fast: bool,
    pub(crate) has_invoke: bool,
    inst_index: usize,
    pub current_block: u32,
    next_inst: Option<Inst>,
    prev_inst: Option<Inst>,
    pub pending_flag: Option<(Value, Cond)>,
    pub last_wide_udiv: Option<(u32, Value, u128, VReg, VReg)>,
}

impl<'a> Lower<'a> {
    pub fn new(module: &'a Module, func: FuncId, scratch: &'a mut LowerScratch, fast: bool) -> Lowered<Lower<'a>> {
        let function = module.func(func);
        let Some(body) = function.body.as_ref() else {
            return unsupported("function without a body");
        };
        scratch.func.clear();
        scratch.symbols.clear();
        if !scratch.symbol_ids.is_empty() {
            scratch.symbol_ids.reset();
        }
        scratch.slots.clear();
        scratch.slots.extend(body.slots.iter().map(|slot| (slot.size, slot.align)));
        for mut entry in scratch.tables.drain(..) {
            entry.clear();
            scratch.table_pool.push(entry);
        }
        scratch.constants.clear();
        scratch.constants256.clear();
        scratch.byte_luts.clear();
        scratch.block_lowered.clear();
        scratch.block_lowered.resize(body.blocks.len(), false);
        scratch.lut_skipped.clear();
        scratch.lut_skipped.resize(body.blocks.len(), false);
        scratch.block_lowered.clear();
        scratch.block_lowered.resize(body.blocks.len(), false);
        scratch.lut_skipped.clear();
        scratch.lut_skipped.resize(body.blocks.len(), false);
        scratch.param_sret = None;
        scratch.param_noalias.clear();
        scratch.dom_valid = false;
        scratch.sunk_to_block.clear();
        scratch.sunk_prefix_start.clear();
        scratch.sunk_prefix_insts.clear();
        refill_indexed(&mut scratch.vals, body.values.len(), None);
        refill_indexed(&mut scratch.use_counts, body.values.len(), 0);
        refill_indexed(&mut scratch.incoming, body.blocks.len(), 0);
        refill_indexed(&mut scratch.block_ids, body.blocks.len(), BLOCK_NONE);
        scratch.forwarded.clear_to(body.blocks.len());
        scratch.block_positions.clear();
        scratch.pending_edges.clear();
        scratch.pending_pads.clear();
        scratch.keyed_cleanup_pads.clear();
        scratch.keyed_cleanup_args.clear();
        scratch.catch_pads.clear();
        refill_indexed(&mut scratch.incoming_call, body.blocks.len(), None);
        refill_indexed(&mut scratch.inst_flags, body.insts.len(), 0);
        refill_indexed(&mut scratch.val_flags, body.values.len(), 0);
        scratch.scaled_adds.clear();
        scratch.block_insts.clear();
        refill_indexed(&mut scratch.address_uses, body.values.len(), 0);
        if !body.slots.is_empty() {
            scratch.slot_escapes.clear_to(body.slots.len());
        }
        scratch.addresses.clear();
        scratch.cold_blocks.clear_to(0);
        let mut lower = Lower {
            module,
            body,
            sig: &function.sig,
            s: scratch,
            outgoing_bytes: 0,
            outgoing_align: 16,
            has_landing_pads: false,
            has_volatile: false,
            stack_addr_escapes: false,
            features: function.target_features,
            fast,
            has_invoke: false,
            inst_index: 0,
            current_block: BLOCK_NONE,
            next_inst: None,
            prev_inst: None,
            pending_flag: None,
            last_wide_udiv: None,
        };
        for slot in &body.slots {
            if slot.align > FRAME_ALIGN_BYTES_MAX {
                return unsupported(format!("stack slot aligned to {} bytes", slot.align));
            }
        }
        let mut addresses = std::mem::take(&mut lower.s.addresses);
        addresses.clear();
        let mut stack_addrs = std::mem::take(&mut lower.s.stack_addrs);
        stack_addrs.clear();
        let mut cand_insts = std::mem::take(&mut lower.s.cand_insts);
        cand_insts.clear();
        let mut has_expensive_const = false;
        let mut has_backedge = false;
        let multi_block = !fast && body.blocks.len() > 1;
        if multi_block {
            refill_indexed(&mut lower.s.hc_state, body.blocks.len(), 0);
        }
        let mut push_addr = |addr: Value, offset: i32, address_uses: &mut IndexSlice<Value, u32>| {
            let resolved = body.resolve(addr);
            address_uses[resolved] += 1;
            addresses.push((resolved, offset));
        };
        for block in &body.layout {
            if multi_block {
                lower.s.hc_state[*block] = 1;
            }
            for inst in &body.blocks[*block].insts {
                body.for_each_arg(*inst, |value| {
                    let value = body.resolve(value);
                    lower.s.use_counts[value] += 1;
                });
                match body.insts[*inst] {
                    InstData::Load { offset, addr, .. } => push_addr(addr, offset, &mut lower.s.address_uses),
                    InstData::Store { offset, args, .. } => push_addr(args[1], offset, &mut lower.s.address_uses),
                    InstData::AtomicLoad { addr, .. } => push_addr(addr, 0, &mut lower.s.address_uses),
                    InstData::AtomicStore { args, .. } => push_addr(args[1], 0, &mut lower.s.address_uses),
                    InstData::AtomicRmw { args, .. } => push_addr(args[0], 0, &mut lower.s.address_uses),
                    InstData::AtomicCas { args, .. } => push_addr(args[0], 0, &mut lower.s.address_uses),
                    InstData::Memcpy { args } | InstData::Memmove { args } if lower.inlines(args[2], INLINE_UNROLL_BYTES_MAX) => {
                        push_addr(args[0], 0, &mut lower.s.address_uses);
                        push_addr(args[1], 0, &mut lower.s.address_uses);
                    }
                    InstData::Memset { args } if lower.inlines(args[2], INLINE_UNROLL_BYTES_MAX) => {
                        push_addr(args[0], 0, &mut lower.s.address_uses);
                    }
                    InstData::StackAddr { slot, .. } => stack_addrs.push((*inst, slot)),
                    InstData::Binary {
                        op: nanorust_ir::BinaryOp::Iadd,
                        ..
                    }
                    | InstData::Icmp {
                        cond: nanorust_ir::IntCC::Eq | nanorust_ir::IntCC::Ne,
                        ..
                    }
                    | InstData::Brif { .. }
                    | InstData::Select { .. }
                    | InstData::InsertLane {
                        lanes: nanorust_ir::Lanes::I64x2,
                        lane: 1,
                        ..
                    } if !fast => cand_insts.push(*inst),
                    InstData::Iconst { ty: Type::V128, imm } if multi_block && imm != 0 => has_expensive_const = true,
                    InstData::Iconst { ty, imm } if multi_block && ty != Type::I128 => {
                        if i32::try_from(ty.sign_extend(imm)).is_err() {
                            has_expensive_const = true;
                        }
                    }
                    InstData::Fconst { bits, .. } if multi_block && bits != 0 => has_expensive_const = true,
                    InstData::DataAddr { .. } | InstData::FuncAddr { .. } if multi_block => has_expensive_const = true,
                    _ => {}
                }
            }
            if let Some(terminator) = body.terminator(*block) {
                body.for_each_successor(terminator, |call| {
                    let target = body.block_call(call).block;
                    if multi_block && lower.s.hc_state[target] != 0 {
                        has_backedge = true;
                    }
                    lower.s.incoming[target] += 1;
                    lower.s.incoming_call[target] = Some(call);
                });
                if let InstData::Invoke { cleanup, .. } = body.insts[terminator] {
                    if !lower.has_invoke {
                        lower.has_invoke = true;
                        lower.s.cleanup_targets.clear_to(body.blocks.len());
                        refill_indexed(&mut lower.s.empty_cleanup_pads, body.blocks.len(), BLOCK_NONE);
                    }
                    let target = body.block_call(cleanup).block;
                    lower.s.cleanup_targets.insert(target);
                }
            }
        }
        lower.compute_dom_and_cold_extract_sinks();
        lower.build_avx2_plan();
        lower.compute_xmm64_vals();
        lower.assign_block_ids();
        lower.detect_xmm64_pair2_loop();
        if !body.slots.is_empty() && !stack_addrs.is_empty() {
            for &(inst, slot) in &stack_addrs {
                let val = body.inst_results(inst)[0];
                let resolved = body.resolve(val);
                if lower.s.use_counts[resolved] != lower.s.address_uses[resolved] {
                    lower.s.slot_escapes.insert(slot);
                    lower.stack_addr_escapes = true;
                }
            }
        }
        lower.s.stack_addrs = stack_addrs;
        let mut any_overflow = false;
        for &(resolved, offset) in &addresses {
            if matches!(
                lower.defining(resolved),
                Some(InstData::Binary {
                    op: nanorust_ir::BinaryOp::Iadd | nanorust_ir::BinaryOp::Isub,
                    ..
                })
            ) {
                let plan = lower.fold_plan(resolved, offset);
                if plan.overflowed {
                    lower.s.val_flags[resolved] |= VAL_ADDR_OVERFLOW;
                    any_overflow = true;
                } else {
                    lower.s.val_flags[body.resolve(plan.base)] |= VAL_PLAN_OPERAND;
                    if let Some((index, _)) = plan.index {
                        lower.s.val_flags[body.resolve(index)] |= VAL_PLAN_OPERAND;
                    }
                    for inst in plan.absorbed.into_iter().flatten() {
                        lower.s.inst_flags[inst] |= INST_ABSORBED;
                    }
                }
            } else {
                lower.s.val_flags[resolved] |= VAL_PLAN_OPERAND;
            }
        }
        if any_overflow {
            for &(resolved, offset) in &addresses {
                if (lower.s.val_flags[resolved] & VAL_ADDR_OVERFLOW) != 0 {
                    let plan = lower.fold_plan(resolved, offset);
                    lower.s.val_flags[body.resolve(plan.base)] |= VAL_PLAN_OPERAND;
                    if let Some((index, _)) = plan.index {
                        lower.s.val_flags[body.resolve(index)] |= VAL_PLAN_OPERAND;
                    }
                    for inst in plan.absorbed.into_iter().flatten() {
                        lower.s.inst_flags[inst] |= INST_ABSORBED;
                    }
                }
            }
        }
        lower.s.addresses = addresses;
        for &inst in &cand_insts {
            if let InstData::InsertLane {
                lanes: nanorust_ir::Lanes::I64x2,
                lane: 1,
                args,
            } = body.insts[inst]
            {
                let vec = body.resolve(args[0]);
                if lower.use_count(vec) == 1
                    && let ValueDef::Result(splat_inst, 0) = body.values[vec].def
                    && let InstData::Splat {
                        lanes: nanorust_ir::Lanes::I64x2,
                        arg,
                    } = body.insts[splat_inst]
                    && (lower.s.inst_flags[splat_inst] & INST_ABSORBED) == 0
                    && !lower.avx2_owns_inst(inst)
                    && !lower.avx2_owns_inst(splat_inst)
                    && !matches!(lower.defining(arg), Some(InstData::Iconst { .. }))
                {
                    lower.s.inst_flags[splat_inst] |= INST_ABSORBED;
                }
                continue;
            }
            if !body.inst_results(inst).first().is_some_and(|&r| lower.is_xmm64(r))
                && let Some(m) = lower.scaled_add_of(inst)
            {
                lower.s.inst_flags[inst] |= INST_SCALED_ADD;
                lower.s.scaled_adds.push((inst.0, m.base, m.index, m.pre_scale, m.scale, m.disp));
                if let Some(a) = m.absorb_a {
                    lower.s.inst_flags[a] |= INST_ABSORBED;
                    lower.s.inst_flags[a] &= !INST_SCALED_ADD;
                }
                if let Some(b) = m.absorb_b {
                    lower.s.inst_flags[b] |= INST_ABSORBED;
                }
                continue;
            }
            if has_adx(lower.features)
                && let InstData::Binary {
                    op: nanorust_ir::BinaryOp::Iadd,
                    args,
                } = body.insts[inst]
                && lower.value_type(body.inst_results(inst)[0]) == Type::I128
            {
                let mut absorbed_child = None;
                for &side in &args {
                    let rv = body.resolve(side);
                    if lower.use_count(rv) != 1 {
                        continue;
                    }
                    let ValueDef::Result(child, 0) = body.values[rv].def else {
                        continue;
                    };
                    if (lower.s.inst_flags[child] & INST_ABSORBED) != 0 {
                        continue;
                    }
                    if let InstData::Binary {
                        op: nanorust_ir::BinaryOp::Iadd,
                        args: cargs,
                    } = body.insts[child]
                    {
                        let child_has_absorbed_grandchild = cargs.iter().any(|&g| {
                            let rg = body.resolve(g);
                            matches!(body.values[rg].def, ValueDef::Result(gi, 0) if (lower.s.inst_flags[gi] & INST_ABSORBED) != 0)
                        });
                        if !child_has_absorbed_grandchild {
                            absorbed_child = Some(child);
                            break;
                        }
                    }
                }
                if let Some(child) = absorbed_child {
                    lower.s.inst_flags[child] |= INST_ABSORBED;
                }
                continue;
            }
            let (other, cmp_const, is_cond_use) = match body.insts[inst] {
                InstData::Icmp {
                    cond: nanorust_ir::IntCC::Eq | nanorust_ir::IntCC::Ne,
                    args,
                } => {
                    if let Some(c) = lower.const_of(args[1]) {
                        (args[0], Some(c), false)
                    } else if let Some(c) = lower.const_of(args[0]) {
                        (args[1], Some(c), false)
                    } else {
                        continue;
                    }
                }
                InstData::Brif { cond, .. } => (cond, Some(0), true),
                InstData::Select { args } if lower.value_type(args[1]) != Type::V128 => (args[0], Some(0), true),
                _ => continue,
            };
            let other = body.resolve(other);
            let ValueDef::Result(first_inst, 0) = body.values[other].def else {
                continue;
            };
            if lower.use_count(other) != 1
                || (lower.s.inst_flags[first_inst] & INST_ABSORBED) != 0
                || (lower.s.val_flags[other] & VAL_PLAN_OPERAND) != 0
            {
                continue;
            }
            let (outer_trunc, band_val, band_inst, band_args) = match body.insts[first_inst] {
                InstData::Binary {
                    op: nanorust_ir::BinaryOp::Band,
                    args: band_args,
                } => (None, other, first_inst, band_args),
                InstData::Cast {
                    op: nanorust_ir::CastOp::Trunc,
                    arg,
                    ..
                } if matches!(cmp_const, Some(0) | Some(1)) && lower.value_type(other) == Type::I8 => {
                    let inner = body.resolve(arg);
                    if lower.use_count(inner) != 1 || (lower.s.val_flags[inner] & VAL_PLAN_OPERAND) != 0 {
                        continue;
                    }
                    let ValueDef::Result(b_inst, 0) = body.values[inner].def else {
                        continue;
                    };
                    if (lower.s.inst_flags[b_inst] & INST_ABSORBED) != 0 {
                        continue;
                    }
                    let InstData::Binary {
                        op: nanorust_ir::BinaryOp::Band,
                        args: band_args,
                    } = body.insts[b_inst]
                    else {
                        continue;
                    };
                    if lower.const_of(band_args[0]) != Some(1) && lower.const_of(band_args[1]) != Some(1) {
                        continue;
                    }
                    (Some(first_inst), inner, b_inst, band_args)
                }
                _ => continue,
            };
            let ty = lower.value_type(band_val);
            if cmp_const != Some(0) {
                if ty == Type::I128 {
                    continue;
                }
                let Some(c) = cmp_const else {
                    continue;
                };
                let mask_val = lower.const_of(band_args[1]).or_else(|| lower.const_of(band_args[0]));
                let Some(m) = mask_val else {
                    continue;
                };
                let bits = match ty {
                    Type::I8 => 8u32,
                    Type::I16 => 16,
                    Type::I32 => 32,
                    Type::I64 | Type::Ptr => 64,
                    _ => continue,
                };
                let mask_u = (m as u64) & (u64::MAX >> (64 - bits));
                let cmp_u = (c as u64) & (u64::MAX >> (64 - bits));
                if mask_u == 0 || !mask_u.is_power_of_two() || cmp_u != mask_u {
                    continue;
                }
            }
            if ty == Type::I128 {
                if is_cond_use {
                    continue;
                }
                let mask = lower.const_of(band_args[1]).or_else(|| lower.const_of(band_args[0]));
                let fits = mask.is_some_and(|c| {
                    let lo = c as u64;
                    let hi = (c >> 64) as u64;
                    (hi == 0 && i32::try_from(lo as i64).is_ok()) || (lo == 0 && i32::try_from(hi as i64).is_ok())
                });
                if !fits {
                    continue;
                }
            }
            if let Some(t_inst) = outer_trunc {
                lower.s.inst_flags[t_inst] |= INST_ABSORBED;
            }
            lower.s.inst_flags[band_inst] |= INST_ABSORBED;
            if matches!(ty, Type::I8 | Type::I16 | Type::I32 | Type::I64) && matches!(cmp_const, Some(0) | Some(1)) {
                let mut absorbed_shift = false;
                for (a, b) in [(band_args[0], band_args[1]), (band_args[1], band_args[0])] {
                    if lower.const_of(b) == Some(1) {
                        let ar = body.resolve(a);
                        if lower.use_count(ar) == 1
                            && let ValueDef::Result(sh_or_trunc, 0) = body.values[ar].def
                            && (lower.s.inst_flags[sh_or_trunc] & INST_ABSORBED) == 0
                        {
                            match body.insts[sh_or_trunc] {
                                InstData::Binary {
                                    op: nanorust_ir::BinaryOp::Ushr | nanorust_ir::BinaryOp::Sshr,
                                    args: sh_args,
                                } if lower.const_of(sh_args[1]).is_none() && lower.value_type(sh_args[1]) != Type::I128 => {
                                    lower.s.inst_flags[sh_or_trunc] |= INST_ABSORBED;
                                    lower.absorb_bt_bit_mask(sh_args[0], sh_args[1]);
                                    absorbed_shift = true;
                                    break;
                                }
                                InstData::Cast {
                                    op: nanorust_ir::CastOp::Trunc,
                                    arg: inner_sh,
                                    ..
                                } if matches!(ty, Type::I8 | Type::I16 | Type::I32) => {
                                    let sr = body.resolve(inner_sh);
                                    if lower.use_count(sr) == 1
                                        && matches!(lower.value_type(sr), Type::I16 | Type::I32 | Type::I64)
                                        && let ValueDef::Result(sh_inst, 0) = body.values[sr].def
                                        && (lower.s.inst_flags[sh_inst] & INST_ABSORBED) == 0
                                        && let InstData::Binary {
                                            op: nanorust_ir::BinaryOp::Ushr | nanorust_ir::BinaryOp::Sshr,
                                            args: sh_args,
                                        } = body.insts[sh_inst]
                                        && lower.const_of(sh_args[1]).is_none()
                                        && lower.value_type(sh_args[1]) != Type::I128
                                    {
                                        lower.s.inst_flags[sh_or_trunc] |= INST_ABSORBED;
                                        lower.s.inst_flags[sh_inst] |= INST_ABSORBED;
                                        lower.absorb_bt_bit_mask(sh_args[0], sh_args[1]);
                                        absorbed_shift = true;
                                        break;
                                    }
                                }
                                _ => {}
                            }
                        }
                    }
                }
                if !absorbed_shift {
                    for s in [band_args[0], band_args[1]] {
                        let sr = body.resolve(s);
                        if lower.use_count(sr) == 1
                            && let ValueDef::Result(sh_inst, 0) = body.values[sr].def
                            && (lower.s.inst_flags[sh_inst] & INST_ABSORBED) == 0
                            && let InstData::Binary {
                                op: nanorust_ir::BinaryOp::Ishl,
                                args: sh_args,
                            } = body.insts[sh_inst]
                            && lower.const_of(sh_args[0]) == Some(1)
                            && lower.const_of(sh_args[1]).is_none()
                            && lower.value_type(sh_args[1]) != Type::I128
                        {
                            lower.s.inst_flags[sh_inst] |= INST_ABSORBED;
                            lower.absorb_bt_bit_mask(band_val, sh_args[1]);
                            break;
                        }
                    }
                }
            }
        }
        for &block in &body.layout {
            for &inst in &body.blocks[block].insts {
                if (lower.s.inst_flags[inst] & INST_ABSORBED) != 0 {
                    continue;
                }
                match body.insts[inst] {
                    InstData::Cast {
                        op: nanorust_ir::CastOp::Trunc,
                        arg,
                        ..
                    } if lower.value_type(body.inst_results(inst)[0]) == Type::I8 => {
                        let br = body.resolve(arg);
                        if lower.use_count(br) != 1 || (lower.s.val_flags[br] & VAL_PLAN_OPERAND) != 0 {
                            continue;
                        }
                        let ValueDef::Result(band_inst, 0) = body.values[br].def else {
                            continue;
                        };
                        if (lower.s.inst_flags[band_inst] & INST_ABSORBED) != 0 || !body.blocks[block].insts.contains(&band_inst) {
                            continue;
                        }
                        let InstData::Binary {
                            op: nanorust_ir::BinaryOp::Band,
                            args: band_args,
                        } = body.insts[band_inst]
                        else {
                            continue;
                        };
                        if !matches!(lower.value_type(br), Type::I16 | Type::I32 | Type::I64) {
                            continue;
                        }
                        for (a, b) in [(band_args[0], band_args[1]), (band_args[1], band_args[0])] {
                            if lower.const_of(b) == Some(1) {
                                let sr = body.resolve(a);
                                if lower.use_count(sr) == 1
                                    && let ValueDef::Result(sh_inst, 0) = body.values[sr].def
                                    && (lower.s.inst_flags[sh_inst] & INST_ABSORBED) == 0
                                    && body.blocks[block].insts.contains(&sh_inst)
                                    && let InstData::Binary {
                                        op: nanorust_ir::BinaryOp::Ushr | nanorust_ir::BinaryOp::Sshr,
                                        args: sh_args,
                                    } = body.insts[sh_inst]
                                    && lower.const_of(sh_args[1]).is_none()
                                    && lower.value_type(sh_args[1]) != Type::I128
                                {
                                    lower.s.inst_flags[band_inst] |= INST_ABSORBED;
                                    lower.s.inst_flags[sh_inst] |= INST_ABSORBED;
                                    lower.absorb_bt_bit_mask(sh_args[0], sh_args[1]);
                                    break;
                                }
                            }
                        }
                    }
                    InstData::Binary {
                        op: nanorust_ir::BinaryOp::Band,
                        args: band_args,
                    } if lower.value_type(body.inst_results(inst)[0]) == Type::I8 => {
                        for (a, b) in [(band_args[0], band_args[1]), (band_args[1], band_args[0])] {
                            if lower.const_of(b) == Some(1) {
                                let ar = body.resolve(a);
                                if lower.use_count(ar) == 1
                                    && let ValueDef::Result(sh_or_trunc, 0) = body.values[ar].def
                                    && (lower.s.inst_flags[sh_or_trunc] & INST_ABSORBED) == 0
                                    && body.blocks[block].insts.contains(&sh_or_trunc)
                                {
                                    match body.insts[sh_or_trunc] {
                                        InstData::Binary {
                                            op: nanorust_ir::BinaryOp::Ushr | nanorust_ir::BinaryOp::Sshr,
                                            args: sh_args,
                                        } if lower.const_of(sh_args[1]).is_none() && lower.value_type(sh_args[1]) != Type::I128 => {
                                            lower.s.inst_flags[sh_or_trunc] |= INST_ABSORBED;
                                            lower.absorb_bt_bit_mask(sh_args[0], sh_args[1]);
                                            break;
                                        }
                                        InstData::Cast {
                                            op: nanorust_ir::CastOp::Trunc,
                                            arg: inner_sh,
                                            ..
                                        } => {
                                            let sr = body.resolve(inner_sh);
                                            if lower.use_count(sr) == 1
                                                && matches!(lower.value_type(sr), Type::I16 | Type::I32 | Type::I64)
                                                && let ValueDef::Result(sh_inst, 0) = body.values[sr].def
                                                && (lower.s.inst_flags[sh_inst] & INST_ABSORBED) == 0
                                                && body.blocks[block].insts.contains(&sh_inst)
                                                && let InstData::Binary {
                                                    op: nanorust_ir::BinaryOp::Ushr | nanorust_ir::BinaryOp::Sshr,
                                                    args: sh_args,
                                                } = body.insts[sh_inst]
                                                && lower.const_of(sh_args[1]).is_none()
                                                && lower.value_type(sh_args[1]) != Type::I128
                                            {
                                                lower.s.inst_flags[sh_or_trunc] |= INST_ABSORBED;
                                                lower.s.inst_flags[sh_inst] |= INST_ABSORBED;
                                                lower.absorb_bt_bit_mask(sh_args[0], sh_args[1]);
                                                break;
                                            }
                                        }
                                        _ => {}
                                    }
                                }
                            }
                        }
                    }
                    _ => {}
                }
            }
        }
        for &block in &body.layout {
            for &inst in &body.blocks[block].insts {
                if (lower.s.inst_flags[inst] & INST_ABSORBED) != 0 {
                    continue;
                }
                let InstData::Icmp { cond, args } = body.insts[inst] else {
                    continue;
                };
                if !matches!(cond, IntCC::Eq | IntCC::Ne) {
                    continue;
                }
                let cand = if lower.const_of(args[1]) == Some(1) {
                    args[0]
                } else if lower.const_of(args[0]) == Some(1) {
                    args[1]
                } else {
                    continue;
                };
                let cand = body.resolve(cand);
                if lower.use_count(cand) != 1 {
                    continue;
                }
                let ValueDef::Result(first_inst, 0) = body.values[cand].def else {
                    continue;
                };
                if (lower.s.inst_flags[first_inst] & INST_ABSORBED) != 0 || !body.blocks[block].insts.contains(&first_inst) {
                    continue;
                }
                let (cast_inst, pop_inst) = match body.insts[first_inst] {
                    InstData::Unary {
                        op: nanorust_ir::UnaryOp::Popcnt,
                        ..
                    } => (None, first_inst),
                    InstData::Cast {
                        op: nanorust_ir::CastOp::Trunc | nanorust_ir::CastOp::Zext,
                        arg,
                        ..
                    } => {
                        let inner = body.resolve(arg);
                        if lower.use_count(inner) != 1 {
                            continue;
                        }
                        let ValueDef::Result(p_inst, 0) = body.values[inner].def else {
                            continue;
                        };
                        if (lower.s.inst_flags[p_inst] & INST_ABSORBED) != 0
                            || !body.blocks[block].insts.contains(&p_inst)
                            || !matches!(
                                body.insts[p_inst],
                                InstData::Unary {
                                    op: nanorust_ir::UnaryOp::Popcnt,
                                    ..
                                }
                            )
                        {
                            continue;
                        }
                        (Some(first_inst), p_inst)
                    }
                    _ => continue,
                };
                let InstData::Unary { arg: pop_arg, .. } = body.insts[pop_inst] else {
                    unreachable!();
                };
                let absorb = match lower.value_type(pop_arg) {
                    Type::I128 => true,
                    Type::I8 | Type::I16 | Type::I32 | Type::I64 => lower.features & nanorust_ir::features::POPCNT == 0,
                    _ => false,
                };
                if !absorb {
                    continue;
                }
                if let Some(c_inst) = cast_inst {
                    lower.s.inst_flags[c_inst] |= INST_ABSORBED;
                }
                lower.s.inst_flags[pop_inst] |= INST_ABSORBED;
            }
        }
        for &(sa_inst, base, index, _, _, _) in &lower.s.scaled_adds {
            if (lower.s.inst_flags[Inst(sa_inst)] & INST_SCALED_ADD) != 0 {
                lower.s.val_flags[body.resolve(base)] |= VAL_PLAN_OPERAND;
                lower.s.val_flags[body.resolve(index)] |= VAL_PLAN_OPERAND;
            }
        }
        if lower.features & nanorust_ir::features::LZCNT == 0 {
            for &block in &body.layout {
                for &inst in &body.blocks[block].insts {
                    if (lower.s.inst_flags[inst] & INST_ABSORBED) != 0 {
                        continue;
                    }
                    let InstData::Binary {
                        op: op @ (nanorust_ir::BinaryOp::Isub | nanorust_ir::BinaryOp::Bxor),
                        args,
                    } = body.insts[inst]
                    else {
                        continue;
                    };
                    let res_val = body.inst_results(inst)[0];
                    let ty = lower.value_type(res_val);
                    let top = match ty {
                        Type::I32 => 31u128,
                        Type::I64 => 63u128,
                        _ => continue,
                    };
                    let clz_val = match op {
                        nanorust_ir::BinaryOp::Isub if lower.const_of(args[0]) == Some(top) => args[1],
                        nanorust_ir::BinaryOp::Bxor if lower.const_of(args[0]) == Some(top) => args[1],
                        nanorust_ir::BinaryOp::Bxor if lower.const_of(args[1]) == Some(top) => args[0],
                        _ => continue,
                    };
                    let clz_val = body.resolve(clz_val);
                    if lower.use_count(clz_val) != 1 {
                        continue;
                    }
                    let ValueDef::Result(clz_inst, 0) = body.values[clz_val].def else {
                        continue;
                    };
                    if body.blocks[block].insts.contains(&clz_inst)
                        && (lower.s.inst_flags[clz_inst] & INST_ABSORBED) == 0
                        && matches!(
                            body.insts[clz_inst],
                            InstData::Unary {
                                op: nanorust_ir::UnaryOp::Clz,
                                ..
                            }
                        )
                    {
                        lower.s.inst_flags[clz_inst] |= INST_ABSORBED;
                    }
                }
            }
        }
        if lower.features & nanorust_ir::features::BMI1 != 0 {
            for &block in &body.layout {
                let blk_insts = &body.blocks[block].insts;
                for (inst_pos, &inst) in blk_insts.iter().enumerate() {
                    if (lower.s.inst_flags[inst] & INST_ABSORBED) != 0 {
                        continue;
                    }
                    let InstData::Binary {
                        op: nanorust_ir::BinaryOp::Band,
                        args,
                    } = body.insts[inst]
                    else {
                        continue;
                    };
                    let res_val = body.inst_results(inst)[0];
                    if lower.is_xmm64(res_val) || (lower.s.val_flags[body.resolve(res_val)] & VAL_PLAN_OPERAND) != 0 {
                        continue;
                    }
                    let ty = lower.value_type(res_val);
                    if !matches!(ty, Type::I32 | Type::I64) {
                        continue;
                    }
                    if lower.const_of(args[0]).is_some() || lower.const_of(args[1]).is_some() {
                        continue;
                    }
                    let all_ones = ty.mask();
                    let bnot_candidate = |val: Value| -> Option<Inst> {
                        let rv = body.resolve(val);
                        if lower.use_count(rv) != 1 || (lower.s.val_flags[rv] & VAL_PLAN_OPERAND) != 0 {
                            return None;
                        }
                        let ValueDef::Result(b_inst, 0) = body.values[rv].def else {
                            return None;
                        };
                        if (lower.s.inst_flags[b_inst] & INST_ABSORBED) != 0 || !blk_insts[..inst_pos].contains(&b_inst) {
                            return None;
                        }
                        let inner = match body.insts[b_inst] {
                            InstData::Unary {
                                op: nanorust_ir::UnaryOp::Bnot,
                                arg,
                            } => Some(arg),
                            InstData::Binary {
                                op: nanorust_ir::BinaryOp::Bxor,
                                args: xargs,
                            } if lower.const_of(xargs[1]) == Some(all_ones) => Some(xargs[0]),
                            InstData::Binary {
                                op: nanorust_ir::BinaryOp::Bxor,
                                args: xargs,
                            } if lower.const_of(xargs[0]) == Some(all_ones) => Some(xargs[1]),
                            _ => None,
                        };
                        inner.map(|_| b_inst)
                    };
                    let likely_load = |val: Value| -> bool {
                        let rv = body.resolve(val);
                        if lower.use_count(rv) != 1 {
                            return false;
                        }
                        let ValueDef::Result(li, 0) = body.values[rv].def else {
                            return false;
                        };
                        matches!(
                            body.insts[li],
                            InstData::Load {
                                flags: nanorust_ir::MemFlags { volatile: false, .. },
                                ..
                            }
                        ) && blk_insts[..inst_pos].contains(&li)
                    };
                    let chosen = if let Some(b1) = bnot_candidate(args[1])
                        && likely_load(args[0])
                    {
                        Some(b1)
                    } else if let Some(b0) = bnot_candidate(args[0]) {
                        Some(b0)
                    } else {
                        bnot_candidate(args[1])
                    };
                    if let Some(b_inst) = chosen {
                        lower.s.inst_flags[b_inst] |= INST_ABSORBED;
                    }
                }
            }
        }
        let mut dead_shift_uses = std::mem::take(&mut lower.s.dead_shift_uses);
        dead_shift_uses.clear();
        for (idx, &flags) in lower.s.inst_flags.iter().enumerate() {
            if (flags & INST_ABSORBED) == 0 {
                continue;
            }
            let InstData::Binary {
                op: nanorust_ir::BinaryOp::Iadd | nanorust_ir::BinaryOp::Isub,
                args,
            } = body.insts[Inst::new(idx)]
            else {
                continue;
            };
            for arg in args {
                let v = body.resolve(arg);
                if lower.s.use_counts[v] <= 1 || (lower.s.val_flags[v] & (VAL_PLAN_OPERAND | VAL_ADDR_OVERFLOW)) != 0 {
                    continue;
                }
                let ValueDef::Result(def_inst, 0) = body.values[v].def else {
                    continue;
                };
                if (lower.s.inst_flags[def_inst] & INST_ABSORBED) != 0 {
                    continue;
                }
                let is_scale_op = match body.insts[def_inst] {
                    InstData::Binary {
                        op: nanorust_ir::BinaryOp::Ishl,
                        args: sargs,
                    } => lower.const_of(sargs[1]).is_some_and(|a| (1..=3).contains(&a)),
                    InstData::Binary {
                        op: nanorust_ir::BinaryOp::Imul,
                        args: sargs,
                    } => lower
                        .const_of(sargs[1])
                        .or_else(|| lower.const_of(sargs[0]))
                        .is_some_and(|c| matches!(c, 2 | 4 | 8)),
                    _ => false,
                };
                if is_scale_op {
                    if let Some(entry) = dead_shift_uses.iter_mut().find(|(val, _)| *val == v.0) {
                        entry.1 += 1;
                    } else {
                        dead_shift_uses.push((v.0, 1));
                    }
                }
            }
        }
        for &(v_raw, absorbed_count) in &dead_shift_uses {
            let v = Value(v_raw);
            if absorbed_count == lower.s.use_counts[v]
                && let ValueDef::Result(def_inst, 0) = body.values[v].def
            {
                lower.s.inst_flags[def_inst] |= INST_ABSORBED;
            }
        }
        lower.s.dead_shift_uses = dead_shift_uses;
        lower.s.cand_insts = cand_insts;
        if has_expensive_const && has_backedge {
            lower.mark_hoisted_constants();
        }
        Ok(lower)
    }

    fn mark_hoisted_constants(&mut self) {
        let body = self.body;
        let block_count = body.blocks.len();
        if block_count <= 1 || body.layout.is_empty() {
            return;
        }
        let mut succs_start = std::mem::take(&mut self.s.hc_succs_start);
        let mut succs = std::mem::take(&mut self.s.hc_succs);
        refill(&mut succs_start, block_count + 1, 0);
        succs.clear();
        for &block in &body.layout {
            if let Some(term) = body.terminator(block) {
                let mut count = 0u32;
                body.for_each_successor(term, |_| count += 1);
                succs_start[block.index() + 1] = count;
            }
        }
        for i in 0..block_count {
            succs_start[i + 1] += succs_start[i];
        }
        let edge_count = succs_start[block_count] as usize;
        refill(&mut succs, edge_count, Block(0));
        for &block in &body.layout {
            if let Some(term) = body.terminator(block) {
                let mut pos = succs_start[block.index()] as usize;
                body.for_each_successor(term, |call| {
                    succs[pos] = body.block_call(call).block;
                    pos += 1;
                });
            }
        }
        let mut state = std::mem::take(&mut self.s.hc_state);
        let mut stack = std::mem::take(&mut self.s.hc_stack);
        let mut backedges = std::mem::take(&mut self.s.hc_backedges);
        refill_indexed(&mut state, block_count, 0);
        stack.clear();
        backedges.clear();
        let entry = body.entry();
        state[entry] = 1;
        stack.push((entry, succs_start[entry.index()]));
        while let Some((b, idx)) = stack.last_mut() {
            let end = succs_start[b.index() + 1];
            if *idx < end {
                let next = succs[*idx as usize];
                *idx += 1;
                match state[next] {
                    0 => {
                        state[next] = 1;
                        stack.push((next, succs_start[next.index()]));
                    }
                    1 => backedges.push((*b, next)),
                    _ => {}
                }
            } else {
                state[*b] = 2;
                stack.pop();
            }
        }
        if backedges.is_empty() {
            self.s.hc_succs_start = succs_start;
            self.s.hc_succs = succs;
            self.s.hc_state = state;
            self.s.hc_stack = stack;
            self.s.hc_backedges = backedges;
            return;
        }
        let mut preds_start = std::mem::take(&mut self.s.hc_preds_start);
        let mut preds = std::mem::take(&mut self.s.hc_preds);
        refill(&mut preds_start, block_count + 1, 0);
        for &target in &succs {
            preds_start[target.index() + 1] += 1;
        }
        for i in 0..block_count {
            preds_start[i + 1] += preds_start[i];
        }
        refill(&mut preds, edge_count, Block(0));
        let mut block_has_call = std::mem::take(&mut self.s.hc_has_call);
        block_has_call.clear_to(block_count);
        for &block in &body.layout {
            let b = block.index();
            let s_start = succs_start[b] as usize;
            let s_end = succs_start[b + 1] as usize;
            for &target in &succs[s_start..s_end] {
                let slot = &mut preds_start[target.index()];
                preds[*slot as usize] = block;
                *slot += 1;
            }
            for &inst in &body.blocks[Block::new(b)].insts {
                let has_call = match body.insts[inst] {
                    InstData::Call { callee, .. } | InstData::TailCall { callee, .. } => !self.is_inline_x86_call(callee),
                    InstData::Invoke { .. } | InstData::Memcpy { .. } | InstData::Memmove { .. } | InstData::Memset { .. } => true,
                    _ => false,
                };
                if has_call {
                    block_has_call.insert(Block::new(b));
                    break;
                }
            }
        }
        for i in (1..=block_count).rev() {
            preds_start[i] = preds_start[i - 1];
        }
        preds_start[0] = 0;
        let mut loop_depth = std::mem::take(&mut self.s.hc_loop_depth);
        let mut leaf_loop = std::mem::take(&mut self.s.hc_leaf_loop);
        let mut seen = std::mem::take(&mut self.s.hc_seen);
        let mut bfs = std::mem::take(&mut self.s.hc_bfs);
        refill_indexed(&mut loop_depth, block_count, 0);
        leaf_loop.clear_to(block_count);
        refill_indexed(&mut seen, block_count, 0);
        let mut gen_id = 0u32;
        for &(latch, header) in &backedges {
            gen_id += 1;
            bfs.clear();
            seen[header] = gen_id;
            if latch != header {
                seen[latch] = gen_id;
                bfs.push(latch);
            }
            let mut cursor = 0;
            while cursor < bfs.len() {
                let cur = bfs[cursor];
                cursor += 1;
                let p_start = preds_start[cur.index()] as usize;
                let p_end = preds_start[cur.index() + 1] as usize;
                for &pred in &preds[p_start..p_end] {
                    if state[pred] == 2 && seen[pred] != gen_id {
                        seen[pred] = gen_id;
                        bfs.push(pred);
                    }
                }
            }
            let mut has_call = block_has_call.contains(header);
            for &b in &bfs {
                has_call |= block_has_call.contains(b);
            }
            loop_depth[header] = loop_depth[header].saturating_add(1);
            if !has_call {
                leaf_loop.insert(header);
            }
            for &b in &bfs {
                loop_depth[b] = loop_depth[b].saturating_add(1);
                if !has_call {
                    leaf_loop.insert(b);
                }
            }
        }
        let mut def_block = std::mem::take(&mut self.s.hc_def_block);
        refill_indexed(&mut def_block, body.values.len(), Block(u32::MAX));
        for &block in &body.layout {
            for &inst in &body.blocks[block].insts {
                for &res in body.inst_results(inst) {
                    def_block[res] = block;
                }
            }
        }
        for &block in &body.layout {
            if loop_depth[block] == 0 || body.blocks[block].cold {
                continue;
            }
            let is_leaf = leaf_loop.contains(block);
            for &inst in &body.blocks[block].insts {
                if (self.s.inst_flags[inst] & INST_ABSORBED) != 0 {
                    continue;
                }
                body.for_each_arg(inst, |arg| {
                    let v = body.resolve(arg);
                    if (self.s.val_flags[v] & VAL_HOISTED) != 0 {
                        return;
                    }
                    let db = def_block[v];
                    if db == Block(u32::MAX) || loop_depth[block] <= loop_depth[db] {
                        return;
                    }
                    let expensive = match self.defining(v) {
                        Some(InstData::Iconst { ty: Type::V128, imm }) => *imm != 0,
                        Some(InstData::Iconst { ty, .. }) => is_leaf && *ty != Type::I128 && self.imm32_of(v).is_none(),
                        Some(InstData::Fconst { bits, .. }) => is_leaf && *bits != 0,
                        Some(InstData::DataAddr { data, .. }) => is_leaf || !self.symbol_is_local(SymbolRef::Data(*data)),
                        Some(InstData::FuncAddr { func }) => !self.symbol_is_local(SymbolRef::Func(*func)),
                        _ => false,
                    };
                    if expensive {
                        self.s.val_flags[v] |= VAL_HOISTED;
                    }
                });
            }
        }
        self.s.hc_succs_start = succs_start;
        self.s.hc_succs = succs;
        self.s.hc_preds_start = preds_start;
        self.s.hc_preds = preds;
        self.s.hc_state = state;
        self.s.hc_stack = stack;
        self.s.hc_backedges = backedges;
        self.s.hc_has_call = block_has_call;
        self.s.hc_loop_depth = loop_depth;
        self.s.hc_leaf_loop = leaf_loop;
        self.s.hc_seen = seen;
        self.s.hc_bfs = bfs;
        self.s.hc_def_block = def_block;
    }

    pub(crate) fn dominates_block(&self, a: u32, b: u32) -> bool {
        if a == b {
            return true;
        }
        if !self.s.dom_valid {
            return false;
        }
        let pa = self.s.dom_rpo_pos[a as usize];
        let pb = self.s.dom_rpo_pos[b as usize];
        if pa == BLOCK_NONE || pb == BLOCK_NONE || pa > pb {
            return false;
        }
        let entry = self.body.entry().index() as u32;
        let mut cur = b;
        while cur != a && cur != entry && cur != BLOCK_NONE {
            let next = self.s.dom_idom[cur as usize];
            if next == cur || next == BLOCK_NONE {
                return false;
            }
            cur = next;
        }
        cur == a
    }

    fn compute_dom_and_cold_extract_sinks(&mut self) {
        let body = self.body;
        let block_count = body.blocks.len();
        if self.fast || block_count <= 2 || block_count > 4096 || body.insts.is_empty() {
            return;
        }
        let mut layout_pos = std::mem::take(&mut self.s.layout_pos);
        refill(&mut layout_pos, block_count, BLOCK_NONE);
        for (pos, &b) in body.layout.iter().enumerate() {
            layout_pos[b.index()] = pos as u32;
        }
        let mut succs_start = std::mem::take(&mut self.s.dom_succs_start);
        let mut succs = std::mem::take(&mut self.s.dom_succs);
        succs_start.clear();
        succs_start.resize(block_count + 1, 0);
        succs.clear();
        for (b, slot) in succs_start.iter_mut().enumerate().take(block_count) {
            *slot = succs.len() as u32;
            if let Some(term) = body.terminator(Block(b as u32)) {
                body.for_each_successor(term, |call| {
                    succs.push(body.block_call(call).block.index() as u32);
                });
            }
        }
        succs_start[block_count] = succs.len() as u32;

        let mut preds_start = std::mem::take(&mut self.s.dom_preds_start);
        let mut preds = std::mem::take(&mut self.s.dom_preds);
        refill(&mut preds_start, block_count + 1, 0);
        for &t in &succs {
            preds_start[t as usize + 1] += 1;
        }
        for b in 0..block_count {
            preds_start[b + 1] += preds_start[b];
        }
        refill(&mut preds, succs.len(), 0);
        for b in 0..block_count {
            let s0 = succs_start[b] as usize;
            let s1 = succs_start[b + 1] as usize;
            for &t in &succs[s0..s1] {
                let slot = &mut preds_start[t as usize];
                preds[*slot as usize] = b as u32;
                *slot += 1;
            }
        }
        for b in (1..=block_count).rev() {
            preds_start[b] = preds_start[b - 1];
        }
        preds_start[0] = 0;

        let mut visited = std::mem::take(&mut self.s.dom_visited);
        let mut stack = std::mem::take(&mut self.s.dom_stack);
        let mut rpo = std::mem::take(&mut self.s.dom_rpo);
        let mut rpo_pos = std::mem::take(&mut self.s.dom_rpo_pos);
        refill(&mut visited, block_count, 0);
        stack.clear();
        rpo.clear();
        let entry = body.entry().index() as u32;
        visited[entry as usize] = 1;
        stack.push((entry, succs_start[entry as usize]));
        while let Some((b, idx)) = stack.last_mut() {
            let b_idx = *b as usize;
            let end = succs_start[b_idx + 1];
            if *idx < end {
                let next = succs[*idx as usize];
                *idx += 1;
                if visited[next as usize] == 0 {
                    visited[next as usize] = 1;
                    stack.push((next, succs_start[next as usize]));
                }
            } else {
                rpo.push(*b);
                stack.pop();
            }
        }
        rpo.reverse();
        refill(&mut rpo_pos, block_count, BLOCK_NONE);
        for (pos, &b) in rpo.iter().enumerate() {
            rpo_pos[b as usize] = pos as u32;
        }

        let mut idom = std::mem::take(&mut self.s.dom_idom);
        refill(&mut idom, block_count, BLOCK_NONE);
        idom[entry as usize] = entry;
        let mut changed = true;
        while changed {
            changed = false;
            for &b in rpo.iter().skip(1) {
                let p0 = preds_start[b as usize] as usize;
                let p1 = preds_start[b as usize + 1] as usize;
                let mut new_idom = BLOCK_NONE;
                for &p in &preds[p0..p1] {
                    if idom[p as usize] == BLOCK_NONE {
                        continue;
                    }
                    if new_idom == BLOCK_NONE {
                        new_idom = p;
                    } else {
                        let mut f1 = p;
                        let mut f2 = new_idom;
                        while f1 != f2 {
                            while rpo_pos[f1 as usize] > rpo_pos[f2 as usize] {
                                f1 = idom[f1 as usize];
                            }
                            while rpo_pos[f2 as usize] > rpo_pos[f1 as usize] {
                                f2 = idom[f2 as usize];
                            }
                        }
                        new_idom = f1;
                    }
                }
                if new_idom != BLOCK_NONE && idom[b as usize] != new_idom {
                    idom[b as usize] = new_idom;
                    changed = true;
                }
            }
        }

        self.s.layout_pos = layout_pos;
        self.s.dom_succs_start = succs_start;
        self.s.dom_succs = succs;
        self.s.dom_preds_start = preds_start;
        self.s.dom_preds = preds;
        self.s.dom_visited = visited;
        self.s.dom_stack = stack;
        self.s.dom_rpo = rpo;
        self.s.dom_rpo_pos = rpo_pos;
        self.s.dom_idom = idom;
        self.s.dom_valid = true;

        let mut brif_targets = std::mem::take(&mut self.s.sink_brif_targets);
        refill(&mut brif_targets, block_count, (BLOCK_NONE, BLOCK_NONE));
        let mut cand_blk = std::mem::take(&mut self.s.sink_cand_blk);
        let mut cand_target = std::mem::take(&mut self.s.sink_cand_target);
        refill(&mut cand_blk, body.values.len(), BLOCK_NONE);
        refill(&mut cand_target, body.values.len(), BLOCK_NONE);
        let mut any_cand = false;

        for &block in &body.layout {
            let bi = block.index();
            let Some(term) = body.terminator(block) else {
                continue;
            };
            let InstData::Brif { then_dest, else_dest, .. } = body.insts[term] else {
                continue;
            };
            let t0 = body.block_call(then_dest).block.index() as u32;
            let t1 = body.block_call(else_dest).block.index() as u32;
            if t0 == t1 {
                continue;
            }
            let valid = |t: u32| -> u32 {
                let ti = t as usize;
                if t != bi as u32
                    && self.s.incoming[Block::new(ti)] == 1
                    && self.s.layout_pos[bi] < self.s.layout_pos[ti]
                    && !body.blocks[Block::new(ti)].catch
                    && !(self.has_invoke && self.s.cleanup_targets.contains(Block::new(ti)))
                {
                    t
                } else {
                    BLOCK_NONE
                }
            };
            let v0 = valid(t0);
            let v1 = valid(t1);
            if v0 == BLOCK_NONE && v1 == BLOCK_NONE {
                continue;
            }
            brif_targets[bi] = (v0, v1);
            for &inst in &body.blocks[Block::new(bi)].insts {
                if matches!(body.insts[inst], InstData::ExtractLane { .. }) {
                    let res = body.resolve(body.inst_results(inst)[0]);
                    if self.s.use_counts[res] > 0 {
                        cand_blk[res.index()] = bi as u32;
                        any_cand = true;
                    }
                }
            }
        }

        if any_cand {
            let sink_reject = BLOCK_NONE - 1;
            for &block in &body.layout {
                let ui = block.index() as u32;
                for &inst in &body.blocks[block].insts {
                    body.for_each_arg(inst, |arg| {
                        let v = body.resolve(arg);
                        let def_b = cand_blk[v.index()];
                        if def_b == BLOCK_NONE {
                            return;
                        }
                        if cand_target[v.index()] == sink_reject {
                            return;
                        }
                        if ui == def_b {
                            cand_target[v.index()] = sink_reject;
                            return;
                        }
                        let (t0, t1) = brif_targets[def_b as usize];
                        let hit = if t0 != BLOCK_NONE && self.dominates_block(t0, ui) {
                            t0
                        } else if t1 != BLOCK_NONE && self.dominates_block(t1, ui) {
                            t1
                        } else {
                            sink_reject
                        };
                        if cand_target[v.index()] == BLOCK_NONE {
                            cand_target[v.index()] = hit;
                        } else if cand_target[v.index()] != hit {
                            cand_target[v.index()] = sink_reject;
                        }
                    });
                }
            }

            let mut sunk_to = std::mem::take(&mut self.s.sunk_to_block);
            refill(&mut sunk_to, body.insts.len(), BLOCK_NONE);
            let mut prefix_start = std::mem::take(&mut self.s.sunk_prefix_start);
            refill(&mut prefix_start, block_count + 1, 0);
            let mut total_sunk = 0usize;
            for &block in &body.layout {
                let bi = block.index();
                if brif_targets[bi] == (BLOCK_NONE, BLOCK_NONE) {
                    continue;
                }
                for &inst in &body.blocks[Block::new(bi)].insts {
                    if matches!(body.insts[inst], InstData::ExtractLane { .. }) {
                        let res = body.resolve(body.inst_results(inst)[0]);
                        let tgt = cand_target[res.index()];
                        if tgt != BLOCK_NONE && tgt != sink_reject {
                            sunk_to[inst.index()] = tgt;
                            prefix_start[tgt as usize + 1] += 1;
                            total_sunk += 1;
                        }
                    }
                }
            }
            if total_sunk > 0 {
                for b in 0..block_count {
                    prefix_start[b + 1] += prefix_start[b];
                }
                let mut prefix_insts = std::mem::take(&mut self.s.sunk_prefix_insts);
                refill(&mut prefix_insts, total_sunk, Inst(0));
                for &block in &body.layout {
                    let bi = block.index();
                    if brif_targets[bi] == (BLOCK_NONE, BLOCK_NONE) {
                        continue;
                    }
                    for &inst in &body.blocks[Block::new(bi)].insts {
                        let tgt = sunk_to[inst.index()];
                        if tgt != BLOCK_NONE {
                            let slot = &mut prefix_start[tgt as usize];
                            prefix_insts[*slot as usize] = inst;
                            *slot += 1;
                        }
                    }
                }
                for b in (1..=block_count).rev() {
                    prefix_start[b] = prefix_start[b - 1];
                }
                prefix_start[0] = 0;
                self.s.sunk_prefix_insts = prefix_insts;
                self.s.sunk_prefix_start = prefix_start;
                self.s.sunk_to_block = sunk_to;
            } else {
                sunk_to.clear();
                prefix_start.clear();
                self.s.sunk_to_block = sunk_to;
                self.s.sunk_prefix_start = prefix_start;
            }
        }

        self.s.sink_brif_targets = brif_targets;
        self.s.sink_cand_blk = cand_blk;
        self.s.sink_cand_target = cand_target;
    }

    fn block_has_sunk_work(&self, block: Block) -> bool {
        let bi = block.index();
        if !self.s.sunk_prefix_start.is_empty() && self.s.sunk_prefix_start[bi] < self.s.sunk_prefix_start[bi + 1] {
            return true;
        }
        self.s.avx2.block_has_prefix(block)
    }

    fn forwards_to(&self, block: Block) -> Option<Block> {
        let data = &self.body.blocks[block];
        if block == self.body.entry()
            || !data.params.is_empty()
            || data.catch
            || data.insts.len() != 1
            || (self.has_invoke && self.s.cleanup_targets.contains(block))
            || self.block_has_sunk_work(block)
        {
            return None;
        }
        let InstData::Jump { dest } = self.body.insts[data.insts[0]] else {
            return None;
        };
        let call = self.body.block_call(dest);
        if !self.body.list(call.args).is_empty() {
            return None;
        }
        Some(call.block)
    }

    fn assign_block_ids(&mut self) {
        let body = self.body;
        let mut next = 0u32;
        for &block in &body.layout {
            if self.s.avx2.is_block_skipped(block) {
                self.s.forwarded.insert(block);
                continue;
            }
            if self.forwards_to(block).is_none() {
                self.s.block_ids[block] = next;
                next += 1;
            }
        }
        for &block in &body.layout {
            if self.s.avx2.is_block_skipped(block) || self.s.block_ids[block] != BLOCK_NONE {
                continue;
            }
            let mut target = block;
            let mut steps = 0u32;
            while let Some(dest) = self.forwards_to(target) {
                steps += 1;
                if dest == block || steps > BLOCK_FORWARD_STEPS_MAX {
                    break;
                }
                target = dest;
            }
            if self.forwards_to(target).is_some() {
                self.s.block_ids[block] = next;
                self.s.forwarded.remove(block);
                next += 1;
                continue;
            }
            let skew = u32::from(armed(Canary::X86ForwardWrongTarget) && self.s.block_ids[target] + 1 < next);
            self.s.block_ids[block] = self.s.block_ids[target] + skew;
            self.s.forwarded.insert(block);
        }
        refill(&mut self.s.block_positions, next as usize, BLOCK_NONE);
    }

    pub fn new_block_id(&mut self) -> u32 {
        self.s.block_positions.push(BLOCK_NONE);
        self.s.block_positions.len() as u32 - 1
    }

    pub fn begin(&mut self, id: u32, params: &[VReg]) {
        assert!(self.s.block_positions[id as usize] == BLOCK_NONE, "a block is started once");
        let position = self.s.func.begin_block(params);
        self.s.block_positions[id as usize] = position;
        self.s.cold_blocks.resize(self.s.cold_blocks.domain_size() + 1);
        self.current_block = id;
    }

    pub fn end(&mut self) {
        self.s.func.end_block();
        self.current_block = BLOCK_NONE;
    }

    pub fn push(&mut self, inst: MInst) {
        self.s.func.push(inst);
    }

    pub fn vreg(&mut self, class: RegClass) -> VReg {
        self.s.func.vreg(class)
    }

    pub fn int(&mut self) -> VReg {
        self.s.func.vreg(RegClass::Int)
    }

    pub fn float(&mut self) -> VReg {
        self.s.func.vreg(RegClass::Float)
    }

    pub fn symbol(&mut self, target: RelocTarget) -> Symbol {
        if self.s.symbol_ids.is_empty() && self.s.symbols.len() <= 16 {
            for (symbol, existing) in self.s.symbols.iter_enumerated() {
                if *existing == target {
                    return symbol;
                }
            }
            let id = self.s.symbols.push(target);
            if self.s.symbols.len() > 16 {
                for (symbol, existing) in self.s.symbols.iter_enumerated() {
                    self.s.symbol_ids.insert(*existing, symbol.0);
                }
            }
            return id;
        }
        if let Some(id) = self.s.symbol_ids.get(target) {
            return Symbol(id);
        }
        let id = self.s.symbols.push(target);
        self.s.symbol_ids.insert(target, id.0);
        id
    }

    pub fn value_type(&self, value: Value) -> Type {
        self.body.value_type(self.body.resolve(value))
    }

    fn fresh_vals(&mut self, ty: Type) -> Vals {
        match ty {
            Type::F32 | Type::F64 | Type::V128 => Vals::One(self.float()),
            Type::I128 => {
                let lo = self.int();
                let hi = self.int();
                Vals::Two(lo, hi)
            }
            _ => Vals::One(self.int()),
        }
    }

    pub fn alias_result(&mut self, inst: Inst, vals: Vals) -> bool {
        let result = self.body.resolve(self.body.inst_results(inst)[0]);
        if self.s.vals[result].is_some() {
            return false;
        }
        self.s.vals[result] = Some(vals);
        true
    }

    #[inline]
    pub fn is_xmm64(&self, value: Value) -> bool {
        let rv = self.body.resolve(value);
        self.s.xmm64_vals.get(rv.index()).copied().unwrap_or(false)
    }

    pub fn xmm64_ternlog_of(&self, inst: Inst) -> Option<(Value, Value, Value, u8)> {
        self.s
            .xmm64_ternlog
            .iter()
            .find(|&&(id, _, _, _, _)| id == inst.0)
            .map(|&(_, a, b, c, imm)| (a, b, c, imm))
    }

    pub fn result_vals(&mut self, value: Value) -> Vals {
        let value = self.body.resolve(value);
        if let Some(vals) = self.s.vals[value] {
            return vals;
        }
        let vals = if self.is_xmm64(value) {
            Vals::One(self.float())
        } else {
            self.fresh_vals(self.body.value_type(value))
        };
        self.s.vals[value] = Some(vals);
        vals
    }

    pub fn defining(&self, value: Value) -> Option<&'a InstData> {
        let value = self.body.resolve(value);
        match self.body.values[value].def {
            ValueDef::Result(inst, _) => Some(&self.body.insts[inst]),
            _ => None,
        }
    }

    fn inlines(&self, len: Value, limit: u64) -> bool {
        self.const_of(len).is_some_and(|value| value <= u128::from(limit))
    }

    pub fn is_inline_x86_call(&self, callee: Callee) -> bool {
        let Callee::Direct(func) = callee else {
            return false;
        };
        let f = self.module.func(func);
        if is_x86_intrinsic_name(&f.name) {
            return true;
        }
        self.features & nanorust_ir::features::FMA != 0
            && f.body.is_none()
            && matches!(f.name.as_str(), "fma" | "fmaf")
            && f.sig.params.len() == 3
            && f.sig.returns.len() == 1
    }

    pub fn is_pure_inline_x86_call(&self, callee: Callee) -> bool {
        let Callee::Direct(func) = callee else {
            return false;
        };
        let f = self.module.func(func);
        if is_x86_intrinsic_name(&f.name) {
            return !f.name.ends_with("_256");
        }
        self.features & nanorust_ir::features::FMA != 0
            && f.body.is_none()
            && matches!(f.name.as_str(), "fma" | "fmaf")
            && f.sig.params.len() == 3
            && f.sig.returns.len() == 1
    }

    pub fn const_of(&self, value: Value) -> Option<u128> {
        match self.defining(value) {
            Some(InstData::Iconst { imm, .. }) => Some(*imm),
            _ => None,
        }
    }

    pub fn imm32_of(&self, value: Value) -> Option<i32> {
        let ty = self.value_type(value);
        if ty == Type::I128 || ty == Type::V128 {
            return None;
        }
        let imm = self.const_of(value)?;
        let signed = ty.sign_extend(imm);
        i32::try_from(signed).ok()
    }

    pub fn is_remat(&self, value: Value) -> bool {
        let value = self.body.resolve(value);
        if (self.s.val_flags[value] & VAL_HOISTED) != 0 {
            return false;
        }
        matches!(
            self.defining(value),
            Some(
                InstData::Iconst { .. }
                    | InstData::Fconst { .. }
                    | InstData::StackAddr { .. }
                    | InstData::FuncAddr { .. }
                    | InstData::DataAddr { .. }
            )
        )
    }

    pub fn get(&mut self, value: Value) -> Lowered<Vals> {
        let value = self.body.resolve(value);
        if (self.s.val_flags[value] & VAL_HOISTED) == 0
            && let ValueDef::Result(inst, _) = self.body.values[value].def
        {
            let data = self.body.insts[inst];
            if matches!(
                data,
                InstData::Iconst { .. }
                    | InstData::Fconst { .. }
                    | InstData::StackAddr { .. }
                    | InstData::FuncAddr { .. }
                    | InstData::DataAddr { .. }
            ) {
                let ty = self.body.value_type(value);
                let vals = self.fresh_vals(ty);
                self.materialize(&data, vals)?;
                return Ok(vals);
            }
        }
        Ok(self.result_vals(value))
    }

    pub fn get_one(&mut self, value: Value) -> Lowered<VReg> {
        Ok(self.get(value)?.one())
    }

    pub fn get_two(&mut self, value: Value) -> Lowered<(VReg, VReg)> {
        Ok(self.get(value)?.two())
    }

    pub fn mov_imm(&mut self, dst: VReg, imm: i64) {
        self.push(MInst::MovImm {
            width: Width::W64,
            dst: Reg::Virtual(dst),
            imm,
        });
    }

    pub fn imm_reg(&mut self, imm: i64) -> VReg {
        let dst = self.int();
        self.mov_imm(dst, imm);
        dst
    }

    pub fn load_vector_const(&mut self, dst: VReg, imm: u128) {
        if imm == 0 {
            self.push(MInst::FloatZero { dst: Reg::Virtual(dst) });
            return;
        }
        let index = match self.s.constants.iter().position(|constant| *constant == imm) {
            Some(index) => index,
            None => {
                self.s.constants.push(imm);
                self.s.constants.len() - 1
            }
        };
        let label = crate::inst::Label(crate::lower_inst::VECTOR_CONSTANT_LABEL_BASE + index as u32);
        self.push(MInst::VectorLoad {
            dst: Reg::Virtual(dst),
            src: Amode::Label { label, addend: 0 },
        });
    }

    pub fn materialize(&mut self, data: &InstData, vals: Vals) -> Lowered<()> {
        match *data {
            InstData::Iconst { ty: Type::V128, imm } => {
                self.load_vector_const(vals.one(), imm);
            }
            InstData::Iconst { ty, imm } => match vals {
                Vals::Two(lo, hi) => {
                    self.mov_imm(lo, imm as u64 as i64);
                    self.mov_imm(hi, (imm >> 64) as u64 as i64);
                }
                Vals::One(dst) => {
                    let value = ty.sign_extend(imm) as i64;
                    let value = if ty == Type::I32 { value as u32 as i64 } else { value };
                    self.mov_imm(dst, value);
                }
            },
            InstData::Fconst { ty, bits } => {
                let dst = vals.one();
                if bits == 0 {
                    self.push(MInst::FloatZero { dst: Reg::Virtual(dst) });
                } else {
                    let tmp = self.imm_reg(bits as i64);
                    self.push(MInst::MovToXmm {
                        width: int_width(ty),
                        dst: Reg::Virtual(dst),
                        src: Reg::Virtual(tmp),
                    });
                }
            }
            InstData::StackAddr { slot, offset } => {
                self.push(MInst::Lea {
                    dst: Reg::Virtual(vals.one()),
                    src: Amode::Slot { slot: slot.0, offset },
                });
            }
            InstData::FuncAddr { func } => self.symbol_address(SymbolRef::Func(func), 0, vals.one()),
            InstData::DataAddr { data, offset } => self.symbol_address(SymbolRef::Data(data), offset, vals.one()),
            _ => unreachable!("only constants and addresses are rematerialized"),
        }
        Ok(())
    }

    pub fn symbol_is_local(&self, target: SymbolRef) -> bool {
        let (linkage, visibility, defined) = match target {
            SymbolRef::Func(func) => {
                let function = self.module.func(func);
                (function.linkage, function.visibility, function.body.is_some())
            }
            SymbolRef::Data(data) => {
                let object = self.module.data(data);
                (object.linkage, object.visibility, object.init.is_some())
            }
        };
        defined && (linkage == Linkage::Local || visibility == Visibility::Hidden)
    }

    pub fn symbol_address(&mut self, target: SymbolRef, offset: i32, dst: VReg) {
        let symbol = self.symbol(RelocTarget::Symbol(target));
        if self.symbol_is_local(target) {
            self.push(MInst::Lea {
                dst: Reg::Virtual(dst),
                src: Amode::Symbol {
                    symbol,
                    addend: offset,
                    access: SymbolAccess::Direct,
                },
            });
        } else {
            self.push(MInst::Load {
                width: Width::W64,
                extend: Extend::None,
                dst: Reg::Virtual(dst),
                src: Amode::Symbol {
                    symbol,
                    addend: 0,
                    access: SymbolAccess::Got,
                },
            });
            if offset != 0 {
                self.push(MInst::AluImm {
                    op: AluOp::Add,
                    width: Width::W64,
                    dst: Reg::Virtual(dst),
                    imm: offset,
                });
            }
        }
    }

    fn def_of(&self, value: Value) -> Option<(Inst, InstData, bool)> {
        let value = self.body.resolve(value);
        match self.body.values[value].def {
            ValueDef::Result(inst, 0) => {
                let uses = self.s.use_counts[value];
                let only_addresses = uses == self.s.address_uses[value] && (self.s.val_flags[value] & VAL_ADDR_OVERFLOW) == 0;
                Some((inst, self.body.insts[inst], uses == 1 || only_addresses))
            }
            _ => None,
        }
    }

    pub fn fold_plan(&self, addr: Value, offset: i32) -> AddressPlan {
        let mut current = self.body.resolve(addr);
        let mut disp = i64::from(offset);
        let mut absorbed: [Option<Inst>; ADDRESS_ABSORBED_MAX] = [None; ADDRESS_ABSORBED_MAX];
        let mut absorbed_count = 0usize;
        let mut absorb = |inst: Inst| {
            if absorbed_count < ADDRESS_ABSORBED_MAX {
                absorbed[absorbed_count] = Some(inst);
                absorbed_count += 1;
            }
        };
        let mut chain = true;
        let mut strict_single = true;
        let mut peeled = 0u32;
        while peeled < ADDRESS_FOLD_DEPTH_MAX {
            let Some((inst, InstData::Binary { op, args }, single)) = self.def_of(current) else {
                break;
            };
            let delta = match op {
                nanorust_ir::BinaryOp::Iadd => self
                    .imm32_of(args[1])
                    .map(|imm| (args[0], i64::from(imm)))
                    .or_else(|| self.imm32_of(args[0]).map(|imm| (args[1], i64::from(imm)))),
                nanorust_ir::BinaryOp::Isub => self.imm32_of(args[1]).map(|imm| (args[0], -i64::from(imm))),
                _ => None,
            };
            let Some((other, delta)) = delta else {
                break;
            };
            if self.folded_load_of(other).is_some() {
                break;
            }
            strict_single &= self.use_count(current) == 1;
            chain &= single;
            if chain {
                absorb(inst);
            }
            disp += delta;
            current = self.body.resolve(other);
            peeled += 1;
        }
        let mut base = current;
        let mut index: Option<(Value, Scale)> = None;
        let mut pre_scale: Option<Scale> = None;
        if let Some((
            inst,
            InstData::Binary {
                op: nanorust_ir::BinaryOp::Iadd,
                args,
            },
            single,
        )) = self.def_of(current)
            && self.const_of(args[0]).is_none()
            && self.const_of(args[1]).is_none()
            && self.folded_load_of(args[0]).is_none()
            && self.folded_load_of(args[1]).is_none()
        {
            strict_single &= self.use_count(current) == 1;
            chain &= single;
            if chain {
                absorb(inst);
            }
            let base_add_right = matches!(self.defining(args[1]), Some(InstData::StackAddr { .. }))
                || matches!(
                    self.defining(args[1]),
                    Some(InstData::Binary {
                        op: nanorust_ir::BinaryOp::Iadd,
                        args: inner,
                    }) if self.imm32_of(inner[1]).is_some() || self.imm32_of(inner[0]).is_some()
                );
            let mut idx_chain = chain;
            let mut chosen = if base_add_right {
                (args[1], args[0], None, Scale::S1)
            } else {
                (args[0], args[1], None, Scale::S1)
            };
            for (left, right) in [(args[0], args[1]), (args[1], args[0])] {
                let (eff_right, bcast_info) = if let Some((
                    bi,
                    InstData::Cast {
                        op: nanorust_ir::CastOp::Bitcast,
                        arg,
                        ..
                    },
                    bsingle,
                )) = self.def_of(right)
                    && matches!(self.value_type(arg), Type::I64 | Type::Ptr)
                {
                    (arg, Some((bi, bsingle)))
                } else {
                    (right, None)
                };
                let bcast_ok = bcast_info.is_none_or(|(_, bs)| bs);
                let Some((shift, InstData::Binary { op, args: shifted }, single)) = self.def_of(eff_right) else {
                    continue;
                };
                if op == nanorust_ir::BinaryOp::Ishl
                    && let Some(amount) = self.const_of(shifted[1])
                    && (1..=3).contains(&amount)
                    && self.const_of(shifted[0]).is_none()
                {
                    if let Some((bi, bs)) = bcast_info
                        && chain
                        && bs
                    {
                        absorb(bi);
                    }
                    if chain && bcast_ok && single {
                        absorb(shift);
                    }
                    idx_chain = chain && bcast_ok && single;
                    let scale = [Scale::S1, Scale::S2, Scale::S4, Scale::S8][amount as usize];
                    chosen = (left, shifted[0], None, scale);
                    break;
                }
                if op == nanorust_ir::BinaryOp::Imul {
                    let pair = self
                        .const_of(shifted[1])
                        .map(|c| (shifted[0], c))
                        .or_else(|| self.const_of(shifted[0]).map(|c| (shifted[1], c)));
                    if let Some((idx_val, c)) = pair
                        && self.const_of(idx_val).is_none()
                    {
                        let direct = match c {
                            2 => Some(Scale::S2),
                            4 => Some(Scale::S4),
                            8 => Some(Scale::S8),
                            _ => None,
                        };
                        if let Some(scale) = direct {
                            if let Some((bi, bs)) = bcast_info
                                && chain
                                && bs
                            {
                                absorb(bi);
                            }
                            if chain && bcast_ok && single {
                                absorb(shift);
                            }
                            idx_chain = chain && bcast_ok && single;
                            chosen = (left, idx_val, None, scale);
                            break;
                        }
                        if strict_single
                            && bcast_ok
                            && self.use_count(eff_right) == 1
                            && matches!(self.value_type(eff_right), Type::I64 | Type::Ptr)
                            && let Some((ps, scale)) = mul_scale_split(c)
                        {
                            if let Some((bi, bs)) = bcast_info
                                && chain
                                && bs
                            {
                                absorb(bi);
                            }
                            if chain && single {
                                absorb(shift);
                            }
                            idx_chain = chain && single;
                            chosen = (left, idx_val, Some(ps), scale);
                            break;
                        }
                    }
                }
            }
            base = self.body.resolve(chosen.0);
            let mut idx_val = self.body.resolve(chosen.1);
            let idx_scale = chosen.3;
            pre_scale = chosen.2;
            if pre_scale.is_none() && matches!(self.value_type(idx_val), Type::I64 | Type::Ptr) {
                let mut peeled_idx = idx_val;
                let mut bitcast_inst: Option<(Inst, bool)> = None;
                if let Some((
                    ci,
                    InstData::Cast {
                        op: nanorust_ir::CastOp::Bitcast,
                        arg,
                        ..
                    },
                    csingle,
                )) = self.def_of(peeled_idx)
                    && matches!(self.value_type(arg), Type::I64 | Type::Ptr)
                {
                    peeled_idx = self.body.resolve(arg);
                    bitcast_inst = Some((ci, csingle));
                }
                if let Some((idx_inst, InstData::Binary { op: iop, args: iargs }, isingle)) = self.def_of(peeled_idx) {
                    let idelta = match iop {
                        nanorust_ir::BinaryOp::Iadd => self
                            .imm32_of(iargs[1])
                            .map(|imm| (iargs[0], i64::from(imm)))
                            .or_else(|| self.imm32_of(iargs[0]).map(|imm| (iargs[1], i64::from(imm)))),
                        nanorust_ir::BinaryOp::Isub => self.imm32_of(iargs[1]).map(|imm| (iargs[0], -i64::from(imm))),
                        _ => None,
                    };
                    let scale_mul: i64 = match idx_scale {
                        Scale::S1 => 1,
                        Scale::S2 => 2,
                        Scale::S4 => 4,
                        Scale::S8 => 8,
                    };
                    if let Some((inner_iv, d)) = idelta
                        && self.folded_load_of(inner_iv).is_none()
                        && let Some(scaled_d) = d.checked_mul(scale_mul)
                        && let Some(new_disp) = disp.checked_add(scaled_d)
                        && i32::try_from(new_disp).is_ok()
                    {
                        if let Some((ci, csingle)) = bitcast_inst
                            && idx_chain
                            && csingle
                        {
                            absorb(ci);
                        }
                        if idx_chain && isingle && bitcast_inst.is_none_or(|(_, cs)| cs) {
                            absorb(idx_inst);
                        }
                        disp = new_disp;
                        idx_val = self.body.resolve(inner_iv);
                    }
                }
            }
            index = Some((idx_val, idx_scale));
            let mut base_chain = chain;
            while peeled < ADDRESS_FOLD_DEPTH_MAX {
                let Some((inst, InstData::Binary { op, args }, single)) = self.def_of(base) else {
                    break;
                };
                let delta = match op {
                    nanorust_ir::BinaryOp::Iadd => self
                        .imm32_of(args[1])
                        .map(|imm| (args[0], i64::from(imm)))
                        .or_else(|| self.imm32_of(args[0]).map(|imm| (args[1], i64::from(imm)))),
                    nanorust_ir::BinaryOp::Isub => self.imm32_of(args[1]).map(|imm| (args[0], -i64::from(imm))),
                    _ => None,
                };
                let Some((other, delta)) = delta else {
                    break;
                };
                if self.folded_load_of(other).is_some() {
                    break;
                }
                base_chain &= single;
                if base_chain {
                    absorb(inst);
                }
                disp += delta;
                base = self.body.resolve(other);
                peeled += 1;
            }
        }
        match i32::try_from(disp) {
            Ok(disp) => AddressPlan {
                base,
                index,
                pre_scale,
                disp,
                absorbed,
                overflowed: false,
            },
            Err(_) => AddressPlan {
                base: self.body.resolve(addr),
                index: None,
                pre_scale: None,
                disp: offset,
                absorbed: [None; ADDRESS_ABSORBED_MAX],
                overflowed: true,
            },
        }
    }

    pub fn amode(&mut self, addr: Value, offset: i32) -> Lowered<Amode> {
        let plan = self.fold_plan(addr, offset);
        let index = match plan.index {
            Some((value, scale)) => {
                let reg = self.get_one(value)?;
                if let Some(ps) = plan.pre_scale {
                    let tmp = self.int();
                    self.push(MInst::Lea {
                        dst: Reg::Virtual(tmp),
                        src: Amode::Base {
                            base: Reg::Virtual(reg),
                            index: Some((Reg::Virtual(reg), ps)),
                            disp: 0,
                        },
                    });
                    Some((Reg::Virtual(tmp), scale))
                } else {
                    Some((Reg::Virtual(reg), scale))
                }
            }
            None => None,
        };
        if let Some(InstData::StackAddr { slot, offset: base }) = self.defining(plan.base).copied()
            && let Some(total) = base.checked_add(plan.disp)
        {
            return Ok(match index {
                Some((index, scale)) => Amode::SlotIndexed {
                    slot: slot.0,
                    offset: total,
                    index,
                    scale,
                },
                None => Amode::Slot {
                    slot: slot.0,
                    offset: total,
                },
            });
        }
        if index.is_none()
            && let Some(InstData::DataAddr { data, offset: base }) = self.defining(plan.base).copied()
            && self.symbol_is_local(SymbolRef::Data(data))
            && let Some(total) = base.checked_add(plan.disp)
        {
            let symbol = self.symbol(RelocTarget::Symbol(SymbolRef::Data(data)));
            return Ok(Amode::Symbol {
                symbol,
                addend: total,
                access: SymbolAccess::Direct,
            });
        }
        let base = self.get_one(plan.base)?;
        Ok(Amode::Base {
            base: Reg::Virtual(base),
            index,
            disp: plan.disp,
        })
    }

    pub fn copy(&mut self, class: RegClass, dst: VReg, src: VReg) {
        self.push(MInst::Copy {
            class,
            dst: Reg::Virtual(dst),
            src: Reg::Virtual(src),
        });
    }

    pub fn copy_vals(&mut self, dst: Vals, src: Vals) {
        match (dst, src) {
            (Vals::One(dst), Vals::One(src)) => {
                let class = self.s.func.vreg_class(dst);
                self.copy(class, dst, src);
            }
            (Vals::Two(dst_lo, dst_hi), Vals::Two(src_lo, src_hi)) => {
                self.copy(RegClass::Int, dst_lo, src_lo);
                self.copy(RegClass::Int, dst_hi, src_hi);
            }
            _ => panic!("copy between values of different shapes"),
        }
    }

    pub fn lower_function(mut self) -> Lowered<LoweredFunction> {
        let body = self.body;
        for block in &body.layout {
            if self.s.forwarded.contains(*block) {
                continue;
            }
            self.lower_block(self.s.block_ids[*block], *block)?;
            let mut pending = std::mem::take(&mut self.s.pending_edges);
            let mut arg_regs = std::mem::take(&mut self.s.regs);
            for &(id, target, call) in &pending {
                self.begin(id, &[]);
                let target_block = body.block_call(call).block;
                if self.block_is_cold(target_block) {
                    self.s.cold_blocks.insert(self.s.cold_blocks.domain_size() - 1);
                }
                arg_regs.clear();
                self.push_block_edge_args(call, &mut arg_regs)?;
                self.s.func.edge(target, &arg_regs);
                self.push(MInst::Jmp { target });
                self.end();
            }
            pending.clear();
            self.s.pending_edges = pending;
            self.s.regs = arg_regs;
        }
        let mut pads = std::mem::take(&mut self.s.pending_pads);
        for &(pad, cleanup) in &pads {
            self.lower_landing_pad(pad, cleanup)?;
        }
        pads.clear();
        self.s.pending_pads = pads;
        self.patch_blocks();
        for index in 0..self.s.catch_pads.len() {
            self.s.catch_pads[index] = self.s.block_positions[self.s.catch_pads[index] as usize];
        }
        self.s.catch_pads.sort_unstable();
        Ok(LoweredFunction {
            has_landing_pads: self.has_landing_pads,
            has_volatile: self.has_volatile,
            catch_pads: std::mem::take(&mut self.s.catch_pads),
            func: std::mem::take(&mut self.s.func),
            symbols: std::mem::take(&mut self.s.symbols),
            slots: std::mem::take(&mut self.s.slots),
            outgoing_bytes: self.outgoing_bytes,
            outgoing_align: self.outgoing_align,
            tables: std::mem::take(&mut self.s.tables),
            constants: std::mem::take(&mut self.s.constants),
            constants256: std::mem::take(&mut self.s.constants256),
            byte_luts: std::mem::take(&mut self.s.byte_luts),
            param_sret: self.s.param_sret,
            param_noalias: std::mem::take(&mut self.s.param_noalias),
            cold_blocks: std::mem::take(&mut self.s.cold_blocks),
        })
    }

    fn patch_blocks(&mut self) {
        let positions = &self.s.block_positions;
        let mut identity = true;
        for (index, &position) in positions.iter().enumerate() {
            assert!(position != BLOCK_NONE, "every block id was started");
            if position as usize != index {
                identity = false;
            }
        }
        if identity {
            return;
        }
        for inst in &mut self.s.func.insts {
            match inst {
                MInst::Jmp { target } => *target = positions[*target as usize],
                MInst::Jcc { taken, not_taken, .. } => {
                    *taken = positions[*taken as usize];
                    *not_taken = positions[*not_taken as usize];
                }
                MInst::Call { landing_pad, .. } if *landing_pad != crate::minst::LANDING_PAD_NONE => {
                    *landing_pad = positions[*landing_pad as usize];
                }
                _ => {}
            }
        }
        for edge in &mut self.s.func.edges {
            edge.block = positions[edge.block as usize];
        }
        for table in &mut self.s.tables {
            for target in table.iter_mut() {
                *target = positions[*target as usize];
            }
        }
    }

    pub(crate) fn uses_machine_params(&self, block: Block) -> bool {
        self.s.incoming[block] > 1 && !self.body.blocks[block].params.is_empty()
    }

    fn lower_block(&mut self, id: u32, block: Block) -> Lowered<()> {
        self.s.block_lowered[block.index()] = true;
        if self.s.lut_skipped[block.index()] {
            self.begin(id, &[]);
            self.push(MInst::Unreachable);
            self.end();
            return Ok(());
        }
        let mut params = std::mem::take(&mut self.s.regs);
        params.clear();
        let is_entry = id == 0;
        let body = self.body;
        if !is_entry && self.uses_machine_params(block) {
            self.push_machine_block_params(block, &mut params);
        }
        self.begin(id, &params);
        if self.block_is_cold(block) {
            self.s.cold_blocks.insert(self.s.cold_blocks.domain_size() - 1);
            self.s.func.cold.insert(self.s.func.block_count() - 1);
        }
        self.s.regs = params;
        if is_entry {
            self.lower_entry_params(block)?;
        } else if !self.uses_machine_params(block)
            && !(self.has_invoke && self.s.cleanup_targets.contains(block))
            && let Some(call) = self.s.incoming_call[block]
        {
            self.copy_params_in(call)?;
        }
        self.lower_avx2_block_prefix(block)?;
        if self.s.xmm64_pair2.as_ref().is_some_and(|p| p.exit_blk == block) {
            self.emit_xmm64_pair2_exit_unpack();
        }
        if !self.s.sunk_prefix_start.is_empty() {
            let s0 = self.s.sunk_prefix_start[block.index()] as usize;
            let s1 = self.s.sunk_prefix_start[block.index() + 1] as usize;
            for k in s0..s1 {
                let sunk_inst = self.s.sunk_prefix_insts[k];
                self.lower_inst(sunk_inst)?;
            }
        }
        let insts = &body.blocks[block].insts;
        self.s.block_insts.clone_from(insts);
        let mut sunk = std::mem::take(&mut self.s.sunk);
        sunk.clear();
        self.s.deferred_sunk.clear();
        self.s.recent_stores.clear();
        self.s.rmw_stores.clear();
        self.s.dual_select_skip = None;
        self.s.coalesced_stores.clear();
        self.s.coalesced_copies.clear();
        self.s.coalesced_zero_fills.clear();
        self.s.muladd_rows.clear();
        self.s.ifma_batches.clear();
        self.s.xmm64_ternlog.clear();
        if !self.fast {
            if !self.s.xmm64_vals.is_empty() {
                self.detect_xmm64_ternlog(insts);
            }
            if has_adx(self.features) && insts.len() >= 12 {
                self.detect_muladd_rows(insts);
            }
            if has_avx512_ifma(self.features) && insts.len() >= 12 {
                self.detect_ifma_batches(insts);
            }
            let mut store_count = 0u32;
            let mut load_count = 0u32;
            let mut last_store_pos = 0usize;
            for (idx, &i) in insts.iter().enumerate() {
                match self.body.insts[i] {
                    InstData::Store { .. } => {
                        store_count += 1;
                        last_store_pos = idx;
                    }
                    InstData::Load { .. } => load_count += 1,
                    _ => {}
                }
            }
            if store_count > 0 {
                let store_slice = &insts[..=last_store_pos];
                if load_count > 0 {
                    self.detect_rmw_stores(store_slice);
                }
                if store_count >= 4 {
                    self.detect_coalesced_zero_fills(store_slice);
                }
                if store_count >= 2 {
                    self.detect_coalesced_stores(store_slice);
                }
                if store_count >= 2 && load_count >= 2 {
                    self.detect_coalesced_copies(store_slice);
                }
            }
        }
        let mut early_store_pair: Option<(usize, Inst)> = None;
        if !self.fast
            && !self.s.muladd_rows.is_empty()
            && insts.len() >= 5
            && matches!(body.insts[insts[insts.len() - 1]], InstData::Return { .. })
            && let Some(last_carry) = self.s.muladd_rows.last().and_then(|r| r.final_carry_i64)
            && let last_idx = insts.len() - 2
            && let InstData::Store {
                offset: last_off,
                args: [last_val, last_addr],
                flags: last_flags,
            } = body.insts[insts[last_idx]]
            && !last_flags.volatile
            && body.resolve(last_val) == body.resolve(last_carry)
            && self.value_type(last_val) == Type::I64
        {
            let base = body.resolve(last_addr);
            let mut run_start = last_idx;
            let mut seen_offs: Vec<i32> = vec![last_off];
            while run_start > 0 {
                let prev = insts[run_start - 1];
                if let InstData::Store {
                    offset: p_off,
                    args: [p_val, p_addr],
                    flags: p_flags,
                } = body.insts[prev]
                    && !p_flags.volatile
                    && body.resolve(p_addr) == base
                    && self.value_type(p_val) == Type::I64
                    && self.rmw_store_of(prev).is_none()
                    && self.coalesced_store_of(prev).is_none()
                    && self.coalesced_zero_fill_of(prev).is_none()
                    && seen_offs
                        .iter()
                        .all(|&o| i64::from(p_off) + 8 <= i64::from(o) || i64::from(o) + 8 <= i64::from(p_off))
                {
                    seen_offs.push(p_off);
                    run_start -= 1;
                } else {
                    break;
                }
            }
            if last_idx - run_start >= 3
                && self.rmw_store_of(insts[last_idx]).is_none()
                && self.coalesced_store_of(insts[last_idx]).is_none()
            {
                early_store_pair = Some((run_start, insts[last_idx]));
            }
        }
        let mut deferred_select: Option<Inst> = None;
        for (index, inst) in insts.iter().enumerate() {
            if !self.s.sunk_to_block.is_empty() && self.s.sunk_to_block[inst.index()] != BLOCK_NONE {
                continue;
            }
            if let Some((start_idx, carry_store)) = early_store_pair {
                if *inst == carry_store {
                    continue;
                }
                if index == start_idx {
                    self.inst_index = index;
                    self.next_inst = Some(*inst);
                    self.prev_inst = if index > 0 { Some(insts[index - 1]) } else { None };
                    self.lower_inst(carry_store)?;
                }
            }
            if let Some(prev_sel) = deferred_select.take() {
                self.inst_index = index;
                self.next_inst = insts.get(index + 1).copied();
                self.prev_inst = if index > 0 { Some(insts[index - 1]) } else { None };
                self.lower_inst(*inst)?;
                self.lower_inst(prev_sel)?;
                continue;
            }
            if !crate::lower::has_avx512(self.features)
                && let Some(&next_i) = insts.get(index + 1)
                && (self.s.sunk_to_block.is_empty() || self.s.sunk_to_block[next_i.index()] == BLOCK_NONE)
                && let (InstData::Select { args: a0 }, InstData::Select { args: a1 }) = (body.insts[*inst], body.insts[next_i])
                && body.resolve(a0[0]) == body.resolve(a1[0])
            {
                let r0 = body.inst_results(*inst)[0];
                let is_blk_param = |v: Value| matches!(body.values[body.resolve(v)].def, ValueDef::Param(b, _) if b == block);
                if body.resolve(a1[1]) != r0
                    && body.resolve(a1[2]) != r0
                    && !is_blk_param(a0[1])
                    && is_blk_param(a0[2])
                    && is_blk_param(a1[1])
                    && !is_blk_param(a1[2])
                {
                    deferred_select = Some(*inst);
                    continue;
                }
            }
            self.inst_index = index;
            self.next_inst = insts.get(index + 1).copied();
            self.prev_inst = if index > 0 { Some(insts[index - 1]) } else { None };
            if index + 1 == insts.len() {
                if self.s.xmm64_pair2.as_ref().is_some_and(|p| p.hdr == block) {
                    self.emit_xmm64_pair2_body()?;
                }
                self.sunk_order(&mut sunk);
                if matches!(body.insts[*inst], InstData::Brif { .. }) {
                    for &deferred in &sunk {
                        if self.sunk_add_preserves_flags(deferred) {
                            self.s.deferred_sunk.push(deferred);
                        } else {
                            self.lower_sunk_add(deferred)?;
                        }
                    }
                } else {
                    for &deferred in &sunk {
                        self.lower_sunk_add(deferred)?;
                    }
                }
                sunk.clear();
            } else if !self.fast && self.sinks_to_terminator(*inst, insts[insts.len() - 1]) {
                sunk.push(*inst);
                continue;
            }
            if index + 2 == insts.len()
                && self.s.allow_tail_calls
                && let InstData::Call { callee, args } = body.insts[*inst]
                && !self.is_inline_x86_call(callee)
            {
                match body.insts[insts[index + 1]] {
                    InstData::Return { args: ret_args } => {
                        if !sunk.is_empty() {
                            self.sunk_order(&mut sunk);
                            for &deferred in &sunk {
                                self.lower_sunk_add(deferred)?;
                            }
                            sunk.clear();
                        }
                        if self.try_lower_tail_call(*inst, callee, body.list(args), body.list(ret_args))? {
                            break;
                        }
                    }
                    InstData::Jump { dest } => {
                        let target_call = body.block_call(dest);
                        let target_block = &body.blocks[target_call.block];
                        if target_block.insts.len() == 1
                            && let InstData::Return { args: ret_args } = body.insts[target_block.insts[0]]
                        {
                            let target_params = &target_block.params;
                            let jump_args = body.list(target_call.args);
                            let raw_ret = body.list(ret_args);
                            if raw_ret.len() <= 2 {
                                let mut resolved_ret = [Value(0); 2];
                                let mut ok = true;
                                for (ri, &rv) in raw_ret.iter().enumerate() {
                                    let rv_res = body.resolve(rv);
                                    if let Some(pi) = target_params.iter().position(|&p| body.resolve(p) == rv_res) {
                                        if pi < jump_args.len() {
                                            resolved_ret[ri] = jump_args[pi];
                                        } else {
                                            ok = false;
                                            break;
                                        }
                                    } else {
                                        resolved_ret[ri] = rv;
                                    }
                                }
                                if ok {
                                    if !sunk.is_empty() {
                                        self.sunk_order(&mut sunk);
                                        for &deferred in &sunk {
                                            self.lower_sunk_add(deferred)?;
                                        }
                                        sunk.clear();
                                    }
                                    if self.try_lower_tail_call(*inst, callee, body.list(args), &resolved_ret[..raw_ret.len()])? {
                                        break;
                                    }
                                }
                            }
                        }
                    }
                    _ => {}
                }
            }
            self.lower_inst(*inst)?;
        }
        assert!(sunk.is_empty(), "sunk instructions are lowered before the terminator");
        assert!(self.s.deferred_sunk.is_empty(), "deferred sunk instructions are lowered before jcc");
        self.s.sunk = sunk;
        Ok(())
    }

    pub fn folded_load_of(&self, value: Value) -> Option<(i32, Value)> {
        let value = self.body.resolve(value);
        let ValueDef::Result(inst, 0) = self.body.values[value].def else {
            return None;
        };
        if (self.s.inst_flags[inst] & INST_FOLDED_LOAD) == 0 {
            return None;
        }
        let InstData::Load { offset, addr, .. } = self.body.insts[inst] else {
            unreachable!("only loads fold");
        };
        Some((offset, addr))
    }

    pub fn mark_folded_load(&mut self, inst: Inst) {
        self.s.inst_flags[inst] |= INST_FOLDED_LOAD;
    }

    pub fn rmw_store_of(&self, inst: Inst) -> Option<(crate::inst::AluOp, Value)> {
        self.s
            .rmw_stores
            .iter()
            .find(|&&(id, _, _)| id == inst.0)
            .map(|&(_, op, rhs)| (op, rhs))
    }

    pub fn coalesced_store_of(&self, inst: Inst) -> Option<(i32, u8, i32)> {
        self.s
            .coalesced_stores
            .iter()
            .find(|&&(id, _, _, _)| id == inst.0)
            .map(|&(_, off, size, imm)| (off, size, imm))
    }

    #[inline]
    fn avx2_owns_inst(&self, inst: Inst) -> bool {
        self.s.avx2.active
            && self
                .s
                .avx2
                .inst_action
                .get(inst.index())
                .is_some_and(|&a| a != crate::lower_avx2::InstAction::Normal)
    }

    fn compute_xmm64_vals(&mut self) {
        self.s.xmm64_vals.clear();
        let body = self.body;
        if self.fast || !has_avx512(self.features) || self.s.avx2.active || body.values.len() < 16 || body.layout.len() < 2 {
            return;
        }
        for v in &body.values {
            if matches!(v.ty, Type::V128 | Type::F32 | Type::F64) {
                return;
            }
        }
        let block_count = body.blocks.len();
        let mut blk_pos = vec![u32::MAX; block_count];
        for (pos, &blk) in body.layout.iter().enumerate() {
            blk_pos[blk.index()] = pos as u32;
            let diverges = matches!(
                body.terminator(blk).map(|t| body.insts[t]),
                Some(InstData::Trap | InstData::Unreachable)
            );
            if !diverges {
                for &inst in &body.blocks[blk].insts {
                    if matches!(body.insts[inst], InstData::Call { .. } | InstData::Invoke { .. }) {
                        return;
                    }
                }
            }
        }
        let mut is_loop_hdr = vec![false; block_count];
        let mut incoming: Vec<Vec<nanorust_ir::BlockCall>> = vec![Vec::new(); block_count];
        for &blk in &body.layout {
            if let Some(term) = body.terminator(blk) {
                body.for_each_successor(term, |call_id| {
                    let target = body.block_call(call_id).block;
                    incoming[target.index()].push(call_id);
                    if blk_pos[blk.index()] >= blk_pos[target.index()] {
                        is_loop_hdr[target.index()] = true;
                    }
                });
            }
        }
        let mut bad_seed = vec![false; body.values.len()];
        for &blk in &body.layout {
            for &inst in &body.blocks[blk].insts {
                match body.insts[inst] {
                    InstData::Binary {
                        op:
                            nanorust_ir::BinaryOp::Bxor
                            | nanorust_ir::BinaryOp::Band
                            | nanorust_ir::BinaryOp::Bor
                            | nanorust_ir::BinaryOp::Iadd
                            | nanorust_ir::BinaryOp::Isub,
                        ..
                    }
                    | InstData::Unary {
                        op: nanorust_ir::UnaryOp::Bnot,
                        ..
                    }
                    | InstData::Jump { .. }
                    | InstData::Brif { .. } => {}
                    InstData::Binary {
                        op:
                            nanorust_ir::BinaryOp::Rotl
                            | nanorust_ir::BinaryOp::Rotr
                            | nanorust_ir::BinaryOp::Ishl
                            | nanorust_ir::BinaryOp::Ushr,
                        args: [_, amt],
                    } => {
                        bad_seed[body.resolve(amt).index()] = true;
                    }
                    InstData::Store { args: [_, addr], .. } => {
                        bad_seed[body.resolve(addr).index()] = true;
                    }
                    _ => {
                        body.for_each_arg(inst, |a| {
                            bad_seed[body.resolve(a).index()] = true;
                        });
                    }
                }
                if let InstData::Brif { cond, .. } = body.insts[inst] {
                    bad_seed[body.resolve(cond).index()] = true;
                }
            }
        }
        let mut xmm64 = vec![false; body.values.len()];
        let mut seeded = 0usize;
        for &blk in &body.layout {
            if !is_loop_hdr[blk.index()] || blk == body.entry() {
                continue;
            }
            let cands: Vec<Value> = body.blocks[blk]
                .params
                .iter()
                .copied()
                .map(|p| body.resolve(p))
                .filter(|&rp| body.value_type(rp) == Type::I64 && !bad_seed[rp.index()])
                .collect();
            if (16..=28).contains(&cands.len()) {
                for rp in cands {
                    if !xmm64[rp.index()] {
                        xmm64[rp.index()] = true;
                        seeded += 1;
                    }
                }
            }
        }
        if seeded < 16 {
            return;
        }
        let is_plain_load64 = |v: Value| -> bool {
            let rv = body.resolve(v);
            if let ValueDef::Result(li, 0) = body.values[rv].def {
                matches!(
                    body.insts[li],
                    InstData::Load {
                        ty: Type::I64,
                        flags: nanorust_ir::MemFlags { volatile: false, .. },
                        ..
                    }
                )
            } else {
                false
            }
        };
        for _ in 0..16 {
            let mut grew = false;
            for &blk in &body.layout {
                if blk != body.entry() && !incoming[blk.index()].is_empty() {
                    let params = &body.blocks[blk].params;
                    for (pi, &p) in params.iter().enumerate() {
                        let rp = body.resolve(p);
                        if body.value_type(rp) != Type::I64 {
                            continue;
                        }
                        if xmm64[rp.index()] {
                            for &call_id in &incoming[blk.index()] {
                                let args = body.list(body.block_call(call_id).args);
                                if let Some(&a) = args.get(pi) {
                                    let ra = body.resolve(a);
                                    if !xmm64[ra.index()] && is_plain_load64(ra) {
                                        xmm64[ra.index()] = true;
                                        grew = true;
                                    }
                                }
                            }
                        } else if incoming[blk.index()].iter().all(|&call_id| {
                            body.list(body.block_call(call_id).args)
                                .get(pi)
                                .is_some_and(|&a| xmm64[body.resolve(a).index()])
                        }) {
                            xmm64[rp.index()] = true;
                            grew = true;
                        }
                    }
                }
                for &inst in &body.blocks[blk].insts {
                    let Some(&res) = body.inst_results(inst).first() else {
                        continue;
                    };
                    let rr = body.resolve(res);
                    if xmm64[rr.index()] || body.value_type(rr) != Type::I64 {
                        continue;
                    }
                    match body.insts[inst] {
                        InstData::Unary {
                            op: nanorust_ir::UnaryOp::Bnot,
                            arg,
                        } => {
                            if xmm64[body.resolve(arg).index()] {
                                xmm64[rr.index()] = true;
                                grew = true;
                            }
                        }
                        InstData::Binary {
                            op:
                                nanorust_ir::BinaryOp::Bxor
                                | nanorust_ir::BinaryOp::Band
                                | nanorust_ir::BinaryOp::Bor
                                | nanorust_ir::BinaryOp::Iadd
                                | nanorust_ir::BinaryOp::Isub,
                            args: [a, b],
                        } => {
                            let ra = body.resolve(a);
                            let rb = body.resolve(b);
                            let xa = xmm64[ra.index()];
                            let xb = xmm64[rb.index()];
                            if xa && xb {
                                xmm64[rr.index()] = true;
                                grew = true;
                            } else if xa && is_plain_load64(rb) {
                                xmm64[rb.index()] = true;
                                xmm64[rr.index()] = true;
                                grew = true;
                            } else if xb && is_plain_load64(ra) {
                                xmm64[ra.index()] = true;
                                xmm64[rr.index()] = true;
                                grew = true;
                            }
                        }
                        InstData::Binary {
                            op:
                                nanorust_ir::BinaryOp::Rotl
                                | nanorust_ir::BinaryOp::Rotr
                                | nanorust_ir::BinaryOp::Ishl
                                | nanorust_ir::BinaryOp::Ushr,
                            args: [a, amt],
                        } if xmm64[body.resolve(a).index()] && self.const_of(amt).is_some() => {
                            xmm64[rr.index()] = true;
                            grew = true;
                        }
                        _ => {}
                    }
                }
            }
            if !grew {
                break;
            }
        }
        loop {
            let mut changed = false;
            for vi in 0..body.values.len() {
                if !xmm64[vi] {
                    continue;
                }
                let v = Value(vi as u32);
                if body.resolve(v) != v || body.value_type(v) != Type::I64 {
                    xmm64[vi] = false;
                    changed = true;
                    continue;
                }
                let def_ok = match body.values[v].def {
                    ValueDef::Param(blk, pi) => {
                        blk != body.entry()
                            && !incoming[blk.index()].is_empty()
                            && incoming[blk.index()].iter().all(|&call_id| {
                                body.list(body.block_call(call_id).args)
                                    .get(pi as usize)
                                    .is_some_and(|&a| xmm64[body.resolve(a).index()])
                            })
                    }
                    ValueDef::Result(inst, 0) => match body.insts[inst] {
                        InstData::Load {
                            ty: Type::I64,
                            flags: nanorust_ir::MemFlags { volatile: false, .. },
                            ..
                        } => true,
                        InstData::Unary {
                            op: nanorust_ir::UnaryOp::Bnot,
                            arg,
                        } => xmm64[body.resolve(arg).index()],
                        InstData::Binary {
                            op:
                                nanorust_ir::BinaryOp::Bxor
                                | nanorust_ir::BinaryOp::Band
                                | nanorust_ir::BinaryOp::Bor
                                | nanorust_ir::BinaryOp::Iadd
                                | nanorust_ir::BinaryOp::Isub,
                            args: [a, b],
                        } => xmm64[body.resolve(a).index()] && xmm64[body.resolve(b).index()],
                        InstData::Binary {
                            op:
                                nanorust_ir::BinaryOp::Rotl
                                | nanorust_ir::BinaryOp::Rotr
                                | nanorust_ir::BinaryOp::Ishl
                                | nanorust_ir::BinaryOp::Ushr,
                            args: [a, amt],
                        } => xmm64[body.resolve(a).index()] && self.const_of(amt).is_some(),
                        _ => false,
                    },
                    _ => false,
                };
                if !def_ok {
                    xmm64[vi] = false;
                    changed = true;
                }
            }
            for &blk in &body.layout {
                for &inst in &body.blocks[blk].insts {
                    let res_is_xmm = body.inst_results(inst).first().is_some_and(|&r| xmm64[body.resolve(r).index()]);
                    match body.insts[inst] {
                        InstData::Store { args: [_, addr], .. } => {
                            let ra = body.resolve(addr).index();
                            if xmm64[ra] {
                                xmm64[ra] = false;
                                changed = true;
                            }
                        }
                        InstData::Unary {
                            op: nanorust_ir::UnaryOp::Bnot,
                            ..
                        } if res_is_xmm => {}
                        InstData::Binary {
                            op:
                                nanorust_ir::BinaryOp::Bxor
                                | nanorust_ir::BinaryOp::Band
                                | nanorust_ir::BinaryOp::Bor
                                | nanorust_ir::BinaryOp::Iadd
                                | nanorust_ir::BinaryOp::Isub,
                            ..
                        } if res_is_xmm => {}
                        InstData::Binary {
                            op:
                                nanorust_ir::BinaryOp::Rotl
                                | nanorust_ir::BinaryOp::Rotr
                                | nanorust_ir::BinaryOp::Ishl
                                | nanorust_ir::BinaryOp::Ushr,
                            args: [_, amt],
                        } if res_is_xmm => {
                            let ramt = body.resolve(amt).index();
                            if xmm64[ramt] {
                                xmm64[ramt] = false;
                                changed = true;
                            }
                        }
                        InstData::Jump { .. } | InstData::Brif { .. } | InstData::Switch { .. } => {
                            if let InstData::Brif { cond, .. } = body.insts[inst] {
                                let rc = body.resolve(cond).index();
                                if xmm64[rc] {
                                    xmm64[rc] = false;
                                    changed = true;
                                }
                            } else if let InstData::Switch { arg, .. } = body.insts[inst] {
                                let ra = body.resolve(arg).index();
                                if xmm64[ra] {
                                    xmm64[ra] = false;
                                    changed = true;
                                }
                            }
                            body.for_each_successor(inst, |call_id| {
                                let bc = body.block_call(call_id);
                                let params = &body.blocks[bc.block].params;
                                for (pi, &a) in body.list(bc.args).iter().enumerate() {
                                    let ra = body.resolve(a).index();
                                    if xmm64[ra] && !params.get(pi).is_some_and(|&p| xmm64[body.resolve(p).index()]) {
                                        xmm64[ra] = false;
                                        changed = true;
                                    }
                                }
                            });
                        }
                        _ => {
                            body.for_each_arg(inst, |a| {
                                let ra = body.resolve(a).index();
                                if xmm64[ra] {
                                    xmm64[ra] = false;
                                    changed = true;
                                }
                            });
                        }
                    }
                }
            }
            if !changed {
                break;
            }
        }
        let mut live_hdr_params = 0usize;
        for &blk in &body.layout {
            if is_loop_hdr[blk.index()] {
                let c = body.blocks[blk].params.iter().filter(|&&p| xmm64[body.resolve(p).index()]).count();
                live_hdr_params = live_hdr_params.max(c);
            }
        }
        if live_hdr_params >= 16 {
            self.s.xmm64_vals = xmm64;
        }
    }

    fn detect_xmm64_pair2_loop(&mut self) {
        self.s.xmm64_pair2 = None;
        if self.fast || !has_avx512(self.features) || self.s.xmm64_vals.is_empty() {
            return;
        }
        let body = self.body;
        for &hdr in &body.layout {
            if body.blocks[hdr].catch || self.s.incoming[hdr] != 2 {
                continue;
            }
            let h_insts = &body.blocks[hdr].insts;
            let Some(&term) = h_insts.last() else {
                continue;
            };
            let InstData::Brif { then_dest, else_dest, .. } = body.insts[term] else {
                continue;
            };
            let t_blk = body.block_call(then_dest).block;
            let e_blk = body.block_call(else_dest).block;
            let (back_call, exit_call, exit_blk) = if t_blk == hdr && e_blk != hdr {
                (then_dest, else_dest, e_blk)
            } else if e_blk == hdr && t_blk != hdr {
                (else_dest, then_dest, t_blk)
            } else {
                continue;
            };
            let layout_pos = |blk: Block| body.layout.iter().position(|&b| b == blk);
            if self.s.incoming[exit_blk] != 1
                || !body.blocks[exit_blk].params.is_empty()
                || !body.list(body.block_call(exit_call).args).is_empty()
                || layout_pos(hdr) >= layout_pos(exit_blk)
            {
                continue;
            }
            let mut entry_call_opt = None;
            let mut entry_blk_opt = None;
            for &b in &body.layout {
                if b == hdr {
                    continue;
                }
                if let Some(&t) = body.blocks[b].insts.last() {
                    body.for_each_successor(t, |call_id| {
                        if body.block_call(call_id).block == hdr {
                            entry_call_opt = Some(call_id);
                            entry_blk_opt = Some(b);
                        }
                    });
                }
            }
            let (Some(entry_call), Some(entry_blk)) = (entry_call_opt, entry_blk_opt) else {
                continue;
            };
            if layout_pos(entry_blk) >= layout_pos(hdr) {
                continue;
            }
            let hdr_params = &body.blocks[hdr].params;
            let back_args = body.list(body.block_call(back_call).args);
            let entry_args = body.list(body.block_call(entry_call).args);
            if back_args.len() != hdr_params.len() || entry_args.len() != hdr_params.len() {
                continue;
            }
            let mut is_state_param = vec![false; hdr_params.len()];
            let mut p_indices = Vec::new();
            let mut p_vals = Vec::new();
            for (idx, &p) in hdr_params.iter().enumerate() {
                let rp = body.resolve(p);
                if self.is_xmm64(rp) {
                    is_state_param[idx] = true;
                    p_indices.push(idx);
                    p_vals.push(rp);
                }
            }
            if p_vals.len() != 25 || hdr_params.len() == 25 {
                continue;
            }
            let param_slot = |v: Value| -> Option<usize> {
                let rv = body.resolve(v);
                p_vals.iter().position(|&p| p == rv)
            };
            let body_insts = &h_insts[..h_insts.len() - 1];
            let mut in_hdr = vec![false; body.insts.len()];
            for &i in body_insts {
                in_hdr[i.index()] = true;
            }
            let mut xor_mask: Vec<Option<(u32, Vec<Inst>)>> = vec![None; body.values.len()];
            for (k, &pv) in p_vals.iter().enumerate() {
                xor_mask[pv.index()] = Some((1u32 << k, Vec::new()));
            }
            let mut col_cands: Vec<(Value, u32, Vec<Inst>)> = Vec::new();
            for &inst in body_insts {
                if let InstData::Binary {
                    op: nanorust_ir::BinaryOp::Bxor,
                    args: [a, b],
                } = body.insts[inst]
                {
                    let res = body.resolve(body.inst_results(inst)[0]);
                    if !self.is_xmm64(res) {
                        continue;
                    }
                    let ra = body.resolve(a);
                    let rb = body.resolve(b);
                    if let (Some((ma, ia)), Some((mb, ib))) = (&xor_mask[ra.index()], &xor_mask[rb.index()])
                        && (ma & mb) == 0
                    {
                        let a_ok = ma.count_ones() == 1 || self.use_count(ra) == 1;
                        let b_ok = mb.count_ones() == 1 || self.use_count(rb) == 1;
                        if a_ok && b_ok {
                            let m = ma | mb;
                            let mut v = Vec::with_capacity(ia.len() + ib.len() + 1);
                            v.extend_from_slice(ia);
                            v.extend_from_slice(ib);
                            v.push(inst);
                            if m.count_ones() == 5 {
                                col_cands.push((res, m, v));
                            } else if m.count_ones() < 5 {
                                xor_mask[res.index()] = Some((m, v));
                            }
                        }
                    }
                }
            }
            if col_cands.len() != 5 {
                continue;
            }
            let mut union_mask = 0u32;
            let mut col_ok = true;
            for &(_, m, _) in &col_cands {
                if (union_mask & m) != 0 {
                    col_ok = false;
                    break;
                }
                union_mask |= m;
            }
            if !col_ok || union_mask != ((1u32 << 25) - 1) {
                continue;
            }
            let mut absorbed: Vec<Inst> = Vec::new();
            let mut col_of_param = [usize::MAX; 25];
            let mut c_vals = [p_vals[0]; 5];
            for (c_idx, (cv, m, insts_used)) in col_cands.into_iter().enumerate() {
                c_vals[c_idx] = cv;
                absorbed.extend_from_slice(&insts_used);
                for (k, slot) in col_of_param.iter_mut().enumerate() {
                    if (m & (1u32 << k)) != 0 {
                        *slot = c_idx;
                    }
                }
            }
            let mut rot1_of_c: [Option<(Value, Inst)>; 5] = [None; 5];
            for &inst in body_insts {
                let (src, is_rot1) = match body.insts[inst] {
                    InstData::Binary {
                        op: nanorust_ir::BinaryOp::Rotl,
                        args: [s, amt],
                    } => (s, self.const_of(amt).is_some_and(|k| (k & 63) == 1)),
                    InstData::Binary {
                        op: nanorust_ir::BinaryOp::Rotr,
                        args: [s, amt],
                    } => (s, self.const_of(amt).is_some_and(|k| (k & 63) == 63)),
                    _ => continue,
                };
                if !is_rot1 {
                    continue;
                }
                let rs = body.resolve(src);
                if let Some(ci) = c_vals.iter().position(|&cv| cv == rs) {
                    let rv = body.resolve(body.inst_results(inst)[0]);
                    rot1_of_c[ci] = Some((rv, inst));
                }
            }
            if rot1_of_c.iter().any(|x| x.is_none()) {
                continue;
            }
            let mut d_cands: Vec<(Value, Inst, usize, usize)> = Vec::new();
            for &inst in body_insts {
                if let InstData::Binary {
                    op: nanorust_ir::BinaryOp::Bxor,
                    args: [a, b],
                } = body.insts[inst]
                {
                    let ra = body.resolve(a);
                    let rb = body.resolve(b);
                    let mut pair = None;
                    for (ca, cb) in [(ra, rb), (rb, ra)] {
                        if let Some(prev) = c_vals.iter().position(|&cv| cv == ca)
                            && let Some(next) = rot1_of_c.iter().position(|r| r.is_some_and(|(rv, _)| rv == cb))
                            && prev != next
                        {
                            pair = Some((prev, next));
                            break;
                        }
                    }
                    if let Some((prev, next)) = pair {
                        let dv = body.resolve(body.inst_results(inst)[0]);
                        d_cands.push((dv, inst, prev, next));
                    }
                }
            }
            for &r in &rot1_of_c {
                if let Some((_, ri)) = r {
                    absorbed.push(ri);
                }
            }
            let mut theta_val: [Option<Value>; 25] = [None; 25];
            let mut prev_col = [usize::MAX; 5];
            let mut next_col = [usize::MAX; 5];
            let mut d_used_col: [Option<(Value, Inst)>; 5] = [None; 5];
            let mut theta_ok = true;
            for &inst in body_insts {
                if let InstData::Binary {
                    op: nanorust_ir::BinaryOp::Bxor,
                    args: [a, b],
                } = body.insts[inst]
                {
                    let ra = body.resolve(a);
                    let rb = body.resolve(b);
                    for (cand_p, cand_d) in [(ra, rb), (rb, ra)] {
                        if let Some(k) = param_slot(cand_p)
                            && let Some(&(dv, di, prev, next)) = d_cands.iter().find(|&&(dv, _, _, _)| dv == cand_d)
                        {
                            let col = col_of_param[k];
                            if let Some((ex_dv, _)) = d_used_col[col] {
                                if ex_dv != dv {
                                    theta_ok = false;
                                }
                            } else {
                                d_used_col[col] = Some((dv, di));
                                prev_col[col] = prev;
                                next_col[col] = next;
                            }
                            if theta_val[k].is_some() {
                                theta_ok = false;
                            }
                            theta_val[k] = Some(body.resolve(body.inst_results(inst)[0]));
                            absorbed.push(inst);
                            break;
                        }
                    }
                }
            }
            if !theta_ok || theta_val.iter().any(|x| x.is_none()) || d_used_col.iter().any(|x| x.is_none()) {
                continue;
            }
            for (_, di) in d_used_col.iter().flatten() {
                absorbed.push(*di);
            }
            let mut b_val = [p_vals[0]; 25];
            let mut rot_l = [0u8; 25];
            for k in 0..25 {
                let tv = theta_val[k].unwrap();
                b_val[k] = tv;
                if self.use_count(tv) == 1 {
                    for &inst in body_insts {
                        match body.insts[inst] {
                            InstData::Binary {
                                op: nanorust_ir::BinaryOp::Rotl,
                                args: [s, amt],
                            } if body.resolve(s) == tv => {
                                if let Some(c) = self.const_of(amt) {
                                    rot_l[k] = (c as u8) & 63;
                                    b_val[k] = body.resolve(body.inst_results(inst)[0]);
                                    absorbed.push(inst);
                                }
                                break;
                            }
                            InstData::Binary {
                                op: nanorust_ir::BinaryOp::Rotr,
                                args: [s, amt],
                            } if body.resolve(s) == tv => {
                                if let Some(c) = self.const_of(amt) {
                                    let r = (c as u8) & 63;
                                    rot_l[k] = (64 - r) & 63;
                                    b_val[k] = body.resolve(body.inst_results(inst)[0]);
                                    absorbed.push(inst);
                                }
                                break;
                            }
                            _ => {}
                        }
                    }
                }
            }
            let b_slot = |v: Value| -> Option<usize> {
                let rv = body.resolve(v);
                b_val.iter().position(|&bv| bv == rv)
            };
            type ChiSlot = (Value, Inst, Inst, Inst, usize, usize);
            let mut chi_info: [Option<ChiSlot>; 25] = [None; 25];
            for &inst in body_insts {
                let InstData::Binary {
                    op: nanorust_ir::BinaryOp::Bxor,
                    args: [x0, x1],
                } = body.insts[inst]
                else {
                    continue;
                };
                for (other, cand) in [(x0, x1), (x1, x0)] {
                    let Some(k0) = b_slot(other) else {
                        continue;
                    };
                    let rc = body.resolve(cand);
                    if self.use_count(rc) != 1 {
                        continue;
                    }
                    let ValueDef::Result(band_inst, 0) = body.values[rc].def else {
                        continue;
                    };
                    if !in_hdr[band_inst.index()] {
                        continue;
                    }
                    let InstData::Binary {
                        op: nanorust_ir::BinaryOp::Band,
                        args: [ba, bb],
                    } = body.insts[band_inst]
                    else {
                        continue;
                    };
                    for (nc, c_arg) in [(ba, bb), (bb, ba)] {
                        let Some(k2) = b_slot(c_arg) else {
                            continue;
                        };
                        let rn = body.resolve(nc);
                        if self.use_count(rn) != 1 {
                            continue;
                        }
                        let ValueDef::Result(bnot_inst, 0) = body.values[rn].def else {
                            continue;
                        };
                        if !in_hdr[bnot_inst.index()] {
                            continue;
                        }
                        if let InstData::Unary {
                            op: nanorust_ir::UnaryOp::Bnot,
                            arg: b_arg,
                        } = body.insts[bnot_inst]
                            && let Some(k1) = b_slot(b_arg)
                        {
                            let cv = body.resolve(body.inst_results(inst)[0]);
                            chi_info[k0] = Some((cv, inst, band_inst, bnot_inst, k1, k2));
                            break;
                        }
                    }
                    if chi_info[k0].is_some() {
                        break;
                    }
                }
            }
            if chi_info.iter().any(|x| x.is_none()) {
                continue;
            }
            let mut visited_chi = [false; 25];
            let mut rings: Vec<[usize; 5]> = Vec::new();
            let mut rings_ok = true;
            for start in 0..25 {
                if visited_chi[start] {
                    continue;
                }
                let mut ring = [0usize; 5];
                let mut cur = start;
                for slot in &mut ring {
                    if visited_chi[cur] {
                        rings_ok = false;
                        break;
                    }
                    visited_chi[cur] = true;
                    *slot = cur;
                    let (_, _, _, _, k1, k2) = chi_info[cur].unwrap();
                    let (_, _, _, _, k1_next, _) = chi_info[k1].unwrap();
                    if k2 != k1_next {
                        rings_ok = false;
                        break;
                    }
                    cur = k1;
                }
                if !rings_ok || cur != start {
                    rings_ok = false;
                    break;
                }
                rings.push(ring);
            }
            if !rings_ok || rings.len() != 5 {
                continue;
            }
            for ci in &chi_info {
                let (_, i0, i1, i2, _, _) = ci.unwrap();
                absorbed.push(i0);
                absorbed.push(i1);
                absorbed.push(i2);
            }
            let mut dest_param_of_chi = [usize::MAX; 25];
            let mut iotas_by_dest: Vec<(usize, Value, Inst)> = Vec::new();
            let mut back_ok = true;
            for dest_k in 0..25 {
                let bv = body.resolve(back_args[p_indices[dest_k]]);
                if let Some(src_k) = chi_info.iter().position(|c| c.unwrap().0 == bv) {
                    if dest_param_of_chi[src_k] != usize::MAX {
                        back_ok = false;
                        break;
                    }
                    dest_param_of_chi[src_k] = dest_k;
                } else if let ValueDef::Result(bi, 0) = body.values[bv].def
                    && in_hdr[bi.index()]
                    && let InstData::Binary {
                        op: nanorust_ir::BinaryOp::Bxor,
                        args: [xa, xb],
                    } = body.insts[bi]
                {
                    let rxa = body.resolve(xa);
                    let rxb = body.resolve(xb);
                    let found = if let Some(src_k) = chi_info.iter().position(|c| c.unwrap().0 == rxa) {
                        Some((src_k, rxb))
                    } else {
                        chi_info.iter().position(|c| c.unwrap().0 == rxb).map(|src_k| (src_k, rxa))
                    };
                    if let Some((src_k, rc_val)) = found
                        && self.use_count(chi_info[src_k].unwrap().0) == 1
                        && dest_param_of_chi[src_k] == usize::MAX
                        && !p_vals.contains(&rc_val)
                    {
                        dest_param_of_chi[src_k] = dest_k;
                        iotas_by_dest.push((dest_k, rc_val, bi));
                    } else {
                        back_ok = false;
                        break;
                    }
                } else {
                    back_ok = false;
                    break;
                }
            }
            if !back_ok || dest_param_of_chi.contains(&usize::MAX) {
                continue;
            }
            for &(_, _, bi) in &iotas_by_dest {
                absorbed.push(bi);
            }
            let mut ring_ordered = [[0usize; 5]; 5];
            let mut param_at = [[0usize; 5]; 5];
            let mut grid_ok = true;
            for (r, ring) in rings.iter().enumerate() {
                let mut shift = None;
                for s in 0..5 {
                    let dk = dest_param_of_chi[ring[s]];
                    if col_of_param[dk] == 0 {
                        shift = Some(s);
                        break;
                    }
                }
                let Some(s0) = shift else {
                    grid_ok = false;
                    break;
                };
                for c in 0..5 {
                    let src_k = ring[(s0 + c) % 5];
                    let dk = dest_param_of_chi[src_k];
                    if col_of_param[dk] != c {
                        grid_ok = false;
                        break;
                    }
                    ring_ordered[r][c] = src_k;
                    param_at[r][c] = dk;
                }
                if !grid_ok {
                    break;
                }
            }
            if !grid_ok {
                continue;
            }
            let mut rc_of_param = [(0usize, 0usize); 25];
            for (r, row) in param_at.iter().enumerate() {
                for (c, &dk) in row.iter().enumerate() {
                    rc_of_param[dk] = (r, c);
                }
            }
            let mut rot_at = [[0u8; 5]; 5];
            let mut src_rc_for_dst = [[(0usize, 0usize); 5]; 5];
            let mut param_idx_at = [[0usize; 5]; 5];
            let mut out_val_at = [[p_vals[0]; 5]; 5];
            for r in 0..5 {
                for c in 0..5 {
                    let dk = param_at[r][c];
                    param_idx_at[r][c] = p_indices[dk];
                    rot_at[r][c] = rot_l[dk];
                    src_rc_for_dst[r][c] = rc_of_param[ring_ordered[r][c]];
                    out_val_at[r][c] = body.resolve(back_args[p_indices[dk]]);
                }
            }
            let mut is_absorbed = vec![false; body.insts.len()];
            for &ai in &absorbed {
                is_absorbed[ai.index()] = true;
            }
            let mut is_out_val = vec![false; body.values.len()];
            for row in &out_val_at {
                for &ov in row {
                    is_out_val[ov.index()] = true;
                }
            }
            let mut is_absorbed_val = vec![false; body.values.len()];
            for &pv in &p_vals {
                is_absorbed_val[pv.index()] = true;
            }
            for &ai in &absorbed {
                for &rv in body.inst_results(ai) {
                    is_absorbed_val[body.resolve(rv).index()] = true;
                }
            }
            let mut sound = true;
            for &(_, rc_val, _) in &iotas_by_dest {
                if is_absorbed_val[rc_val.index()] || !self.is_xmm64(rc_val) {
                    sound = false;
                    break;
                }
            }
            if sound {
                for &blk in &body.layout {
                    for &inst in &body.blocks[blk].insts {
                        if is_absorbed[inst.index()] {
                            continue;
                        }
                        if blk == hdr && inst == term {
                            if let InstData::Brif { cond, .. } = body.insts[inst]
                                && is_absorbed_val[body.resolve(cond).index()]
                            {
                                sound = false;
                                break;
                            }
                            continue;
                        }
                        body.for_each_arg(inst, |v| {
                            let rv = body.resolve(v);
                            if is_absorbed_val[rv.index()] && !(blk == exit_blk && is_out_val[rv.index()]) {
                                sound = false;
                            }
                        });
                        if !sound {
                            break;
                        }
                    }
                    if !sound {
                        break;
                    }
                }
            }
            if !sound {
                continue;
            }
            for &ai in &absorbed {
                self.s.inst_flags[ai] |= INST_ABSORBED;
            }
            let mut iotas = Vec::with_capacity(iotas_by_dest.len());
            for (dk, rc_val, _) in iotas_by_dest {
                let (r, c) = rc_of_param[dk];
                iotas.push((r, c, rc_val));
            }
            let mut hdr_packed = [VReg::new(0); 15];
            let mut out_packed = [VReg::new(0); 15];
            for i in 0..15 {
                hdr_packed[i] = self.float();
                out_packed[i] = self.float();
            }
            self.s.xmm64_pair2 = Some(Xmm64Pair2Loop {
                hdr,
                exit_blk,
                entry_call,
                back_call,
                is_state_param,
                param_idx_at,
                prev_col,
                next_col,
                rot_at,
                src_rc_for_dst,
                out_val_at,
                iotas,
                hdr_packed,
                out_packed,
            });
            return;
        }
    }

    fn push_machine_block_params(&mut self, block: Block, out: &mut Vec<VReg>) {
        if let Some(p2) = self.s.xmm64_pair2.as_ref().filter(|p| p.hdr == block).cloned() {
            let params = self.body.block_params(block);
            for (idx, &param) in params.iter().enumerate() {
                if !p2.is_state_param[idx] {
                    let vals = self.result_vals(param);
                    vals.push_into(out);
                }
            }
            out.extend_from_slice(&p2.hdr_packed);
            return;
        }
        self.avx2_push_block_params(block, out);
    }

    fn push_block_edge_args(&mut self, call: nanorust_ir::BlockCall, out: &mut Vec<VReg>) -> Lowered<()> {
        let target = self.body.block_call(call).block;
        if let Some(p2) = self.s.xmm64_pair2.as_ref().filter(|p| p.hdr == target).cloned() {
            let args = self.body.list(self.body.block_call(call).args);
            for (idx, &arg) in args.iter().enumerate() {
                if !p2.is_state_param[idx] {
                    let vals = self.get(arg)?;
                    vals.push_into(out);
                }
            }
            if call == p2.entry_call {
                let zero = self.float();
                self.push(MInst::FloatZero { dst: Reg::Virtual(zero) });
                let mut packed = [VReg::new(0); 15];
                for c in 0..5 {
                    let r0 = self.get_one(args[p2.param_idx_at[0][c]])?;
                    let r1 = self.get_one(args[p2.param_idx_at[1][c]])?;
                    let d01 = self.float();
                    self.push(MInst::EvexPackedRR {
                        op: crate::inst::EvexPackedOp::Vpunpcklqdq,
                        width: crate::inst::EvexWidth::W128,
                        dst: Reg::Virtual(d01),
                        src1: Reg::Virtual(r0),
                        src2: Reg::Virtual(r1),
                    });
                    packed[c] = d01;
                    let r2 = self.get_one(args[p2.param_idx_at[2][c]])?;
                    let r3 = self.get_one(args[p2.param_idx_at[3][c]])?;
                    let d23 = self.float();
                    self.push(MInst::EvexPackedRR {
                        op: crate::inst::EvexPackedOp::Vpunpcklqdq,
                        width: crate::inst::EvexWidth::W128,
                        dst: Reg::Virtual(d23),
                        src1: Reg::Virtual(r2),
                        src2: Reg::Virtual(r3),
                    });
                    packed[5 + c] = d23;
                    let r4 = self.get_one(args[p2.param_idx_at[4][c]])?;
                    let d4 = self.float();
                    self.push(MInst::EvexPackedRR {
                        op: crate::inst::EvexPackedOp::Vpunpcklqdq,
                        width: crate::inst::EvexWidth::W128,
                        dst: Reg::Virtual(d4),
                        src1: Reg::Virtual(r4),
                        src2: Reg::Virtual(zero),
                    });
                    packed[10 + c] = d4;
                }
                out.extend_from_slice(&packed);
            } else if call == p2.back_call {
                out.extend_from_slice(&p2.out_packed);
            }
            return Ok(());
        }
        self.avx2_push_edge_args(call, out)
    }

    fn vector_const_label(&mut self, imm: u128) -> crate::inst::Label {
        let index = match self.s.constants.iter().position(|c| *c == imm) {
            Some(i) => i,
            None => {
                self.s.constants.push(imm);
                self.s.constants.len() - 1
            }
        };
        crate::inst::Label(crate::lower_inst::VECTOR_CONSTANT_LABEL_BASE + index as u32)
    }

    fn emit_xmm64_pair2_body(&mut self) -> Lowered<()> {
        let Some(p2) = self.s.xmm64_pair2.clone() else {
            return Ok(());
        };
        let w = crate::inst::EvexWidth::W128;
        let mut c_regs = [VReg::new(0); 5];
        for c in 0..5 {
            let t = self.float();
            self.copy(RegClass::Float, t, p2.hdr_packed[c]);
            self.push(MInst::EvexTernlog {
                qword: true,
                width: w,
                dst: Reg::Virtual(t),
                src1: Reg::Virtual(p2.hdr_packed[5 + c]),
                src2: Reg::Virtual(p2.hdr_packed[10 + c]),
                imm: 0x96,
            });
            let sw = self.float();
            self.push(MInst::EvexShuffleImm {
                op: crate::inst::VexShuffleImmOp::Vpshufd,
                width: w,
                dst: Reg::Virtual(sw),
                src: Reg::Virtual(t),
                imm: 0x4e,
            });
            let cv = self.float();
            self.push(MInst::EvexPackedRR {
                op: crate::inst::EvexPackedOp::Vpxord,
                width: w,
                dst: Reg::Virtual(cv),
                src1: Reg::Virtual(t),
                src2: Reg::Virtual(sw),
            });
            c_regs[c] = cv;
        }
        let mut a_packed = [VReg::new(0); 15];
        for c in 0..5 {
            let cp = c_regs[p2.prev_col[c]];
            let cn = c_regs[p2.next_col[c]];
            let rc = self.float();
            self.push(MInst::EvexRotateImm {
                right: true,
                qword: true,
                width: w,
                dst: Reg::Virtual(rc),
                src: Reg::Virtual(cn),
                imm: 63,
            });
            let t01 = self.float();
            self.copy(RegClass::Float, t01, p2.hdr_packed[c]);
            self.push(MInst::EvexTernlog {
                qword: true,
                width: w,
                dst: Reg::Virtual(t01),
                src1: Reg::Virtual(cp),
                src2: Reg::Virtual(rc),
                imm: 0x96,
            });
            let r0 = u128::from(p2.rot_at[0][c]);
            let r1 = u128::from(p2.rot_at[1][c]);
            let fin01 = if r0 != 0 || r1 != 0 {
                let lbl = self.vector_const_label(r0 | (r1 << 64));
                let dst = self.float();
                self.push(MInst::EvexPackedRM {
                    op: crate::inst::EvexPackedOp::Vprolvq,
                    width: w,
                    dst: Reg::Virtual(dst),
                    src1: Reg::Virtual(t01),
                    src2: Amode::Label { label: lbl, addend: 0 },
                });
                dst
            } else {
                t01
            };
            a_packed[c] = fin01;

            let t23 = self.float();
            self.copy(RegClass::Float, t23, p2.hdr_packed[5 + c]);
            self.push(MInst::EvexTernlog {
                qword: true,
                width: w,
                dst: Reg::Virtual(t23),
                src1: Reg::Virtual(cp),
                src2: Reg::Virtual(rc),
                imm: 0x96,
            });
            let r2 = u128::from(p2.rot_at[2][c]);
            let r3 = u128::from(p2.rot_at[3][c]);
            let fin23 = if r2 != 0 || r3 != 0 {
                let lbl = self.vector_const_label(r2 | (r3 << 64));
                let dst = self.float();
                self.push(MInst::EvexPackedRM {
                    op: crate::inst::EvexPackedOp::Vprolvq,
                    width: w,
                    dst: Reg::Virtual(dst),
                    src1: Reg::Virtual(t23),
                    src2: Amode::Label { label: lbl, addend: 0 },
                });
                dst
            } else {
                t23
            };
            a_packed[5 + c] = fin23;

            let t4 = self.float();
            self.copy(RegClass::Float, t4, p2.hdr_packed[10 + c]);
            self.push(MInst::EvexTernlog {
                qword: true,
                width: w,
                dst: Reg::Virtual(t4),
                src1: Reg::Virtual(cp),
                src2: Reg::Virtual(rc),
                imm: 0x96,
            });
            let r4 = p2.rot_at[4][c];
            let fin4 = if r4 != 0 {
                let dst = self.float();
                self.push(MInst::EvexRotateImm {
                    right: true,
                    qword: true,
                    width: w,
                    dst: Reg::Virtual(dst),
                    src: Reg::Virtual(t4),
                    imm: (64 - r4) & 63,
                });
                dst
            } else {
                t4
            };
            a_packed[10 + c] = fin4;
        }
        let loc_of = |(r, c): (usize, usize)| -> (VReg, u8) {
            match r {
                0 => (a_packed[c], 0),
                1 => (a_packed[c], 1),
                2 => (a_packed[5 + c], 0),
                3 => (a_packed[5 + c], 1),
                _ => (a_packed[10 + c], 0),
            }
        };
        let zero = self.float();
        self.push(MInst::FloatZero { dst: Reg::Virtual(zero) });
        let mut b_packed = [VReg::new(0); 15];
        for c in 0..5 {
            let (s0, h0) = loc_of(p2.src_rc_for_dst[0][c]);
            let (s1, h1) = loc_of(p2.src_rc_for_dst[1][c]);
            let b01 = self.float();
            self.push(MInst::EvexShufpd {
                width: w,
                dst: Reg::Virtual(b01),
                src1: Reg::Virtual(s0),
                src2: Reg::Virtual(s1),
                imm: h0 | (h1 << 1),
            });
            b_packed[c] = b01;

            let (s2, h2) = loc_of(p2.src_rc_for_dst[2][c]);
            let (s3, h3) = loc_of(p2.src_rc_for_dst[3][c]);
            let b23 = self.float();
            self.push(MInst::EvexShufpd {
                width: w,
                dst: Reg::Virtual(b23),
                src1: Reg::Virtual(s2),
                src2: Reg::Virtual(s3),
                imm: h2 | (h3 << 1),
            });
            b_packed[5 + c] = b23;

            let (s4, h4) = loc_of(p2.src_rc_for_dst[4][c]);
            let b4 = self.float();
            let uop = if h4 == 0 {
                crate::inst::EvexPackedOp::Vpunpcklqdq
            } else {
                crate::inst::EvexPackedOp::Vpunpckhqdq
            };
            self.push(MInst::EvexPackedRR {
                op: uop,
                width: w,
                dst: Reg::Virtual(b4),
                src1: Reg::Virtual(s4),
                src2: Reg::Virtual(zero),
            });
            b_packed[10 + c] = b4;
        }
        let mut has_iota = [false; 15];
        for &(r, c, _) in &p2.iotas {
            let slot = match r {
                0 | 1 => c,
                2 | 3 => 5 + c,
                _ => 10 + c,
            };
            has_iota[slot] = true;
        }
        let mut chi_packed = [VReg::new(0); 15];
        for g in 0..3 {
            let base = g * 5;
            for c in 0..5 {
                let slot = base + c;
                let d = if has_iota[slot] { self.float() } else { p2.out_packed[slot] };
                self.copy(RegClass::Float, d, b_packed[slot]);
                self.push(MInst::EvexTernlog {
                    qword: true,
                    width: w,
                    dst: Reg::Virtual(d),
                    src1: Reg::Virtual(b_packed[base + (c + 1) % 5]),
                    src2: Reg::Virtual(b_packed[base + (c + 2) % 5]),
                    imm: 0xd2,
                });
                chi_packed[slot] = d;
            }
        }
        for &(r, c, rc_val) in &p2.iotas {
            let rc_reg = self.get_one(rc_val)?;
            let (slot, hi_lane) = match r {
                0 => (c, false),
                1 => (c, true),
                2 => (5 + c, false),
                3 => (5 + c, true),
                _ => (10 + c, false),
            };
            let mask_reg = if hi_lane {
                let m = self.float();
                self.push(MInst::EvexPackedRR {
                    op: crate::inst::EvexPackedOp::Vpunpcklqdq,
                    width: w,
                    dst: Reg::Virtual(m),
                    src1: Reg::Virtual(zero),
                    src2: Reg::Virtual(rc_reg),
                });
                m
            } else {
                rc_reg
            };
            self.push(MInst::EvexPackedRR {
                op: crate::inst::EvexPackedOp::Vpxord,
                width: w,
                dst: Reg::Virtual(p2.out_packed[slot]),
                src1: Reg::Virtual(chi_packed[slot]),
                src2: Reg::Virtual(mask_reg),
            });
            chi_packed[slot] = p2.out_packed[slot];
        }
        Ok(())
    }

    fn emit_xmm64_pair2_exit_unpack(&mut self) {
        let Some(p2) = self.s.xmm64_pair2.clone() else {
            return;
        };
        let w = crate::inst::EvexWidth::W128;
        for r in 0..5 {
            for c in 0..5 {
                let ov = p2.out_val_at[r][c];
                let dst = self.result_vals(ov).one();
                let (slot, hi_lane) = match r {
                    0 => (c, false),
                    1 => (c, true),
                    2 => (5 + c, false),
                    3 => (5 + c, true),
                    _ => (10 + c, false),
                };
                if hi_lane {
                    self.push(MInst::EvexShuffleImm {
                        op: crate::inst::VexShuffleImmOp::Vpshufd,
                        width: w,
                        dst: Reg::Virtual(dst),
                        src: Reg::Virtual(p2.out_packed[slot]),
                        imm: 0x4e,
                    });
                } else {
                    self.copy(RegClass::Float, dst, p2.out_packed[slot]);
                }
            }
        }
    }

    fn detect_xmm64_ternlog(&mut self, insts: &[Inst]) {
        let body = self.body;
        for (pos, &inst) in insts.iter().enumerate() {
            if (self.s.inst_flags[inst] & INST_ABSORBED) != 0 {
                continue;
            }
            let InstData::Binary {
                op: nanorust_ir::BinaryOp::Bxor,
                args: [x0, x1],
            } = body.insts[inst]
            else {
                continue;
            };
            let res = body.inst_results(inst)[0];
            if !self.is_xmm64(res) {
                continue;
            }
            let mut matched_chi = None;
            for (other, cand) in [(x0, x1), (x1, x0)] {
                let rc = body.resolve(cand);
                if self.use_count(rc) != 1 {
                    continue;
                }
                let ValueDef::Result(band_inst, 0) = body.values[rc].def else {
                    continue;
                };
                if (self.s.inst_flags[band_inst] & INST_ABSORBED) != 0 || !insts[..pos].contains(&band_inst) {
                    continue;
                }
                let InstData::Binary {
                    op: nanorust_ir::BinaryOp::Band,
                    args: [b0, b1],
                } = body.insts[band_inst]
                else {
                    continue;
                };
                for (n_cand, c_val) in [(b0, b1), (b1, b0)] {
                    let rn = body.resolve(n_cand);
                    if self.use_count(rn) != 1 {
                        continue;
                    }
                    let ValueDef::Result(bnot_inst, 0) = body.values[rn].def else {
                        continue;
                    };
                    if (self.s.inst_flags[bnot_inst] & INST_ABSORBED) != 0 || !insts[..pos].contains(&bnot_inst) {
                        continue;
                    }
                    if let InstData::Unary {
                        op: nanorust_ir::UnaryOp::Bnot,
                        arg: b_val,
                    } = body.insts[bnot_inst]
                    {
                        matched_chi = Some((band_inst, bnot_inst, other, b_val, c_val));
                        break;
                    }
                }
                if matched_chi.is_some() {
                    break;
                }
            }
            if let Some((band_inst, bnot_inst, a_val, b_val, c_val)) = matched_chi {
                self.s.inst_flags[band_inst] |= INST_ABSORBED;
                self.s.inst_flags[bnot_inst] |= INST_ABSORBED;
                self.s.xmm64_ternlog.push((inst.0, a_val, b_val, c_val, 0xd2));
            }
        }
        for (pos, &inst) in insts.iter().enumerate() {
            if (self.s.inst_flags[inst] & INST_ABSORBED) != 0 || self.xmm64_ternlog_of(inst).is_some() {
                continue;
            }
            let InstData::Binary {
                op: nanorust_ir::BinaryOp::Bxor,
                args: [x0, x1],
            } = body.insts[inst]
            else {
                continue;
            };
            let res = body.inst_results(inst)[0];
            if !self.is_xmm64(res) {
                continue;
            }
            for (cand, third) in [(x0, x1), (x1, x0)] {
                let rc = body.resolve(cand);
                if self.use_count(rc) != 1 {
                    continue;
                }
                let ValueDef::Result(inner_inst, 0) = body.values[rc].def else {
                    continue;
                };
                if (self.s.inst_flags[inner_inst] & INST_ABSORBED) != 0
                    || self.xmm64_ternlog_of(inner_inst).is_some()
                    || !insts[..pos].contains(&inner_inst)
                {
                    continue;
                }
                if let InstData::Binary {
                    op: nanorust_ir::BinaryOp::Bxor,
                    args: [a, b],
                } = body.insts[inner_inst]
                {
                    self.s.inst_flags[inner_inst] |= INST_ABSORBED;
                    let ra = body.resolve(a);
                    let rb = body.resolve(b);
                    let rc = body.resolve(third);
                    let (t0, t1, t2) = if self.use_count(ra) == 1 {
                        (a, b, third)
                    } else if self.use_count(rb) == 1 {
                        (b, a, third)
                    } else if self.use_count(rc) == 1 {
                        (third, a, b)
                    } else {
                        (a, b, third)
                    };
                    self.s.xmm64_ternlog.push((inst.0, t0, t1, t2, 0x96));
                    break;
                }
            }
        }
    }

    fn detect_coalesced_stores(&mut self, insts: &[Inst]) {
        if insts.len() < 2 {
            return;
        }
        let mut i = 0usize;
        while i + 1 < insts.len() {
            let first_inst = insts[i];
            if (self.s.inst_flags[first_inst] & INST_ABSORBED) != 0 || self.avx2_owns_inst(first_inst) {
                i += 1;
                continue;
            }
            let InstData::Store {
                offset: off1,
                args: [val1, addr1],
                flags: flags1,
            } = self.body.insts[first_inst]
            else {
                i += 1;
                continue;
            };
            if flags1.volatile
                || self.rmw_store_of(first_inst).is_some()
                || self.coalesced_store_of(first_inst).is_some()
                || self.coalesced_zero_fill_of(first_inst).is_some()
            {
                i += 1;
                continue;
            }
            let ty1 = self.value_type(val1);
            let size1: i32 = match ty1 {
                Type::I8 => 1,
                Type::I16 => 2,
                Type::I32 => 4,
                Type::I64 | Type::Ptr => 8,
                _ => {
                    i += 1;
                    continue;
                }
            };
            let Some(c1) = self.const_of(val1) else {
                i += 1;
                continue;
            };
            let base1 = self.body.resolve(addr1);
            let mut matched = None;
            let limit = (i + 8).min(insts.len());
            for &second_inst in &insts[i + 1..limit] {
                if (self.s.inst_flags[second_inst] & INST_ABSORBED) != 0 {
                    continue;
                }
                if self.avx2_owns_inst(second_inst) {
                    break;
                }
                match self.body.insts[second_inst] {
                    InstData::Store {
                        offset: off2,
                        args: [val2, addr2],
                        flags: flags2,
                    } => {
                        if flags2.volatile || self.body.resolve(addr2) != base1 {
                            break;
                        }
                        if self.rmw_store_of(second_inst).is_none()
                            && self.coalesced_store_of(second_inst).is_none()
                            && self.coalesced_zero_fill_of(second_inst).is_none()
                            && self.value_type(val2) == ty1
                            && let Some(c2) = self.const_of(val2)
                            && (off2 == off1.wrapping_add(size1) || off1 == off2.wrapping_add(size1))
                        {
                            let (min_off, lo, hi) = if off1 < off2 { (off1, c1, c2) } else { (off2, c2, c1) };
                            let combined = match size1 {
                                8 if lo == 0 && hi == 0 => Some((16u8, 0i32)),
                                4 => {
                                    let bits = ((lo as u32) as u64) | (((hi as u32) as u64) << 32);
                                    i32::try_from(bits as i64).ok().map(|imm| (8u8, imm))
                                }
                                2 => {
                                    let bits = ((lo as u16) as u32) | (((hi as u16) as u32) << 16);
                                    Some((4u8, bits as i32))
                                }
                                1 => {
                                    let bits = ((lo as u8) as u16) | (((hi as u8) as u16) << 8);
                                    Some((2u8, i32::from(bits)))
                                }
                                _ => None,
                            };
                            if let Some((new_size, imm)) = combined {
                                matched = Some((second_inst, min_off, new_size, imm));
                                break;
                            }
                        }
                        let ty2 = self.value_type(val2);
                        let sz2 = match ty2 {
                            Type::I8 => 1,
                            Type::I16 => 2,
                            Type::I32 | Type::F32 => 4,
                            Type::I64 | Type::Ptr | Type::F64 => 8,
                            _ => break,
                        };
                        let overlaps_first = off2 < off1.wrapping_add(size1) && off1 < off2.wrapping_add(sz2);
                        if overlaps_first {
                            break;
                        }
                    }
                    InstData::Iconst { .. }
                    | InstData::Fconst { .. }
                    | InstData::StackAddr { .. }
                    | InstData::DataAddr { .. }
                    | InstData::FuncAddr { .. }
                    | InstData::Unary { .. }
                    | InstData::Icmp { .. }
                    | InstData::Fcmp { .. }
                    | InstData::Select { .. }
                    | InstData::Cast { .. } => {}
                    InstData::Binary { op, .. }
                        if !matches!(
                            op,
                            nanorust_ir::BinaryOp::Udiv
                                | nanorust_ir::BinaryOp::Sdiv
                                | nanorust_ir::BinaryOp::Urem
                                | nanorust_ir::BinaryOp::Srem
                        ) => {}
                    _ => break,
                }
            }
            if let Some((second_inst, min_off, new_size, imm)) = matched {
                self.s.inst_flags[first_inst] |= INST_ABSORBED;
                self.s.coalesced_stores.push((second_inst.0, min_off, new_size, imm));
            }
            i += 1;
        }
    }

    fn detect_rmw_stores(&mut self, insts: &[Inst]) {
        if insts.len() < 3 {
            return;
        }
        for (store_pos, &store_inst) in insts.iter().enumerate() {
            let InstData::Store {
                offset: store_off,
                args: [val, store_addr],
                flags: store_flags,
            } = self.body.insts[store_inst]
            else {
                continue;
            };
            if store_flags.volatile || self.avx2_owns_inst(store_inst) {
                continue;
            }
            let val_res = self.body.resolve(val);
            if self.use_count(val_res) != 1 || (self.s.val_flags[val_res] & VAL_PLAN_OPERAND) != 0 {
                continue;
            }
            let ValueDef::Result(alu_inst, 0) = self.body.values[val_res].def else {
                continue;
            };
            if (self.s.inst_flags[alu_inst] & (INST_ABSORBED | INST_SCALED_ADD)) != 0 || self.avx2_owns_inst(alu_inst) || self.is_xmm64(val)
            {
                continue;
            }
            let InstData::Binary { op, args: alu_args } = self.body.insts[alu_inst] else {
                continue;
            };
            let (alu_op, commutative) = match op {
                nanorust_ir::BinaryOp::Iadd => (crate::inst::AluOp::Add, true),
                nanorust_ir::BinaryOp::Isub => (crate::inst::AluOp::Sub, false),
                nanorust_ir::BinaryOp::Band => (crate::inst::AluOp::And, true),
                nanorust_ir::BinaryOp::Bor => (crate::inst::AluOp::Or, true),
                nanorust_ir::BinaryOp::Bxor => (crate::inst::AluOp::Xor, true),
                _ => continue,
            };
            let ty = self.value_type(val_res);
            if !matches!(ty, Type::I8 | Type::I16 | Type::I32 | Type::I64 | Type::Ptr) {
                continue;
            }
            let Some(alu_pos) = insts[..store_pos].iter().rposition(|&i| i == alu_inst) else {
                continue;
            };
            let store_addr_res = self.body.resolve(store_addr);
            let candidates: [(Value, Value); 2] = if commutative {
                [(alu_args[0], alu_args[1]), (alu_args[1], alu_args[0])]
            } else {
                [(alu_args[0], alu_args[1]), (alu_args[0], alu_args[1])]
            };
            let candidate_count = if commutative { 2 } else { 1 };
            let mut found = None;
            for &(cand_load, rhs) in &candidates[..candidate_count] {
                let load_res = self.body.resolve(cand_load);
                let rhs_res = self.body.resolve(rhs);
                if load_res == rhs_res {
                    continue;
                }
                if let ValueDef::Result(rhs_inst, 0) = self.body.values[rhs_res].def
                    && (self.s.inst_flags[rhs_inst] & INST_ABSORBED) != 0
                {
                    continue;
                }
                if self.use_count(load_res) != 1 || (self.s.val_flags[load_res] & VAL_PLAN_OPERAND) != 0 {
                    continue;
                }
                let ValueDef::Result(load_inst, 0) = self.body.values[load_res].def else {
                    continue;
                };
                if (self.s.inst_flags[load_inst] & INST_ABSORBED) != 0 || self.avx2_owns_inst(load_inst) {
                    continue;
                }
                let InstData::Load {
                    ty: load_ty,
                    offset: load_off,
                    addr: load_addr,
                    flags: load_flags,
                } = self.body.insts[load_inst]
                else {
                    continue;
                };
                if load_flags.volatile || load_ty != ty || load_off != store_off || self.body.resolve(load_addr) != store_addr_res {
                    continue;
                }
                let Some(load_pos) = insts[..alu_pos].iter().rposition(|&i| i == load_inst) else {
                    continue;
                };
                let mut pure_between = true;
                for &between in &insts[load_pos + 1..store_pos] {
                    if between == alu_inst {
                        continue;
                    }
                    let pure = match self.body.insts[between] {
                        InstData::Binary { op, .. } => !matches!(
                            op,
                            nanorust_ir::BinaryOp::Udiv
                                | nanorust_ir::BinaryOp::Sdiv
                                | nanorust_ir::BinaryOp::Urem
                                | nanorust_ir::BinaryOp::Srem
                        ),
                        InstData::Iconst { .. }
                        | InstData::Fconst { .. }
                        | InstData::Unary { .. }
                        | InstData::Icmp { .. }
                        | InstData::Fcmp { .. }
                        | InstData::Select { .. }
                        | InstData::Cast { .. }
                        | InstData::Load { .. }
                        | InstData::StackAddr { .. }
                        | InstData::DataAddr { .. }
                        | InstData::FuncAddr { .. } => true,
                        _ => false,
                    };
                    if !pure {
                        pure_between = false;
                        break;
                    }
                }
                if pure_between {
                    found = Some((load_inst, rhs));
                    break;
                }
            }
            if let Some((load_inst, rhs)) = found {
                self.s.inst_flags[load_inst] |= INST_ABSORBED;
                self.s.inst_flags[alu_inst] |= INST_ABSORBED;
                self.s.rmw_stores.push((store_inst.0, alu_op, rhs));
            }
        }
    }

    pub fn in_cold_block(&self) -> bool {
        let block = self.current_block as usize;
        block < self.s.cold_blocks.domain_size() && self.s.cold_blocks.contains(block)
    }

    pub fn coalesced_copy_of(&self, inst: Inst) -> Option<CoalescedCopy> {
        self.s.coalesced_copies.iter().copied().find(|entry| entry.trigger_inst == inst.0)
    }

    pub fn coalesced_zero_fill_of(&self, inst: Inst) -> Option<CoalescedZeroFill> {
        self.s
            .coalesced_zero_fills
            .iter()
            .copied()
            .find(|entry| entry.trigger_inst == inst.0)
    }

    fn detect_coalesced_zero_fills(&mut self, insts: &[Inst]) {
        let mut zbuf = std::mem::take(&mut self.s.zero_stores);
        let threshold: u32 = if self.in_cold_block() { 48 } else { 128 };
        let mut pos = 0usize;
        while pos + 3 < insts.len() {
            let first_inst = insts[pos];
            if (self.s.inst_flags[first_inst] & INST_ABSORBED) != 0 || self.avx2_owns_inst(first_inst) {
                pos += 1;
                continue;
            }
            let InstData::Store {
                offset: off0,
                args: [val0, addr0],
                flags: flags0,
            } = self.body.insts[first_inst]
            else {
                pos += 1;
                continue;
            };
            if flags0.volatile || self.rmw_store_of(first_inst).is_some() {
                pos += 1;
                continue;
            }
            let sz0 = Self::scalar_copy_size(self.value_type(val0));
            if sz0 == 0 || sz0 > 8 || self.const_of(val0) != Some(0) {
                pos += 1;
                continue;
            }
            let (base_k, base_id, tot0) = self.resolve_copy_base(addr0, off0);
            zbuf.clear();
            zbuf.push((pos, first_inst, tot0, addr0, off0, sz0));
            let mut cursor = pos + 1;
            while cursor < insts.len() {
                let ci = insts[cursor];
                if (self.s.inst_flags[ci] & INST_ABSORBED) != 0 {
                    cursor += 1;
                    continue;
                }
                if self.avx2_owns_inst(ci) {
                    break;
                }
                match self.body.insts[ci] {
                    InstData::Store {
                        offset: off,
                        args: [val, addr],
                        flags,
                    } => {
                        if flags.volatile || self.rmw_store_of(ci).is_some() {
                            break;
                        }
                        let sz = Self::scalar_copy_size(self.value_type(val));
                        if sz == 0 || sz > 8 || self.const_of(val) != Some(0) {
                            break;
                        }
                        let (bk, bid, tot) = self.resolve_copy_base(addr, off);
                        if bk != base_k || bid != base_id {
                            break;
                        }
                        zbuf.push((cursor, ci, tot, addr, off, sz));
                    }
                    InstData::Iconst { .. }
                    | InstData::Fconst { .. }
                    | InstData::StackAddr { .. }
                    | InstData::DataAddr { .. }
                    | InstData::FuncAddr { .. } => {}
                    InstData::Binary {
                        op: nanorust_ir::BinaryOp::Iadd,
                        ..
                    } => {}
                    _ => break,
                }
                cursor += 1;
            }
            if zbuf.len() < 4 {
                pos += 1;
                continue;
            }
            let max_pos = zbuf[zbuf.len() - 1].0;
            zbuf.sort_unstable_by_key(|e| e.2);
            let mut emitted_any = false;
            let mut s0 = 0usize;
            while s0 < zbuf.len() {
                let mut s1 = s0 + 1;
                let mut total = zbuf[s0].5;
                while s1 < zbuf.len() && zbuf[s1].2 == zbuf[s1 - 1].2 + i64::from(zbuf[s1 - 1].5) {
                    total = total.saturating_add(zbuf[s1].5);
                    s1 += 1;
                }
                let slice = &zbuf[s0..s1];
                if slice.len() >= 4 && total >= threshold {
                    let mut last_inst = slice[0].1;
                    let mut last_p = slice[0].0;
                    for e in slice {
                        if e.0 > last_p {
                            last_p = e.0;
                            last_inst = e.1;
                        }
                    }
                    let min_e = slice[0];
                    if min_e.4.checked_add(total as i32).is_some() {
                        for e in slice {
                            if e.1 != last_inst {
                                self.s.inst_flags[e.1] |= INST_ABSORBED;
                            }
                        }
                        self.s.coalesced_zero_fills.push(CoalescedZeroFill {
                            trigger_inst: last_inst.0,
                            dst_addr: min_e.3,
                            dst_off: min_e.4,
                            len: total,
                        });
                        emitted_any = true;
                    }
                }
                s0 = s1;
            }
            if emitted_any {
                pos = max_pos + 1;
            } else {
                pos += 1;
            }
        }
        self.s.zero_stores = zbuf;
    }

    fn resolve_copy_base(&self, addr: Value, offset: i32) -> (u8, u32, i64) {
        let mut cur = self.body.resolve(addr);
        let mut total = i64::from(offset);
        for _ in 0..2 {
            let ValueDef::Result(def_inst, 0) = self.body.values[cur].def else {
                break;
            };
            match self.body.insts[def_inst] {
                InstData::StackAddr { slot, offset } => return (1, slot.0, total + i64::from(offset)),
                InstData::Binary {
                    op: nanorust_ir::BinaryOp::Iadd,
                    args,
                } => {
                    if let Some(c) = self.imm32_of(args[1]) {
                        total += i64::from(c);
                        cur = self.body.resolve(args[0]);
                    } else if let Some(c) = self.imm32_of(args[0]) {
                        total += i64::from(c);
                        cur = self.body.resolve(args[1]);
                    } else {
                        break;
                    }
                }
                _ => break,
            }
        }
        (0, cur.0, total)
    }

    fn scalar_copy_size(ty: Type) -> u32 {
        match ty {
            Type::V128 => 16,
            Type::I64 | Type::Ptr | Type::F64 => 8,
            Type::I32 | Type::F32 => 4,
            Type::I16 => 2,
            Type::I8 => 1,
            _ => 0,
        }
    }

    fn detect_coalesced_copies(&mut self, insts: &[Inst]) {
        if insts.len() < 4 || !self.s.xmm64_vals.is_empty() {
            return;
        }
        let mut pending = std::mem::take(&mut self.s.copy_pending);
        let mut pairs = std::mem::take(&mut self.s.copy_pairs);
        let mut pos = 0usize;
        while pos + 3 < insts.len() {
            let first_inst = insts[pos];
            if (self.s.inst_flags[first_inst] & INST_ABSORBED) != 0 || self.avx2_owns_inst(first_inst) {
                pos += 1;
                continue;
            }
            let InstData::Load {
                ty,
                offset: first_src_raw,
                addr: first_src_addr,
                flags: first_flags,
            } = self.body.insts[first_inst]
            else {
                pos += 1;
                continue;
            };
            let first_sz = Self::scalar_copy_size(ty);
            if first_sz == 0 || first_flags.volatile {
                pos += 1;
                continue;
            }
            let first_res = self.body.resolve(self.body.inst_results(first_inst)[0]);
            if self.use_count(first_res) != 1 || (self.s.val_flags[first_res] & VAL_PLAN_OPERAND) != 0 {
                pos += 1;
                continue;
            }
            let (src_kind, src_id, first_src_off) = self.resolve_copy_base(first_src_addr, first_src_raw);
            pending.clear();
            pairs.clear();
            pending.push(PendingCopyLoad {
                pos,
                inst: first_inst,
                res: first_res,
                src_off: first_src_off,
                src_addr: first_src_addr,
                raw_src_off: first_src_raw,
                size: first_sz,
                matched: false,
            });
            let mut dst_base: Option<(u8, u32, i64)> = None;
            let mut cursor = pos + 1;
            let mut has_unmatched_load_after_store = false;
            let mut skipped_loads = 0u32;
            let mut blocked_dst = [(0u8, 0u32, 0i64, 0u32); 4];
            let mut blocked_dst_len = 0usize;
            let mut loads_closed = false;
            while cursor < insts.len() {
                let cur_inst = insts[cursor];
                if (self.s.inst_flags[cur_inst] & INST_ABSORBED) != 0 {
                    cursor += 1;
                    continue;
                }
                match self.body.insts[cur_inst] {
                    InstData::Load {
                        ty: lty,
                        offset: loff,
                        addr: laddr,
                        flags: lflags,
                    } => {
                        if lflags.volatile {
                            break;
                        }
                        let lsz = Self::scalar_copy_size(lty);
                        let lres = self.body.resolve(self.body.inst_results(cur_inst)[0]);
                        let (lk, lid, ltot) = self.resolve_copy_base(laddr, loff);
                        if !loads_closed
                            && lsz != 0
                            && !self.avx2_owns_inst(cur_inst)
                            && self.use_count(lres) == 1
                            && (self.s.val_flags[lres] & VAL_PLAN_OPERAND) == 0
                            && lk == src_kind
                            && lid == src_id
                        {
                            pending.push(PendingCopyLoad {
                                pos: cursor,
                                inst: cur_inst,
                                res: lres,
                                src_off: ltot,
                                src_addr: laddr,
                                raw_src_off: loff,
                                size: lsz,
                                matched: false,
                            });
                        } else if pairs.is_empty() && skipped_loads < 8 {
                            skipped_loads += 1;
                        } else {
                            break;
                        }
                    }
                    InstData::Store {
                        offset: soff,
                        args: [sval, saddr],
                        flags: sflags,
                    } => {
                        if sflags.volatile
                            || self.avx2_owns_inst(cur_inst)
                            || self.rmw_store_of(cur_inst).is_some()
                            || self.coalesced_store_of(cur_inst).is_some()
                            || self.coalesced_zero_fill_of(cur_inst).is_some()
                        {
                            break;
                        }
                        let sval_res = self.body.resolve(sval);
                        let mut found_pi = None;
                        for (pi, pl) in pending.iter().enumerate() {
                            if !pl.matched && pl.res == sval_res {
                                found_pi = Some(pi);
                                break;
                            }
                        }
                        let Some(pi) = found_pi else {
                            let (dk, did, dtot) = self.resolve_copy_base(saddr, soff);
                            let ssz = Self::scalar_copy_size(self.value_type(sval)).max(8);
                            let safe_skip = blocked_dst_len < 4
                                && src_kind == 1
                                && ((dk == 1 && did != src_id) || !self.s.slot_escapes.contains(nanorust_ir::StackSlot(src_id)));
                            if safe_skip {
                                loads_closed = true;
                                blocked_dst[blocked_dst_len] = (dk, did, dtot, ssz);
                                blocked_dst_len += 1;
                                cursor += 1;
                                continue;
                            }
                            break;
                        };
                        let (dk, did, dtot) = self.resolve_copy_base(saddr, soff);
                        let delta = dtot - pending[pi].src_off;
                        if let Some((exp_dk, exp_did, exp_delta)) = dst_base {
                            if dk != exp_dk || did != exp_did || delta != exp_delta {
                                break;
                            }
                        } else {
                            dst_base = Some((dk, did, delta));
                        }
                        pending[pi].matched = true;
                        let pl = pending[pi];
                        pairs.push(CopyPair {
                            load_pos: pl.pos,
                            store_pos: cursor,
                            load_inst: pl.inst,
                            store_inst: cur_inst,
                            src_off: pl.src_off,
                            dst_off: dtot,
                            src_addr: pl.src_addr,
                            raw_src_off: pl.raw_src_off,
                            dst_addr: saddr,
                            raw_dst_off: soff,
                            size: pl.size,
                        });
                    }
                    InstData::Iconst { .. }
                    | InstData::Fconst { .. }
                    | InstData::StackAddr { .. }
                    | InstData::DataAddr { .. }
                    | InstData::FuncAddr { .. }
                    | InstData::Unary { .. }
                    | InstData::Icmp { .. }
                    | InstData::Fcmp { .. }
                    | InstData::Select { .. }
                    | InstData::Cast { .. } => {}
                    InstData::Binary { op, .. }
                        if !matches!(
                            op,
                            nanorust_ir::BinaryOp::Udiv
                                | nanorust_ir::BinaryOp::Sdiv
                                | nanorust_ir::BinaryOp::Urem
                                | nanorust_ir::BinaryOp::Srem
                        ) => {}
                    _ => break,
                }
                cursor += 1;
            }
            if pairs.len() < 2 {
                if pairs.is_empty() && skipped_loads == 0 && blocked_dst_len == 0 && cursor > pos {
                    let is_other_load = cursor < insts.len() && matches!(self.body.insts[insts[cursor]], InstData::Load { .. });
                    pos = if is_other_load { cursor } else { cursor + 1 };
                } else {
                    pos += 1;
                }
                continue;
            }
            let Some((dst_kind, dst_id, _)) = dst_base else {
                pos += 1;
                continue;
            };
            let mut max_store_pos = 0usize;
            for p in &pairs {
                if p.store_pos > max_store_pos {
                    max_store_pos = p.store_pos;
                }
            }
            for pl in &pending {
                if !pl.matched && pl.pos < max_store_pos {
                    has_unmatched_load_after_store = true;
                    break;
                }
            }
            if has_unmatched_load_after_store {
                pos += 1;
                continue;
            }
            pairs.sort_unstable_by_key(|p| p.src_off);
            let mut emitted_any = false;
            let mut sub_start = 0usize;
            while sub_start < pairs.len() {
                let mut sub_end = sub_start + 1;
                let mut total_bytes = pairs[sub_start].size;
                while sub_end < pairs.len() && pairs[sub_end].src_off == pairs[sub_end - 1].src_off + i64::from(pairs[sub_end - 1].size) {
                    total_bytes = total_bytes.saturating_add(pairs[sub_end].size);
                    sub_end += 1;
                }
                let slice = &pairs[sub_start..sub_end];
                if slice.len() >= 2 && total_bytes >= 16 {
                    let mut min_sp = usize::MAX;
                    let mut max_sp = 0usize;
                    let mut max_lp = 0usize;
                    let mut last_store_inst = Inst(0);
                    for p in slice {
                        if p.store_pos < min_sp {
                            min_sp = p.store_pos;
                        }
                        if p.store_pos > max_sp {
                            max_sp = p.store_pos;
                            last_store_inst = p.store_inst;
                        }
                        if p.load_pos > max_lp {
                            max_lp = p.load_pos;
                        }
                    }
                    let min_src = slice[0].src_off;
                    let min_dst = slice[0].dst_off;
                    let total_i64 = i64::from(total_bytes);
                    let disjoint = match (src_kind, dst_kind) {
                        (1, 1) => src_id != dst_id || min_dst + total_i64 <= min_src || min_src + total_i64 <= min_dst,
                        (1, 0) => !self.s.slot_escapes.contains(nanorust_ir::StackSlot(src_id)),
                        (0, 1) => !self.s.slot_escapes.contains(nanorust_ir::StackSlot(dst_id)),
                        _ => src_id == dst_id && (min_dst + total_i64 <= min_src || min_src + total_i64 <= min_dst),
                    };
                    let all_loads_before_stores = max_lp < min_sp;
                    let mut overlaps_blocked = false;
                    for &(bk, bid, boff, bsz) in &blocked_dst[..blocked_dst_len] {
                        let same_dst = bk == dst_kind && bid == dst_id;
                        if !same_dst || (boff < min_dst + total_i64 && boff + i64::from(bsz) > min_dst) {
                            overlaps_blocked = true;
                            break;
                        }
                    }
                    let min_pair = slice[0];
                    if !overlaps_blocked
                        && (disjoint || all_loads_before_stores)
                        && min_pair.raw_src_off.checked_add(total_bytes as i32).is_some()
                        && min_pair.raw_dst_off.checked_add(total_bytes as i32).is_some()
                    {
                        for p in slice {
                            self.s.inst_flags[p.load_inst] |= INST_ABSORBED;
                            if p.store_inst != last_store_inst {
                                self.s.inst_flags[p.store_inst] |= INST_ABSORBED;
                            }
                        }
                        self.s.coalesced_copies.push(CoalescedCopy {
                            trigger_inst: last_store_inst.0,
                            src_addr: min_pair.src_addr,
                            src_off: min_pair.raw_src_off,
                            dst_addr: min_pair.dst_addr,
                            dst_off: min_pair.raw_dst_off,
                            len: total_bytes,
                            disjoint,
                        });
                        emitted_any = true;
                    }
                }
                sub_start = sub_end;
            }
            if emitted_any {
                pos = max_store_pos + 1;
            } else {
                pos += 1;
            }
        }
        self.s.copy_pending = pending;
        self.s.copy_pairs = pairs;
    }

    pub fn load_folds(&self, inst: Inst) -> bool {
        let InstData::Load { ty, flags, .. } = self.body.insts[inst] else {
            return false;
        };
        if flags.volatile
            || self.avx2_owns_inst(inst)
            || !matches!(ty, Type::I8 | Type::I16 | Type::I32 | Type::I64 | Type::Ptr | Type::F32 | Type::F64)
        {
            return false;
        }
        let result = self.body.inst_results(inst)[0];
        if self.use_count(result) != 1 || (self.s.val_flags[self.body.resolve(result)] & VAL_PLAN_OPERAND) != 0 {
            return false;
        }
        let last = self.s.block_insts.len().min(self.inst_index + LOAD_FOLD_DISTANCE_MAX);
        for position in self.inst_index + 1..last {
            let other = self.s.block_insts[position];
            let mut uses = false;
            self.body.for_each_arg(other, |arg| uses |= self.body.resolve(arg) == result);
            if uses {
                return self.folds_into(other, result, ty);
            }
            let pure = match self.body.insts[other] {
                InstData::Binary { op, .. } => !matches!(
                    op,
                    nanorust_ir::BinaryOp::Udiv | nanorust_ir::BinaryOp::Sdiv | nanorust_ir::BinaryOp::Urem | nanorust_ir::BinaryOp::Srem
                ),
                InstData::Store { .. } => armed(Canary::X86LoadFoldPastStore),
                InstData::Iconst { .. }
                | InstData::Fconst { .. }
                | InstData::Unary { .. }
                | InstData::Icmp { .. }
                | InstData::Fcmp { .. }
                | InstData::Select { .. }
                | InstData::Cast { .. }
                | InstData::Load { .. }
                | InstData::StackAddr { .. }
                | InstData::DataAddr { .. }
                | InstData::FuncAddr { .. } => true,
                _ => false,
            };
            if !pure {
                return false;
            }
        }
        false
    }

    fn folds_into(&self, user: Inst, loaded: Value, ty: Type) -> bool {
        if let InstData::Cast {
            op: nanorust_ir::CastOp::Sext,
            to,
            arg,
        } = self.body.insts[user]
        {
            return matches!(ty, Type::I8 | Type::I16 | Type::I32) && to != Type::I128 && self.body.resolve(arg) == loaded;
        }
        if let InstData::Brif { cond, .. } = self.body.insts[user] {
            return self.body.resolve(cond) == loaded;
        }
        if let InstData::Icmp { args, .. } = self.body.insts[user] {
            let left = self.body.resolve(args[0]);
            let right = self.body.resolve(args[1]);
            if self.value_type(left) != ty || left == right {
                return false;
            }
            let other = if right == loaded { left } else { right };
            if self.folded_load_of(other).is_some() {
                return false;
            }
            if self.imm32_of(other).is_some() {
                return true;
            }
            return true;
        }
        if let InstData::Binary {
            op: nanorust_ir::BinaryOp::Band,
            args,
        } = self.body.insts[user]
            && self.is_absorbed(user)
        {
            let left = self.body.resolve(args[0]);
            let right = self.body.resolve(args[1]);
            if left == right {
                return false;
            }
            let other = if right == loaded { left } else { right };
            if self.imm32_of(other).is_none() {
                return false;
            }
            let band_val = self.body.inst_results(user)[0];
            let block_len = self.s.block_insts.len();
            let mut found = false;
            for &later in &self.s.block_insts[self.inst_index + 1..block_len] {
                if later == user {
                    found = true;
                    continue;
                }
                if !found {
                    continue;
                }
                let mut uses = false;
                self.body.for_each_arg(later, |arg| uses |= self.body.resolve(arg) == band_val);
                if uses {
                    return matches!(self.body.insts[later], InstData::Icmp { .. } | InstData::Brif { .. });
                }
                let pure = match self.body.insts[later] {
                    InstData::Binary { op, .. } => !matches!(
                        op,
                        nanorust_ir::BinaryOp::Udiv
                            | nanorust_ir::BinaryOp::Sdiv
                            | nanorust_ir::BinaryOp::Urem
                            | nanorust_ir::BinaryOp::Srem
                    ),
                    InstData::Iconst { .. }
                    | InstData::Fconst { .. }
                    | InstData::Unary { .. }
                    | InstData::Icmp { .. }
                    | InstData::Fcmp { .. }
                    | InstData::Select { .. }
                    | InstData::Cast { .. }
                    | InstData::Load { .. }
                    | InstData::StackAddr { .. }
                    | InstData::DataAddr { .. }
                    | InstData::FuncAddr { .. } => true,
                    _ => false,
                };
                if !pure {
                    return false;
                }
            }
            return false;
        }
        if matches!(ty, Type::F32 | Type::F64) {
            match self.body.insts[user] {
                InstData::Binary { op, args }
                    if matches!(
                        op,
                        nanorust_ir::BinaryOp::Fadd
                            | nanorust_ir::BinaryOp::Fsub
                            | nanorust_ir::BinaryOp::Fmul
                            | nanorust_ir::BinaryOp::Fdiv
                    ) =>
                {
                    let left = self.body.resolve(args[0]);
                    let right = self.body.resolve(args[1]);
                    if self.value_type(left) != ty || left == right {
                        return false;
                    }
                    let commutative = matches!(op, nanorust_ir::BinaryOp::Fadd | nanorust_ir::BinaryOp::Fmul);
                    let other = if right == loaded {
                        left
                    } else if commutative && left == loaded {
                        right
                    } else {
                        return false;
                    };
                    return self.folded_load_of(other).is_none();
                }
                InstData::Fcmp { cond, args } => {
                    let left = self.body.resolve(args[0]);
                    let right = self.body.resolve(args[1]);
                    if self.value_type(left) != ty || left == right {
                        return false;
                    }
                    let swap = matches!(
                        cond,
                        nanorust_ir::FloatCC::Olt | nanorust_ir::FloatCC::Ole | nanorust_ir::FloatCC::Uge | nanorust_ir::FloatCC::Ugt
                    );
                    let symmetric = matches!(
                        cond,
                        nanorust_ir::FloatCC::Oeq
                            | nanorust_ir::FloatCC::Une
                            | nanorust_ir::FloatCC::One
                            | nanorust_ir::FloatCC::Ueq
                            | nanorust_ir::FloatCC::Ord
                            | nanorust_ir::FloatCC::Uno
                    );
                    let (a, b) = if swap { (right, left) } else { (left, right) };
                    let other = if b == loaded {
                        a
                    } else if symmetric && a == loaded {
                        b
                    } else {
                        return false;
                    };
                    return self.folded_load_of(other).is_none();
                }
                InstData::Call {
                    callee: Callee::Direct(func),
                    args,
                } => {
                    if self.features & nanorust_ir::features::FMA == 0 {
                        return false;
                    }
                    let f = self.module.func(func);
                    if f.body.is_some() || !matches!(f.name.as_str(), "fma" | "fmaf") {
                        return false;
                    }
                    let list = self.body.list(args);
                    if list.len() != 3 {
                        return false;
                    }
                    let a = self.body.resolve(list[0]);
                    let b = self.body.resolve(list[1]);
                    let c = self.body.resolve(list[2]);
                    if self.value_type(a) != ty || a == b || c == loaded {
                        return false;
                    }
                    let other = if b == loaded {
                        a
                    } else if a == loaded {
                        b
                    } else {
                        return false;
                    };
                    return self.folded_load_of(other).is_none();
                }
                InstData::X86 {
                    op: nanorust_ir::X86Op::Fmadd32 | nanorust_ir::X86Op::Fmadd64,
                    args,
                    ..
                } => {
                    if self.features & nanorust_ir::features::FMA == 0 {
                        return false;
                    }
                    let list = self.body.list(args);
                    if list.len() != 3 {
                        return false;
                    }
                    let a = self.body.resolve(list[0]);
                    let b = self.body.resolve(list[1]);
                    let c = self.body.resolve(list[2]);
                    if self.value_type(a) != ty || a == b || c == loaded {
                        return false;
                    }
                    let other = if b == loaded {
                        a
                    } else if a == loaded {
                        b
                    } else {
                        return false;
                    };
                    return self.folded_load_of(other).is_none();
                }
                _ => return false,
            }
        }
        if ty == Type::V128 {
            if let InstData::Arm {
                op: nanorust_ir::ArmOp::Fmla32 | nanorust_ir::ArmOp::Fmla64,
                args,
            } = self.body.insts[user]
            {
                if self.features & nanorust_ir::features::FMA == 0 {
                    return false;
                }
                let list = self.body.list(args);
                if list.len() != 3 {
                    return false;
                }
                let a = self.body.resolve(list[0]);
                let b = self.body.resolve(list[1]);
                let c = self.body.resolve(list[2]);
                if a == b || c == loaded {
                    return false;
                }
                let other = if b == loaded {
                    a
                } else if a == loaded {
                    b
                } else {
                    return false;
                };
                return self.folded_load_of(other).is_none();
            }
            return false;
        }
        if !matches!(ty, Type::I32 | Type::I64 | Type::Ptr) {
            return false;
        }
        if let InstData::Select { args } = self.body.insts[user] {
            let cond = self.body.resolve(args[0]);
            let when_true = self.body.resolve(args[1]);
            let when_false = self.body.resolve(args[2]);
            if self.value_type(when_true) != ty || cond == loaded || when_true == when_false {
                return false;
            }
            let other = if when_true == loaded {
                when_false
            } else if when_false == loaded {
                when_true
            } else {
                return false;
            };
            return self.folded_load_of(other).is_none();
        }
        let InstData::Binary { op, args } = self.body.insts[user] else {
            return false;
        };
        if (self.s.inst_flags[user] & (INST_ABSORBED | INST_SCALED_ADD)) != 0 {
            return false;
        }
        let commutative = match op {
            nanorust_ir::BinaryOp::Iadd
            | nanorust_ir::BinaryOp::Band
            | nanorust_ir::BinaryOp::Bor
            | nanorust_ir::BinaryOp::Bxor
            | nanorust_ir::BinaryOp::Imul => true,
            nanorust_ir::BinaryOp::Isub => false,
            _ => return false,
        };
        let left = self.body.resolve(args[0]);
        let right = self.body.resolve(args[1]);
        if self.value_type(left) != ty || left == right {
            return false;
        }
        let other = if right == loaded {
            left
        } else if commutative && left == loaded {
            right
        } else {
            return false;
        };
        if self.folded_load_of(other).is_some() {
            return false;
        }
        if let Some(imm) = self.imm32_of(other) {
            return op == nanorust_ir::BinaryOp::Imul && !is_cheap_imul(imm);
        }
        true
    }

    fn scaled_add_of(&self, inst: Inst) -> Option<ScaledAddMatch> {
        let InstData::Binary { op: outer_op, args } = self.body.insts[inst] else {
            return None;
        };
        if !matches!(outer_op, nanorust_ir::BinaryOp::Iadd | nanorust_ir::BinaryOp::Isub) {
            return None;
        }
        let ty = self.value_type(args[0]);
        if (!ty.is_int() && ty != Type::Ptr) || ty == Type::I128 || (self.s.inst_flags[inst] & INST_ABSORBED) != 0 {
            return None;
        }
        if outer_op == nanorust_ir::BinaryOp::Iadd {
            for (shifted, other) in [(args[1], args[0]), (args[0], args[1])] {
                let shifted = self.body.resolve(shifted);
                let other = self.body.resolve(other);
                let Some((shift, InstData::Binary { op: sop, args: operands }, _)) = self.def_of(shifted) else {
                    continue;
                };
                if self.use_count(shifted) != 1
                    || (self.s.inst_flags[shift] & INST_ABSORBED) != 0
                    || (self.s.val_flags[shifted] & VAL_PLAN_OPERAND) != 0
                    || shifted == other
                {
                    continue;
                }
                let scaled = match sop {
                    nanorust_ir::BinaryOp::Ishl => self
                        .const_of(operands[1])
                        .filter(|a| (1..=3).contains(a))
                        .map(|a| (operands[0], None, [Scale::S1, Scale::S2, Scale::S4, Scale::S8][a as usize])),
                    nanorust_ir::BinaryOp::Imul => {
                        let pair = self
                            .const_of(operands[1])
                            .map(|c| (operands[0], c))
                            .or_else(|| self.const_of(operands[0]).map(|c| (operands[1], c)));
                        pair.and_then(|(idx_val, c)| match c {
                            2 => Some((idx_val, None, Scale::S2)),
                            4 => Some((idx_val, None, Scale::S4)),
                            8 => Some((idx_val, None, Scale::S8)),
                            _ if matches!(ty, Type::I32 | Type::I64 | Type::Ptr) => {
                                mul_scale_split(c).map(|(ps, sc)| (idx_val, Some(ps), sc))
                            }
                            _ => None,
                        })
                    }
                    _ => None,
                };
                let Some((idx_val, pre_scale, scale)) = scaled else {
                    continue;
                };
                if self.const_of(idx_val).is_some() {
                    continue;
                }
                if matches!(ty, Type::I32 | Type::I64 | Type::Ptr)
                    && self.use_count(other) == 1
                    && (self.s.val_flags[other] & VAL_PLAN_OPERAND) == 0
                    && self.s.address_uses[other] == 0
                    && let Some((base_inst, InstData::Binary { op: bop, args: bargs }, _)) = self.def_of(other)
                    && (self.s.inst_flags[base_inst] & (INST_ABSORBED | INST_SCALED_ADD)) == 0
                {
                    let pair = match bop {
                        nanorust_ir::BinaryOp::Iadd => self
                            .imm32_of(bargs[1])
                            .map(|d| (self.body.resolve(bargs[0]), d))
                            .or_else(|| self.imm32_of(bargs[0]).map(|d| (self.body.resolve(bargs[1]), d))),
                        nanorust_ir::BinaryOp::Isub => self
                            .imm32_of(bargs[1])
                            .and_then(|d| d.checked_neg().map(|nd| (self.body.resolve(bargs[0]), nd))),
                        _ => None,
                    };
                    if let Some((real_base, disp)) = pair
                        && self.const_of(real_base).is_none()
                    {
                        return Some(ScaledAddMatch {
                            base: real_base,
                            index: self.body.resolve(idx_val),
                            pre_scale,
                            scale,
                            disp,
                            absorb_a: Some(base_inst),
                            absorb_b: Some(shift),
                        });
                    }
                }
                if self.const_of(other).is_some() {
                    continue;
                }
                return Some(ScaledAddMatch {
                    base: other,
                    index: self.body.resolve(idx_val),
                    pre_scale,
                    scale,
                    disp: 0,
                    absorb_a: None,
                    absorb_b: Some(shift),
                });
            }
        }
        if matches!(ty, Type::I32 | Type::I64 | Type::Ptr) {
            let candidates: [(Value, Option<i32>); 2] = if outer_op == nanorust_ir::BinaryOp::Iadd {
                [(args[0], self.imm32_of(args[1])), (args[1], self.imm32_of(args[0]))]
            } else {
                [(args[0], self.imm32_of(args[1]).and_then(i32::checked_neg)), (args[1], None)]
            };
            for (inner_val, maybe_disp) in candidates {
                let Some(disp) = maybe_disp else {
                    continue;
                };
                let inner = self.body.resolve(inner_val);
                if self.use_count(inner) != 1 || (self.s.val_flags[inner] & VAL_PLAN_OPERAND) != 0 || self.s.address_uses[inner] > 0 {
                    continue;
                }
                let ValueDef::Result(inner_inst, 0) = self.body.values[inner].def else {
                    continue;
                };
                if (self.s.inst_flags[inner_inst] & INST_ABSORBED) != 0 {
                    continue;
                }
                if let Some((base, index, pre_scale, scale, inner_disp)) = self.scaled_add(inner_inst) {
                    if let Some(total) = inner_disp.checked_add(disp) {
                        return Some(ScaledAddMatch {
                            base,
                            index,
                            pre_scale,
                            scale,
                            disp: total,
                            absorb_a: Some(inner_inst),
                            absorb_b: None,
                        });
                    }
                    continue;
                }
                if let InstData::Binary {
                    op: nanorust_ir::BinaryOp::Iadd,
                    args: iargs,
                } = self.body.insts[inner_inst]
                {
                    let b = self.body.resolve(iargs[0]);
                    let idx = self.body.resolve(iargs[1]);
                    if self.const_of(b).is_none() && self.const_of(idx).is_none() {
                        return Some(ScaledAddMatch {
                            base: b,
                            index: idx,
                            pre_scale: None,
                            scale: Scale::S1,
                            disp,
                            absorb_a: Some(inner_inst),
                            absorb_b: None,
                        });
                    }
                }
            }
        }
        None
    }

    pub fn scaled_add(&self, inst: Inst) -> Option<(Value, Value, Option<Scale>, Scale, i32)> {
        if (self.s.inst_flags[inst] & INST_SCALED_ADD) == 0 {
            return None;
        }
        self.s
            .scaled_adds
            .iter()
            .rev()
            .find(|&&(id, _, _, _, _, _)| id == inst.0)
            .map(|&(_, b, idx, ps, sc, d)| (b, idx, ps, sc, d))
    }

    fn operand_vregs(&self, inst: Inst) -> [Option<VReg>; 2] {
        let InstData::Binary { args, .. } = self.body.insts[inst] else {
            unreachable!("only adds sink to the terminator");
        };
        args.map(|arg| {
            let arg = self.body.resolve(arg);
            match self.s.vals[arg] {
                Some(Vals::One(vreg)) if !self.is_remat(arg) => Some(vreg),
                _ => None,
            }
        })
    }

    fn sunk_order(&self, pending: &mut [Inst]) {
        for placed in 0..pending.len() {
            let rest = &pending[placed..];
            let shared = |position: usize| {
                let mine = self.operand_vregs(rest[position]);
                rest.iter().enumerate().any(|(other, inst)| {
                    other != position && self.operand_vregs(*inst).iter().flatten().any(|vreg| mine.contains(&Some(*vreg)))
                })
            };
            let increment = |position: usize| {
                let InstData::Binary { args, .. } = self.body.insts[rest[position]] else {
                    unreachable!("only adds sink to the terminator");
                };
                self.imm32_of(args[0]).is_some() || self.imm32_of(args[1]).is_some()
            };
            let pick = (0..rest.len())
                .find(|position| !shared(*position))
                .or_else(|| (0..rest.len()).find(|position| !increment(*position)))
                .unwrap_or(0);
            let chosen = pending[placed + pick];
            pending.copy_within(placed..placed + pick, placed + 1);
            pending[placed] = chosen;
        }
    }

    fn sinks_to_terminator(&self, inst: Inst, terminator: Inst) -> bool {
        if self.s.avx2.active && self.s.avx2.inst_action[inst.index()] != crate::lower_avx2::InstAction::Normal {
            return false;
        }
        if self.body.inst_results(inst).first().is_some_and(|&r| self.is_xmm64(r)) {
            return false;
        }
        let InstData::Binary {
            op: nanorust_ir::BinaryOp::Iadd,
            args,
        } = self.body.insts[inst]
        else {
            return false;
        };
        let ty = self.value_type(args[0]);
        if !ty.is_int() || ty == Type::I128 || (self.imm32_of(args[0]).is_some() && self.imm32_of(args[1]).is_some()) {
            return false;
        }
        if matches!(ty, Type::I64 | Type::Ptr)
            && (self.const_of(args[0]) == Some(1u128 << 63) || self.const_of(args[1]) == Some(1u128 << 63))
        {
            return false;
        }
        if self.folded_load_of(args[0]).is_some() || self.folded_load_of(args[1]).is_some() {
            return false;
        }
        let result = self.body.inst_results(inst)[0];
        let calls: [nanorust_ir::BlockCall; 2] = match self.body.insts[terminator] {
            InstData::Jump { dest } => [dest, dest],
            InstData::Brif {
                cond,
                then_dest,
                else_dest,
            } => {
                if self.body.resolve(cond) == result {
                    return false;
                }
                [then_dest, else_dest]
            }
            _ => return false,
        };
        if self.use_count(result) == 1
            && calls.iter().any(|call| {
                let data = self.body.block_call(*call);
                self.body.list(data.args).iter().any(|arg| self.body.resolve(*arg) == result)
            })
        {
            return true;
        }
        if self.is_absorbed(inst) {
            return false;
        }
        if matches!(self.body.insts[terminator], InstData::Brif { .. }) && !self.sunk_add_preserves_flags(inst) {
            return false;
        }
        let base = if self.imm32_of(args[1]).is_some() {
            self.body.resolve(args[0])
        } else if self.imm32_of(args[0]).is_some() {
            self.body.resolve(args[1])
        } else {
            return false;
        };
        let insts = &self.s.block_insts;
        if insts.len() < 2 {
            return false;
        }
        let pos = if insts.get(self.inst_index) == Some(&inst) {
            self.inst_index
        } else if let Some(p) = insts.iter().position(|&x| x == inst) {
            p
        } else {
            return false;
        };
        let rest = &insts[pos + 1..insts.len() - 1];
        if rest.is_empty() {
            return false;
        }
        let mut uses_base = false;
        for &other in rest {
            let blocks_sink = match self.body.insts[other] {
                InstData::Call { callee, .. } | InstData::TailCall { callee, .. } => !self.is_pure_inline_x86_call(callee),
                InstData::Invoke { .. } | InstData::Trap | InstData::Unreachable | InstData::Return { .. } => true,
                _ => false,
            };
            if blocks_sink {
                return false;
            }
            let mut uses_result = false;
            self.body.for_each_arg(other, |arg| {
                let v = self.body.resolve(arg);
                if v == result {
                    uses_result = true;
                }
                if v == base {
                    uses_base = true;
                }
            });
            if uses_result {
                return false;
            }
        }
        uses_base
    }

    pub fn sunk_add_preserves_flags(&self, inst: Inst) -> bool {
        if let Some((base, index, _, _, _)) = self.scaled_add(inst) {
            return !self.is_remat(base) && !self.is_remat(index);
        }
        let InstData::Binary { args, .. } = self.body.insts[inst] else {
            return false;
        };
        let (left, right) = if self.imm32_of(args[0]).is_some() {
            (args[1], args[0])
        } else {
            (args[0], args[1])
        };
        !self.is_remat(left) && (self.imm32_of(right).is_some() || !self.is_remat(right))
    }

    pub fn block_insts(&self) -> &[Inst] {
        &self.s.block_insts
    }

    pub fn current_inst_index(&self) -> usize {
        self.inst_index
    }

    pub fn is_sunk_to_terminator(&self, inst: Inst, terminator: Inst) -> bool {
        self.sinks_to_terminator(inst, terminator)
    }
    fn lower_entry_params(&mut self, block: Block) -> Lowered<()> {
        let mut locs = std::mem::take(&mut self.s.arg_locs);
        let result = classify_params_into(self.sig.call_conv, &self.sig.params, &mut locs);
        if let Err(err) = result {
            self.s.arg_locs = locs;
            return Err(err);
        }
        let body = self.body;
        let params = body.block_params(block);
        assert!(params.len() == locs.len());
        for ((param, loc), abi) in params.iter().zip(locs.iter()).zip(self.sig.params.iter()) {
            let vals = self.result_vals(*param);
            if let Vals::One(vreg) = vals {
                match abi.kind {
                    nanorust_ir::ParamKind::Sret => self.s.param_sret = Some(vreg),
                    nanorust_ir::ParamKind::NoAlias { bytes } if bytes > 0 => self.s.param_noalias.push((vreg, bytes)),
                    _ => {}
                }
            }
            match (*loc, vals) {
                (ArgLoc::Int(gpr), Vals::One(dst)) => self.push(MInst::Copy {
                    class: RegClass::Int,
                    dst: Reg::Virtual(dst),
                    src: gpr_reg(gpr),
                }),
                (ArgLoc::IntPair(lo_gpr, hi_gpr), Vals::Two(lo, hi)) => {
                    self.push(MInst::Copy {
                        class: RegClass::Int,
                        dst: Reg::Virtual(lo),
                        src: gpr_reg(lo_gpr),
                    });
                    self.push(MInst::Copy {
                        class: RegClass::Int,
                        dst: Reg::Virtual(hi),
                        src: gpr_reg(hi_gpr),
                    });
                }
                (ArgLoc::StackVector { offset }, Vals::One(dst)) => self.push(MInst::VectorLoad {
                    dst: Reg::Virtual(dst),
                    src: Amode::Incoming { offset: offset as i32 },
                }),
                (ArgLoc::Vector(number), vals) => {
                    let packed = self.float();
                    self.push(MInst::Copy {
                        class: RegClass::Float,
                        dst: Reg::Virtual(packed),
                        src: xmm_reg(number),
                    });
                    self.unpack_vector(packed, vals);
                }
                (ArgLoc::Float(number), Vals::One(dst)) => self.push(MInst::Copy {
                    class: RegClass::Float,
                    dst: Reg::Virtual(dst),
                    src: xmm_reg(number),
                }),
                (ArgLoc::Stack { offset }, Vals::One(dst)) => {
                    let ty = self.value_type(*param);
                    let src = Amode::Incoming { offset: offset as i32 };
                    if ty.is_float() {
                        self.push(MInst::FloatLoad {
                            precision: precision(ty),
                            dst: Reg::Virtual(dst),
                            src,
                        });
                    } else {
                        self.push(MInst::Load {
                            width: Width::W64,
                            extend: Extend::None,
                            dst: Reg::Virtual(dst),
                            src,
                        });
                    }
                }
                (ArgLoc::ByVal { offset, .. }, Vals::One(dst)) => self.push(MInst::Lea {
                    dst: Reg::Virtual(dst),
                    src: Amode::Incoming { offset: offset as i32 },
                }),
                (ArgLoc::StackPair { offset }, Vals::Two(lo, hi)) => {
                    let offset = offset as i32;
                    self.push(MInst::Load {
                        width: Width::W64,
                        extend: Extend::None,
                        dst: Reg::Virtual(lo),
                        src: Amode::Incoming { offset },
                    });
                    self.push(MInst::Load {
                        width: Width::W64,
                        extend: Extend::None,
                        dst: Reg::Virtual(hi),
                        src: Amode::Incoming { offset: offset + 8 },
                    });
                }
                _ => unreachable!("parameter shape matches its location"),
            }
        }
        self.s.arg_locs = locs;
        Ok(())
    }

    pub fn block_target(&mut self, call: nanorust_ir::BlockCall, single_successor: bool) -> Lowered<u32> {
        let body = self.body;
        let data = body.block_call(call);
        let target_id = self.s.block_ids[data.block];
        if !self.uses_machine_params(data.block) {
            self.s.func.edge(target_id, &[]);
            return Ok(target_id);
        }
        if single_successor {
            let mut arg_regs = std::mem::take(&mut self.s.regs);
            arg_regs.clear();
            self.push_block_edge_args(call, &mut arg_regs)?;
            self.s.func.edge(target_id, &arg_regs);
            self.s.regs = arg_regs;
            return Ok(target_id);
        }
        let edge_id = self.new_block_id();
        self.s.func.edge(edge_id, &[]);
        self.s.pending_edges.push((edge_id, target_id, call));
        Ok(edge_id)
    }

    pub fn copy_params_in(&mut self, call: nanorust_ir::BlockCall) -> Lowered<()> {
        let body = self.body;
        let data = body.block_call(call);
        if self.uses_machine_params(data.block) {
            return Ok(());
        }
        let params = body.block_params(data.block);
        let args = body.list(data.args);
        for (param, arg) in params.iter().zip(args.iter()) {
            let dst = self.result_vals(*param);
            let src = self.get(*arg)?;
            self.copy_vals(dst, src);
        }
        Ok(())
    }

    pub fn defer_landing_pad(&mut self, cleanup: nanorust_ir::BlockCall) -> u32 {
        self.has_landing_pads = true;
        let data = self.body.block_call(cleanup);
        let args = self.body.list(data.args);
        if args.is_empty() {
            let existing = self.s.empty_cleanup_pads[data.block];
            if existing != BLOCK_NONE {
                return existing;
            }
            let pad = self.new_block_id();
            self.s.empty_cleanup_pads[data.block] = pad;
            self.s.pending_pads.push((pad, cleanup));
            return pad;
        }
        let arg_len = args.len() as u32;
        for &(block, start, len, pad) in &self.s.keyed_cleanup_pads {
            if block == data.block && len == arg_len {
                let stored = &self.s.keyed_cleanup_args[start as usize..(start + len) as usize];
                let mut same = true;
                for (i, &arg) in args.iter().enumerate() {
                    if stored[i] != self.body.resolve(arg) {
                        same = false;
                        break;
                    }
                }
                if same {
                    return pad;
                }
            }
        }
        let pad = self.new_block_id();
        let start = self.s.keyed_cleanup_args.len() as u32;
        for &arg in args {
            self.s.keyed_cleanup_args.push(self.body.resolve(arg));
        }
        self.s.keyed_cleanup_pads.push((data.block, start, arg_len, pad));
        self.s.pending_pads.push((pad, cleanup));
        pad
    }

    fn block_is_cold(&self, block: Block) -> bool {
        let data = &self.body.blocks[block];
        if data.cold || data.catch {
            return true;
        }
        if matches!(
            self.body.terminator(block).map(|inst| self.body.insts[inst]),
            Some(InstData::Trap | InstData::Unreachable)
        ) {
            return true;
        }
        data.insts.iter().any(|&inst| match self.body.insts[inst] {
            InstData::Call {
                callee: Callee::Direct(func),
                ..
            }
            | InstData::TailCall {
                callee: Callee::Direct(func),
                ..
            }
            | InstData::Invoke {
                callee: Callee::Direct(func),
                ..
            } => self.module.func(func).cold,
            _ => false,
        })
    }

    fn lower_landing_pad(&mut self, pad: u32, cleanup: nanorust_ir::BlockCall) -> Lowered<()> {
        self.begin(pad, &[]);
        self.s.cold_blocks.insert(self.s.cold_blocks.domain_size() - 1);
        self.s.func.cold.insert(self.s.func.block_count() - 1);
        if self.body.blocks[self.body.block_call(cleanup).block].catch {
            self.s.catch_pads.push(pad);
        }
        let exception = self.int();
        self.push(MInst::Copy {
            class: RegClass::Int,
            dst: Reg::Virtual(exception),
            src: gpr_reg(Gpr::Rax),
        });
        let data = self.body.block_call(cleanup);
        let target = self.s.block_ids[data.block];
        let body = self.body;
        let params = body.block_params(data.block);
        let args = body.list(data.args);
        assert!(params.len() == args.len() + 1, "the cleanup block takes the exception first");
        if self.uses_machine_params(data.block) {
            let mut arg_regs = std::mem::take(&mut self.s.regs);
            arg_regs.clear();
            arg_regs.push(exception);
            for arg in args {
                let vals = self.get(*arg)?;
                vals.push_into(&mut arg_regs);
            }
            self.s.func.edge(target, &arg_regs);
            self.s.regs = arg_regs;
        } else {
            let first = self.result_vals(params[0]).one();
            self.copy(RegClass::Int, first, exception);
            for (param, arg) in params[1..].iter().zip(args.iter()) {
                let dst = self.result_vals(*param);
                let src = self.get(*arg)?;
                self.copy_vals(dst, src);
            }
            self.s.func.edge(target, &[]);
        }
        self.push(MInst::Jmp { target });
        self.end();
        Ok(())
    }

    fn absorb_bt_bit_mask(&mut self, x: Value, bit: Value) {
        let need_mask: u128 = match self.value_type(x) {
            Type::I64 | Type::Ptr => 63,
            Type::I32 => 31,
            _ => return,
        };
        let br = self.body.resolve(bit);
        if self.use_count(br) != 1 || (self.s.val_flags[br] & VAL_PLAN_OPERAND) != 0 {
            return;
        }
        let ValueDef::Result(mask_inst, 0) = self.body.values[br].def else {
            return;
        };
        if (self.s.inst_flags[mask_inst] & INST_ABSORBED) != 0 {
            return;
        }
        let (cast_inst, cand_inst) = match self.body.insts[mask_inst] {
            InstData::Cast {
                op: nanorust_ir::CastOp::Zext | nanorust_ir::CastOp::Sext | nanorust_ir::CastOp::Trunc,
                arg,
                ..
            } => {
                let inner = self.body.resolve(arg);
                if self.use_count(inner) != 1 || (self.s.val_flags[inner] & VAL_PLAN_OPERAND) != 0 {
                    return;
                }
                let ValueDef::Result(mi, 0) = self.body.values[inner].def else {
                    return;
                };
                if (self.s.inst_flags[mi] & INST_ABSORBED) != 0 {
                    return;
                }
                (Some(mask_inst), mi)
            }
            _ => (None, mask_inst),
        };
        if let InstData::Binary {
            op: nanorust_ir::BinaryOp::Band,
            args: margs,
        } = self.body.insts[cand_inst]
        {
            let other = if self.const_of(margs[1]) == Some(need_mask) {
                Some(margs[0])
            } else if self.const_of(margs[0]) == Some(need_mask) {
                Some(margs[1])
            } else {
                None
            };
            if let Some(o) = other
                && self.value_type(o) != Type::I128
            {
                if let Some(ci) = cast_inst {
                    self.s.inst_flags[ci] |= INST_ABSORBED;
                }
                self.s.inst_flags[cand_inst] |= INST_ABSORBED;
            }
        }
    }

    pub fn is_absorbed(&self, inst: Inst) -> bool {
        (self.s.inst_flags[inst] & INST_ABSORBED) != 0
    }

    pub fn next_inst(&self) -> Option<Inst> {
        self.next_inst
    }

    pub fn prev_inst(&self) -> Option<Inst> {
        self.prev_inst
    }

    pub fn fuses_brif(&self, inst: Inst, index: usize) -> Option<Value> {
        let value = self.body.inst_results(inst)[index];
        let fuses = self.use_count(value) == 1
            && self.next_inst.is_some_and(
                |next| matches!(self.body.insts[next], InstData::Brif { cond: tested, .. } if self.body.resolve(tested) == value),
            )
            && self.sunk_adds_keep_flags();
        fuses.then_some(value)
    }

    pub fn set_pending_flag(&mut self, value: Value, cond: Cond) {
        self.pending_flag = Some((value, cond));
    }

    pub fn emit_flag(&mut self, inst: Inst, index: usize, cond: Cond) {
        let value = self.body.inst_results(inst)[index];
        if self.fuses_brif(inst, index).is_some() {
            self.pending_flag = Some((value, cond));
            return;
        }
        let dst = self.result_vals(value).one();
        self.push(MInst::Setcc {
            cond,
            dst: Reg::Virtual(dst),
        });
    }

    fn sunk_adds_keep_flags(&self) -> bool {
        let Some(&terminator) = self.s.block_insts.last() else {
            return true;
        };
        self.s
            .block_insts
            .iter()
            .all(|&other| !self.sinks_to_terminator(other, terminator) || self.sunk_add_preserves_flags(other))
    }

    pub fn use_count(&self, value: Value) -> u32 {
        self.s.use_counts[self.body.resolve(value)]
    }

    pub fn block_id_of(&self, block: Block) -> u32 {
        self.s.block_ids[block]
    }

    pub fn temp_slot(&mut self, size: u32, align: u32) -> u32 {
        self.s.slots.push((size, align));
        self.s.slots.len() as u32 - 1
    }

    pub fn note_outgoing(&mut self, bytes: u32) {
        self.outgoing_bytes = self.outgoing_bytes.max(bytes);
    }

    pub fn extern_symbol(&mut self, name: &'static str) -> Symbol {
        self.symbol(RelocTarget::Extern(name))
    }

    pub fn func_symbol(&mut self, func: FuncId) -> Symbol {
        self.symbol(RelocTarget::Symbol(SymbolRef::Func(func)))
    }

    pub fn data_symbol(&mut self, data: DataId) -> Symbol {
        self.symbol(RelocTarget::Symbol(SymbolRef::Data(data)))
    }

    pub fn callee_signature(&self, callee: Callee) -> &'a Signature {
        match callee {
            Callee::Direct(func) => &self.module.func(func).sig,
            Callee::Indirect(sig) => self.module.sig(sig),
        }
    }

    pub fn shift_op(op: nanorust_ir::BinaryOp) -> ShiftOp {
        match op {
            nanorust_ir::BinaryOp::Ishl => ShiftOp::Shl,
            nanorust_ir::BinaryOp::Ushr => ShiftOp::Shr,
            nanorust_ir::BinaryOp::Sshr => ShiftOp::Sar,
            nanorust_ir::BinaryOp::Rotl => ShiftOp::Rol,
            nanorust_ir::BinaryOp::Rotr => ShiftOp::Ror,
            other => panic!("{other} is not a shift"),
        }
    }

    pub fn scale_of(bytes: u32) -> Option<Scale> {
        match bytes {
            1 => Some(Scale::S1),
            2 => Some(Scale::S2),
            4 => Some(Scale::S4),
            8 => Some(Scale::S8),
            _ => None,
        }
    }

    pub fn unary(&mut self, op: XUnary, width: Width, dst: VReg) {
        self.push(MInst::Unary {
            op,
            width,
            dst: Reg::Virtual(dst),
        });
    }

    pub fn use_got_call_func(&self, func: FuncId) -> bool {
        if self.fast || !self.s.allow_tail_calls {
            return false;
        }
        let function = self.module.func(func);
        function.linkage == Linkage::Import
            && function.body.is_none()
            && function.visibility == Visibility::Default
            && !function.name.starts_with("_ZN")
            && !function.name.starts_with("_R")
    }

    pub fn use_got_call_extern(&self) -> bool {
        !self.fast && self.s.allow_tail_calls
    }

    pub fn direct_call_target(&mut self, func: FuncId) -> CallTarget {
        let symbol = self.func_symbol(func);
        if self.use_got_call_func(func) {
            CallTarget::GotSymbol(symbol)
        } else {
            CallTarget::Symbol(symbol)
        }
    }

    pub fn call_target(&mut self, callee: Callee, args: &[Value]) -> Lowered<(CallTarget, usize)> {
        match callee {
            Callee::Direct(func) => Ok((self.direct_call_target(func), 0)),
            Callee::Indirect(_) => {
                let target = self.get_one(args[0])?;
                Ok((CallTarget::Reg(Reg::Virtual(target)), 1))
            }
        }
    }
}

pub struct LoweredFunction {
    pub has_landing_pads: bool,
    pub has_volatile: bool,
    pub catch_pads: Vec<u32>,
    pub func: MachFunction<MInst>,
    pub symbols: IndexVec<Symbol, RelocTarget>,
    pub slots: Vec<(u32, u32)>,
    pub outgoing_bytes: u32,
    pub outgoing_align: u32,
    pub tables: Vec<Vec<u32>>,
    pub constants: Vec<u128>,
    pub constants256: Vec<u128>,
    pub byte_luts: Vec<[u8; 256]>,
    pub param_sret: Option<VReg>,
    pub param_noalias: Vec<(VReg, u32)>,
    pub cold_blocks: DenseBitSet<usize>,
}
