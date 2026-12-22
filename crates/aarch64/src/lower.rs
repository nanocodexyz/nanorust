use crate::abi::{
    Abi, ArgLoc, CALLEE_SAVED_FLOAT_LOW_HALVES, CALLER_SAVED_FLOATS, CALLER_SAVED_INTS, PRESERVE_MOST_SAVED_INTS, classify_params_for,
    classify_returns_for,
};
use crate::encode::{Sym, logical_immediate};
use crate::inst::{AddOp, Addr, BitfieldOp, Extend, FpUnOp, IndexExtend, Inst, LogicImmOp, LogicOp, MemOp, MovOp, MulOp, Shift};
use crate::lower_inst::inline_memop_uses_q;
use crate::minst::{CallTarget, LANDING_PAD_NONE, MInst, Ops, def, float_preg, float_reg, int_preg, int_reg, use_, v, x};
use crate::regs::{Fp, Reg as Hw, Size};
use nanorust_abi::FRAME_ALIGN_MAX_BYTES;
use nanorust_codegen::{MachFunction, Operand, PRegSet, Reg, RegClass, VReg};
use nanorust_index::{DenseBitSet, Idx, IndexVec};
use nanorust_ir::{
    BinaryOp, Block, Body, CallConv, Callee, CastOp, DataId, FuncId, Inst as IrInst, InstData, Linkage, Module, ParamKind, Signature,
    SymbolRef, Type, Value, ValueDef, Visibility,
};

pub use nanorust_abi::{Lowered, Unsupported, unsupported};

type SymbolIds = nanorust_ir::FastMap<RelocTarget, Sym>;

pub const BLOCK_NONE: u32 = u32::MAX;
pub const KNOWN_ZEXT_DEPTH_MAX: u32 = 4;
const HELD_LOOP_INSTS_MAX: u32 = 128;
const HELD_LOOP_CONSTANTS_MAX: u32 = 8;

struct HeldLoop {
    blocks: DenseBitSet<Block>,
    fits: bool,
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

pub fn size_of(ty: Type) -> Size {
    match ty {
        Type::I64 | Type::Ptr | Type::F64 => Size::X,
        _ => Size::W,
    }
}

pub fn fp_of(ty: Type) -> Fp {
    match ty {
        Type::F32 => Fp::S,
        Type::F64 => Fp::D,
        other => panic!("{other} is not a float type"),
    }
}

pub fn caller_saved() -> PRegSet {
    caller_saved_keeping(&[])
}

fn caller_saved_keeping(kept: &[u8]) -> PRegSet {
    let mut set = PRegSet::EMPTY;
    for number in CALLER_SAVED_INTS {
        if !kept.contains(&number) {
            set.insert(int_preg(number));
        }
    }
    for number in CALLER_SAVED_FLOATS {
        set.insert(float_preg(number));
    }
    set
}

pub fn load_op(ty: Type) -> MemOp {
    match ty {
        Type::I8 => MemOp::Ldrb,
        Type::I16 => MemOp::Ldrh,
        Type::I32 => MemOp::LdrW,
        Type::I64 | Type::Ptr | Type::I128 => MemOp::LdrX,
        Type::V128 => MemOp::LdrQ,
        Type::F32 => MemOp::LdrS,
        Type::F64 => MemOp::LdrD,
    }
}

pub fn store_op(ty: Type) -> MemOp {
    match ty {
        Type::I8 => MemOp::Strb,
        Type::I16 => MemOp::Strh,
        Type::I32 => MemOp::StrW,
        Type::I64 | Type::Ptr | Type::I128 => MemOp::StrX,
        Type::V128 => MemOp::StrQ,
        Type::F32 => MemOp::StrS,
        Type::F64 => MemOp::StrD,
    }
}

const CARRY_BIT_DEPTH: u32 = 4;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Fused {
    Madd {
        a: Value,
        b: Value,
        c: Value,
    },
    Msub {
        a: Value,
        b: Value,
        c: Value,
    },
    Mneg {
        a: Value,
        b: Value,
    },
    AddShifted {
        op: AddOp,
        lhs: Value,
        rhs: Value,
        shift: Shift,
        amount: u8,
    },
    AddExtended {
        op: AddOp,
        lhs: Value,
        rhs: Value,
        extend: Extend,
        amount: u8,
    },
    WideMulAdd {
        op: MulOp,
        a: Value,
        b: Value,
        c: Option<Value>,
    },
    LogicShifted {
        op: LogicOp,
        lhs: Value,
        rhs: Value,
        shift: Shift,
        amount: u8,
    },
    PopcntMovemaskPair {
        c0: Value,
        c1: Value,
        invert: bool,
    },
    CondSelOp {
        op: crate::inst::CselOp,
        cond: Value,
        rn: Value,
        rm: Value,
        invert: bool,
    },
    Bitfield {
        op: BitfieldOp,
        src: Value,
        immr: u8,
        imms: u8,
    },
    BitfieldInsert {
        dst: Value,
        src: Value,
        immr: u8,
        imms: u8,
    },
    Extr {
        hi: Value,
        lo: Value,
        lsb: u8,
    },
    WideCopyLoad {
        addr: Value,
        offset: i32,
    },
    WideCopyStore {
        val: Value,
        addr: Value,
        offset: i32,
    },
    WideMul {
        a: Value,
        b: Value,
        a_narrow: Option<Value>,
        b_narrow: Option<Value>,
        a_zero_hi: bool,
        b_zero_hi: bool,
    },
    WideShiftTrunc {
        op: nanorust_ir::BinaryOp,
        src: Value,
        amount: u8,
    },
    CondCmp {
        is_or: bool,
        cc1: nanorust_ir::IntCC,
        a1: [Value; 2],
        cc2: nanorust_ir::IntCC,
        a2: [Value; 2],
    },
    LoadDZeroHi {
        addr: Value,
        offset: i32,
    },
    CopyVec {
        src: Value,
    },
    GprToLowZeroHi {
        src: Value,
    },
    StoreLane0D {
        vec: Value,
        addr: Value,
        offset: i32,
    },
    Ld1r {
        arr: crate::neon::Arr,
        addr: Value,
    },
    CombineLanes64 {
        lo_vec: Value,
        lo_lane: u8,
        hi_vec: Value,
        hi_lane: u8,
    },
    InsertLaneFromVec {
        base: Value,
        src: Value,
        src_lane: u8,
    },
    DupLane {
        arr: crate::neon::Arr,
        src: Value,
        index: u8,
    },
    AddCarry {
        op: AddOp,
        a: Value,
        b: Value,
        carry: Option<Value>,
        carry_out: Option<Value>,
        carry_in_flags: bool,
        carry_out_in_flags: bool,
    },
    FlagAdd {
        add: IrInst,
    },
    BitTest {
        src: Value,
        amount: Option<Value>,
        bit: u8,
    },
    WideSwap {
        a: Value,
        off_a: i32,
        b: Value,
        off_b: i32,
        bytes: u8,
    },
    Rbit8 {
        src: Value,
    },
    WidenZero {
        src: Value,
        arr: crate::neon::Arr,
    },
    Umull {
        a: Value,
        b: Value,
        arr: crate::neon::Arr,
    },
    Umlal {
        acc: Value,
        a: Value,
        b: Value,
        arr: crate::neon::Arr,
    },
    Shrn {
        src: Value,
        arr: crate::neon::Arr,
        amount: u8,
    },
    CombineParams64 {
        lo: Value,
        hi: Value,
    },
}

#[derive(Default)]
pub struct Scratch {
    pub func: MachFunction<MInst>,
    pub symbols: IndexVec<Sym, RelocTarget>,
    symbol_ids: SymbolIds,
    pub slots: Vec<(u32, u32)>,
    vals: IndexVec<Value, Option<Vals>>,
    use_counts: IndexVec<Value, u32>,
    incoming: IndexVec<Block, u32>,
    block_ids: IndexVec<Block, u32>,
    block_positions: Vec<u32>,
    pending_edges: Vec<(u32, u32, u32, u32)>,
    edge_args: Vec<Value>,
    regs: Vec<VReg>,
    stack: Vec<Block>,
    arg_locs: Vec<ArgLoc>,
    moves: Vec<(Reg, VReg, RegClass)>,
    pending_pads: Vec<(u32, nanorust_ir::BlockCall)>,
    cleanup_targets: DenseBitSet<Block>,
    pub catch_pads: Vec<u32>,
    incoming_call: IndexVec<Block, Option<nanorust_ir::BlockCall>>,
    deferred: DenseBitSet<Value>,
    flag_conds: IndexVec<Value, Option<crate::regs::Cond>>,
    absorbed: DenseBitSet<IrInst>,
    has_fused: DenseBitSet<IrInst>,
    fused_slot: IndexVec<IrInst, u32>,
    fused_pool: Vec<Fused>,
    forward: IndexVec<Block, Block>,
    pub(crate) reachable: DenseBitSet<Block>,
    pinned: DenseBitSet<IrInst>,
    def_block: IndexVec<IrInst, u32>,
    held: DenseBitSet<Value>,
    held_used: DenseBitSet<Value>,
    held_insts: Vec<(Value, u32, u32)>,
}

fn reset<T: Clone>(buffer: &mut Vec<T>, len: usize, value: T) -> Vec<T> {
    let mut taken = std::mem::take(buffer);
    taken.clear();
    taken.resize(len, value);
    taken
}

fn emptied<T>(buffer: &mut Vec<T>) -> Vec<T> {
    let mut taken = std::mem::take(buffer);
    taken.clear();
    taken
}

fn reset_bits<T: Idx>(buffer: &mut DenseBitSet<T>, len: usize) -> DenseBitSet<T> {
    let mut taken = std::mem::take(buffer);
    taken.clear_to(len);
    taken
}

fn reset_indexed<I: Idx, T: Clone>(buffer: &mut IndexVec<I, T>, len: usize, value: T) -> IndexVec<I, T> {
    let mut taken = std::mem::take(buffer);
    taken.clear();
    taken.resize(len, value);
    taken
}

fn emptied_indexed<I: Idx, T>(buffer: &mut IndexVec<I, T>) -> IndexVec<I, T> {
    let mut taken = std::mem::take(buffer);
    taken.clear();
    taken
}

pub struct Lower<'a> {
    pub module: &'a Module,
    pub body: &'a Body,
    pub sig: &'a Signature,
    pub abi: Abi,
    pub func: MachFunction<MInst>,
    pub symbols: IndexVec<Sym, RelocTarget>,
    symbol_ids: SymbolIds,
    pub slots: Vec<(u32, u32)>,
    pub outgoing_bytes: u32,
    pub outgoing_align: u32,
    vals: IndexVec<Value, Option<Vals>>,
    pub(crate) use_counts: IndexVec<Value, u32>,
    incoming: IndexVec<Block, u32>,
    block_ids: IndexVec<Block, u32>,
    pub block_positions: Vec<u32>,
    pending_edges: Vec<(u32, u32, u32, u32)>,
    edge_args: Vec<Value>,
    regs: Vec<VReg>,
    stack: Vec<Block>,
    pub arg_locs: Vec<ArgLoc>,
    pub moves: Vec<(Reg, VReg, RegClass)>,
    pending_pads: Vec<(u32, nanorust_ir::BlockCall)>,
    cleanup_targets: DenseBitSet<Block>,
    pub has_landing_pads: bool,
    catch_pads: Vec<u32>,
    incoming_call: IndexVec<Block, Option<nanorust_ir::BlockCall>>,
    next_inst: Option<IrInst>,
    pub deferred: DenseBitSet<Value>,
    pub flag_conds: IndexVec<Value, Option<crate::regs::Cond>>,
    pub capture_flag: Option<VReg>,
    pub captured: Option<crate::regs::Cond>,
    pub block_insts: &'a [IrInst],
    pub inst_index: usize,
    pub has_calls: bool,
    pub tail_called: bool,
    pub stack_addr_escapes: bool,
    current_layout_index: u32,
    pub vector: bool,
    pub recent_compare: Option<(Value, crate::regs::Cond, usize)>,
    pub shared_flag: Option<(Value, crate::regs::Cond, u32)>,
    pub absorbed: DenseBitSet<IrInst>,
    has_fused: DenseBitSet<IrInst>,
    fused_slot: IndexVec<IrInst, u32>,
    fused_pool: Vec<Fused>,
    has_aliases: bool,
    forward: IndexVec<Block, Block>,
    pub(crate) reachable: DenseBitSet<Block>,
    pinned: DenseBitSet<IrInst>,
    def_block: IndexVec<IrInst, u32>,
    pub vector_param_fp: std::collections::BTreeMap<Value, VReg>,
    pub lse: bool,
    pub flag_add: Option<IrInst>,
    held: DenseBitSet<Value>,
    held_used: DenseBitSet<Value>,
    held_insts: Vec<(Value, u32, u32)>,
    held_loops: Vec<HeldLoop>,
}

impl<'a> Lower<'a> {
    #[inline(always)]
    pub fn resolve(&self, val: Value) -> Value {
        if self.has_aliases { self.body.resolve(val) } else { val }
    }

    #[inline(always)]
    pub fn fused_of(&self, inst: IrInst) -> Option<Fused> {
        if self.has_fused.contains(inst) {
            Some(self.fused_pool[self.fused_slot[inst] as usize])
        } else {
            None
        }
    }

    #[inline(always)]
    fn set_fused(&mut self, inst: &IrInst, fused: Fused) {
        self.has_fused.insert(*inst);
        self.fused_slot[*inst] = self.fused_pool.len() as u32;
        self.fused_pool.push(fused);
    }

    pub fn new(module: &'a Module, func: FuncId, abi: Abi, spare: &mut Scratch) -> Lowered<Lower<'a>> {
        let function = module.func(func);
        let Some(body) = function.body.as_ref() else {
            return unsupported("function without a body");
        };
        let mut vector = function
            .sig
            .params
            .iter()
            .chain(function.sig.returns.iter())
            .any(|param| param.ty == Type::V128);
        let mut has_aliases = false;
        for value in &body.values {
            if value.ty == Type::V128 {
                vector = true;
            }
            if matches!(value.def, ValueDef::Alias(_)) {
                has_aliases = true;
            }
        }
        for slot in &body.slots {
            if slot.align > FRAME_ALIGN_MAX_BYTES {
                return unsupported(format!("stack slot aligned to {} bytes", slot.align));
            }
        }
        let mut lower = Lower {
            module,
            body,
            sig: &function.sig,
            abi,
            func: {
                let mut func = std::mem::take(&mut spare.func);
                func.clear();
                func
            },
            symbols: emptied_indexed(&mut spare.symbols),
            symbol_ids: {
                let mut ids = std::mem::take(&mut spare.symbol_ids);
                ids.clear();
                ids
            },
            slots: emptied(&mut spare.slots),
            outgoing_bytes: 0,
            outgoing_align: 1,
            vals: reset_indexed(&mut spare.vals, body.values.len(), None),
            use_counts: reset_indexed(&mut spare.use_counts, body.values.len(), 0),
            incoming: reset_indexed(&mut spare.incoming, body.blocks.len(), 0),
            block_ids: reset_indexed(&mut spare.block_ids, body.blocks.len(), BLOCK_NONE),
            block_positions: reset(&mut spare.block_positions, body.layout.len(), BLOCK_NONE),
            pending_edges: emptied(&mut spare.pending_edges),
            edge_args: emptied(&mut spare.edge_args),
            regs: emptied(&mut spare.regs),
            stack: emptied(&mut spare.stack),
            arg_locs: emptied(&mut spare.arg_locs),
            moves: emptied(&mut spare.moves),
            pending_pads: emptied(&mut spare.pending_pads),
            cleanup_targets: reset_bits(&mut spare.cleanup_targets, body.blocks.len()),
            has_landing_pads: false,
            catch_pads: emptied(&mut spare.catch_pads),
            incoming_call: reset_indexed(&mut spare.incoming_call, body.blocks.len(), None),
            next_inst: None,
            deferred: reset_bits(&mut spare.deferred, body.values.len()),
            flag_conds: reset_indexed(&mut spare.flag_conds, body.values.len(), None),
            capture_flag: None,
            captured: None,
            block_insts: &[],
            inst_index: 0,
            has_calls: false,
            tail_called: false,
            stack_addr_escapes: false,
            current_layout_index: 0,
            vector,
            recent_compare: None,
            shared_flag: None,
            absorbed: reset_bits(&mut spare.absorbed, body.insts.len()),
            has_fused: reset_bits(&mut spare.has_fused, body.insts.len()),
            fused_slot: {
                let mut slots = std::mem::take(&mut spare.fused_slot);
                if slots.len() < body.insts.len() {
                    slots.resize(body.insts.len(), 0);
                }
                slots
            },
            fused_pool: emptied(&mut spare.fused_pool),
            has_aliases,
            forward: emptied_indexed(&mut spare.forward),
            reachable: reset_bits(&mut spare.reachable, body.blocks.len()),
            pinned: DenseBitSet::new_empty(0),
            def_block: IndexVec::new(),
            vector_param_fp: std::collections::BTreeMap::new(),
            lse: function.target_features & nanorust_ir::features::LSE != 0,
            flag_add: None,
            held: reset_bits(&mut spare.held, body.values.len()),
            held_used: reset_bits(&mut spare.held_used, body.values.len()),
            held_insts: emptied(&mut spare.held_insts),
            held_loops: Vec::new(),
        };
        lower.slots.extend(body.slots.iter().map(|slot| (slot.size, slot.align)));
        lower.forward.extend(body.blocks.indices());
        for (index, block) in body.layout.iter().enumerate() {
            lower.block_ids[*block] = index as u32;
        }
        let entry = body.layout[0];
        let trivial = |block: Block| -> Option<Block> {
            let data = &body.blocks[block];
            if block == entry || !data.params.is_empty() || data.insts.len() != 1 || data.catch {
                return None;
            }
            match body.insts[data.insts[0]] {
                InstData::Jump { dest } if body.block_call_args(dest).is_empty() && body.block_call(dest).block != block => {
                    Some(body.block_call(dest).block)
                }
                _ => None,
            }
        };
        for block in &body.layout {
            let mut target = *block;
            for _ in 0..body.blocks.len() {
                match trivial(target) {
                    Some(next) if next != *block => target = next,
                    _ => break,
                }
            }
            lower.forward[*block] = target;
        }
        let mut stack = std::mem::take(&mut lower.stack);
        stack.push(entry);
        lower.reachable.insert(entry);
        while let Some(block) = stack.pop() {
            if let Some(terminator) = body.terminator(block) {
                let (forward, reachable) = (&lower.forward, &mut lower.reachable);
                body.for_each_successor(terminator, |call| {
                    let target = forward[body.block_call(call).block];
                    if reachable.insert(target) {
                        stack.push(target);
                    }
                });
            }
        }
        lower.stack = stack;
        let has_slots = !body.slots.is_empty();
        let is_stack_addr = |val: Value| -> bool {
            let resolved = if has_aliases { body.resolve(val) } else { val };
            matches!(
                body.values[resolved].def,
                ValueDef::Result(def, 0) if matches!(body.insts[def], InstData::StackAddr { .. })
            )
        };
        for block in &body.layout {
            if !lower.reachable.contains(*block) {
                continue;
            }
            for inst in &body.blocks[*block].insts {
                let data = body.insts[*inst];
                body.for_each_arg(*inst, |value| {
                    let value = if has_aliases { body.resolve(value) } else { value };
                    lower.use_counts[value] += 1;
                });
                if has_slots && !lower.stack_addr_escapes {
                    match data {
                        InstData::Load { .. }
                        | InstData::AtomicLoad { .. }
                        | InstData::Memcpy { .. }
                        | InstData::Memmove { .. }
                        | InstData::Memset { .. } => {}
                        InstData::Store { args, .. } | InstData::AtomicStore { args, .. } => {
                            if is_stack_addr(args[0]) {
                                lower.stack_addr_escapes = true;
                            }
                        }
                        _ => {
                            body.for_each_arg(*inst, |value| {
                                if is_stack_addr(value) {
                                    lower.stack_addr_escapes = true;
                                }
                            });
                        }
                    }
                }
                if !lower.vector
                    && let InstData::Memcpy { args } | InstData::Memmove { args } | InstData::Memset { args } = data
                {
                    let resolved = if has_aliases { body.resolve(args[2]) } else { args[2] };
                    if matches!(body.values[resolved].def, ValueDef::Result(c, 0) if matches!(body.insts[c], InstData::Iconst { imm, .. } if inline_memop_uses_q(data, imm)))
                    {
                        lower.vector = true;
                    }
                }
            }
            if let Some(terminator) = body.terminator(*block) {
                let (forward, incoming, incoming_call) = (&lower.forward, &mut lower.incoming, &mut lower.incoming_call);
                body.for_each_successor(terminator, |call| {
                    let target = forward[body.block_call(call).block];
                    incoming[target] += 1;
                    incoming_call[target] = Some(call);
                });
                if let InstData::Invoke { cleanup, .. } = body.insts[terminator] {
                    let target = body.block_call(cleanup).block;
                    lower.cleanup_targets.insert(target);
                }
            }
        }
        let mut pinned = reset_bits(&mut spare.pinned, body.insts.len());
        let mut def_block = reset_indexed(&mut spare.def_block, body.insts.len(), u32::MAX);
        let planted_shared_add = nanorust_sim_core::armed(nanorust_sim_core::Canary::Aarch64AbsorbsSharedAdd);
        let mut vec_i64_params: std::collections::BTreeSet<Value> = std::collections::BTreeSet::new();
        if lower.sig.variadic.is_none()
            && lower
                .sig
                .params
                .iter()
                .any(|p| p.kind == nanorust_ir::ParamKind::Vector && p.ty == Type::I64)
        {
            let mut plocs = Vec::new();
            if classify_params_for(lower.abi, lower.sig.call_conv, &lower.sig.params, None, &mut plocs).is_ok() {
                let eparams = body.block_params(entry);
                for ((&param, pinfo), loc) in eparams.iter().zip(lower.sig.params.iter()).zip(plocs.iter()) {
                    if pinfo.ty == Type::I64 && matches!(loc, ArgLoc::Float(_)) {
                        vec_i64_params.insert(param);
                    }
                }
            }
        }
        let mut vec_i64_ret_indices: Vec<usize> = Vec::new();
        if lower
            .sig
            .returns
            .iter()
            .any(|r| r.kind == nanorust_ir::ParamKind::Vector && r.ty == Type::I64)
        {
            let mut rlocs = Vec::new();
            if classify_returns_for(lower.abi, &lower.sig.returns, &mut rlocs).is_ok() {
                for (idx, (rinfo, loc)) in lower.sig.returns.iter().zip(rlocs.iter()).enumerate() {
                    if rinfo.ty == Type::I64 && matches!(loc, ArgLoc::Float(_)) {
                        vec_i64_ret_indices.push(idx);
                    }
                }
            }
        }
        for block in &body.layout {
            if !lower.reachable.contains(*block) {
                continue;
            }
            let insts = &body.blocks[*block].insts;
            let mut pos = 0usize;
            while pos + 7 < insts.len() {
                let matched = match_wide_swap(&lower, body, lower.sig, entry, insts, pos);
                if let Some((count, a, off_a, b, off_b, bytes)) = matched {
                    lower.set_fused(&insts[pos], Fused::WideSwap { a, off_a, b, off_b, bytes });
                    for k in 1..count {
                        lower.absorbed.insert(insts[pos + k]);
                    }
                    lower.vector = true;
                    pos += count;
                    continue;
                }
                pos += 1;
            }
        }
        for block in &body.layout {
            if !lower.reachable.contains(*block) {
                continue;
            }
            let insts = &body.blocks[*block].insts;
            let mut pos = 0usize;
            while pos + 1 < insts.len() {
                let l0 = insts[pos];
                let l1 = insts[pos + 1];
                if !lower.absorbed.contains(l0)
                    && !lower.has_fused.contains(l0)
                    && !lower.absorbed.contains(l1)
                    && !lower.has_fused.contains(l1)
                    && let (
                        InstData::Load {
                            ty: t0,
                            offset: o0,
                            addr: a0,
                            flags: f0,
                        },
                        InstData::Load {
                            ty: t1,
                            offset: o1,
                            addr: a1,
                            flags: f1,
                        },
                    ) = (body.insts[l0], body.insts[l1])
                    && matches!(t0, Type::I64 | Type::Ptr)
                    && matches!(t1, Type::I64 | Type::Ptr)
                    && !f0.volatile
                    && !f1.volatile
                    && o0.checked_add(8) == Some(o1)
                    && lower.resolve(a0) == lower.resolve(a1)
                {
                    let v0 = lower.resolve(body.inst_results(l0)[0]);
                    let v1 = lower.resolve(body.inst_results(l1)[0]);
                    if lower.use_counts[v0] == 1 && lower.use_counts[v1] == 1 {
                        let scan_end = insts.len().min(pos + 66);
                        let mut matched_store = None;
                        let mut j = pos + 2;
                        while j + 1 < scan_end {
                            let s0 = insts[j];
                            let s1 = insts[j + 1];
                            if !lower.absorbed.contains(s0)
                                && !lower.has_fused.contains(s0)
                                && !lower.absorbed.contains(s1)
                                && !lower.has_fused.contains(s1)
                                && let (
                                    InstData::Store {
                                        offset: do0,
                                        args: sa0,
                                        flags: sf0,
                                    },
                                    InstData::Store {
                                        offset: do1,
                                        args: sa1,
                                        flags: sf1,
                                    },
                                ) = (body.insts[s0], body.insts[s1])
                                && !sf0.volatile
                                && !sf1.volatile
                                && do0.checked_add(8) == Some(do1)
                                && lower.resolve(sa0[0]) == v0
                                && lower.resolve(sa1[0]) == v1
                                && lower.resolve(sa0[1]) == lower.resolve(sa1[1])
                            {
                                matched_store = Some((s0, s1, sa0[1], do0));
                                break;
                            }
                            j += 1;
                        }
                        if let Some((s0, s1, da0, do0)) = matched_store {
                            lower.set_fused(&l0, Fused::WideCopyLoad { addr: a0, offset: o0 });
                            lower.absorbed.insert(l1);
                            lower.set_fused(
                                &s0,
                                Fused::WideCopyStore {
                                    val: v0,
                                    addr: da0,
                                    offset: do0,
                                },
                            );
                            lower.absorbed.insert(s1);
                            lower.vector = true;
                            pos += 2;
                            continue;
                        }
                    }
                }
                pos += 1;
            }
        }
        for block in &body.layout {
            if !lower.reachable.contains(*block) {
                continue;
            }
            let bid = block.index() as u32;
            for inst in &body.blocks[*block].insts {
                def_block[*inst] = bid;
                if lower.absorbed.contains(*inst) || lower.has_fused.contains(*inst) {
                    continue;
                }
                let (addr, offset, ty) = match body.insts[*inst] {
                    InstData::Load { ty, offset, addr, .. } => (addr, offset, ty),
                    InstData::Store { offset, args, .. } => (args[1], offset, lower.value_type(args[0])),
                    _ => continue,
                };
                if let Some(plan) = lower.index_plan(addr, i64::from(offset), ty) {
                    for absorbed_inst in plan.absorbed.into_iter().flatten() {
                        lower.absorbed.insert(absorbed_inst);
                    }
                    for val in [plan.base, plan.index] {
                        let resolved = if has_aliases { body.resolve(val) } else { val };
                        if let ValueDef::Result(def, _) = body.values[resolved].def {
                            pinned.insert(def);
                        }
                    }
                    continue;
                }
                if let Some(InstData::Binary {
                    op: op @ (nanorust_ir::BinaryOp::Iadd | nanorust_ir::BinaryOp::Isub),
                    ..
                }) = lower.defining(addr)
                {
                    let fold = if lower.use_count(addr) == 1 {
                        lower.offset_fold(addr, i64::from(offset))
                    } else {
                        None
                    };
                    if ((planted_shared_add && *op == nanorust_ir::BinaryOp::Iadd) || fold.is_some())
                        && let ValueDef::Result(add, 0) = body.values[if has_aliases { body.resolve(addr) } else { addr }].def
                    {
                        lower.absorbed.insert(add);
                        if let Some(OffsetFold::Base { base, .. }) = fold {
                            let resolved = if has_aliases { body.resolve(base) } else { base };
                            if let ValueDef::Result(def, _) = body.values[resolved].def {
                                pinned.insert(def);
                            }
                        }
                    }
                }
            }
        }
        let block_count = body.blocks.len();
        let mut layout_pos = vec![u32::MAX; block_count];
        let mut block_has_call = vec![false; block_count];
        let mut single_pred = vec![u32::MAX; block_count];
        let mut pred_multi = vec![false; block_count];
        for (lpos, &b) in body.layout.iter().enumerate() {
            layout_pos[b.index()] = lpos as u32;
            if !lower.reachable.contains(b) {
                continue;
            }
            for &inst in &body.blocks[b].insts {
                if matches!(
                    body.insts[inst],
                    InstData::Call { .. } | InstData::TailCall { .. } | InstData::Invoke { .. }
                ) {
                    block_has_call[b.index()] = true;
                }
            }
            body.for_each_successor_block(b, |succ| {
                let si = succ.index();
                if single_pred[si] == u32::MAX {
                    single_pred[si] = b.index() as u32;
                } else if single_pred[si] != b.index() as u32 {
                    pred_multi[si] = true;
                }
            });
        }
        for i in 0..block_count {
            if pred_multi[i] {
                single_pred[i] = u32::MAX;
            }
        }
        for block in &body.layout {
            if !lower.reachable.contains(*block) {
                continue;
            }
            let bid = block.index() as u32;
            for (pos, inst) in body.blocks[*block].insts.iter().enumerate() {
                if lower.absorbed.contains(*inst) {
                    continue;
                }
                let can_absorb = |lower: &Lower, val: Value| -> Option<IrInst> {
                    let resolved = if has_aliases { body.resolve(val) } else { val };
                    if lower.use_counts[resolved] != 1 {
                        return None;
                    }
                    let ValueDef::Result(prod, 0) = body.values[resolved].def else {
                        return None;
                    };
                    if def_block[prod] != bid || pinned.contains(prod) || lower.absorbed.contains(prod) || lower.has_fused.contains(prod) {
                        return None;
                    }
                    Some(prod)
                };
                if let InstData::Unary {
                    op: nanorust_ir::UnaryOp::Ineg,
                    arg,
                } = body.insts[*inst]
                {
                    let ty = lower.value_type(arg);
                    if matches!(ty, Type::I32 | Type::I64 | Type::Ptr)
                        && let Some(prod) = can_absorb(&lower, arg)
                        && let InstData::Binary {
                            op: nanorust_ir::BinaryOp::Imul,
                            args: margs,
                        } = body.insts[prod]
                    {
                        lower.absorbed.insert(prod);
                        lower.set_fused(inst, Fused::Mneg { a: margs[0], b: margs[1] });
                    }
                    continue;
                }
                if let InstData::Brif { cond, .. } = body.insts[*inst] {
                    if let Some(comb) = can_absorb(&lower, cond)
                        && let InstData::Binary {
                            op: op @ (nanorust_ir::BinaryOp::Bor | nanorust_ir::BinaryOp::Band),
                            args: bargs,
                        } = body.insts[comb]
                        && let Some(c1) = can_absorb(&lower, bargs[0])
                        && let Some(c2) = can_absorb(&lower, bargs[1])
                        && c1 != c2
                        && let (InstData::Icmp { cond: cc1, args: a1 }, InstData::Icmp { cond: cc2, args: a2 }) =
                            (body.insts[c1], body.insts[c2])
                        && matches!(lower.value_type(a1[0]), Type::I8 | Type::I16 | Type::I32 | Type::I64 | Type::Ptr)
                        && matches!(lower.value_type(a2[0]), Type::I8 | Type::I16 | Type::I32 | Type::I64 | Type::Ptr)
                        && !lower.is_absorbed_value(a1[0])
                        && !lower.is_absorbed_value(a1[1])
                        && !lower.is_absorbed_value(a2[0])
                        && !lower.is_absorbed_value(a2[1])
                    {
                        lower.absorbed.insert(comb);
                        lower.absorbed.insert(c1);
                        lower.absorbed.insert(c2);
                        for val in [a1[0], a1[1], a2[0], a2[1]] {
                            let resolved = if has_aliases { body.resolve(val) } else { val };
                            if let ValueDef::Result(def, _) = body.values[resolved].def {
                                pinned.insert(def);
                            }
                        }
                        lower.set_fused(
                            &comb,
                            Fused::CondCmp {
                                is_or: op == nanorust_ir::BinaryOp::Bor,
                                cc1,
                                a1,
                                cc2,
                                a2,
                            },
                        );
                    } else if let Some(band) = can_absorb(&lower, cond)
                        && let InstData::Binary {
                            op: nanorust_ir::BinaryOp::Band,
                            args: bargs,
                        } = body.insts[band]
                        && matches!(lower.value_type(bargs[0]), Type::I8 | Type::I16 | Type::I32 | Type::I64)
                    {
                        let mask = lower.value_type(bargs[0]).mask();
                        let test =
                            [(bargs[0], bargs[1]), (bargs[1], bargs[0])].into_iter().find_map(|(src, tested)| {
                                if lower.is_absorbed_value(src) {
                                    return None;
                                }
                                if let Some(imm) = lower.const_of(tested) {
                                    let bits = (imm & mask) as u64;
                                    return bits.is_power_of_two().then_some((src, None, bits.trailing_zeros() as u8));
                                }
                                let shl = can_absorb(&lower, tested)?;
                                let InstData::Binary {
                                    op: nanorust_ir::BinaryOp::Ishl,
                                    args: sargs,
                                } = body.insts[shl]
                                else {
                                    return None;
                                };
                                (lower.const_of(sargs[0]).is_some_and(|one| one & mask == 1) && !lower.is_absorbed_value(sargs[1]))
                                    .then_some((src, Some((shl, sargs[1])), 0))
                            });
                        if let Some((src, shift, bit)) = test {
                            lower.absorbed.insert(band);
                            if let Some((shl, _)) = shift {
                                lower.absorbed.insert(shl);
                            }
                            let amount = shift.map(|(_, amount)| amount);
                            for val in std::iter::once(src).chain(amount) {
                                let resolved = if has_aliases { body.resolve(val) } else { val };
                                if let ValueDef::Result(def, _) = body.values[resolved].def {
                                    pinned.insert(def);
                                }
                            }
                            lower.set_fused(&band, Fused::BitTest { src, amount, bit });
                        }
                    }
                    continue;
                }
                if let InstData::Cast {
                    op: nanorust_ir::CastOp::Trunc,
                    arg,
                    ..
                } = body.insts[*inst]
                {
                    if lower.value_type(arg) == Type::I128
                        && let Some(prod) = can_absorb(&lower, arg)
                        && let InstData::Binary {
                            op:
                                op @ (nanorust_ir::BinaryOp::Ushr
                                | nanorust_ir::BinaryOp::Sshr
                                | nanorust_ir::BinaryOp::Rotr
                                | nanorust_ir::BinaryOp::Rotl),
                            args: sargs,
                        } = body.insts[prod]
                        && let Some(imm) = lower.const_of(sargs[1])
                    {
                        lower.absorbed.insert(prod);
                        lower.set_fused(
                            inst,
                            Fused::WideShiftTrunc {
                                op,
                                src: sargs[0],
                                amount: (imm & 127) as u8,
                            },
                        );
                    }
                    continue;
                }
                if let InstData::Select { args } = body.insts[*inst] {
                    let ty = lower.value_type(args[1]);
                    if matches!(ty, Type::I32 | Type::I64 | Type::Ptr) {
                        let match_csel = |lower: &Lower, cand: Value, other: Value, invert: bool| -> Option<(IrInst, Fused)> {
                            let prod = can_absorb(lower, cand)?;
                            match body.insts[prod] {
                                InstData::Unary {
                                    op: nanorust_ir::UnaryOp::Ineg,
                                    arg,
                                } => Some((
                                    prod,
                                    Fused::CondSelOp {
                                        op: crate::inst::CselOp::Csneg,
                                        cond: args[0],
                                        rn: other,
                                        rm: arg,
                                        invert,
                                    },
                                )),
                                InstData::Unary {
                                    op: nanorust_ir::UnaryOp::Bnot,
                                    arg,
                                } => Some((
                                    prod,
                                    Fused::CondSelOp {
                                        op: crate::inst::CselOp::Csinv,
                                        cond: args[0],
                                        rn: other,
                                        rm: arg,
                                        invert,
                                    },
                                )),
                                InstData::Binary {
                                    op: nanorust_ir::BinaryOp::Iadd,
                                    args: add_args,
                                } => {
                                    let base = if lower.const_of(add_args[1]).is_some_and(|imm| imm & ty.mask() == 1) {
                                        Some(add_args[0])
                                    } else if lower.const_of(add_args[0]).is_some_and(|imm| imm & ty.mask() == 1) {
                                        Some(add_args[1])
                                    } else {
                                        None
                                    }?;
                                    Some((
                                        prod,
                                        Fused::CondSelOp {
                                            op: crate::inst::CselOp::Csinc,
                                            cond: args[0],
                                            rn: other,
                                            rm: base,
                                            invert,
                                        },
                                    ))
                                }
                                InstData::Binary {
                                    op: nanorust_ir::BinaryOp::Isub,
                                    args: [a, b],
                                } if lower.const_of(b).is_some_and(|imm| imm & ty.mask() == ty.mask()) => Some((
                                    prod,
                                    Fused::CondSelOp {
                                        op: crate::inst::CselOp::Csinc,
                                        cond: args[0],
                                        rn: other,
                                        rm: a,
                                        invert,
                                    },
                                )),
                                InstData::Binary {
                                    op: nanorust_ir::BinaryOp::Isub,
                                    args: [a, b],
                                } if lower.const_of(a).is_some_and(|imm| imm & ty.mask() == 0) => Some((
                                    prod,
                                    Fused::CondSelOp {
                                        op: crate::inst::CselOp::Csneg,
                                        cond: args[0],
                                        rn: other,
                                        rm: b,
                                        invert,
                                    },
                                )),
                                InstData::Binary {
                                    op: nanorust_ir::BinaryOp::Bxor,
                                    args: [a, b],
                                } => {
                                    let base = if lower.const_of(b).is_some_and(|imm| imm & ty.mask() == ty.mask()) {
                                        Some(a)
                                    } else if lower.const_of(a).is_some_and(|imm| imm & ty.mask() == ty.mask()) {
                                        Some(b)
                                    } else {
                                        None
                                    }?;
                                    Some((
                                        prod,
                                        Fused::CondSelOp {
                                            op: crate::inst::CselOp::Csinv,
                                            cond: args[0],
                                            rn: other,
                                            rm: base,
                                            invert,
                                        },
                                    ))
                                }
                                _ => None,
                            }
                        };
                        if let Some((prod, fused)) =
                            match_csel(&lower, args[2], args[1], false).or_else(|| match_csel(&lower, args[1], args[2], true))
                        {
                            lower.absorbed.insert(prod);
                            lower.set_fused(inst, fused);
                        }
                    }
                    if let Some(comb) = can_absorb(&lower, args[0])
                        && let InstData::Binary {
                            op: op @ (nanorust_ir::BinaryOp::Bor | nanorust_ir::BinaryOp::Band),
                            args: bargs,
                        } = body.insts[comb]
                        && let Some(c1) = can_absorb(&lower, bargs[0])
                        && let Some(c2) = can_absorb(&lower, bargs[1])
                        && c1 != c2
                        && let (InstData::Icmp { cond: cc1, args: a1 }, InstData::Icmp { cond: cc2, args: a2 }) =
                            (body.insts[c1], body.insts[c2])
                        && matches!(lower.value_type(a1[0]), Type::I8 | Type::I16 | Type::I32 | Type::I64 | Type::Ptr)
                        && matches!(lower.value_type(a2[0]), Type::I8 | Type::I16 | Type::I32 | Type::I64 | Type::Ptr)
                        && !lower.is_absorbed_value(a1[0])
                        && !lower.is_absorbed_value(a1[1])
                        && !lower.is_absorbed_value(a2[0])
                        && !lower.is_absorbed_value(a2[1])
                    {
                        lower.absorbed.insert(comb);
                        lower.absorbed.insert(c1);
                        lower.absorbed.insert(c2);
                        for val in [a1[0], a1[1], a2[0], a2[1]] {
                            let resolved = if has_aliases { body.resolve(val) } else { val };
                            if let ValueDef::Result(def, _) = body.values[resolved].def {
                                pinned.insert(def);
                            }
                        }
                        lower.set_fused(
                            &comb,
                            Fused::CondCmp {
                                is_or: op == nanorust_ir::BinaryOp::Bor,
                                cc1,
                                a1,
                                cc2,
                                a2,
                            },
                        );
                    }
                    continue;
                }
                if let InstData::Icmp { cond: cc, args } = body.insts[*inst]
                    && matches!(cc, nanorust_ir::IntCC::Eq | nanorust_ir::IntCC::Ne)
                {
                    let cmp_ty = lower.value_type(args[0]);
                    if cmp_ty.is_int() && cmp_ty != Type::I128 {
                        let mask_all = cmp_ty.mask();
                        let res_val = body.resolve(body.inst_results(*inst)[0]);
                        let insts = &body.blocks[*block].insts;
                        let feeds_brif = pos + 1 < insts.len()
                            && lower.use_counts[res_val] == 1
                            && matches!(body.insts[insts[pos + 1]], InstData::Brif { cond, .. } if body.resolve(cond) == res_val);
                        let other_zero = if lower.const_of(args[1]).is_some_and(|imm| imm & mask_all == 0) {
                            Some(args[0])
                        } else if lower.const_of(args[0]).is_some_and(|imm| imm & mask_all == 0) {
                            Some(args[1])
                        } else {
                            None
                        };
                        let mut absorbed_band = false;
                        if let Some(other) = other_zero
                            && let Some(prod) = can_absorb(&lower, other)
                            && let InstData::Binary {
                                op: nanorust_ir::BinaryOp::Band,
                                args: bargs,
                            } = body.insts[prod]
                            && lower.value_type(bargs[0]) == cmp_ty
                        {
                            let is_pow2_bit = [(bargs[0], bargs[1]), (bargs[1], bargs[0])].into_iter().any(|(_, c)| {
                                lower.const_of(c).is_some_and(|imm| {
                                    let mask = (imm & mask_all) as u64;
                                    mask.is_power_of_two() && mask.trailing_zeros() < cmp_ty.bits()
                                })
                            });
                            if (feeds_brif && is_pow2_bit) || matches!(cmp_ty, Type::I32 | Type::I64 | Type::Ptr) {
                                lower.absorbed.insert(prod);
                                absorbed_band = true;
                            }
                        }
                        if !absorbed_band && feeds_brif {
                            for (val, c) in [(args[0], args[1]), (args[1], args[0])] {
                                let Some(imm) = lower.const_of(c) else { continue };
                                let mask = (imm & mask_all) as u64;
                                if !mask.is_power_of_two() || mask.trailing_zeros() >= cmp_ty.bits() {
                                    continue;
                                }
                                let Some(prod) = can_absorb(&lower, val) else { continue };
                                let InstData::Binary {
                                    op: nanorust_ir::BinaryOp::Band,
                                    args: bargs,
                                } = body.insts[prod]
                                else {
                                    continue;
                                };
                                if lower.value_type(bargs[0]) != cmp_ty {
                                    continue;
                                }
                                let same_mask = [(bargs[0], bargs[1]), (bargs[1], bargs[0])]
                                    .into_iter()
                                    .any(|(_, bc)| lower.const_of(bc).is_some_and(|bimm| (bimm & mask_all) as u64 == mask));
                                if same_mask {
                                    lower.absorbed.insert(prod);
                                    break;
                                }
                            }
                        }
                    }
                    continue;
                }
                if let InstData::InsertLane { lanes, lane, args } = body.insts[*inst] {
                    let resolve_val = |v: Value| if has_aliases { body.resolve(v) } else { v };
                    let extract_of = |lower: &Lower, v: Value| -> Option<(IrInst, Value, u8)> {
                        let rv = resolve_val(v);
                        let ValueDef::Result(prod, 0) = body.values[rv].def else {
                            return None;
                        };
                        if lower.absorbed.contains(prod) || lower.has_fused.contains(prod) {
                            return None;
                        }
                        if let InstData::ExtractLane {
                            lanes: elanes,
                            lane: idx,
                            arg: vec,
                        } = body.insts[prod]
                            && elanes == lanes
                            && !lower.is_absorbed_value(vec)
                        {
                            Some((prod, vec, idx))
                        } else {
                            None
                        }
                    };
                    if matches!(lanes, nanorust_ir::Lanes::I64x2 | nanorust_ir::Lanes::F64x2) && lane <= 1 {
                        let base_resolved = resolve_val(args[0]);
                        let base_src = if let ValueDef::Result(base_inst, 0) = body.values[base_resolved].def
                            && !lower.absorbed.contains(base_inst)
                        {
                            if !lower.has_fused.contains(base_inst) {
                                let other_val = match body.insts[base_inst] {
                                    InstData::Splat {
                                        lanes: splat_lanes,
                                        arg: other,
                                    } if splat_lanes == lanes => Some(other),
                                    InstData::InsertLane {
                                        lanes: prev_lanes,
                                        lane: prev_lane,
                                        args: prev_args,
                                    } if prev_lanes == lanes && prev_lane == 1 - lane => Some(prev_args[1]),
                                    _ => None,
                                };
                                other_val
                                    .and_then(|ov| extract_of(&lower, ov).map(|(einst, vec, idx)| (base_inst, Some((ov, einst)), vec, idx)))
                            } else if let InstData::InsertLane {
                                lanes: prev_lanes,
                                lane: prev_lane,
                                ..
                            } = body.insts[base_inst]
                                && prev_lanes == lanes
                                && prev_lane == 1 - lane
                            {
                                match lower.fused_of(base_inst) {
                                    Some(Fused::InsertLaneFromVec { src, src_lane, .. }) if !lower.is_absorbed_value(src) => {
                                        Some((base_inst, None, src, src_lane))
                                    }
                                    Some(Fused::CopyVec { src }) if !lower.is_absorbed_value(src) => Some((base_inst, None, src, 1 - lane)),
                                    _ => None,
                                }
                            } else {
                                None
                            }
                        } else {
                            None
                        };
                        if let Some((base_inst, other_ext, other_vec, other_lane)) = base_src
                            && let Some((cur_inst, cur_vec, cur_lane)) = extract_of(&lower, args[1])
                        {
                            let can_absorb_base =
                                lower.use_counts[base_resolved] == 1 && !pinned.contains(base_inst) && !lower.absorbed.contains(base_inst);
                            if can_absorb_base {
                                lower.absorbed.insert(base_inst);
                            }
                            let cur_res = resolve_val(args[1]);
                            lower.use_counts[cur_res] = lower.use_counts[cur_res].saturating_sub(1);
                            if let Some((other_val, other_inst)) = other_ext
                                && can_absorb_base
                            {
                                let other_res = resolve_val(other_val);
                                lower.use_counts[other_res] = lower.use_counts[other_res].saturating_sub(1);
                                if lower.use_counts[other_res] == 0 && !pinned.contains(other_inst) {
                                    lower.absorbed.insert(other_inst);
                                }
                            }
                            if lower.use_counts[cur_res] == 0 && !pinned.contains(cur_inst) {
                                lower.absorbed.insert(cur_inst);
                            }
                            let ((lo_vec, lo_lane), (hi_vec, hi_lane)) = if lane == 1 {
                                ((other_vec, other_lane), (cur_vec, cur_lane))
                            } else {
                                ((cur_vec, cur_lane), (other_vec, other_lane))
                            };
                            for vec in [lo_vec, hi_vec] {
                                let rv = resolve_val(vec);
                                if let ValueDef::Result(vdef, _) = body.values[rv].def {
                                    pinned.insert(vdef);
                                }
                            }
                            if resolve_val(lo_vec) == resolve_val(hi_vec) && lo_lane == 0 && hi_lane == 1 {
                                lower.set_fused(inst, Fused::CopyVec { src: lo_vec });
                            } else {
                                lower.set_fused(
                                    inst,
                                    Fused::CombineLanes64 {
                                        lo_vec,
                                        lo_lane,
                                        hi_vec,
                                        hi_lane,
                                    },
                                );
                            }
                            lower.vector = true;
                            continue;
                        }
                    }
                    if lanes == nanorust_ir::Lanes::I64x2
                        && lane == 1
                        && let Some(splat_inst) = can_absorb(&lower, args[0])
                        && let InstData::Splat {
                            lanes: nanorust_ir::Lanes::I64x2,
                            arg: src,
                        } = body.insts[splat_inst]
                    {
                        let resolved_src = resolve_val(src);
                        let load_of = |lower: &Lower, resolved: Value| -> Option<(IrInst, Value, i32)> {
                            if lower.use_counts[resolved] != 1 {
                                return None;
                            }
                            let ValueDef::Result(load_inst, 0) = body.values[resolved].def else {
                                return None;
                            };
                            let lbid = def_block[load_inst];
                            let block_ok = lbid == bid
                                || (single_pred[bid as usize] == lbid
                                    && layout_pos[lbid as usize] < layout_pos[bid as usize]
                                    && !block_has_call[lbid as usize]);
                            if !block_ok
                                || pinned.contains(load_inst)
                                || lower.absorbed.contains(load_inst)
                                || lower.has_fused.contains(load_inst)
                            {
                                return None;
                            }
                            if let InstData::Load {
                                ty: Type::I64,
                                offset,
                                addr,
                                flags,
                            } = body.insts[load_inst]
                                && !flags.volatile
                            {
                                Some((load_inst, addr, offset))
                            } else {
                                None
                            }
                        };
                        if lower.const_of(args[1]) == Some(0) {
                            let fused_load = if let Some((load_inst, addr, offset)) = load_of(&lower, resolved_src) {
                                lower.absorbed.insert(splat_inst);
                                lower.set_fused(&load_inst, Fused::LoadDZeroHi { addr, offset });
                                lower.set_fused(inst, Fused::CopyVec { src });
                                lower.vector = true;
                                true
                            } else {
                                false
                            };
                            if !fused_load && !lower.is_absorbed_value(src) {
                                lower.absorbed.insert(splat_inst);
                                lower.set_fused(inst, Fused::GprToLowZeroHi { src });
                                if vec_i64_params.contains(&resolved_src) {
                                    lower.use_counts[resolved_src] = lower.use_counts[resolved_src].saturating_sub(1);
                                }
                                lower.vector = true;
                            }
                            continue;
                        }
                        let resolved_hi = resolve_val(args[1]);
                        if vec_i64_params.contains(&resolved_src) && vec_i64_params.contains(&resolved_hi) {
                            lower.absorbed.insert(splat_inst);
                            lower.use_counts[resolved_src] = lower.use_counts[resolved_src].saturating_sub(1);
                            lower.use_counts[resolved_hi] = lower.use_counts[resolved_hi].saturating_sub(1);
                            lower.set_fused(
                                inst,
                                Fused::CombineParams64 {
                                    lo: resolved_src,
                                    hi: resolved_hi,
                                },
                            );
                            lower.vector = true;
                            continue;
                        }
                        if resolved_src != resolved_hi
                            && let Some((lo_load, lo_addr, lo_off)) = load_of(&lower, resolved_src)
                            && let Some((hi_load, hi_addr, hi_off)) = load_of(&lower, resolved_hi)
                        {
                            lower.absorbed.insert(splat_inst);
                            lower.set_fused(
                                &lo_load,
                                Fused::LoadDZeroHi {
                                    addr: lo_addr,
                                    offset: lo_off,
                                },
                            );
                            lower.set_fused(
                                &hi_load,
                                Fused::LoadDZeroHi {
                                    addr: hi_addr,
                                    offset: hi_off,
                                },
                            );
                            lower.set_fused(
                                inst,
                                Fused::CombineLanes64 {
                                    lo_vec: src,
                                    lo_lane: 0,
                                    hi_vec: args[1],
                                    hi_lane: 0,
                                },
                            );
                            lower.vector = true;
                            continue;
                        }
                    }
                    if !lower.is_absorbed_value(args[0])
                        && let Some((ext_inst, src_vec, src_lane)) = extract_of(&lower, args[1])
                    {
                        let ext_res = resolve_val(args[1]);
                        lower.use_counts[ext_res] = lower.use_counts[ext_res].saturating_sub(1);
                        if lower.use_counts[ext_res] == 0 && !pinned.contains(ext_inst) {
                            lower.absorbed.insert(ext_inst);
                        }
                        for vec in [args[0], src_vec] {
                            let rv = resolve_val(vec);
                            if let ValueDef::Result(vdef, _) = body.values[rv].def {
                                pinned.insert(vdef);
                            }
                        }
                        if resolve_val(args[0]) == resolve_val(src_vec) && src_lane == lane {
                            lower.set_fused(inst, Fused::CopyVec { src: args[0] });
                        } else {
                            lower.set_fused(
                                inst,
                                Fused::InsertLaneFromVec {
                                    base: args[0],
                                    src: src_vec,
                                    src_lane,
                                },
                            );
                        }
                        lower.vector = true;
                    }
                    continue;
                }
                if let InstData::Return { args: ret_args } = body.insts[*inst] {
                    if !vec_i64_ret_indices.is_empty() {
                        let list = body.list(ret_args);
                        for &idx in &vec_i64_ret_indices {
                            if let Some(&rval) = list.get(idx) {
                                let resolved = lower.resolve(rval);
                                if vec_i64_params.contains(&resolved) {
                                    lower.use_counts[resolved] = lower.use_counts[resolved].saturating_sub(1);
                                } else if let Some(prod) = can_absorb(&lower, rval)
                                    && let InstData::ExtractLane {
                                        lanes: nanorust_ir::Lanes::I64x2,
                                        arg: vec,
                                        ..
                                    } = body.insts[prod]
                                    && !lower.is_absorbed_value(vec)
                                {
                                    lower.absorbed.insert(prod);
                                }
                            }
                        }
                    }
                    continue;
                }
                if let InstData::Unary {
                    op: nanorust_ir::UnaryOp::Popcnt,
                    arg: pop_arg,
                } = body.insts[*inst]
                    && body.value_type(pop_arg) == Type::I32
                {
                    let mut cur_val = lower.resolve(pop_arg);
                    let mut invert = false;
                    let mut bnot_inst = None;
                    if let Some(bn) = can_absorb(&lower, cur_val)
                        && let InstData::Unary {
                            op: nanorust_ir::UnaryOp::Bnot,
                            arg: inner,
                        } = body.insts[bn]
                    {
                        invert = true;
                        bnot_inst = Some(bn);
                        cur_val = lower.resolve(inner);
                    }
                    if let ValueDef::Result(bor_inst, 0) = body.values[cur_val].def
                        && lower.use_counts[cur_val] == 1
                        && !pinned.contains(bor_inst)
                        && !lower.absorbed.contains(bor_inst)
                        && let InstData::Binary {
                            op: BinaryOp::Bor,
                            args: bor_args,
                        } = body.insts[bor_inst]
                    {
                        let match_mm = |v: Value| -> Option<(IrInst, Value)> {
                            let mm_inst = can_absorb(&lower, v)?;
                            let InstData::Movemask {
                                lanes: nanorust_ir::Lanes::I8x16,
                                arg,
                            } = body.insts[mm_inst]
                            else {
                                return None;
                            };
                            Some((mm_inst, arg))
                        };
                        let match_mm_pair = |lo_v: Value, hi_sh_v: Value| -> Option<(IrInst, Option<IrInst>, IrInst, Value, Value)> {
                            let (mm0_inst, c0) = match_mm(lo_v)?;
                            let sh_inst = can_absorb(&lower, hi_sh_v)?;
                            let InstData::Binary {
                                op: BinaryOp::Ishl,
                                args: sh_args,
                            } = body.insts[sh_inst]
                            else {
                                return None;
                            };
                            if lower.const_of(sh_args[1]) != Some(16) {
                                return None;
                            }
                            let (mm1_inst, c1) = match_mm(sh_args[0])?;
                            Some((mm0_inst, Some(sh_inst), mm1_inst, c0, c1))
                        };
                        fn is_byte_mask_vec(body: &Body, v: Value, depth: u8) -> bool {
                            if depth == 0 {
                                return false;
                            }
                            let rv = body.resolve(v);
                            let ValueDef::Result(prod, 0) = body.values[rv].def else {
                                return false;
                            };
                            match body.insts[prod] {
                                InstData::Vector {
                                    op: nanorust_ir::VectorOp::CmpEq | nanorust_ir::VectorOp::CmpGtS,
                                    lanes: nanorust_ir::Lanes::I8x16,
                                    ..
                                } => true,
                                InstData::Vector {
                                    op: nanorust_ir::VectorOp::Or | nanorust_ir::VectorOp::And | nanorust_ir::VectorOp::Xor,
                                    lanes: nanorust_ir::Lanes::I8x16,
                                    args,
                                } => is_byte_mask_vec(body, args[0], depth - 1) && is_byte_mask_vec(body, args[1], depth - 1),
                                _ => false,
                            }
                        }
                        let matched = if let Some(Fused::LogicShifted {
                            op: LogicOp::Orr,
                            lhs,
                            rhs,
                            shift: Shift::Lsl,
                            amount: 16,
                        }) = lower.fused_of(bor_inst)
                        {
                            match (match_mm(lhs), match_mm(rhs)) {
                                (Some((mm0_inst, c0)), Some((mm1_inst, c1))) => Some((mm0_inst, None, mm1_inst, c0, c1)),
                                _ => None,
                            }
                        } else if !lower.has_fused.contains(bor_inst) {
                            match_mm_pair(bor_args[0], bor_args[1]).or_else(|| match_mm_pair(bor_args[1], bor_args[0]))
                        } else {
                            None
                        };
                        if let Some((mm0_inst, sh_inst, mm1_inst, c0, c1)) = matched
                            && is_byte_mask_vec(body, c0, 6)
                            && is_byte_mask_vec(body, c1, 6)
                        {
                            if let Some(bn) = bnot_inst {
                                lower.absorbed.insert(bn);
                            }
                            lower.has_fused.remove(bor_inst);
                            lower.absorbed.insert(bor_inst);
                            lower.absorbed.insert(mm0_inst);
                            if let Some(sh) = sh_inst {
                                lower.absorbed.insert(sh);
                            }
                            lower.absorbed.insert(mm1_inst);
                            lower.set_fused(inst, Fused::PopcntMovemaskPair { c0, c1, invert });
                            lower.vector = true;
                            continue;
                        }
                    }
                }
                if let InstData::Shuffle { args: sargs, mask } = body.insts[*inst] {
                    let bytes = body.shuffles[mask as usize];
                    let is_zero_vec = |val: Value| -> bool {
                        let rv = lower.resolve(val);
                        let ValueDef::Result(prod, 0) = body.values[rv].def else {
                            return false;
                        };
                        match body.insts[prod] {
                            InstData::Splat { arg, .. } => lower.const_of(arg) == Some(0),
                            InstData::Iconst { ty: Type::V128, imm: 0 } => true,
                            _ => false,
                        }
                    };
                    let match_widen = |b: &[u8; 16], base: u8, zero_lo: u8, zero_hi: u8| -> Option<crate::neon::Arr> {
                        if (0..8).all(|i| b[2 * i] == base + i as u8 && b[2 * i + 1] >= zero_lo && b[2 * i + 1] < zero_hi) {
                            return Some(crate::neon::Arr::B8);
                        }
                        if (0..4).all(|i| {
                            b[4 * i] == base + (2 * i) as u8
                                && b[4 * i + 1] == base + (2 * i + 1) as u8
                                && b[4 * i + 2] >= zero_lo
                                && b[4 * i + 2] < zero_hi
                                && b[4 * i + 3] >= zero_lo
                                && b[4 * i + 3] < zero_hi
                        }) {
                            return Some(crate::neon::Arr::H4);
                        }
                        if (0..2).all(|i| {
                            (0..4).all(|j| b[8 * i + j] == base + (4 * i + j) as u8)
                                && (4..8).all(|j| b[8 * i + j] >= zero_lo && b[8 * i + j] < zero_hi)
                        }) {
                            return Some(crate::neon::Arr::S2);
                        }
                        None
                    };
                    let widen_match = if is_zero_vec(sargs[1]) {
                        match_widen(&bytes, 0, 16, 32).map(|arr| (sargs[0], sargs[1], arr))
                    } else if is_zero_vec(sargs[0]) {
                        match_widen(&bytes, 16, 0, 16).map(|arr| (sargs[1], sargs[0], arr))
                    } else {
                        None
                    };
                    if let Some((src_vec, zero_vec, arr)) = widen_match
                        && !lower.is_absorbed_value(src_vec)
                    {
                        let mut actual_src = src_vec;
                        let rsrc = lower.resolve(src_vec);
                        if lower.use_counts[rsrc] == 1
                            && let ValueDef::Result(prod, 0) = body.values[rsrc].def
                            && def_block[prod] == bid
                            && !pinned.contains(prod)
                            && !lower.absorbed.contains(prod)
                            && let Some(Fused::GprToLowZeroHi { src: param }) = lower.fused_of(prod)
                            && vec_i64_params.contains(&lower.resolve(param))
                        {
                            lower.absorbed.insert(prod);
                            actual_src = param;
                        }
                        if let Some(zprod) = can_absorb(&lower, zero_vec) {
                            lower.absorbed.insert(zprod);
                        }
                        lower.set_fused(inst, Fused::WidenZero { src: actual_src, arr });
                        lower.vector = true;
                        continue;
                    }
                    let shuf_res = body.inst_results(*inst)[0];
                    if lower.use_counts[shuf_res] == 1 {
                        let used_low64_only = body.blocks[*block].insts.iter().any(|&u| match body.insts[u] {
                            InstData::ExtractLane {
                                lanes: nanorust_ir::Lanes::I64x2,
                                lane: 0,
                                arg,
                            } => lower.resolve(arg) == shuf_res,
                            _ => false,
                        });
                        if used_low64_only && lower.resolve(sargs[0]) == lower.resolve(sargs[1]) {
                            let shrn_arr = if bytes[0..8] == [0, 2, 4, 6, 8, 10, 12, 14] {
                                Some((crate::neon::Arr::B8, nanorust_ir::Lanes::I16x8, 8u8))
                            } else if bytes[0..8] == [0, 1, 4, 5, 8, 9, 12, 13] {
                                Some((crate::neon::Arr::H4, nanorust_ir::Lanes::I32x4, 16u8))
                            } else if bytes[0..8] == [0, 1, 2, 3, 8, 9, 10, 11] {
                                Some((crate::neon::Arr::S2, nanorust_ir::Lanes::I64x2, 32u8))
                            } else {
                                None
                            };
                            let sh_src = lower.resolve(sargs[0]);
                            let sh_prod = if lower.use_counts[sh_src] == 2
                                && let ValueDef::Result(prod, 0) = body.values[sh_src].def
                                && def_block[prod] == bid
                                && !pinned.contains(prod)
                                && !lower.absorbed.contains(prod)
                                && !lower.has_fused.contains(prod)
                            {
                                Some(prod)
                            } else {
                                None
                            };
                            if let Some((arr, expect_lanes, max_shift)) = shrn_arr
                                && let Some(prod) = sh_prod
                                && let InstData::VectorShift {
                                    op: nanorust_ir::VectorShiftOp::ShrU | nanorust_ir::VectorShiftOp::ShrS,
                                    lanes: slanes,
                                    args: vsargs,
                                } = body.insts[prod]
                                && slanes == expect_lanes
                                && let Some(amt) = lower.const_of(vsargs[1])
                                && amt >= 1
                                && amt <= u128::from(max_shift)
                                && !lower.is_absorbed_value(vsargs[0])
                            {
                                lower.absorbed.insert(prod);
                                lower.set_fused(
                                    inst,
                                    Fused::Shrn {
                                        src: vsargs[0],
                                        arr,
                                        amount: amt as u8,
                                    },
                                );
                                lower.vector = true;
                                continue;
                            }
                        }
                    }
                    continue;
                }
                if let InstData::Vector {
                    op: vop,
                    lanes: vlanes,
                    args: vargs,
                } = body.insts[*inst]
                {
                    let absorb_fused = |lower: &Lower, val: Value| -> Option<IrInst> {
                        let rv = lower.resolve(val);
                        if lower.use_counts[rv] != 1 {
                            return None;
                        }
                        let ValueDef::Result(prod, 0) = body.values[rv].def else {
                            return None;
                        };
                        if def_block[prod] != bid || pinned.contains(prod) || lower.absorbed.contains(prod) {
                            return None;
                        }
                        Some(prod)
                    };
                    if vop == nanorust_ir::VectorOp::Mul {
                        let expect_arr = match vlanes {
                            nanorust_ir::Lanes::I16x8 => Some(crate::neon::Arr::B8),
                            nanorust_ir::Lanes::I32x4 => Some(crate::neon::Arr::H4),
                            nanorust_ir::Lanes::I64x2 => Some(crate::neon::Arr::S2),
                            _ => None,
                        };
                        if let Some(arr) = expect_arr
                            && let Some(p0) = absorb_fused(&lower, vargs[0])
                            && let Some(p1) = absorb_fused(&lower, vargs[1])
                            && p0 != p1
                            && let Some(Fused::WidenZero { src: a_src, arr: a_arr }) = lower.fused_of(p0)
                            && let Some(Fused::WidenZero { src: b_src, arr: b_arr }) = lower.fused_of(p1)
                            && a_arr == arr
                            && b_arr == arr
                        {
                            lower.absorbed.insert(p0);
                            lower.absorbed.insert(p1);
                            lower.set_fused(inst, Fused::Umull { a: a_src, b: b_src, arr });
                            lower.vector = true;
                            continue;
                        }
                    }
                    if vop == nanorust_ir::VectorOp::Add
                        && matches!(
                            vlanes,
                            nanorust_ir::Lanes::I16x8 | nanorust_ir::Lanes::I32x4 | nanorust_ir::Lanes::I64x2
                        )
                    {
                        for (mul_arg, acc_arg) in [(vargs[0], vargs[1]), (vargs[1], vargs[0])] {
                            if !lower.is_absorbed_value(acc_arg)
                                && let Some(mp) = absorb_fused(&lower, mul_arg)
                                && let Some(Fused::Umull { a, b, arr }) = lower.fused_of(mp)
                            {
                                lower.absorbed.insert(mp);
                                lower.set_fused(inst, Fused::Umlal { acc: acc_arg, a, b, arr });
                                lower.vector = true;
                                break;
                            }
                        }
                        if lower.has_fused.contains(*inst) {
                            continue;
                        }
                    }
                    if vop == nanorust_ir::VectorOp::Or {
                        let splat_byte_of = |val: Value| -> Option<(u8, IrInst)> {
                            let rv = lower.resolve(val);
                            let ValueDef::Result(prod, 0) = body.values[rv].def else {
                                return None;
                            };
                            match body.insts[prod] {
                                InstData::Splat {
                                    lanes: nanorust_ir::Lanes::I8x16,
                                    arg,
                                } => lower.const_of(arg).map(|c| (c as u8, prod)),
                                InstData::Iconst { ty: Type::V128, imm } => {
                                    let b = imm as u8;
                                    (imm == u128::from_ne_bytes([b; 16])).then_some((b, prod))
                                }
                                _ => None,
                            }
                        };
                        let match_stage_body = |args: [Value; 2], shift: u128, mask_byte: u8| -> Option<(Value, [IrInst; 4], [Value; 2])> {
                            for (a_side, b_side) in [(args[0], args[1]), (args[1], args[0])] {
                                let Some(and_r) = can_absorb(&lower, a_side) else { continue };
                                let InstData::Vector {
                                    op: nanorust_ir::VectorOp::And,
                                    args: ar_args,
                                    ..
                                } = body.insts[and_r]
                                else {
                                    continue;
                                };
                                let (shr_val, mask_val_r) = if splat_byte_of(ar_args[1]).is_some_and(|(b, _)| b == mask_byte) {
                                    (ar_args[0], ar_args[1])
                                } else if splat_byte_of(ar_args[0]).is_some_and(|(b, _)| b == mask_byte) {
                                    (ar_args[1], ar_args[0])
                                } else {
                                    continue;
                                };
                                let Some(shr_inst) = can_absorb(&lower, shr_val) else { continue };
                                let InstData::VectorShift {
                                    op: nanorust_ir::VectorShiftOp::ShrU,
                                    lanes: nanorust_ir::Lanes::I16x8 | nanorust_ir::Lanes::I8x16,
                                    args: shr_args,
                                } = body.insts[shr_inst]
                                else {
                                    continue;
                                };
                                if lower.const_of(shr_args[1]) != Some(shift) {
                                    continue;
                                }
                                let src = lower.resolve(shr_args[0]);
                                let Some(shl_inst) = can_absorb(&lower, b_side) else { continue };
                                let InstData::VectorShift {
                                    op: nanorust_ir::VectorShiftOp::Shl,
                                    lanes: nanorust_ir::Lanes::I16x8 | nanorust_ir::Lanes::I8x16,
                                    args: shl_args,
                                } = body.insts[shl_inst]
                                else {
                                    continue;
                                };
                                if lower.const_of(shl_args[1]) != Some(shift) {
                                    continue;
                                }
                                let Some(and_l) = can_absorb(&lower, shl_args[0]) else { continue };
                                let InstData::Vector {
                                    op: nanorust_ir::VectorOp::And,
                                    args: al_args,
                                    ..
                                } = body.insts[and_l]
                                else {
                                    continue;
                                };
                                let mask_val_l = if lower.resolve(al_args[0]) == src
                                    && splat_byte_of(al_args[1]).is_some_and(|(b, _)| b == mask_byte)
                                {
                                    al_args[1]
                                } else if lower.resolve(al_args[1]) == src && splat_byte_of(al_args[0]).is_some_and(|(b, _)| b == mask_byte)
                                {
                                    al_args[0]
                                } else {
                                    continue;
                                };
                                return Some((
                                    src,
                                    [and_r, shr_inst, shl_inst, and_l],
                                    [lower.resolve(mask_val_r), lower.resolve(mask_val_l)],
                                ));
                            }
                            None
                        };
                        let match_mid_stage =
                            |val: Value, shift: u128, mask_byte: u8| -> Option<(Value, IrInst, [IrInst; 4], [Value; 2])> {
                                let rv = lower.resolve(val);
                                if lower.use_counts[rv] != 2 {
                                    return None;
                                }
                                let ValueDef::Result(or_inst, 0) = body.values[rv].def else {
                                    return None;
                                };
                                if def_block[or_inst] != bid
                                    || pinned.contains(or_inst)
                                    || lower.absorbed.contains(or_inst)
                                    || lower.has_fused.contains(or_inst)
                                {
                                    return None;
                                }
                                let InstData::Vector {
                                    op: nanorust_ir::VectorOp::Or,
                                    args: oargs,
                                    ..
                                } = body.insts[or_inst]
                                else {
                                    return None;
                                };
                                let (src, inner, mval) = match_stage_body(oargs, shift, mask_byte)?;
                                Some((src, or_inst, inner, mval))
                            };
                        if let Some((mid2, s3, m3)) = match_stage_body(vargs, 4, 0x0f)
                            && let Some((mid1, or2, s2, m2)) = match_mid_stage(mid2, 2, 0x33)
                            && let Some((root_src, or1, s1, m1)) = match_mid_stage(mid1, 1, 0x55)
                            && !lower.is_absorbed_value(root_src)
                        {
                            lower.absorbed.insert(or2);
                            lower.absorbed.insert(or1);
                            for dead in s3.into_iter().chain(s2).chain(s1) {
                                lower.absorbed.insert(dead);
                            }
                            for mv in m3.into_iter().chain(m2).chain(m1) {
                                lower.use_counts[mv] = lower.use_counts[mv].saturating_sub(1);
                                if lower.use_counts[mv] == 0
                                    && let ValueDef::Result(mp, 0) = body.values[mv].def
                                    && def_block[mp] == bid
                                    && !pinned.contains(mp)
                                {
                                    lower.absorbed.insert(mp);
                                }
                            }
                            lower.set_fused(inst, Fused::Rbit8 { src: root_src });
                            lower.vector = true;
                            continue;
                        }
                    }
                    continue;
                }
                if let InstData::Store { offset, args, flags } = body.insts[*inst] {
                    if !flags.volatile
                        && !lower.has_fused.contains(*inst)
                        && let Some(prod) = can_absorb(&lower, args[0])
                        && let InstData::ExtractLane {
                            lanes: nanorust_ir::Lanes::I64x2 | nanorust_ir::Lanes::F64x2,
                            lane: 0,
                            arg: vec,
                        } = body.insts[prod]
                        && !lower.is_absorbed_value(vec)
                    {
                        lower.absorbed.insert(prod);
                        lower.set_fused(
                            inst,
                            Fused::StoreLane0D {
                                vec,
                                addr: args[1],
                                offset,
                            },
                        );
                        lower.vector = true;
                    }
                    continue;
                }
                let carry_anchor = match body.insts[*inst] {
                    InstData::Overflow {
                        op: op @ (nanorust_ir::OverflowOp::Uadd | nanorust_ir::OverflowOp::Usub),
                        args,
                    } => Some((op == nanorust_ir::OverflowOp::Uadd, args, true)),
                    InstData::Binary {
                        op: op @ (nanorust_ir::BinaryOp::Iadd | nanorust_ir::BinaryOp::Isub),
                        args,
                    } => Some((op == nanorust_ir::BinaryOp::Iadd, args, false)),
                    _ => None,
                };
                if let Some((is_add, args, overflow)) = carry_anchor
                    && lower.value_type(args[0]) == Type::I64
                {
                    let orders: &[(Value, Value)] = if is_add {
                        &[(args[0], args[1]), (args[1], args[0])]
                    } else {
                        &[(args[0], args[1])]
                    };
                    let mut link = None;
                    for &(partial, extended) in orders {
                        if let Some(first) = can_absorb(&lower, partial)
                            && let Some(widen) = can_absorb(&lower, extended)
                            && first != widen
                            && let InstData::Cast {
                                op: nanorust_ir::CastOp::Zext,
                                arg: carry,
                                ..
                            } = body.insts[widen]
                            && lower.value_type(carry) == Type::I8
                            && lower.is_carry_bit(carry, CARRY_BIT_DEPTH)
                            && let Some([a, b]) = (match body.insts[first] {
                                InstData::Overflow { op, args }
                                    if overflow
                                        && op
                                            == if is_add {
                                                nanorust_ir::OverflowOp::Uadd
                                            } else {
                                                nanorust_ir::OverflowOp::Usub
                                            } =>
                                {
                                    Some(args)
                                }
                                InstData::Binary { op, args }
                                    if !overflow
                                        && op
                                            == if is_add {
                                                nanorust_ir::BinaryOp::Iadd
                                            } else {
                                                nanorust_ir::BinaryOp::Isub
                                            } =>
                                {
                                    Some(args)
                                }
                                _ => None,
                            })
                            && !lower.is_absorbed_value(a)
                            && !lower.is_absorbed_value(b)
                        {
                            link = Some((first, widen, a, b, carry));
                            break;
                        }
                    }
                    if let Some((first, widen, a, b, carry)) = link {
                        let comb = if overflow {
                            let first_carry = lower.resolve(body.inst_results(first)[1]);
                            let own_carry = lower.resolve(body.inst_results(*inst)[1]);
                            body.blocks[*block].insts[pos + 1..]
                                .iter()
                                .copied()
                                .find(|&next| {
                                    let mut uses = false;
                                    body.for_each_arg(next, |arg| uses |= lower.resolve(arg) == own_carry);
                                    uses
                                })
                                .filter(|&next| {
                                    lower.use_count(first_carry) == 1
                                        && lower.use_count(own_carry) == 1
                                        && !lower.absorbed.contains(next)
                                        && !lower.has_fused.contains(next)
                                        && !pinned.contains(next)
                                        && matches!(
                                            body.insts[next],
                                            InstData::Binary { op: nanorust_ir::BinaryOp::Bor, args: [x, y] }
                                                if [lower.resolve(x), lower.resolve(y)] == [first_carry, own_carry]
                                                    || [lower.resolve(x), lower.resolve(y)] == [own_carry, first_carry]
                                        )
                                })
                        } else {
                            None
                        };
                        if !overflow || comb.is_some() {
                            lower.absorbed.insert(first);
                            lower.absorbed.insert(widen);
                            if let Some(comb) = comb {
                                lower.absorbed.insert(comb);
                            }
                            for val in [a, b] {
                                let resolved = if has_aliases { body.resolve(val) } else { val };
                                if let ValueDef::Result(def, _) = body.values[resolved].def {
                                    pinned.insert(def);
                                }
                            }
                            lower.set_fused(
                                inst,
                                Fused::AddCarry {
                                    op: if is_add { AddOp::Add } else { AddOp::Sub },
                                    a,
                                    b,
                                    carry: Some(carry),
                                    carry_out: comb.map(|comb| body.inst_results(comb)[0]),
                                    carry_in_flags: false,
                                    carry_out_in_flags: false,
                                },
                            );
                            continue;
                        }
                    }
                }
                let InstData::Binary { op, args } = body.insts[*inst] else {
                    continue;
                };
                let ty = lower.value_type(args[0]);
                if ty == Type::I128 && op == nanorust_ir::BinaryOp::Imul {
                    let a_narrow = if let Some(prod) = can_absorb(&lower, args[0])
                        && let InstData::Cast {
                            op: nanorust_ir::CastOp::Zext,
                            arg,
                            ..
                        } = body.insts[prod]
                    {
                        lower.absorbed.insert(prod);
                        Some(arg)
                    } else {
                        None
                    };
                    let b_narrow = if let Some(prod) = can_absorb(&lower, args[1])
                        && let InstData::Cast {
                            op: nanorust_ir::CastOp::Zext,
                            arg,
                            ..
                        } = body.insts[prod]
                    {
                        lower.absorbed.insert(prod);
                        Some(arg)
                    } else {
                        None
                    };
                    let a_zero_hi = a_narrow.is_some() || lower.wide_high_is_zero(args[0], 0);
                    let b_zero_hi = b_narrow.is_some() || lower.wide_high_is_zero(args[1], 0);
                    if a_zero_hi || b_zero_hi {
                        lower.set_fused(
                            inst,
                            Fused::WideMul {
                                a: args[0],
                                b: args[1],
                                a_narrow,
                                b_narrow,
                                a_zero_hi,
                                b_zero_hi,
                            },
                        );
                    }
                    continue;
                }
                if !ty.is_int() || ty == Type::I128 {
                    continue;
                }
                let wide_int = matches!(ty, Type::I32 | Type::I64 | Type::Ptr);
                let bits = ty.bits() as u8;
                let shift_of = |lower: &Lower, val: Value, allow_ror: bool| -> Option<(IrInst, Value, Shift, u8)> {
                    if !wide_int {
                        return None;
                    }
                    let prod = can_absorb(lower, val)?;
                    let InstData::Binary { op: sop, args: sargs } = body.insts[prod] else {
                        return None;
                    };
                    let imm = lower.const_of(sargs[1])?;
                    let amount = (imm % u128::from(bits)) as u8;
                    if amount == 0 || amount >= bits {
                        return None;
                    }
                    let shift = match sop {
                        nanorust_ir::BinaryOp::Ishl => Shift::Lsl,
                        nanorust_ir::BinaryOp::Ushr => Shift::Lsr,
                        nanorust_ir::BinaryOp::Sshr => Shift::Asr,
                        nanorust_ir::BinaryOp::Rotr if allow_ror => Shift::Ror,
                        nanorust_ir::BinaryOp::Rotl if allow_ror => {
                            return Some((prod, sargs[0], Shift::Ror, bits - amount));
                        }
                        _ => return None,
                    };
                    Some((prod, sargs[0], shift, amount))
                };
                match op {
                    nanorust_ir::BinaryOp::Iadd | nanorust_ir::BinaryOp::Isub => {
                        let add_op = if op == nanorust_ir::BinaryOp::Iadd {
                            AddOp::Add
                        } else {
                            AddOp::Sub
                        };
                        let pairs: &[(Value, Value)] = if op == nanorust_ir::BinaryOp::Iadd {
                            &[(args[0], args[1]), (args[1], args[0])]
                        } else {
                            &[(args[0], args[1])]
                        };
                        let mut matched = None;
                        for &(lhs, rhs) in pairs {
                            if wide_int
                                && let Some(prod) = can_absorb(&lower, rhs)
                                && let InstData::Cast {
                                    op: cast_op @ (nanorust_ir::CastOp::Zext | nanorust_ir::CastOp::Sext),
                                    arg,
                                    ..
                                } = body.insts[prod]
                            {
                                let src_ty = lower.value_type(arg);
                                let extend = match (cast_op, src_ty) {
                                    (nanorust_ir::CastOp::Zext, Type::I8) => Some(Extend::Uxtb),
                                    (nanorust_ir::CastOp::Zext, Type::I16) => Some(Extend::Uxth),
                                    (nanorust_ir::CastOp::Zext, Type::I32) if ty != Type::I32 => Some(Extend::Uxtw),
                                    (nanorust_ir::CastOp::Sext, Type::I8) => Some(Extend::Sxtb),
                                    (nanorust_ir::CastOp::Sext, Type::I16) => Some(Extend::Sxth),
                                    (nanorust_ir::CastOp::Sext, Type::I32) if ty != Type::I32 => Some(Extend::Sxtw),
                                    _ => None,
                                };
                                if let Some(extend) = extend {
                                    matched = Some((
                                        prod,
                                        None,
                                        Fused::AddExtended {
                                            op: add_op,
                                            lhs,
                                            rhs: arg,
                                            extend,
                                            amount: 0,
                                        },
                                    ));
                                    break;
                                }
                            }
                            if let Some((prod, inner, shift, amount)) = shift_of(&lower, rhs, false) {
                                if shift == Shift::Lsl
                                    && amount <= 4
                                    && let Some(cast_prod) = can_absorb(&lower, inner)
                                    && let InstData::Cast {
                                        op: cast_op @ (nanorust_ir::CastOp::Zext | nanorust_ir::CastOp::Sext),
                                        arg,
                                        ..
                                    } = body.insts[cast_prod]
                                {
                                    let src_ty = lower.value_type(arg);
                                    let extend = match (cast_op, src_ty) {
                                        (nanorust_ir::CastOp::Zext, Type::I8) => Some(Extend::Uxtb),
                                        (nanorust_ir::CastOp::Zext, Type::I16) => Some(Extend::Uxth),
                                        (nanorust_ir::CastOp::Zext, Type::I32) if ty != Type::I32 => Some(Extend::Uxtw),
                                        (nanorust_ir::CastOp::Sext, Type::I8) => Some(Extend::Sxtb),
                                        (nanorust_ir::CastOp::Sext, Type::I16) => Some(Extend::Sxth),
                                        (nanorust_ir::CastOp::Sext, Type::I32) if ty != Type::I32 => Some(Extend::Sxtw),
                                        _ => None,
                                    };
                                    if let Some(extend) = extend {
                                        matched = Some((
                                            prod,
                                            Some(cast_prod),
                                            Fused::AddExtended {
                                                op: add_op,
                                                lhs,
                                                rhs: arg,
                                                extend,
                                                amount,
                                            },
                                        ));
                                        break;
                                    }
                                }
                                matched = Some((
                                    prod,
                                    None,
                                    Fused::AddShifted {
                                        op: add_op,
                                        lhs,
                                        rhs: inner,
                                        shift,
                                        amount,
                                    },
                                ));
                                break;
                            }
                            if let Some(prod) = {
                                let resolved = body.resolve(rhs);
                                if lower.use_counts[resolved] == 1
                                    && let ValueDef::Result(prod, 0) = body.values[resolved].def
                                    && def_block[prod] == bid
                                    && !pinned.contains(prod)
                                    && !lower.absorbed.contains(prod)
                                    && matches!(lower.fused_of(prod), None | Some(Fused::WideMulAdd { c: None, .. }))
                                {
                                    Some(prod)
                                } else {
                                    None
                                }
                            } && let InstData::Binary {
                                op: nanorust_ir::BinaryOp::Imul,
                                args: margs,
                            } = body.insts[prod]
                            {
                                if let Some(Fused::WideMulAdd {
                                    op: wop,
                                    a: wa,
                                    b: wb,
                                    c: None,
                                }) = lower.fused_of(prod)
                                {
                                    let fused_op = match (wop, op) {
                                        (MulOp::Smaddl, nanorust_ir::BinaryOp::Iadd) => MulOp::Smaddl,
                                        (MulOp::Smaddl, nanorust_ir::BinaryOp::Isub) => MulOp::Smsubl,
                                        (MulOp::Umaddl, nanorust_ir::BinaryOp::Iadd) => MulOp::Umaddl,
                                        _ => MulOp::Umsubl,
                                    };
                                    let c = if op == nanorust_ir::BinaryOp::Isub
                                        && lower.const_of(lhs).is_some_and(|imm| imm & ty.mask() == 0)
                                    {
                                        None
                                    } else {
                                        Some(lhs)
                                    };
                                    matched = Some((
                                        prod,
                                        None,
                                        Fused::WideMulAdd {
                                            op: fused_op,
                                            a: wa,
                                            b: wb,
                                            c,
                                        },
                                    ));
                                    break;
                                }
                                let pow2 = if wide_int {
                                    [(margs[0], margs[1]), (margs[1], margs[0])].into_iter().find_map(|(v, c)| {
                                        let imm = lower.const_of(c)?;
                                        let val = (imm & ty.mask()) as u64;
                                        if val.is_power_of_two() && val > 1 && (val.trailing_zeros() as u8) < bits {
                                            Some((v, val.trailing_zeros() as u8))
                                        } else {
                                            None
                                        }
                                    })
                                } else {
                                    None
                                };
                                let fused = if let Some((v, amount)) = pow2 {
                                    Fused::AddShifted {
                                        op: add_op,
                                        lhs,
                                        rhs: v,
                                        shift: Shift::Lsl,
                                        amount,
                                    }
                                } else if op == nanorust_ir::BinaryOp::Iadd {
                                    Fused::Madd {
                                        a: margs[0],
                                        b: margs[1],
                                        c: lhs,
                                    }
                                } else if lower.const_of(lhs).is_some_and(|imm| imm & ty.mask() == 0) {
                                    Fused::Mneg { a: margs[0], b: margs[1] }
                                } else {
                                    Fused::Msub {
                                        a: margs[0],
                                        b: margs[1],
                                        c: lhs,
                                    }
                                };
                                matched = Some((prod, None, fused));
                                break;
                            }
                        }
                        if let Some((prod, extra, fused)) = matched {
                            lower.absorbed.insert(prod);
                            if let Some(extra) = extra {
                                lower.absorbed.insert(extra);
                            }
                            lower.set_fused(inst, fused);
                        }
                    }
                    nanorust_ir::BinaryOp::Imul if ty == Type::I64 => {
                        let cast_i32 = |val: Value| -> Option<(nanorust_ir::CastOp, Value, Option<IrInst>)> {
                            let resolved = body.resolve(val);
                            let ValueDef::Result(prod, 0) = body.values[resolved].def else {
                                return None;
                            };
                            let InstData::Cast {
                                op: cast_op @ (nanorust_ir::CastOp::Zext | nanorust_ir::CastOp::Sext),
                                arg,
                                ..
                            } = body.insts[prod]
                            else {
                                return None;
                            };
                            if lower.value_type(arg) != Type::I32 {
                                return None;
                            }
                            let absorb = if def_block[prod] == bid
                                && !pinned.contains(prod)
                                && !lower.absorbed.contains(prod)
                                && !lower.has_fused.contains(prod)
                                && lower.use_counts[resolved] == 1
                            {
                                Some(prod)
                            } else {
                                None
                            };
                            Some((cast_op, arg, absorb))
                        };
                        if let (Some((op0, a, abs0)), Some((op1, b, abs1))) = (cast_i32(args[0]), cast_i32(args[1]))
                            && op0 == op1
                        {
                            if body.resolve(args[0]) == body.resolve(args[1]) {
                                let resolved = body.resolve(args[0]);
                                if let ValueDef::Result(prod, 0) = body.values[resolved].def
                                    && def_block[prod] == bid
                                    && !pinned.contains(prod)
                                    && !lower.absorbed.contains(prod)
                                    && !lower.has_fused.contains(prod)
                                    && lower.use_counts[resolved] == 2
                                {
                                    lower.absorbed.insert(prod);
                                }
                            } else {
                                if let Some(p) = abs0 {
                                    lower.absorbed.insert(p);
                                }
                                if let Some(p) = abs1 {
                                    lower.absorbed.insert(p);
                                }
                            }
                            let wop = if op0 == nanorust_ir::CastOp::Sext {
                                MulOp::Smaddl
                            } else {
                                MulOp::Umaddl
                            };
                            lower.set_fused(inst, Fused::WideMulAdd { op: wop, a, b, c: None });
                        }
                    }
                    nanorust_ir::BinaryOp::Band | nanorust_ir::BinaryOp::Bor | nanorust_ir::BinaryOp::Bxor => {
                        let bits = ty.bits() as u8;
                        let mask_all = ty.mask();
                        let const_shift = |v: Value| -> Option<u8> {
                            let imm = lower.const_of(v)?;
                            let s = (imm % u128::from(bits)) as u8;
                            (s > 0 && s < bits).then_some(s)
                        };
                        let low_width = |m: u128| -> Option<u8> {
                            let m = m & mask_all;
                            if m == 0 || (m & (m + 1)) != 0 {
                                return None;
                            }
                            let w = m.trailing_ones() as u8;
                            (w >= 1 && w < bits).then_some(w)
                        };
                        let band_const = |prod: IrInst| -> Option<(Value, u128)> {
                            let InstData::Binary {
                                op: nanorust_ir::BinaryOp::Band,
                                args: [a, b],
                            } = body.insts[prod]
                            else {
                                return None;
                            };
                            if let Some(imm) = lower.const_of(b) {
                                Some((a, imm & mask_all))
                            } else {
                                lower.const_of(a).map(|imm| (b, imm & mask_all))
                            }
                        };

                        let mut fused_bf = false;
                        if op == nanorust_ir::BinaryOp::Band && wide_int {
                            for (val, mask_val) in [(args[0], args[1]), (args[1], args[0])] {
                                if let Some(mask_raw) = lower.const_of(mask_val)
                                    && let Some(width) = low_width(mask_raw)
                                    && let Some(prod) = can_absorb(&lower, val)
                                    && let InstData::Binary {
                                        op: nanorust_ir::BinaryOp::Ushr,
                                        args: [src, sh],
                                    } = body.insts[prod]
                                    && let Some(lsb) = const_shift(sh)
                                {
                                    let w = width.min(bits - lsb);
                                    lower.absorbed.insert(prod);
                                    lower.set_fused(
                                        inst,
                                        Fused::Bitfield {
                                            op: BitfieldOp::Ubfm,
                                            src,
                                            immr: lsb,
                                            imms: lsb + w - 1,
                                        },
                                    );
                                    fused_bf = true;
                                    break;
                                }
                            }
                        } else if op == nanorust_ir::BinaryOp::Bor && wide_int {
                            for (lhs, rhs) in [(args[0], args[1]), (args[1], args[0])] {
                                let Some(dst_and) = can_absorb(&lower, lhs) else {
                                    continue;
                                };
                                let Some((dst_val, clear)) = band_const(dst_and) else {
                                    continue;
                                };
                                let field_mask = (!clear) & mask_all;
                                if field_mask == 0 || field_mask == mask_all {
                                    continue;
                                }
                                let lsb = field_mask.trailing_zeros() as u8;
                                let shifted = field_mask >> lsb;
                                if (shifted & (shifted + 1)) != 0 {
                                    continue;
                                }
                                let width = shifted.trailing_ones() as u8;
                                if width == 0 || width >= bits || lsb + width > bits {
                                    continue;
                                }
                                let low_mask = (1u128 << width) - 1;
                                let Some(rhs_prod) = can_absorb(&lower, rhs) else {
                                    continue;
                                };
                                if rhs_prod == dst_and {
                                    continue;
                                }
                                let mut insert_match: Option<(Value, u8, u8, Option<IrInst>)> = None;
                                if lsb > 0 {
                                    let immr = bits - lsb;
                                    let imms = width - 1;
                                    match body.insts[rhs_prod] {
                                        InstData::Binary {
                                            op: nanorust_ir::BinaryOp::Ishl,
                                            args: [inner, sh],
                                        } if const_shift(sh) == Some(lsb) => {
                                            if lsb + width == bits {
                                                insert_match = Some((inner, immr, imms, None));
                                            } else if let Some(src_and) = can_absorb(&lower, inner)
                                                && src_and != dst_and
                                                && src_and != rhs_prod
                                                && let Some((src, m)) = band_const(src_and)
                                                && m == low_mask
                                            {
                                                insert_match = Some((src, immr, imms, Some(src_and)));
                                            }
                                        }
                                        _ => {
                                            if let Some((inner, m)) = band_const(rhs_prod)
                                                && m == field_mask
                                                && let Some(sh_inst) = can_absorb(&lower, inner)
                                                && sh_inst != dst_and
                                                && sh_inst != rhs_prod
                                                && let InstData::Binary {
                                                    op: nanorust_ir::BinaryOp::Ishl,
                                                    args: [src, sh],
                                                } = body.insts[sh_inst]
                                                && const_shift(sh) == Some(lsb)
                                            {
                                                insert_match = Some((src, immr, imms, Some(sh_inst)));
                                            }
                                        }
                                    }
                                } else if let Some((inner, m)) = band_const(rhs_prod)
                                    && m == low_mask
                                {
                                    if let Some(sh_inst) = can_absorb(&lower, inner)
                                        && sh_inst != dst_and
                                        && sh_inst != rhs_prod
                                        && let InstData::Binary {
                                            op: nanorust_ir::BinaryOp::Ushr,
                                            args: [src, sh],
                                        } = body.insts[sh_inst]
                                        && let Some(src_lsb) = const_shift(sh)
                                        && src_lsb + width <= bits
                                    {
                                        insert_match = Some((src, src_lsb, src_lsb + width - 1, Some(sh_inst)));
                                    } else {
                                        insert_match = Some((inner, 0, width - 1, None));
                                    }
                                } else if let InstData::Binary {
                                    op: nanorust_ir::BinaryOp::Ushr,
                                    args: [src, sh],
                                } = body.insts[rhs_prod]
                                    && let Some(src_lsb) = const_shift(sh)
                                    && src_lsb + width == bits
                                {
                                    insert_match = Some((src, src_lsb, bits - 1, None));
                                }
                                if let Some((src, immr, imms, extra)) = insert_match {
                                    lower.absorbed.insert(dst_and);
                                    lower.absorbed.insert(rhs_prod);
                                    if let Some(extra) = extra {
                                        lower.absorbed.insert(extra);
                                    }
                                    lower.set_fused(
                                        inst,
                                        Fused::BitfieldInsert {
                                            dst: dst_val,
                                            src,
                                            immr,
                                            imms,
                                        },
                                    );
                                    fused_bf = true;
                                    break;
                                }
                            }
                            if !fused_bf && matches!(ty, Type::I32 | Type::I64) {
                                for (lhs, rhs) in [(args[0], args[1]), (args[1], args[0])] {
                                    let Some(p_lo) = can_absorb(&lower, lhs) else {
                                        continue;
                                    };
                                    let Some(p_hi) = can_absorb(&lower, rhs) else {
                                        continue;
                                    };
                                    if p_lo == p_hi {
                                        continue;
                                    }
                                    if let InstData::Binary {
                                        op: nanorust_ir::BinaryOp::Ushr,
                                        args: [lo, sh_lo],
                                    } = body.insts[p_lo]
                                        && let InstData::Binary {
                                            op: nanorust_ir::BinaryOp::Ishl,
                                            args: [hi, sh_hi],
                                        } = body.insts[p_hi]
                                        && let Some(lsb_raw) = lower.const_of(sh_lo)
                                        && let Some(shl_raw) = lower.const_of(sh_hi)
                                    {
                                        let lsb = (lsb_raw % u128::from(bits)) as u8;
                                        let shl = (shl_raw % u128::from(bits)) as u8;
                                        if lsb > 0
                                            && lsb < bits
                                            && lsb + shl == bits
                                            && !lower.is_absorbed_value(lo)
                                            && !lower.is_absorbed_value(hi)
                                        {
                                            lower.absorbed.insert(p_lo);
                                            lower.absorbed.insert(p_hi);
                                            lower.set_fused(inst, Fused::Extr { hi, lo, lsb });
                                            fused_bf = true;
                                            break;
                                        }
                                    }
                                }
                            }
                        }

                        if !fused_bf {
                            let (normal, inverted) = match op {
                                nanorust_ir::BinaryOp::Band => (LogicOp::And, LogicOp::Bic),
                                nanorust_ir::BinaryOp::Bor => (LogicOp::Orr, LogicOp::Orn),
                                _ => (LogicOp::Eor, LogicOp::Eon),
                            };
                            let mut matched = None;
                            for (lhs, rhs) in [(args[0], args[1]), (args[1], args[0])] {
                                if let Some(prod) = can_absorb(&lower, rhs)
                                    && let InstData::Unary {
                                        op: nanorust_ir::UnaryOp::Bnot,
                                        arg,
                                    } = body.insts[prod]
                                {
                                    matched = Some((
                                        prod,
                                        Fused::LogicShifted {
                                            op: inverted,
                                            lhs,
                                            rhs: arg,
                                            shift: Shift::Lsl,
                                            amount: 0,
                                        },
                                    ));
                                    break;
                                }
                                if let Some((prod, inner, shift, amount)) = shift_of(&lower, rhs, true) {
                                    matched = Some((
                                        prod,
                                        Fused::LogicShifted {
                                            op: normal,
                                            lhs,
                                            rhs: inner,
                                            shift,
                                            amount,
                                        },
                                    ));
                                    break;
                                }
                            }
                            if let Some((prod, fused)) = matched {
                                lower.absorbed.insert(prod);
                                lower.set_fused(inst, fused);
                            }
                        }
                    }
                    nanorust_ir::BinaryOp::Ushr | nanorust_ir::BinaryOp::Sshr if wide_int => {
                        let bits = ty.bits() as u8;
                        let mask_all = ty.mask();
                        let const_shift = |v: Value| -> Option<u8> {
                            let imm = lower.const_of(v)?;
                            let s = (imm % u128::from(bits)) as u8;
                            (s > 0 && s < bits).then_some(s)
                        };
                        if let Some(right) = const_shift(args[1])
                            && let Some(prod) = can_absorb(&lower, args[0])
                        {
                            match body.insts[prod] {
                                InstData::Binary {
                                    op: nanorust_ir::BinaryOp::Ishl,
                                    args: [src, left_val],
                                } if const_shift(left_val).is_some_and(|left| right >= left) => {
                                    let left = const_shift(left_val).expect("checked shift");
                                    let bf_op = if op == nanorust_ir::BinaryOp::Sshr {
                                        BitfieldOp::Sbfm
                                    } else {
                                        BitfieldOp::Ubfm
                                    };
                                    lower.absorbed.insert(prod);
                                    lower.set_fused(
                                        inst,
                                        Fused::Bitfield {
                                            op: bf_op,
                                            src,
                                            immr: right - left,
                                            imms: bits - 1 - left,
                                        },
                                    );
                                }
                                InstData::Binary {
                                    op: nanorust_ir::BinaryOp::Band,
                                    args: [a, b],
                                } if op == nanorust_ir::BinaryOp::Ushr => {
                                    let pair = if let Some(imm) = lower.const_of(b) {
                                        Some((a, imm & mask_all))
                                    } else {
                                        lower.const_of(a).map(|imm| (b, imm & mask_all))
                                    };
                                    if let Some((src, m)) = pair {
                                        let shifted = m >> right;
                                        if shifted != 0 && (shifted & (shifted + 1)) == 0 {
                                            let width = shifted.trailing_ones() as u8;
                                            if width >= 1 && right + width <= bits {
                                                lower.absorbed.insert(prod);
                                                lower.set_fused(
                                                    inst,
                                                    Fused::Bitfield {
                                                        op: BitfieldOp::Ubfm,
                                                        src,
                                                        immr: right,
                                                        imms: right + width - 1,
                                                    },
                                                );
                                            }
                                        }
                                    }
                                }
                                _ => {}
                            }
                        }
                    }
                    nanorust_ir::BinaryOp::Ishl if wide_int => {
                        let bits = ty.bits() as u8;
                        let mask_all = ty.mask();
                        if let Some(imm) = lower.const_of(args[1]) {
                            let shift = (imm % u128::from(bits)) as u8;
                            if shift > 0
                                && shift < bits
                                && let Some(prod) = can_absorb(&lower, args[0])
                                && let InstData::Binary {
                                    op: nanorust_ir::BinaryOp::Band,
                                    args: [a, b],
                                } = body.insts[prod]
                            {
                                let pair = if let Some(m) = lower.const_of(b) {
                                    Some((a, m & mask_all))
                                } else {
                                    lower.const_of(a).map(|m| (b, m & mask_all))
                                };
                                if let Some((src, m)) = pair
                                    && m != 0
                                    && (m & (m + 1)) == 0
                                {
                                    let width = m.trailing_ones() as u8;
                                    if width >= 1 && width < bits {
                                        let w = width.min(bits - shift);
                                        lower.absorbed.insert(prod);
                                        lower.set_fused(
                                            inst,
                                            Fused::Bitfield {
                                                op: BitfieldOp::Ubfm,
                                                src,
                                                immr: bits - shift,
                                                imms: w - 1,
                                            },
                                        );
                                    }
                                }
                            }
                        }
                    }
                    _ => {}
                }
            }
        }
        for block in &body.layout {
            if !lower.reachable.contains(*block) {
                continue;
            }
            let bid = block.index() as u32;
            let insts = &body.blocks[*block].insts;
            for (pos, inst) in insts.iter().enumerate() {
                if lower.absorbed.contains(*inst) || lower.has_fused.contains(*inst) {
                    continue;
                }
                let InstData::Splat { lanes, arg } = body.insts[*inst] else {
                    continue;
                };
                let resolved = if has_aliases { body.resolve(arg) } else { arg };
                let ValueDef::Result(def_inst, 0) = body.values[resolved].def else {
                    continue;
                };
                if !lower.absorbed.contains(def_inst)
                    && !lower.has_fused.contains(def_inst)
                    && let InstData::ExtractLane {
                        lanes: elanes,
                        lane: index,
                        arg: src,
                    } = body.insts[def_inst]
                    && elanes == lanes
                    && !lower.is_absorbed_value(src)
                {
                    lower.use_counts[resolved] = lower.use_counts[resolved].saturating_sub(1);
                    if lower.use_counts[resolved] == 0 && !pinned.contains(def_inst) {
                        lower.absorbed.insert(def_inst);
                    }
                    let rsrc = if has_aliases { body.resolve(src) } else { src };
                    if let ValueDef::Result(vdef, _) = body.values[rsrc].def {
                        pinned.insert(vdef);
                    }
                    lower.set_fused(
                        inst,
                        Fused::DupLane {
                            arr: crate::lower_vector::arr_of(lanes),
                            src,
                            index,
                        },
                    );
                    lower.vector = true;
                    continue;
                }
                if lower.use_counts[resolved] != 1 {
                    continue;
                }
                let load_inst = def_inst;
                if def_block[load_inst] != bid
                    || pinned.contains(load_inst)
                    || lower.absorbed.contains(load_inst)
                    || lower.has_fused.contains(load_inst)
                {
                    continue;
                }
                let InstData::Load {
                    ty,
                    offset: 0,
                    addr,
                    flags,
                } = body.insts[load_inst]
                else {
                    continue;
                };
                let lane_ty = match lanes {
                    nanorust_ir::Lanes::I8x16 => Type::I8,
                    nanorust_ir::Lanes::I16x8 => Type::I16,
                    nanorust_ir::Lanes::I32x4 => Type::I32,
                    nanorust_ir::Lanes::I64x2 => Type::I64,
                    nanorust_ir::Lanes::F32x4 => Type::F32,
                    nanorust_ir::Lanes::F64x2 => Type::F64,
                };
                if flags.volatile || ty != lane_ty || lower.is_absorbed_value(addr) {
                    continue;
                }
                let Some(load_pos) = insts[..pos].iter().rposition(|&candidate| candidate == load_inst) else {
                    continue;
                };
                let safe_to_sink = insts[load_pos + 1..pos].iter().all(|&mid| {
                    matches!(
                        body.insts[mid],
                        InstData::Iconst { .. }
                            | InstData::Fconst { .. }
                            | InstData::Unary { .. }
                            | InstData::Cast { .. }
                            | InstData::Icmp { .. }
                            | InstData::Fcmp { .. }
                            | InstData::Select { .. }
                            | InstData::Vector { .. }
                            | InstData::VectorShift { .. }
                            | InstData::Splat { .. }
                            | InstData::ExtractLane { .. }
                            | InstData::InsertLane { .. }
                            | InstData::Shuffle { .. }
                            | InstData::Arm { .. }
                            | InstData::X86 { .. }
                            | InstData::Kernel { .. }
                            | InstData::Binary {
                                op: nanorust_ir::BinaryOp::Iadd
                                    | nanorust_ir::BinaryOp::Isub
                                    | nanorust_ir::BinaryOp::Imul
                                    | nanorust_ir::BinaryOp::Band
                                    | nanorust_ir::BinaryOp::Bor
                                    | nanorust_ir::BinaryOp::Bxor
                                    | nanorust_ir::BinaryOp::Ishl
                                    | nanorust_ir::BinaryOp::Ushr
                                    | nanorust_ir::BinaryOp::Sshr
                                    | nanorust_ir::BinaryOp::Rotl
                                    | nanorust_ir::BinaryOp::Rotr
                                    | nanorust_ir::BinaryOp::Fadd
                                    | nanorust_ir::BinaryOp::Fsub
                                    | nanorust_ir::BinaryOp::Fmul
                                    | nanorust_ir::BinaryOp::Fdiv
                                    | nanorust_ir::BinaryOp::Frem,
                                ..
                            }
                    )
                });
                if !safe_to_sink {
                    continue;
                }
                lower.absorbed.insert(load_inst);
                lower.set_fused(
                    inst,
                    Fused::Ld1r {
                        arr: crate::lower_vector::arr_of(lanes),
                        addr,
                    },
                );
                lower.vector = true;
            }
        }
        for block in &body.layout {
            if !lower.reachable.contains(*block) {
                continue;
            }
            let mut live: Option<(IrInst, Value, AddOp)> = None;
            for &inst in &body.blocks[*block].insts {
                if lower.absorbed.contains(inst)
                    || matches!(
                        body.insts[inst],
                        InstData::Iconst { .. }
                            | InstData::Fconst { .. }
                            | InstData::StackAddr { .. }
                            | InstData::FuncAddr { .. }
                            | InstData::DataAddr { .. }
                    )
                {
                    continue;
                }
                if let Some(Fused::AddCarry {
                    op, carry: Some(carry), ..
                }) = lower.fused_of(inst)
                    && let Some((from, held, held_op)) = live
                    && held == lower.resolve(carry)
                    && held_op == op
                    && lower.use_count(carry) == 1
                {
                    lower.chain_carry(from, inst);
                }
                live = match (lower.fused_of(inst), body.insts[inst]) {
                    (
                        Some(Fused::AddCarry {
                            op, carry_out: Some(out), ..
                        }),
                        _,
                    ) => Some((inst, lower.resolve(out), op)),
                    (
                        None,
                        InstData::Overflow {
                            op: op @ (nanorust_ir::OverflowOp::Uadd | nanorust_ir::OverflowOp::Usub),
                            args,
                        },
                    ) if lower.value_type(args[0]) == Type::I64
                        && !lower.is_absorbed_value(args[0])
                        && !lower.is_absorbed_value(args[1]) =>
                    {
                        let op = if op == nanorust_ir::OverflowOp::Uadd {
                            AddOp::Add
                        } else {
                            AddOp::Sub
                        };
                        Some((inst, lower.resolve(body.inst_results(inst)[1]), op))
                    }
                    _ if nanorust_sim_core::armed(nanorust_sim_core::Canary::Aarch64CarryKeptAcrossClobber) => live,
                    _ => None,
                };
            }
        }
        let planted_any_addend = nanorust_sim_core::armed(nanorust_sim_core::Canary::Aarch64FlagAddIgnoresAddend);
        for block in &body.layout {
            if !lower.reachable.contains(*block) {
                continue;
            }
            let Some((&last, rest)) = body.blocks[*block].insts.split_last() else {
                continue;
            };
            let InstData::Brif { cond, .. } = body.insts[last] else {
                continue;
            };
            let tested = lower.resolve(cond);
            let ValueDef::Result(cmp, 0) = body.values[tested].def else {
                continue;
            };
            let InstData::Icmp { cond: cc, args } = body.insts[cmp] else {
                continue;
            };
            let ty = lower.value_type(args[0]);
            if lower.use_counts[tested] != 1
                || def_block[cmp] != block.index() as u32
                || lower.absorbed.contains(cmp)
                || lower.has_fused.contains(cmp)
                || !matches!(ty, Type::I32 | Type::I64)
                || lower.is_absorbed_value(args[0])
                || lower.is_absorbed_value(args[1])
            {
                continue;
            }
            let mask = ty.mask();
            let (minuend, subtrahend) = match (lower.const_of(args[0]), lower.const_of(args[1])) {
                (Some(_), Some(_)) => continue,
                (None, Some(c)) => (args[0], Some(c)),
                (Some(c), None) => (args[1], Some(c)),
                (None, None) => (args[0], None),
            };
            let masked_band = matches!(cc, nanorust_ir::IntCC::Eq | nanorust_ir::IntCC::Ne)
                && args.iter().any(|&arg| {
                    matches!(
                        lower.defining(arg),
                        Some(InstData::Binary {
                            op: nanorust_ir::BinaryOp::Band,
                            ..
                        })
                    )
                });
            if subtrahend.is_some_and(|c| c & mask == 0) || masked_band {
                continue;
            }
            let minuend = lower.resolve(minuend);
            let Some(add) = rest.iter().copied().find(|&inst| {
                let InstData::Binary { op, args: aargs } = body.insts[inst] else {
                    return false;
                };
                if lower.value_type(aargs[0]) != ty || lower.resolve(aargs[0]) != minuend {
                    return false;
                }
                match (op, subtrahend) {
                    (nanorust_ir::BinaryOp::Iadd, Some(c)) => lower
                        .const_of(aargs[1])
                        .is_some_and(|k| planted_any_addend || k.wrapping_add(c) & mask == 0),
                    (nanorust_ir::BinaryOp::Isub, Some(c)) => lower.const_of(aargs[1]).is_some_and(|k| k.wrapping_sub(c) & mask == 0),
                    (nanorust_ir::BinaryOp::Isub, None) => lower.resolve(aargs[1]) == lower.resolve(args[1]),
                    _ => false,
                }
            }) else {
                continue;
            };
            let sum = lower.resolve(body.inst_results(add)[0]);
            let used_here = rest.iter().any(|&inst| {
                let mut uses = false;
                body.for_each_arg(inst, |arg| uses |= lower.resolve(arg) == sum);
                uses
            });
            if used_here || lower.absorbed.contains(add) || lower.has_fused.contains(add) || pinned.contains(add) {
                continue;
            }
            lower.absorbed.insert(add);
            lower.set_fused(&cmp, Fused::FlagAdd { add });
        }
        lower.pinned = pinned;
        lower.def_block = def_block;
        lower.plan_held_constants();
        Ok(lower)
    }

    pub fn new_block_id(&mut self) -> u32 {
        self.block_positions.push(BLOCK_NONE);
        self.block_positions.len() as u32 - 1
    }

    pub fn begin(&mut self, id: u32, params: &[VReg]) {
        assert!(self.block_positions[id as usize] == BLOCK_NONE, "a block is started once");
        let position = self.func.begin_block(params);
        self.block_positions[id as usize] = position;
    }

    pub fn end(&mut self) {
        self.func.end_block();
    }

    #[inline(always)]
    pub fn push(&mut self, inst: MInst) {
        self.func.push(inst);
    }

    #[inline(always)]
    pub fn op(&mut self, inst: Inst, operands: &[Operand]) {
        self.func.push(MInst::Op {
            inst,
            ops: Ops::new(operands),
        });
    }

    pub fn int(&mut self) -> VReg {
        self.func.vreg(RegClass::Int)
    }

    pub fn float(&mut self) -> VReg {
        self.func.vreg(RegClass::Float)
    }

    pub fn symbol(&mut self, target: RelocTarget) -> Sym {
        if self.symbol_ids.is_empty() {
            if let Some((sym, _)) = self.symbols.iter_enumerated().find(|(_, existing)| **existing == target) {
                return sym;
            }
            let id = self.symbols.push(target);
            if self.symbols.len() > 8 {
                self.symbol_ids.reserve(self.symbols.len() * 2);
                for (sym, &existing) in self.symbols.iter_enumerated() {
                    self.symbol_ids.insert(existing, sym);
                }
            }
            return id;
        }
        if let Some(&id) = self.symbol_ids.get(&target) {
            return id;
        }
        let id = self.symbols.push(target);
        self.symbol_ids.insert(target, id);
        id
    }

    pub fn value_type(&self, value: Value) -> Type {
        self.body.value_type(self.resolve(value))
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

    pub fn result_vals(&mut self, value: Value) -> Vals {
        let value = self.resolve(value);
        if let Some(vals) = self.vals[value] {
            return vals;
        }
        let vals = self.fresh_vals(self.body.value_type(value));
        self.vals[value] = Some(vals);
        vals
    }

    pub fn result(&mut self, inst: IrInst, index: usize) -> Vals {
        let value = self.body.inst_results(inst)[index];
        self.result_vals(value)
    }

    pub fn defining(&self, value: Value) -> Option<&'a InstData> {
        let value = self.resolve(value);
        match self.body.values[value].def {
            ValueDef::Result(inst, _) => Some(&self.body.insts[inst]),
            _ => None,
        }
    }

    pub fn known_zext(&self, value: Value) -> bool {
        self.known_zext_within(value, KNOWN_ZEXT_DEPTH_MAX, false)
    }

    pub fn known_zext_x(&self, value: Value) -> bool {
        self.known_zext_within(value, KNOWN_ZEXT_DEPTH_MAX, true)
    }

    fn known_zext_within(&self, value: Value, depth: u32, wide: bool) -> bool {
        let ty = self.value_type(value);
        if !matches!(ty, Type::I8 | Type::I16) {
            return false;
        }
        let value = self.resolve(value);
        let ValueDef::Result(inst, index) = self.body.values[value].def else {
            return false;
        };
        match self.body.insts[inst] {
            InstData::Load { ty: loaded, .. } | InstData::AtomicLoad { ty: loaded, .. } => loaded == ty,
            InstData::Icmp { .. } | InstData::Fcmp { .. } => ty == Type::I8,
            InstData::Overflow { .. } => index == 1 && ty == Type::I8,
            InstData::Cast { op: CastOp::Zext, arg, .. } => !wide || (depth > 0 && self.known_zext_within(arg, depth - 1, true)),
            InstData::Iconst { imm, .. } => imm <= ty.mask() >> 1,
            InstData::Select { args } => {
                depth > 0 && self.known_zext_within(args[1], depth - 1, wide) && self.known_zext_within(args[2], depth - 1, wide)
            }
            InstData::Call { callee, .. } => {
                !wide
                    && self
                        .callee_signature(callee)
                        .returns
                        .get(index as usize)
                        .is_some_and(|ret| ret.kind == ParamKind::Zext && ret.ty == ty)
            }
            InstData::Binary {
                op: BinaryOp::Band | BinaryOp::Bor | BinaryOp::Bxor,
                args,
            } => {
                depth > 0
                    && args
                        .iter()
                        .all(|&arg| self.const_of(arg).is_none() && self.known_zext_within(arg, depth - 1, wide))
            }
            _ => false,
        }
    }

    pub fn const_of(&self, value: Value) -> Option<u128> {
        match self.defining(value) {
            Some(InstData::Iconst { imm, .. }) => Some(*imm),
            _ => None,
        }
    }

    pub fn existing_val(&self, value: Value) -> Option<Vals> {
        let resolved = self.resolve(value);
        self.vals[resolved]
    }

    pub fn set_val(&mut self, value: Value, vals: Vals) {
        let resolved = self.resolve(value);
        self.vals[resolved] = Some(vals);
    }

    pub fn wide_high_is_zero(&self, value: Value, depth: u8) -> bool {
        if depth >= 4 {
            return false;
        }
        if let Some(imm) = self.const_of(value) {
            return (imm >> 64) == 0;
        }
        match self.defining(value) {
            Some(InstData::Cast {
                op: nanorust_ir::CastOp::Zext,
                ..
            }) => true,
            Some(InstData::Binary {
                op: nanorust_ir::BinaryOp::Band,
                args,
            }) => self.wide_high_is_zero(args[0], depth + 1) || self.wide_high_is_zero(args[1], depth + 1),
            Some(InstData::Binary {
                op: nanorust_ir::BinaryOp::Bor | nanorust_ir::BinaryOp::Bxor,
                args,
            }) => self.wide_high_is_zero(args[0], depth + 1) && self.wide_high_is_zero(args[1], depth + 1),
            Some(InstData::Binary {
                op: nanorust_ir::BinaryOp::Ushr,
                args,
            }) => self.const_of(args[1]).is_some_and(|shift| (shift & 127) >= 64) || self.wide_high_is_zero(args[0], depth + 1),
            Some(InstData::Binary {
                op: nanorust_ir::BinaryOp::Urem,
                args,
            }) => self.wide_high_is_zero(args[1], depth + 1),
            Some(InstData::Binary {
                op: nanorust_ir::BinaryOp::Udiv,
                args,
            }) => self.wide_high_is_zero(args[0], depth + 1),
            Some(InstData::Select { args }) => self.wide_high_is_zero(args[1], depth + 1) && self.wide_high_is_zero(args[2], depth + 1),
            _ => false,
        }
    }

    pub fn is_held(&self, value: Value) -> bool {
        self.held.contains(value)
    }

    pub fn is_remat(&self, value: Value) -> bool {
        match self.defining(value) {
            Some(InstData::Iconst { ty: Type::V128, .. }) => self.use_count(value) <= 1,
            Some(
                InstData::Iconst { .. }
                | InstData::Fconst { .. }
                | InstData::StackAddr { .. }
                | InstData::FuncAddr { .. }
                | InstData::DataAddr { .. },
            ) => true,
            _ => false,
        }
    }

    pub fn get(&mut self, value: Value) -> Lowered<Vals> {
        let value = self.resolve(value);
        if self.held.contains(value) && self.held_here(value) {
            if !nanorust_sim_core::armed(nanorust_sim_core::Canary::Aarch64HeldConstantDropped) {
                self.held_used.insert(value);
            }
            return Ok(self.result_vals(value));
        }
        if self.is_remat(value) {
            let data = *self.defining(value).expect("remat values have a definition");
            let ty = self.body.value_type(value);
            let vals = self.fresh_vals(ty);
            self.materialize(&data, vals)?;
            return Ok(vals);
        }
        Ok(self.result_vals(value))
    }

    pub fn get_one(&mut self, value: Value) -> Lowered<VReg> {
        Ok(self.get(value)?.one())
    }

    pub fn get_two(&mut self, value: Value) -> Lowered<(VReg, VReg)> {
        Ok(self.get(value)?.two())
    }

    pub fn use_count(&self, value: Value) -> u32 {
        self.use_counts[self.resolve(value)]
    }

    pub fn next_inst(&self) -> Option<IrInst> {
        self.next_inst
    }

    pub fn mov_imm(&mut self, dst: VReg, value: u64, size: Size) {
        let value = if size == Size::W { value & 0xffff_ffff } else { value };
        let chunks = if size == Size::W { 2 } else { 4 };
        let all_halves: [u16; 4] = std::array::from_fn(|i| (value >> (16 * i)) as u16);
        let halves = &all_halves[..chunks];
        let zeros = halves.iter().filter(|&&h| h == 0).count();
        let ones = halves.iter().filter(|&&h| h == 0xffff).count();
        if zeros < chunks - 1 && ones < chunks - 1 {
            if logical_immediate(value, size).is_some() {
                self.op(
                    Inst::LogicalImm {
                        op: LogicImmOp::Orr,
                        size,
                        rd: x(0),
                        rn: Hw::ZR,
                        imm: value,
                    },
                    &[def(dst)],
                );
                return;
            }
            if size == Size::X && value <= u64::from(u32::MAX) {
                let lo = all_halves[0];
                let hi = all_halves[1];
                if hi == 0xffff {
                    self.op(
                        Inst::MovWide {
                            op: MovOp::Movn,
                            size: Size::W,
                            rd: x(0),
                            imm16: !lo,
                            shift: 0,
                        },
                        &[def(dst)],
                    );
                    return;
                }
                if lo == 0xffff {
                    self.op(
                        Inst::MovWide {
                            op: MovOp::Movn,
                            size: Size::W,
                            rd: x(0),
                            imm16: !hi,
                            shift: 16,
                        },
                        &[def(dst)],
                    );
                    return;
                }
                if logical_immediate(value, Size::W).is_some() {
                    self.op(
                        Inst::LogicalImm {
                            op: LogicImmOp::Orr,
                            size: Size::W,
                            rd: x(0),
                            rn: Hw::ZR,
                            imm: value,
                        },
                        &[def(dst)],
                    );
                    return;
                }
            }
        }
        let inverted = ones > zeros;
        let mut first = true;
        for (index, half) in halves.iter().enumerate() {
            let skip = if inverted { *half == 0xffff } else { *half == 0 };
            if skip {
                continue;
            }
            let shift = (16 * index) as u8;
            if first {
                let (op, imm16) = if inverted { (MovOp::Movn, !*half) } else { (MovOp::Movz, *half) };
                self.op(
                    Inst::MovWide {
                        op,
                        size,
                        rd: x(0),
                        imm16,
                        shift,
                    },
                    &[def(dst)],
                );
                first = false;
            } else {
                self.op(
                    Inst::MovWide {
                        op: MovOp::Movk,
                        size,
                        rd: x(0),
                        imm16: *half,
                        shift,
                    },
                    &[crate::minst::mod_(dst)],
                );
            }
        }
        if first {
            let (op, imm16) = if inverted { (MovOp::Movn, 0) } else { (MovOp::Movz, 0) };
            self.op(
                Inst::MovWide {
                    op,
                    size,
                    rd: x(0),
                    imm16,
                    shift: 0,
                },
                &[def(dst)],
            );
        }
    }

    pub fn imm_reg(&mut self, value: u64, size: Size) -> VReg {
        let dst = self.int();
        self.mov_imm(dst, value, size);
        dst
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
                let class = self.func.vreg_class(dst);
                self.copy(class, dst, src);
            }
            (Vals::Two(dst_lo, dst_hi), Vals::Two(src_lo, src_hi)) => {
                self.copy(RegClass::Int, dst_lo, src_lo);
                self.copy(RegClass::Int, dst_hi, src_hi);
            }
            _ => panic!("copy between values of different shapes"),
        }
    }

    pub fn materialize(&mut self, data: &InstData, vals: Vals) -> Lowered<()> {
        match *data {
            InstData::Iconst { ty: Type::V128, imm } => self.vector_const_into(vals.one(), imm),
            InstData::Iconst { ty, imm } => match vals {
                Vals::Two(lo, hi) => {
                    self.mov_imm(lo, imm as u64, Size::X);
                    self.mov_imm(hi, (imm >> 64) as u64, Size::X);
                }
                Vals::One(dst) => self.mov_imm(dst, imm as u64, size_of(ty)),
            },
            InstData::Fconst { ty, bits } => {
                let dst = vals.one();
                let fp = fp_of(ty);
                if let Some(imm8) = fmov_imm8(ty, bits) {
                    self.op(Inst::FmovImm { ty: fp, rd: v(0), imm8 }, &[def(dst)]);
                } else if bits == 0 {
                    let size = size_of(ty);
                    self.op(
                        Inst::FmovFromGpr {
                            ty: fp,
                            size,
                            rd: v(0),
                            rn: Hw::ZR,
                        },
                        &[def(dst)],
                    );
                } else {
                    let size = size_of(ty);
                    let tmp = self.imm_reg(bits, size);
                    self.op(
                        Inst::FmovFromGpr {
                            ty: fp,
                            size,
                            rd: v(0),
                            rn: x(1),
                        },
                        &[def(dst), use_(tmp)],
                    );
                }
            }
            InstData::StackAddr { slot, offset } => {
                self.push(MInst::SlotAddr {
                    dst: Reg::Virtual(vals.one()),
                    slot: slot.0,
                    offset: i64::from(offset),
                });
            }
            InstData::FuncAddr { func } => self.symbol_address(SymbolRef::Func(func), 0, vals.one()),
            InstData::DataAddr { data, offset } => self.symbol_address(SymbolRef::Data(data), i64::from(offset), vals.one()),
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

    pub fn symbol_address(&mut self, target: SymbolRef, offset: i64, dst: VReg) {
        let symbol = self.symbol(RelocTarget::Symbol(target));
        if self.symbol_is_local(target) && (-(1 << 20)..(1 << 20)).contains(&offset) {
            self.push(MInst::SymAddr {
                dst: Reg::Virtual(dst),
                symbol,
                addend: offset,
                got: false,
            });
            return;
        }
        if offset == 0 {
            self.push(MInst::SymAddr {
                dst: Reg::Virtual(dst),
                symbol,
                addend: 0,
                got: true,
            });
            return;
        }
        let base = self.int();
        self.push(MInst::SymAddr {
            dst: Reg::Virtual(base),
            symbol,
            addend: 0,
            got: true,
        });
        self.add_offset(dst, base, offset);
    }

    pub fn add_offset(&mut self, dst: VReg, base: VReg, offset: i64) {
        let magnitude = offset.unsigned_abs();
        let op = if offset < 0 { AddOp::Sub } else { AddOp::Add };
        if magnitude < 4096 {
            let inst = Inst::AddImm {
                op,
                flags: false,
                size: Size::X,
                rd: x(0),
                rn: x(1),
                imm12: magnitude as u16,
                shift12: false,
            };
            self.op(inst, &[def(dst), use_(base)]);
        } else if magnitude < (1 << 24) && magnitude & 0xfff == 0 {
            let inst = Inst::AddImm {
                op,
                flags: false,
                size: Size::X,
                rd: x(0),
                rn: x(1),
                imm12: (magnitude >> 12) as u16,
                shift12: true,
            };
            self.op(inst, &[def(dst), use_(base)]);
        } else {
            let amount = self.imm_reg(offset as u64, Size::X);
            let inst = Inst::AddShifted {
                op: AddOp::Add,
                flags: false,
                size: Size::X,
                rd: x(0),
                rn: x(1),
                rm: x(2),
                shift: Shift::Lsl,
                amount: 0,
            };
            self.op(inst, &[def(dst), use_(base), use_(amount)]);
        }
    }

    pub fn lower_function(mut self) -> Lowered<LoweredFunction> {
        let body = self.body;
        for (index, block) in body.layout.iter().enumerate() {
            if !self.reachable.contains(*block) {
                continue;
            }
            self.current_layout_index = index as u32;
            self.lower_block(index as u32, *block)?;
            for position in 0..self.pending_edges.len() {
                let (id, target, start, end) = self.pending_edges[position];
                self.begin(id, &[]);
                let args = std::mem::take(&mut self.edge_args);
                let result = self.edge_with_args(target, None, &args[start as usize..end as usize]);
                self.edge_args = args;
                result?;
                self.push(MInst::Jump { target });
                self.end();
            }
            self.pending_edges.clear();
            self.edge_args.clear();
        }
        for position in 0..self.pending_pads.len() {
            let (pad, cleanup) = self.pending_pads[position];
            self.lower_landing_pad(pad, cleanup)?;
        }
        self.drop_unused_held();
        self.patch_blocks();
        for pad in self.catch_pads.iter_mut() {
            *pad = self.block_positions[*pad as usize];
        }
        self.catch_pads.sort_unstable();
        let has_calls = self.has_calls || self.has_landing_pads;
        Ok(LoweredFunction {
            outgoing_bytes: self.outgoing_bytes,
            outgoing_align: self.outgoing_align,
            has_landing_pads: self.has_landing_pads,
            has_calls,
            vector: self.vector,
            call_conv: self.sig.call_conv,
            scratch: Scratch {
                func: self.func,
                symbols: self.symbols,
                symbol_ids: self.symbol_ids,
                slots: self.slots,
                vals: self.vals,
                use_counts: self.use_counts,
                incoming: self.incoming,
                block_ids: self.block_ids,
                block_positions: self.block_positions,
                pending_edges: self.pending_edges,
                edge_args: self.edge_args,
                regs: self.regs,
                stack: self.stack,
                arg_locs: self.arg_locs,
                moves: self.moves,
                pending_pads: self.pending_pads,
                cleanup_targets: self.cleanup_targets,
                catch_pads: self.catch_pads,
                incoming_call: self.incoming_call,
                deferred: self.deferred,
                flag_conds: self.flag_conds,
                absorbed: self.absorbed,
                has_fused: self.has_fused,
                fused_slot: self.fused_slot,
                fused_pool: self.fused_pool,
                forward: self.forward,
                reachable: self.reachable,
                pinned: self.pinned,
                def_block: self.def_block,
                held: self.held,
                held_used: self.held_used,
                held_insts: self.held_insts,
            },
        })
    }

    fn patch_blocks(&mut self) {
        let positions = &self.block_positions;
        if positions.iter().enumerate().all(|(i, &p)| p as usize == i) {
            return;
        }
        for inst in &mut self.func.insts {
            match inst {
                MInst::Jump { target } => *target = positions[*target as usize],
                MInst::CondJump { taken, not_taken, .. } => {
                    *taken = positions[*taken as usize];
                    *not_taken = positions[*not_taken as usize];
                }
                MInst::Call { landing_pad, .. } if *landing_pad != LANDING_PAD_NONE => *landing_pad = positions[*landing_pad as usize],
                MInst::CbzJump { taken, not_taken, .. } => {
                    *taken = positions[*taken as usize];
                    *not_taken = positions[*not_taken as usize];
                }
                MInst::TbzJump { taken, not_taken, .. } => {
                    *taken = positions[*taken as usize];
                    *not_taken = positions[*not_taken as usize];
                }
                _ => {}
            }
        }
        for edge in &mut self.func.edges {
            edge.block = positions[edge.block as usize];
        }
    }

    fn plan_held_constants(&mut self) {
        let body = self.body;
        let mut cyclic = false;
        for block in &body.layout {
            if self.reachable.contains(*block) {
                body.for_each_successor_block(*block, |succ| cyclic |= succ.index() <= block.index());
            }
        }
        if !cyclic {
            return;
        }
        let mut candidates = false;
        'scan: for block in &body.layout {
            if !self.reachable.contains(*block) {
                continue;
            }
            for &inst in &body.blocks[*block].insts {
                if let InstData::Iconst { .. } = body.insts[inst]
                    && self.held_candidate(body.inst_results(inst)[0]).is_some()
                {
                    candidates = true;
                    break 'scan;
                }
            }
        }
        if !candidates {
            return;
        }
        self.find_held_loops();
        if self.held_loops.is_empty() {
            return;
        }
        for block in &body.layout {
            if !self.reachable.contains(*block)
                || self.block_is_cold(*block)
                || !self.held_loops.iter().any(|held_loop| held_loop.blocks.contains(*block))
            {
                continue;
            }
            for &inst in &body.blocks[*block].insts {
                body.for_each_arg(inst, |arg| {
                    let value = self.resolve(arg);
                    if let Some(def) = self.held_candidate(value)
                        && self.held_crosses(*block, def)
                    {
                        self.held.insert(value);
                    }
                });
            }
        }
    }

    fn find_held_loops(&mut self) {
        let body = self.body;
        let entry = body.layout[0];
        let blocks = body.blocks.len();
        let mut succ_list: Vec<Block> = Vec::new();
        let mut succ_range: IndexVec<Block, (u32, u32)> = IndexVec::from_elem_n((0, 0), blocks);
        for block in body.blocks.indices() {
            let start = succ_list.len() as u32;
            body.for_each_successor_block(block, |succ| succ_list.push(succ));
            succ_range[block] = (start, succ_list.len() as u32);
        }
        let mut state: IndexVec<Block, u8> = IndexVec::from_elem_n(0, blocks);
        let mut stack = vec![(entry, succ_range[entry].0)];
        let mut back_edges: Vec<(Block, Block)> = Vec::new();
        state[entry] = 1;
        while let Some(top) = stack.last_mut() {
            let (block, next) = *top;
            if next < succ_range[block].1 {
                top.1 += 1;
                let target = succ_list[next as usize];
                match state[target] {
                    0 => {
                        state[target] = 1;
                        stack.push((target, succ_range[target].0));
                    }
                    1 => back_edges.push((block, target)),
                    _ => {}
                }
            } else {
                state[block] = 2;
                stack.pop();
            }
        }
        if back_edges.is_empty() {
            return;
        }
        let mut pred_range: IndexVec<Block, (u32, u32)> = IndexVec::from_elem_n((0, 0), blocks);
        for block in body.blocks.indices() {
            if state[block] == 2 {
                let (start, end) = succ_range[block];
                for &succ in &succ_list[start as usize..end as usize] {
                    pred_range[succ].1 += 1;
                }
            }
        }
        let mut total = 0u32;
        for block in body.blocks.indices() {
            let count = pred_range[block].1;
            pred_range[block] = (total, total);
            total += count;
        }
        let mut pred_list: Vec<Block> = vec![entry; total as usize];
        for block in body.blocks.indices() {
            if state[block] == 2 {
                let (start, end) = succ_range[block];
                for &succ in &succ_list[start as usize..end as usize] {
                    let slot = &mut pred_range[succ].1;
                    pred_list[*slot as usize] = block;
                    *slot += 1;
                }
            }
        }
        back_edges.sort_unstable_by_key(|&(latch, header)| (header.index(), latch.index()));
        let mut work: Vec<Block> = Vec::new();
        let mut index = 0usize;
        while index < back_edges.len() {
            let header = back_edges[index].1;
            let mut end = index + 1;
            while end < back_edges.len() && back_edges[end].1 == header {
                end += 1;
            }
            let mut members = DenseBitSet::new_empty(blocks);
            members.insert(header);
            work.clear();
            for &(latch, _) in &back_edges[index..end] {
                if members.insert(latch) {
                    work.push(latch);
                }
            }
            let mut reducible = true;
            while let Some(block) = work.pop() {
                let (start, end) = pred_range[block];
                for &pred in &pred_list[start as usize..end as usize] {
                    if members.insert(pred) {
                        if pred == entry {
                            reducible = false;
                        }
                        work.push(pred);
                    }
                }
            }
            index = end;
            if !reducible {
                continue;
            }
            let mut insts_count = 0u32;
            let mut calls = false;
            let mut constants: Vec<Value> = Vec::new();
            for block in members.iter() {
                if self.block_is_cold(block) {
                    continue;
                }
                insts_count = insts_count.saturating_add(body.blocks[block].insts.len() as u32);
                if insts_count > HELD_LOOP_INSTS_MAX {
                    break;
                }
                for &inst in &body.blocks[block].insts {
                    calls |= matches!(
                        body.insts[inst],
                        InstData::Call { .. }
                            | InstData::Invoke { .. }
                            | InstData::Memcpy { .. }
                            | InstData::Memmove { .. }
                            | InstData::Memset { .. }
                    );
                    body.for_each_arg(inst, |arg| {
                        let value = self.resolve(arg);
                        if self.held_candidate(value).is_some_and(|def| !members.contains(def)) && !constants.contains(&value) {
                            constants.push(value);
                        }
                    });
                }
            }
            let fits = !calls && insts_count <= HELD_LOOP_INSTS_MAX && constants.len() as u32 <= HELD_LOOP_CONSTANTS_MAX;
            self.held_loops.push(HeldLoop { blocks: members, fits });
        }
    }

    fn held_candidate(&self, value: Value) -> Option<Block> {
        let ValueDef::Result(inst, 0) = self.body.values[value].def else {
            return None;
        };
        let InstData::Iconst { ty, imm } = self.body.insts[inst] else {
            return None;
        };
        if !matches!(ty, Type::I8 | Type::I16 | Type::I32 | Type::I64 | Type::Ptr)
            || mov_imm_single(imm as u64, size_of(ty))
            || self.absorbed.contains(inst)
        {
            return None;
        }
        self.held_def_block(value)
    }

    fn held_def_block(&self, value: Value) -> Option<Block> {
        let ValueDef::Result(inst, 0) = self.body.values[value].def else {
            return None;
        };
        let block = self.def_block[inst];
        (block != u32::MAX).then(|| Block::new(block as usize))
    }

    fn held_crosses(&self, block: Block, def: Block) -> bool {
        let mut crosses = false;
        for held_loop in &self.held_loops {
            if held_loop.blocks.contains(block) && !held_loop.blocks.contains(def) {
                if !held_loop.fits {
                    return false;
                }
                crosses = true;
            }
        }
        crosses
    }

    fn held_here(&self, value: Value) -> bool {
        let block = self.body.layout[self.current_layout_index as usize];
        !self.block_is_cold(block) && self.held_def_block(value).is_some_and(|def| self.held_crosses(block, def))
    }

    pub fn lower_held(&mut self, value: Value, data: &InstData) -> Lowered<()> {
        let vals = self.result_vals(value);
        let start = self.func.insts.len() as u32;
        self.materialize(data, vals)?;
        self.held_insts.push((value, start, self.func.insts.len() as u32));
        Ok(())
    }

    fn drop_unused_held(&mut self) {
        let held_used = &self.held_used;
        let dropped: Vec<(u32, u32)> = self
            .held_insts
            .iter()
            .filter(|&&(value, _, _)| !held_used.contains(value))
            .map(|&(_, start, end)| (start, end))
            .collect();
        if dropped.is_empty() {
            return;
        }
        let shift = |position: u32| -> u32 {
            dropped
                .iter()
                .filter(|&&(_, end)| end <= position)
                .map(|&(start, end)| end - start)
                .sum()
        };
        for block in &mut self.func.blocks {
            block.insts_start -= shift(block.insts_start);
            block.insts_end -= shift(block.insts_end);
        }
        let mut index = 0u32;
        let mut range = 0usize;
        self.func.insts.retain(|_| {
            while range < dropped.len() && dropped[range].1 <= index {
                range += 1;
            }
            let keep = range == dropped.len() || index < dropped[range].0;
            index += 1;
            keep
        });
    }

    fn uses_machine_params(&self, block: Block) -> bool {
        self.incoming[block] > 1 && !self.body.block_params(block).is_empty()
    }

    fn lower_block(&mut self, id: u32, block: Block) -> Lowered<()> {
        let body = self.body;
        let is_entry = id == 0;
        let mut params = std::mem::take(&mut self.regs);
        params.clear();
        if !is_entry && self.uses_machine_params(block) {
            for param in body.block_params(block) {
                let vals = self.result_vals(*param);
                vals.push_into(&mut params);
            }
        }
        self.begin(id, &params);
        if !is_entry && self.block_is_cold(block) {
            self.func.cold.insert(self.func.block_count() - 1);
        }
        self.regs = params;
        if is_entry {
            self.lower_entry_params(block)?;
        } else if !self.uses_machine_params(block)
            && !self.cleanup_targets.contains(block)
            && let Some(call) = self.incoming_call[block]
        {
            self.copy_params_in(call)?;
        }
        let insts: &[IrInst] = &body.blocks[block].insts;
        self.block_insts = insts;
        self.recent_compare = None;
        self.shared_flag = None;
        for (index, inst) in insts.iter().enumerate() {
            self.next_inst = insts.get(index + 1).copied();
            self.inst_index = index;
            self.lower_inst(*inst)?;
            if self.tail_called {
                self.tail_called = false;
                break;
            }
        }
        Ok(())
    }

    fn lower_entry_params(&mut self, block: Block) -> Lowered<()> {
        if self.sig.variadic.is_some() {
            return unsupported("defining a C-variadic function");
        }
        let mut locs = std::mem::take(&mut self.arg_locs);
        classify_params_for(self.abi, self.sig.call_conv, &self.sig.params, None, &mut locs)?;
        let body = self.body;
        let params = body.block_params(block);
        assert!(params.len() == locs.len());
        for (param, loc) in params.iter().zip(locs.iter()) {
            let vals = self.result_vals(*param);
            let ty = self.value_type(*param);
            match (*loc, vals) {
                (ArgLoc::Int(number), Vals::One(dst)) => self.push(MInst::Copy {
                    class: RegClass::Int,
                    dst: Reg::Virtual(dst),
                    src: int_reg(number),
                }),
                (ArgLoc::IntPair(lo_number, hi_number), Vals::Two(lo, hi)) => {
                    self.push(MInst::Copy {
                        class: RegClass::Int,
                        dst: Reg::Virtual(lo),
                        src: int_reg(lo_number),
                    });
                    self.push(MInst::Copy {
                        class: RegClass::Int,
                        dst: Reg::Virtual(hi),
                        src: int_reg(hi_number),
                    });
                }
                (ArgLoc::IntAndStack { reg, offset }, Vals::Two(lo, hi)) => {
                    self.push(MInst::Copy {
                        class: RegClass::Int,
                        dst: Reg::Virtual(lo),
                        src: int_reg(reg),
                    });
                    self.push(MInst::ArgMem {
                        op: MemOp::LdrX,
                        rt: Reg::Virtual(hi),
                        offset,
                        incoming: true,
                    });
                }
                (ArgLoc::Float(number), Vals::One(dst)) if self.func.vreg_class(dst) == RegClass::Int => {
                    let bits = self.float();
                    self.push(MInst::Copy {
                        class: RegClass::Float,
                        dst: Reg::Virtual(bits),
                        src: float_reg(number),
                    });
                    self.vector_param_fp.insert(*param, bits);
                    if self.use_counts[*param] > 0 {
                        self.op(
                            Inst::FmovToGpr {
                                ty: Fp::D,
                                size: Size::X,
                                rd: x(0),
                                rn: v(1),
                            },
                            &[def(dst), use_(bits)],
                        );
                    }
                }
                (ArgLoc::Float(number), Vals::One(dst)) => self.push(MInst::Copy {
                    class: RegClass::Float,
                    dst: Reg::Virtual(dst),
                    src: float_reg(number),
                }),
                (ArgLoc::Stack { offset }, Vals::One(dst)) => {
                    self.push(MInst::ArgMem {
                        op: load_op(ty),
                        rt: Reg::Virtual(dst),
                        offset,
                        incoming: true,
                    });
                }
                (ArgLoc::StackPair { offset }, Vals::Two(lo, hi)) => {
                    self.push(MInst::ArgMem {
                        op: MemOp::LdrX,
                        rt: Reg::Virtual(lo),
                        offset,
                        incoming: true,
                    });
                    self.push(MInst::ArgMem {
                        op: MemOp::LdrX,
                        rt: Reg::Virtual(hi),
                        offset: offset + 8,
                        incoming: true,
                    });
                }
                (ArgLoc::ByVal { offset, .. }, Vals::One(dst)) => {
                    self.push(MInst::ArgAddr {
                        dst: Reg::Virtual(dst),
                        offset,
                        incoming: true,
                    });
                }
                _ => unreachable!("parameter shape matches its location"),
            }
        }
        self.arg_locs = locs;
        Ok(())
    }

    pub fn block_target(&mut self, call: nanorust_ir::BlockCall, single_successor: bool) -> Lowered<u32> {
        let data = self.body.block_call(call);
        let target_block = self.forward[data.block];
        let target_id = self.block_ids[target_block];
        let body = self.body;
        let args = body.list(data.args);
        if !self.uses_machine_params(target_block) {
            self.func.edge(target_id, &[]);
            return Ok(target_id);
        }
        if single_successor {
            self.edge_with_args(target_id, None, args)?;
            return Ok(target_id);
        }
        let edge_id = self.new_block_id();
        self.func.edge(edge_id, &[]);
        let start = self.edge_args.len() as u32;
        self.edge_args.extend_from_slice(args);
        self.pending_edges.push((edge_id, target_id, start, self.edge_args.len() as u32));
        Ok(edge_id)
    }

    fn edge_with_args(&mut self, target: u32, first: Option<VReg>, args: &[Value]) -> Lowered<()> {
        let mut regs = std::mem::take(&mut self.regs);
        regs.clear();
        regs.extend(first);
        for arg in args {
            match self.get(*arg) {
                Ok(vals) => vals.push_into(&mut regs),
                Err(error) => {
                    self.regs = regs;
                    return Err(error);
                }
            }
        }
        self.func.edge(target, &regs);
        self.regs = regs;
        Ok(())
    }

    pub fn copy_params_in(&mut self, call: nanorust_ir::BlockCall) -> Lowered<()> {
        let data = self.body.block_call(call);
        if self.uses_machine_params(data.block) {
            return Ok(());
        }
        let body = self.body;
        let params = body.block_params(data.block);
        let args = body.list(data.args);
        for (param, arg) in params.iter().zip(args.iter()) {
            let dst = self.result_vals(*param);
            let src = self.get(*arg)?;
            self.copy_vals(dst, src);
        }
        Ok(())
    }

    pub fn defer_landing_pad(&mut self, pad: u32, cleanup: nanorust_ir::BlockCall) {
        self.has_landing_pads = true;
        self.pending_pads.push((pad, cleanup));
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
                callee: nanorust_ir::Callee::Direct(func),
                ..
            }
            | InstData::TailCall {
                callee: nanorust_ir::Callee::Direct(func),
                ..
            }
            | InstData::Invoke {
                callee: nanorust_ir::Callee::Direct(func),
                ..
            } => self.module.func(func).cold,
            _ => false,
        })
    }

    fn lower_landing_pad(&mut self, pad: u32, cleanup: nanorust_ir::BlockCall) -> Lowered<()> {
        self.begin(pad, &[]);
        self.func.cold.insert(self.func.block_count() - 1);
        if self.body.blocks[self.body.block_call(cleanup).block].catch {
            self.catch_pads.push(pad);
        }
        let exception = self.int();
        self.push(MInst::Copy {
            class: RegClass::Int,
            dst: Reg::Virtual(exception),
            src: int_reg(0),
        });
        let data = self.body.block_call(cleanup);
        let target = self.block_ids[data.block];
        let body = self.body;
        let params = body.block_params(data.block);
        let args = body.list(data.args);
        assert!(params.len() == args.len() + 1, "the cleanup block takes the exception first");
        if self.uses_machine_params(data.block) {
            self.edge_with_args(target, Some(exception), args)?;
        } else {
            let first = self.result_vals(params[0]).one();
            self.copy(RegClass::Int, first, exception);
            for (param, arg) in params[1..].iter().zip(args.iter()) {
                let dst = self.result_vals(*param);
                let src = self.get(*arg)?;
                self.copy_vals(dst, src);
            }
            self.func.edge(target, &[]);
        }
        self.push(MInst::Jump { target });
        self.end();
        Ok(())
    }

    fn int_from_vector_reg(&mut self, dst: VReg, number: u8) {
        let bits = self.float();
        self.push(MInst::Copy {
            class: RegClass::Float,
            dst: Reg::Virtual(bits),
            src: float_reg(number),
        });
        self.op(
            Inst::FmovToGpr {
                ty: Fp::D,
                size: Size::X,
                rd: x(0),
                rn: v(1),
            },
            &[def(dst), use_(bits)],
        );
    }

    fn vector_reg_from_int(&mut self, src: VReg) -> VReg {
        let bits = self.float();
        self.op(
            Inst::FmovFromGpr {
                ty: Fp::D,
                size: Size::X,
                rd: v(0),
                rn: x(1),
            },
            &[def(bits), use_(src)],
        );
        bits
    }

    pub fn call_clobbers(&self) -> PRegSet {
        self.call_clobbers_for(CallConv::C)
    }

    pub fn call_clobbers_for(&self, call_conv: CallConv) -> PRegSet {
        let mut set = if call_conv == CallConv::PreserveMost {
            caller_saved_keeping(&PRESERVE_MOST_SAVED_INTS)
        } else {
            caller_saved()
        };
        if call_conv == CallConv::PreserveNone {
            for number in 19u8..=28 {
                set.insert(int_preg(number));
            }
            for number in CALLEE_SAVED_FLOAT_LOW_HALVES {
                set.insert(float_preg(number));
            }
            return set;
        }
        if self.vector {
            for number in CALLEE_SAVED_FLOAT_LOW_HALVES {
                set.insert(float_preg(number));
            }
        }
        set
    }

    pub fn note_outgoing(&mut self, bytes: u32) {
        self.outgoing_bytes = self.outgoing_bytes.max(bytes);
    }

    pub fn extern_symbol(&mut self, name: &'static str) -> Sym {
        self.symbol(RelocTarget::Extern(name))
    }

    pub fn callee_signature(&self, callee: Callee) -> &'a Signature {
        match callee {
            Callee::Direct(func) => &self.module.func(func).sig,
            Callee::Indirect(sig) => self.module.sig(sig),
        }
    }

    pub fn data_symbol(&mut self, data: DataId) -> Sym {
        self.symbol(RelocTarget::Symbol(SymbolRef::Data(data)))
    }

    pub fn extend_into(&mut self, dst: VReg, src: VReg, ty: Type, signed: bool, size: Size) {
        let imms = match ty {
            Type::I8 => 7,
            Type::I16 => 15,
            Type::I32 => 31,
            _ => {
                self.copy(RegClass::Int, dst, src);
                return;
            }
        };
        if !signed && ty == Type::I32 {
            let inst = Inst::Logical {
                op: LogicOp::Orr,
                size: Size::W,
                rd: x(0),
                rn: Hw::ZR,
                rm: x(1),
                shift: Shift::Lsl,
                amount: 0,
            };
            self.op(inst, &[def(dst), use_(src)]);
            return;
        }
        let (op, size) = if signed {
            (BitfieldOp::Sbfm, size)
        } else {
            (BitfieldOp::Ubfm, Size::W)
        };
        self.op(
            Inst::Bitfield {
                op,
                size,
                rd: x(0),
                rn: x(1),
                immr: 0,
                imms,
            },
            &[def(dst), use_(src)],
        );
    }

    pub fn extended(&mut self, src: VReg, ty: Type, signed: bool, size: Size) -> VReg {
        if matches!(ty, Type::I64 | Type::Ptr) || (ty == Type::I32 && size == Size::W) {
            return src;
        }
        let dst = self.int();
        self.extend_into(dst, src, ty, signed, size);
        dst
    }

    pub fn call_args(&mut self, sig: &Signature, args: &[Value]) -> Lowered<PRegSet> {
        self.call_args_for(sig.call_conv, &sig.params, sig.variadic, args)
    }

    pub fn call_args_parts(&mut self, params: &[nanorust_ir::AbiParam], variadic: Option<u32>, args: &[Value]) -> Lowered<PRegSet> {
        self.call_args_for(CallConv::C, params, variadic, args)
    }

    pub fn call_args_for(
        &mut self,
        call_conv: CallConv,
        params: &[nanorust_ir::AbiParam],
        variadic: Option<u32>,
        args: &[Value],
    ) -> Lowered<PRegSet> {
        self.call_args_for_inner(call_conv, params, variadic, args, false)
    }

    fn call_args_for_inner(
        &mut self,
        call_conv: CallConv,
        params: &[nanorust_ir::AbiParam],
        variadic: Option<u32>,
        args: &[Value],
        tail: bool,
    ) -> Lowered<PRegSet> {
        let mut locs = std::mem::take(&mut self.arg_locs);
        let stack_bytes = classify_params_for(self.abi, call_conv, params, variadic, &mut locs)?;
        assert!(args.len() == locs.len());
        for (index, (arg, loc)) in args.iter().zip(locs.iter()).enumerate() {
            if let ArgLoc::ByVal { offset, size } = *loc {
                if let ParamKind::ByVal { align, .. } = params[index].kind {
                    self.outgoing_align = self.outgoing_align.max(align);
                }
                let pointer = self.get_one(*arg)?;
                if size > 0 {
                    let copy = self.int();
                    self.push(MInst::ArgAddr {
                        dst: Reg::Virtual(copy),
                        offset,
                        incoming: false,
                    });
                    let len = self.imm_reg(u64::from(size), Size::X);
                    let mut copy_uses = PRegSet::EMPTY;
                    for (reg, src) in [(0u8, copy), (1, pointer), (2, len)] {
                        self.push(MInst::Copy {
                            class: RegClass::Int,
                            dst: int_reg(reg),
                            src: Reg::Virtual(src),
                        });
                        copy_uses.insert(int_preg(reg));
                    }
                    let mut copy_defs = PRegSet::EMPTY;
                    copy_defs.insert(int_preg(0));
                    let memcpy = self.extern_symbol("memcpy");
                    self.has_calls = true;
                    self.push(MInst::Call {
                        target: CallTarget::Symbol(memcpy),
                        uses: copy_uses,
                        defs: copy_defs,
                        clobbers: self.call_clobbers(),
                        landing_pad: LANDING_PAD_NONE,
                    });
                }
            }
        }
        let mut moves = std::mem::take(&mut self.moves);
        moves.clear();
        let mut uses = PRegSet::EMPTY;
        for (index, (arg, loc)) in args.iter().zip(locs.iter()).enumerate() {
            if matches!(*loc, ArgLoc::ByVal { .. }) {
                continue;
            }
            let vals = self.get(*arg)?;
            let ty = self.value_type(*arg);
            let kind = params[index].kind;
            match (*loc, vals) {
                (ArgLoc::Int(number), Vals::One(reg)) => {
                    let reg = self.extend_for_abi(kind, ty, reg, *arg);
                    moves.push((int_reg(number), reg, RegClass::Int));
                    uses.insert(int_preg(number));
                }
                (ArgLoc::IntPair(lo_number, hi_number), Vals::Two(lo, hi)) => {
                    moves.push((int_reg(lo_number), lo, RegClass::Int));
                    moves.push((int_reg(hi_number), hi, RegClass::Int));
                    uses.insert(int_preg(lo_number));
                    uses.insert(int_preg(hi_number));
                }
                (ArgLoc::IntAndStack { reg, offset }, Vals::Two(lo, hi)) => {
                    self.push(MInst::ArgMem {
                        op: MemOp::StrX,
                        rt: Reg::Virtual(hi),
                        offset,
                        incoming: tail,
                    });
                    moves.push((int_reg(reg), lo, RegClass::Int));
                    uses.insert(int_preg(reg));
                }
                (ArgLoc::Float(number), Vals::One(reg)) if self.func.vreg_class(reg) == RegClass::Int => {
                    let bits = self.vector_reg_from_int(reg);
                    moves.push((float_reg(number), bits, RegClass::Float));
                    uses.insert(float_preg(number));
                }
                (ArgLoc::Float(number), Vals::One(reg)) => {
                    moves.push((float_reg(number), reg, RegClass::Float));
                    uses.insert(float_preg(number));
                }
                (ArgLoc::Stack { offset }, Vals::One(reg)) => {
                    let reg = if ty.is_float() {
                        reg
                    } else {
                        self.extend_for_abi(kind, ty, reg, *arg)
                    };
                    let anonymous = variadic.is_some_and(|fixed| index as u32 >= fixed);
                    let op = match (self.abi, ty) {
                        (_, Type::V128) => MemOp::StrQ,
                        (_, Type::F32) if self.abi == Abi::Aapcs64 || anonymous => MemOp::StrS,
                        (_, Type::F64) if self.abi == Abi::Aapcs64 || anonymous => MemOp::StrD,
                        (Abi::Aapcs64, _) => MemOp::StrX,
                        (Abi::Darwin, _) if anonymous => MemOp::StrX,
                        (Abi::Darwin, ty) => store_op(ty),
                    };
                    self.push(MInst::ArgMem {
                        op,
                        rt: Reg::Virtual(reg),
                        offset,
                        incoming: tail,
                    });
                }
                (ArgLoc::StackPair { offset }, Vals::Two(lo, hi)) => {
                    self.push(MInst::ArgMem {
                        op: MemOp::StrX,
                        rt: Reg::Virtual(lo),
                        offset,
                        incoming: tail,
                    });
                    self.push(MInst::ArgMem {
                        op: MemOp::StrX,
                        rt: Reg::Virtual(hi),
                        offset: offset + 8,
                        incoming: tail,
                    });
                }
                _ => unreachable!("argument shape matches its location"),
            }
        }
        if !tail {
            self.note_outgoing(stack_bytes);
        }
        for &(dst, src, class) in &moves {
            self.push(MInst::Copy {
                class,
                dst,
                src: Reg::Virtual(src),
            });
        }
        self.arg_locs = locs;
        self.moves = moves;
        Ok(uses)
    }

    pub fn extend_for_abi(&mut self, kind: ParamKind, ty: Type, reg: VReg, value: Value) -> VReg {
        let signed = match kind {
            ParamKind::Sext => true,
            ParamKind::Zext => false,
            _ => return reg,
        };
        if !matches!(ty, Type::I8 | Type::I16) {
            return reg;
        }
        if !signed && self.value_type(value) == ty && self.known_zext(value) {
            return reg;
        }
        self.extended(reg, ty, signed, Size::W)
    }

    pub fn emit_call(&mut self, target: CallTarget, sig: &Signature, args: &[Value], results: Option<IrInst>) -> Lowered<()> {
        self.emit_call_with(target, sig, args, results, LANDING_PAD_NONE)
    }

    pub fn try_lower_tail_call(&mut self, inst: IrInst, callee: nanorust_ir::Callee, sig: &Signature, args: &[Value]) -> Lowered<bool> {
        if self.stack_addr_escapes || self.has_landing_pads || !self.cleanup_targets.is_empty() {
            return Ok(false);
        }
        if sig.call_conv != self.sig.call_conv {
            return Ok(false);
        }
        if sig.variadic.is_some()
            || self.sig.variadic.is_some()
            || self.sig.params.iter().any(|param| matches!(param.kind, ParamKind::ByVal { .. }))
            || sig.params.iter().any(|param| matches!(param.kind, ParamKind::ByVal { .. }))
        {
            return Ok(false);
        }
        let caller_sret = self.sig.params.first().is_some_and(|param| param.kind == ParamKind::Sret);
        let callee_sret = sig.params.first().is_some_and(|param| param.kind == ParamKind::Sret);
        if caller_sret != callee_sret {
            return Ok(false);
        }
        let skip_preview = usize::from(matches!(callee, Callee::Indirect(_)));
        let call_args = &args[skip_preview..];
        if caller_sret {
            let entry_params = self.body.block_params(self.body.layout[0]);
            if entry_params.is_empty()
                || call_args.is_empty()
                || !sig.returns.is_empty()
                || self.resolve(call_args[0]) != self.resolve(entry_params[0])
            {
                return Ok(false);
            }
        }
        let Some(next) = self.next_inst else {
            return Ok(false);
        };
        let mut dead_return_block: Option<Block> = None;
        let mut resolved_ret = [Value(0); 8];
        let ret_len;
        match self.body.insts[next] {
            InstData::Return { args: ret_values } => {
                let raw_ret = self.body.list(ret_values);
                if raw_ret.len() > resolved_ret.len() {
                    return Ok(false);
                }
                ret_len = raw_ret.len();
                resolved_ret[..ret_len].copy_from_slice(raw_ret);
            }
            InstData::Jump { dest } => {
                let target_call = self.body.block_call(dest);
                let target = self.forward[target_call.block];
                let target_block = &self.body.blocks[target];
                if target_block.insts.len() != 1 {
                    return Ok(false);
                }
                let InstData::Return { args: ret_values } = self.body.insts[target_block.insts[0]] else {
                    return Ok(false);
                };
                let raw_ret = self.body.list(ret_values);
                if raw_ret.len() > resolved_ret.len() {
                    return Ok(false);
                }
                let target_params = &target_block.params;
                let jump_args = self.body.list(target_call.args);
                let mut uses_non_param = false;
                for (ri, &rv) in raw_ret.iter().enumerate() {
                    let rv_res = self.resolve(rv);
                    if let Some(pi) = target_params.iter().position(|&p| self.resolve(p) == rv_res) {
                        if pi >= jump_args.len() {
                            return Ok(false);
                        }
                        resolved_ret[ri] = jump_args[pi];
                    } else {
                        uses_non_param = true;
                        resolved_ret[ri] = rv;
                    }
                }
                if uses_non_param {
                    if self.incoming[target] != 1 || self.block_ids[target] <= self.current_layout_index {
                        return Ok(false);
                    }
                    dead_return_block = Some(target);
                }
                ret_len = raw_ret.len();
            }
            _ => return Ok(false),
        }
        if self.sig.returns.is_empty() {
            if ret_len != 0 {
                return Ok(false);
            }
            let mut callee_returns = std::mem::take(&mut self.arg_locs);
            let ok = classify_returns_for(self.abi, &sig.returns, &mut callee_returns).is_ok();
            self.arg_locs = callee_returns;
            if !ok {
                return Ok(false);
            }
        } else {
            if sig.returns != self.sig.returns {
                return Ok(false);
            }
            let ret_vals = &resolved_ret[..ret_len];
            let call_results = self.body.inst_results(inst);
            if ret_vals.len() != call_results.len() {
                return Ok(false);
            }
            for (ret_val, call_res) in ret_vals.iter().zip(call_results.iter()) {
                if self.resolve(*ret_val) != *call_res {
                    return Ok(false);
                }
            }
        }
        let mut param_locs = std::mem::take(&mut self.arg_locs);
        let stack_bytes = match classify_params_for(self.abi, sig.call_conv, &sig.params, None, &mut param_locs) {
            Ok(bytes) => bytes,
            Err(_) => {
                self.arg_locs = param_locs;
                return Ok(false);
            }
        };
        let has_stack_arg = stack_bytes != 0
            || param_locs.iter().any(|loc| {
                matches!(
                    loc,
                    ArgLoc::Stack { .. } | ArgLoc::StackPair { .. } | ArgLoc::IntAndStack { .. } | ArgLoc::ByVal { .. }
                )
            });
        self.arg_locs = param_locs;
        if has_stack_arg {
            return Ok(false);
        }
        if let Some(target) = dead_return_block {
            self.reachable.remove(target);
        }
        let (target, skip) = self.call_target(callee, args)?;
        let uses = self.call_args_for_inner(sig.call_conv, &sig.params, None, &args[skip..], true)?;
        self.push(MInst::TailCall { target, uses });
        self.end();
        Ok(true)
    }

    pub fn lower_tail_call(&mut self, callee: nanorust_ir::Callee, args: &[Value]) -> Lowered<()> {
        let sig = self.callee_signature(callee);
        if sig.call_conv != self.sig.call_conv {
            return unsupported("tail call across calling conventions");
        }
        if sig.variadic.is_some() || self.sig.variadic.is_some() {
            return unsupported("variadic tail call");
        }
        let caller_sret = self.sig.params.first().is_some_and(|p| matches!(p.kind, ParamKind::Sret));
        let callee_sret = sig.params.first().is_some_and(|p| matches!(p.kind, ParamKind::Sret));
        if caller_sret != callee_sret {
            return unsupported("tail call with mismatched sret");
        }
        if !self.sig.returns.is_empty() && sig.returns != self.sig.returns {
            return unsupported("tail call with mismatched return signature");
        }
        let mut callee_locs = Vec::new();
        let callee_stack_bytes = classify_params_for(self.abi, sig.call_conv, &sig.params, None, &mut callee_locs)?;
        if callee_stack_bytes > 0 {
            let mut caller_locs = Vec::new();
            let caller_stack_bytes =
                classify_params_for(self.abi, self.sig.call_conv, &self.sig.params, self.sig.variadic, &mut caller_locs)?;
            if callee_stack_bytes > caller_stack_bytes {
                return unsupported("tail call with more stack arguments than caller");
            }
            if callee_locs.iter().any(|loc| matches!(loc, ArgLoc::ByVal { .. }))
                || caller_locs.iter().any(|loc| matches!(loc, ArgLoc::ByVal { .. }))
            {
                return unsupported("tail call with byval stack arguments");
            }
        }
        let (target, skip) = self.call_target(callee, args)?;
        let uses = self.call_args_for_inner(sig.call_conv, &sig.params, None, &args[skip..], true)?;
        self.push(MInst::TailCall { target, uses });
        self.end();
        Ok(())
    }

    pub fn emit_call_with(
        &mut self,
        target: CallTarget,
        sig: &Signature,
        args: &[Value],
        results: Option<IrInst>,
        landing_pad: u32,
    ) -> Lowered<()> {
        self.emit_call_parts_for(
            sig.call_conv,
            target,
            &sig.params,
            &sig.returns,
            sig.variadic,
            args,
            results,
            landing_pad,
        )
    }

    #[allow(clippy::too_many_arguments)]
    pub fn emit_call_parts(
        &mut self,
        target: CallTarget,
        params: &[nanorust_ir::AbiParam],
        return_params: &[nanorust_ir::AbiParam],
        variadic: Option<u32>,
        args: &[Value],
        results: Option<IrInst>,
        landing_pad: u32,
    ) -> Lowered<()> {
        self.emit_call_parts_for(CallConv::C, target, params, return_params, variadic, args, results, landing_pad)
    }

    #[allow(clippy::too_many_arguments)]
    pub fn emit_call_parts_for(
        &mut self,
        call_conv: CallConv,
        target: CallTarget,
        params: &[nanorust_ir::AbiParam],
        return_params: &[nanorust_ir::AbiParam],
        variadic: Option<u32>,
        args: &[Value],
        results: Option<IrInst>,
        landing_pad: u32,
    ) -> Lowered<()> {
        let uses = self.call_args_for(call_conv, params, variadic, args)?;
        let mut returns = std::mem::take(&mut self.arg_locs);
        classify_returns_for(self.abi, return_params, &mut returns)?;
        let mut defs = PRegSet::EMPTY;
        for loc in &returns {
            match *loc {
                ArgLoc::Int(number) => defs.insert(int_preg(number)),
                ArgLoc::IntPair(lo, hi) => {
                    defs.insert(int_preg(lo));
                    defs.insert(int_preg(hi));
                }
                ArgLoc::Float(number) => defs.insert(float_preg(number)),
                _ => unreachable!("returns live in registers"),
            }
        }
        self.has_calls = true;
        self.push(MInst::Call {
            target,
            uses,
            defs,
            clobbers: self.call_clobbers_for(call_conv),
            landing_pad,
        });
        let Some(inst) = results else {
            self.arg_locs = returns;
            return Ok(());
        };
        for (index, loc) in returns.iter().enumerate() {
            let vals = self.result(inst, index);
            match (*loc, vals) {
                (ArgLoc::Int(number), Vals::One(dst)) => self.push(MInst::Copy {
                    class: RegClass::Int,
                    dst: Reg::Virtual(dst),
                    src: int_reg(number),
                }),
                (ArgLoc::IntPair(lo_number, hi_number), Vals::Two(lo, hi)) => {
                    self.push(MInst::Copy {
                        class: RegClass::Int,
                        dst: Reg::Virtual(lo),
                        src: int_reg(lo_number),
                    });
                    self.push(MInst::Copy {
                        class: RegClass::Int,
                        dst: Reg::Virtual(hi),
                        src: int_reg(hi_number),
                    });
                }
                (ArgLoc::Float(number), Vals::One(dst)) if self.func.vreg_class(dst) == RegClass::Int => {
                    self.int_from_vector_reg(dst, number)
                }
                (ArgLoc::Float(number), Vals::One(dst)) => self.push(MInst::Copy {
                    class: RegClass::Float,
                    dst: Reg::Virtual(dst),
                    src: float_reg(number),
                }),
                _ => unreachable!("return shape matches its location"),
            }
        }
        self.arg_locs = returns;
        Ok(())
    }

    pub fn lower_return(&mut self, args: &[Value]) -> Lowered<()> {
        let mut returns = std::mem::take(&mut self.arg_locs);
        classify_returns_for(self.abi, &self.sig.returns, &mut returns)?;
        let mut uses = PRegSet::EMPTY;
        let mut moves = std::mem::take(&mut self.moves);
        moves.clear();
        for (index, (arg, loc)) in args.iter().zip(returns.iter()).enumerate() {
            let kind = self.sig.returns[index].kind;
            let ty = self.sig.returns[index].ty;
            if let ArgLoc::Float(number) = *loc
                && ty == Type::I64
            {
                let resolved = self.resolve(*arg);
                if let Some(fp) = self.vector_param_fp.get(&resolved).copied() {
                    moves.push((float_reg(number), fp, RegClass::Float));
                    uses.insert(float_preg(number));
                    continue;
                }
                if let ValueDef::Result(prod, 0) = self.body.values[resolved].def
                    && let InstData::ExtractLane {
                        lanes: nanorust_ir::Lanes::I64x2,
                        lane,
                        arg: vec,
                    } = self.body.insts[prod]
                    && !self.is_absorbed_value(vec)
                {
                    let vec_reg = self.get_one(vec)?;
                    let out = if lane == 0 {
                        vec_reg
                    } else {
                        let tmp = self.float();
                        self.neon(
                            crate::neon::Neon::DupScalar {
                                elem: crate::neon::Elem::D,
                                rd: v(0),
                                rn: v(1),
                                index: lane,
                            },
                            &[def(tmp), use_(vec_reg)],
                        );
                        tmp
                    };
                    moves.push((float_reg(number), out, RegClass::Float));
                    uses.insert(float_preg(number));
                    continue;
                }
            }
            let vals = self.get(*arg)?;
            match (*loc, vals) {
                (ArgLoc::Int(number), Vals::One(reg)) => {
                    let reg = self.extend_for_abi(kind, ty, reg, *arg);
                    moves.push((int_reg(number), reg, RegClass::Int));
                    uses.insert(int_preg(number));
                }
                (ArgLoc::IntPair(lo_number, hi_number), Vals::Two(lo, hi)) => {
                    moves.push((int_reg(lo_number), lo, RegClass::Int));
                    moves.push((int_reg(hi_number), hi, RegClass::Int));
                    uses.insert(int_preg(lo_number));
                    uses.insert(int_preg(hi_number));
                }
                (ArgLoc::Float(number), Vals::One(reg)) if self.func.vreg_class(reg) == RegClass::Int => {
                    let bits = self.vector_reg_from_int(reg);
                    moves.push((float_reg(number), bits, RegClass::Float));
                    uses.insert(float_preg(number));
                }
                (ArgLoc::Float(number), Vals::One(reg)) => {
                    moves.push((float_reg(number), reg, RegClass::Float));
                    uses.insert(float_preg(number));
                }
                _ => unreachable!("return shape matches its location"),
            }
        }
        for &(dst, src, class) in &moves {
            self.push(MInst::Copy {
                class,
                dst,
                src: Reg::Virtual(src),
            });
        }
        self.arg_locs = returns;
        self.moves = moves;
        self.push(MInst::Ret { uses });
        Ok(())
    }

    pub fn fp_unary(&mut self, op: FpUnOp, ty: Type, dst: VReg, src: VReg) {
        self.op(
            Inst::FpUnary {
                op,
                ty: fp_of(ty),
                rd: v(0),
                rn: v(1),
            },
            &[def(dst), use_(src)],
        );
    }

    fn is_carry_bit(&self, value: Value, depth: u32) -> bool {
        match self.body.values[self.resolve(value)].def {
            ValueDef::Result(inst, 1) => matches!(self.body.insts[inst], InstData::Overflow { .. }),
            ValueDef::Result(inst, 0) => match self.body.insts[inst] {
                InstData::Icmp { .. } => true,
                InstData::Binary {
                    op: nanorust_ir::BinaryOp::Bor | nanorust_ir::BinaryOp::Band | nanorust_ir::BinaryOp::Bxor,
                    args,
                } => depth > 0 && self.is_carry_bit(args[0], depth - 1) && self.is_carry_bit(args[1], depth - 1),
                _ => false,
            },
            _ => false,
        }
    }

    fn chain_carry(&mut self, from: IrInst, to: IrInst) {
        if self.has_fused.contains(from) {
            if let Fused::AddCarry { carry_out_in_flags, .. } = &mut self.fused_pool[self.fused_slot[from] as usize] {
                *carry_out_in_flags = true;
            }
        } else if let InstData::Overflow { op, args } = self.body.insts[from] {
            let op = if op == nanorust_ir::OverflowOp::Uadd {
                AddOp::Add
            } else {
                AddOp::Sub
            };
            let carry_out = self.body.inst_results(from)[1];
            self.set_fused(
                &from,
                Fused::AddCarry {
                    op,
                    a: args[0],
                    b: args[1],
                    carry: None,
                    carry_out: Some(carry_out),
                    carry_in_flags: false,
                    carry_out_in_flags: true,
                },
            );
        }
        if let Fused::AddCarry { carry_in_flags, .. } = &mut self.fused_pool[self.fused_slot[to] as usize] {
            *carry_in_flags = true;
        }
    }

    pub fn is_absorbed_value(&self, value: Value) -> bool {
        let resolved = self.resolve(value);
        match self.body.values[resolved].def {
            ValueDef::Result(inst, 0) => self.absorbed.contains(inst),
            _ => false,
        }
    }

    pub fn shift_amount_in_range(&self, amount: Value, bits: u32) -> bool {
        if nanorust_sim_core::armed(nanorust_sim_core::Canary::Aarch64NarrowShiftSkipsMask) {
            return true;
        }
        let mask = self.value_type(amount).mask();
        let below = |value: Value| self.const_of(value).is_some_and(|imm| imm & mask < u128::from(bits));
        match self.defining(amount) {
            Some(InstData::Iconst { .. }) => below(amount),
            Some(&InstData::Binary {
                op: nanorust_ir::BinaryOp::Band,
                args,
            }) => below(args[0]) || below(args[1]),
            _ => false,
        }
    }

    pub fn has_fused_value(&self, value: Value) -> bool {
        let resolved = self.resolve(value);
        match self.body.values[resolved].def {
            ValueDef::Result(inst, 0) => self.has_fused.contains(inst),
            _ => false,
        }
    }

    fn extend_index_i32(&self, val: Value) -> Option<(Value, IndexExtend, IrInst)> {
        let resolved = self.resolve(val);
        let ValueDef::Result(prod, 0) = self.body.values[resolved].def else {
            return None;
        };
        match self.body.insts[prod] {
            InstData::Cast { op, arg, .. } if self.value_type(arg) == Type::I32 => {
                let extend = match op {
                    nanorust_ir::CastOp::Zext => IndexExtend::Uxtw,
                    nanorust_ir::CastOp::Sext => IndexExtend::Sxtw,
                    _ => return None,
                };
                Some((arg, extend, prod))
            }
            InstData::Binary {
                op: nanorust_ir::BinaryOp::Band,
                args: [a, b],
            } if matches!(self.value_type(resolved), Type::I64 | Type::Ptr) => {
                if self.const_of(b).is_some_and(|c| c == 0xffff_ffff) {
                    Some((a, IndexExtend::Uxtw, prod))
                } else if self.const_of(a).is_some_and(|c| c == 0xffff_ffff) {
                    Some((b, IndexExtend::Uxtw, prod))
                } else {
                    None
                }
            }
            _ => None,
        }
    }

    pub fn index_plan(&self, addr: Value, offset: i64, ty: Type) -> Option<IndexPlan> {
        if offset != 0 || ty == Type::I128 {
            return None;
        }
        let addr = self.resolve(addr);
        if self.use_counts[addr] != 1 {
            return None;
        }
        let ValueDef::Result(add, 0) = self.body.values[addr].def else {
            return None;
        };
        let InstData::Binary {
            op: nanorust_ir::BinaryOp::Iadd,
            args,
        } = self.body.insts[add]
        else {
            return None;
        };
        if self.const_of(args[0]).is_some() || self.const_of(args[1]).is_some() {
            return None;
        }
        let bytes = u128::from(ty.bytes());
        for (base, index) in [(args[0], args[1]), (args[1], args[0])] {
            let index = self.resolve(index);
            if let ValueDef::Result(scale_inst, 0) = self.body.values[index].def
                && bytes > 1
            {
                let scaled_inner = match self.body.insts[scale_inst] {
                    InstData::Binary {
                        op: nanorust_ir::BinaryOp::Ishl,
                        args: shifted,
                    } => {
                        let amount = self.const_of(shifted[1]).map(|imm| imm & self.value_type(shifted[1]).mask());
                        if amount == Some(u128::from(bytes.trailing_zeros())) {
                            Some(shifted[0])
                        } else {
                            None
                        }
                    }
                    InstData::Binary {
                        op: nanorust_ir::BinaryOp::Imul,
                        args: margs,
                    } => [(margs[0], margs[1]), (margs[1], margs[0])].into_iter().find_map(|(v, c)| {
                        let imm = self.const_of(c)? & self.value_type(c).mask();
                        (imm == bytes).then_some(v)
                    }),
                    _ => None,
                };
                if let Some(inner) = scaled_inner {
                    let scale_single = self.use_counts[index] == 1;
                    let mut absorbed = [Some(add), scale_single.then_some(scale_inst), None];
                    if let Some((w, extend, cast_inst)) = self.extend_index_i32(inner) {
                        if scale_single && self.use_counts[self.resolve(inner)] == 1 {
                            absorbed[2] = Some(cast_inst);
                        }
                        return Some(IndexPlan {
                            base,
                            index: w,
                            extend,
                            shift: true,
                            absorbed,
                        });
                    }
                    return Some(IndexPlan {
                        base,
                        index: inner,
                        extend: IndexExtend::Lsl,
                        shift: true,
                        absorbed,
                    });
                }
            }
            if let Some((w, extend, cast_inst)) = self.extend_index_i32(index) {
                let cast_single = self.use_counts[index] == 1;
                return Some(IndexPlan {
                    base,
                    index: w,
                    extend,
                    shift: false,
                    absorbed: [Some(add), cast_single.then_some(cast_inst), None],
                });
            }
        }
        Some(IndexPlan {
            base: args[0],
            index: args[1],
            extend: IndexExtend::Lsl,
            shift: false,
            absorbed: [Some(add), None, None],
        })
    }

    fn sym_mem_plan(&mut self, addr: Value, offset: i64, ty: Type) -> Option<MemAddr> {
        if ty == Type::I128 || self.use_count(addr) != 1 {
            return None;
        }
        let (data, base_off) = match self.defining(addr).copied()? {
            InstData::DataAddr { data, offset: data_off } => (data, i64::from(data_off)),
            _ => return None,
        };
        let data_obj = &self.module.datas[data];
        if data_obj.tls || !self.symbol_is_local(SymbolRef::Data(data)) {
            return None;
        }
        let access = ty.bytes();
        if !matches!(access, 1 | 2 | 4 | 8 | 16) || data_obj.align < access {
            return None;
        }
        let total = base_off.checked_add(offset)?;
        if !(-(1 << 20)..(1 << 20)).contains(&total) || total.rem_euclid(i64::from(access)) != 0 {
            return None;
        }
        let symbol = self.symbol(RelocTarget::Symbol(SymbolRef::Data(data)));
        Some(MemAddr::Sym {
            symbol,
            addend: total as i32,
        })
    }

    pub fn access_addr(&mut self, addr: Value, offset: i64, ty: Type) -> Lowered<MemAddr> {
        if let Some(sym_addr) = self.sym_mem_plan(addr, offset, ty) {
            return Ok(sym_addr);
        }
        if let Some(plan) = self.index_plan(addr, offset, ty) {
            let base = self.get_one(plan.base)?;
            let index = self.get_one(plan.index)?;
            return Ok(MemAddr::Indexed {
                base,
                index,
                extend: plan.extend,
                shift: plan.shift,
            });
        }
        self.mem_addr(addr, offset)
    }

    pub fn mem_addr(&mut self, addr: Value, offset: i64) -> Lowered<MemAddr> {
        if let Some(InstData::StackAddr { slot, offset: base }) = self.defining(addr).copied() {
            return Ok(MemAddr::Slot {
                slot: slot.0,
                offset: i64::from(base) + offset,
            });
        }
        match self.offset_fold(addr, offset) {
            Some(OffsetFold::Slot { slot, offset }) => Ok(MemAddr::Slot { slot, offset }),
            Some(OffsetFold::Base { base, offset }) => {
                let base = self.get_one(base)?;
                Ok(MemAddr::Base { base, offset })
            }
            None => {
                let base = self.get_one(addr)?;
                Ok(MemAddr::Base { base, offset })
            }
        }
    }

    fn offset_fold(&self, addr: Value, offset: i64) -> Option<OffsetFold> {
        if self.has_fused_value(addr) {
            return None;
        }
        let (base_val, imm) = match self.defining(addr).copied()? {
            InstData::Binary {
                op: nanorust_ir::BinaryOp::Iadd,
                args: [a, b],
            } => {
                if let Some(raw) = self.const_of(b) {
                    let imm = i64::try_from(self.value_type(b).sign_extend(raw)).ok()?;
                    (a, imm)
                } else {
                    let raw = self.const_of(a)?;
                    let imm = i64::try_from(self.value_type(a).sign_extend(raw)).ok()?;
                    (b, imm)
                }
            }
            InstData::Binary {
                op: nanorust_ir::BinaryOp::Isub,
                args: [a, b],
            } => {
                let raw = self.const_of(b)?;
                let imm = i64::try_from(self.value_type(b).sign_extend(raw)).ok()?;
                (a, imm.checked_neg()?)
            }
            _ => return None,
        };
        if let Some(InstData::StackAddr { slot, offset: base }) = self.defining(base_val).copied() {
            let total = imm.checked_add(offset).and_then(|total| total.checked_add(i64::from(base)))?;
            return Some(OffsetFold::Slot {
                slot: slot.0,
                offset: total,
            });
        }
        if self.use_count(addr) != 1 || self.is_remat(base_val) || self.is_absorbed_value(base_val) {
            return None;
        }
        Some(OffsetFold::Base {
            base: base_val,
            offset: imm.checked_add(offset)?,
        })
    }

    pub fn mem(&mut self, op: MemOp, rt: VReg, addr: MemAddr) {
        let load = op.info().load;
        let rt_operand = if load { def(rt) } else { use_(rt) };
        let vector = op.info().vector;
        let rt_hw = if vector { v(0) } else { x(0) };
        match addr {
            MemAddr::Slot { slot, offset } => self.push(MInst::SlotMem {
                op,
                rt: Reg::Virtual(rt),
                slot,
                offset,
            }),
            MemAddr::Sym { symbol, addend } => self.push(MInst::SymMem {
                op,
                rt: Reg::Virtual(rt),
                symbol,
                addend,
            }),
            MemAddr::Indexed {
                base,
                index,
                extend,
                shift,
            } => self.op(
                Inst::Mem {
                    op,
                    rt: rt_hw,
                    addr: Addr::Register {
                        base: x(1),
                        index: x(2),
                        extend,
                        shift,
                    },
                },
                &[rt_operand, use_(base), use_(index)],
            ),
            MemAddr::Base { base, offset } => {
                let scale = i64::from(op.info().access_bytes);
                let address = if offset >= 0 && offset % scale == 0 && offset / scale < 4096 {
                    Some(Addr::Scaled {
                        base: x(1),
                        offset: offset as u32,
                    })
                } else if (-256..256).contains(&offset) {
                    Some(Addr::Unscaled {
                        base: x(1),
                        offset: offset as i16,
                    })
                } else {
                    None
                };
                if let Some(address) = address {
                    self.op(
                        Inst::Mem {
                            op,
                            rt: rt_hw,
                            addr: address,
                        },
                        &[rt_operand, use_(base)],
                    );
                } else {
                    let index = self.imm_reg(offset as u64, Size::X);
                    let address = Addr::Register {
                        base: x(1),
                        index: x(2),
                        extend: crate::inst::IndexExtend::Lsl,
                        shift: false,
                    };
                    self.op(
                        Inst::Mem {
                            op,
                            rt: rt_hw,
                            addr: address,
                        },
                        &[rt_operand, use_(base), use_(index)],
                    );
                }
            }
        }
    }
    pub fn store_zero(&mut self, op: MemOp, addr: MemAddr) {
        match addr {
            MemAddr::Slot { slot, offset } => self.push(MInst::SlotZero { op, slot, offset }),
            MemAddr::Sym { symbol, addend } => self.push(MInst::SymZero { op, symbol, addend }),
            MemAddr::Indexed {
                base,
                index,
                extend,
                shift,
            } => self.op(
                Inst::Mem {
                    op,
                    rt: Hw::ZR,
                    addr: Addr::Register {
                        base: x(0),
                        index: x(1),
                        extend,
                        shift,
                    },
                },
                &[use_(base), use_(index)],
            ),
            MemAddr::Base { base, offset } => {
                let scale = i64::from(op.info().access_bytes);
                let address = if offset >= 0 && offset % scale == 0 && offset / scale < 4096 {
                    Some(Addr::Scaled {
                        base: x(0),
                        offset: offset as u32,
                    })
                } else if (-256..256).contains(&offset) {
                    Some(Addr::Unscaled {
                        base: x(0),
                        offset: offset as i16,
                    })
                } else {
                    None
                };
                if let Some(address) = address {
                    self.op(
                        Inst::Mem {
                            op,
                            rt: Hw::ZR,
                            addr: address,
                        },
                        &[use_(base)],
                    );
                } else {
                    let index = self.imm_reg(offset as u64, Size::X);
                    let address = Addr::Register {
                        base: x(0),
                        index: x(1),
                        extend: crate::inst::IndexExtend::Lsl,
                        shift: false,
                    };
                    self.op(
                        Inst::Mem {
                            op,
                            rt: Hw::ZR,
                            addr: address,
                        },
                        &[use_(base), use_(index)],
                    );
                }
            }
        }
    }

    pub fn single_entry_ahead(&self, block: Block) -> bool {
        self.incoming[block] == 1 && self.block_ids[block] > self.current_layout_index
    }
}

enum OffsetFold {
    Slot { slot: u32, offset: i64 },
    Base { base: Value, offset: i64 },
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct IndexPlan {
    pub base: Value,
    pub index: Value,
    pub extend: IndexExtend,
    pub shift: bool,
    pub absorbed: [Option<IrInst>; 3],
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum MemAddr {
    Slot {
        slot: u32,
        offset: i64,
    },
    Sym {
        symbol: Sym,
        addend: i32,
    },
    Base {
        base: VReg,
        offset: i64,
    },
    Indexed {
        base: VReg,
        index: VReg,
        extend: IndexExtend,
        shift: bool,
    },
}

pub fn fmov_imm8(ty: Type, bits: u64) -> Option<u8> {
    let (sign, exponent, fraction) = match ty {
        Type::F64 => {
            if bits & ((1u64 << 48) - 1) != 0 {
                return None;
            }
            ((bits >> 63) as u8, ((bits >> 52) & 0x7ff) as i32 - 1023, ((bits >> 48) & 0xf) as u8)
        }
        Type::F32 => {
            let bits = bits as u32;
            if bits & ((1u32 << 19) - 1) != 0 {
                return None;
            }
            ((bits >> 31) as u8, ((bits >> 23) & 0xff) as i32 - 127, ((bits >> 19) & 0xf) as u8)
        }
        _ => return None,
    };
    if !(-3..=4).contains(&exponent) {
        return None;
    }
    let (b, cd) = if exponent >= 1 {
        (0u8, (exponent - 1) as u8)
    } else {
        (1u8, (exponent + 3) as u8)
    };
    Some((sign << 7) | (b << 6) | (cd << 4) | fraction)
}

pub fn mov_imm_single(value: u64, size: Size) -> bool {
    let value = if size == Size::W { value & 0xffff_ffff } else { value };
    let chunks = if size == Size::W { 2 } else { 4 };
    let all_halves: [u16; 4] = std::array::from_fn(|i| (value >> (16 * i)) as u16);
    let halves = &all_halves[..chunks];
    let zeros = halves.iter().filter(|&&h| h == 0).count();
    let ones = halves.iter().filter(|&&h| h == 0xffff).count();
    if zeros >= chunks - 1 || ones >= chunks - 1 || logical_immediate(value, size).is_some() {
        return true;
    }
    size == Size::X
        && value <= u64::from(u32::MAX)
        && (all_halves[0] == 0xffff || all_halves[1] == 0xffff || logical_immediate(value, Size::W).is_some())
}

pub struct LoweredFunction {
    pub outgoing_bytes: u32,
    pub outgoing_align: u32,
    pub has_landing_pads: bool,
    pub has_calls: bool,
    pub vector: bool,
    pub call_conv: CallConv,
    pub scratch: Scratch,
}

fn swap_chunk_at(lower: &Lower<'_>, body: &Body, insts: &[IrInst], pos: usize) -> Option<(Value, i32, Value, i32, u8)> {
    if pos + 3 >= insts.len() {
        return None;
    }
    let (i0, i1, i2, i3) = (insts[pos], insts[pos + 1], insts[pos + 2], insts[pos + 3]);
    for i in [i0, i1, i2, i3] {
        if lower.absorbed.contains(i) || lower.has_fused.contains(i) {
            return None;
        }
    }
    let (
        InstData::Load {
            ty: t0,
            offset: oa,
            addr: a,
            flags: fa,
        },
        InstData::Load {
            ty: t1,
            offset: ob,
            addr: b,
            flags: fb,
        },
        InstData::Store {
            offset: so0,
            args: sa0,
            flags: sf0,
        },
        InstData::Store {
            offset: so1,
            args: sa1,
            flags: sf1,
        },
    ) = (body.insts[i0], body.insts[i1], body.insts[i2], body.insts[i3])
    else {
        return None;
    };
    if fa.volatile || fb.volatile || sf0.volatile || sf1.volatile {
        return None;
    }
    let chunk_bytes = if matches!(t0, Type::I64 | Type::Ptr) && matches!(t1, Type::I64 | Type::Ptr) {
        8u8
    } else if t0 == Type::V128 && t1 == Type::V128 {
        16u8
    } else {
        return None;
    };
    let va = lower.resolve(body.inst_results(i0)[0]);
    let vb = lower.resolve(body.inst_results(i1)[0]);
    if lower.use_counts[va] != 1 || lower.use_counts[vb] != 1 {
        return None;
    }
    let ra = lower.resolve(a);
    let rb = lower.resolve(b);
    let forward = lower.resolve(sa0[0]) == vb
        && lower.resolve(sa0[1]) == ra
        && so0 == oa
        && lower.resolve(sa1[0]) == va
        && lower.resolve(sa1[1]) == rb
        && so1 == ob;
    let reverse = lower.resolve(sa0[0]) == va
        && lower.resolve(sa0[1]) == rb
        && so0 == ob
        && lower.resolve(sa1[0]) == vb
        && lower.resolve(sa1[1]) == ra
        && so1 == oa;
    if forward || reverse {
        Some((ra, oa, rb, ob, chunk_bytes))
    } else {
        None
    }
}

#[allow(clippy::too_many_arguments)]
fn swap_bases_disjoint(
    lower: &Lower<'_>,
    body: &Body,
    sig: &Signature,
    entry: Block,
    a: Value,
    off_a: i32,
    b: Value,
    off_b: i32,
    bytes: i64,
) -> bool {
    let ra = lower.resolve(a);
    let rb = lower.resolve(b);
    if ra == rb {
        let a0 = i64::from(off_a);
        let b0 = i64::from(off_b);
        return a0 + bytes <= b0 || b0 + bytes <= a0;
    }
    let is_noalias_param = |v: Value| -> Option<usize> {
        if let ValueDef::Param(block, index) = body.values[v].def
            && block == entry
            && let Some(param) = sig.params.get(index as usize)
            && matches!(param.kind, ParamKind::NoAlias { .. })
        {
            return Some(index as usize);
        }
        None
    };
    let stack_slot = |v: Value| -> Option<nanorust_ir::StackSlot> {
        if let ValueDef::Result(inst, 0) = body.values[v].def
            && let InstData::StackAddr { slot, .. } = body.insts[inst]
        {
            return Some(slot);
        }
        None
    };
    if let (Some(pa), Some(pb)) = (is_noalias_param(ra), is_noalias_param(rb))
        && pa != pb
    {
        return true;
    }
    if let (Some(sa), Some(sb)) = (stack_slot(ra), stack_slot(rb))
        && sa != sb
    {
        return true;
    }
    (is_noalias_param(ra).is_some() && stack_slot(rb).is_some()) || (stack_slot(ra).is_some() && is_noalias_param(rb).is_some())
}

fn match_wide_swap(
    lower: &Lower<'_>,
    body: &Body,
    sig: &Signature,
    entry: Block,
    insts: &[IrInst],
    pos: usize,
) -> Option<(usize, Value, i32, Value, i32, u8)> {
    let (a, off_a, b, off_b, chunk_bytes) = swap_chunk_at(lower, body, insts, pos)?;
    let step = i32::from(chunk_bytes);
    let check_chunk = |k: usize| -> bool {
        let Some((ak, oak, bk, obk, ck)) = swap_chunk_at(lower, body, insts, pos + 4 * k) else {
            return false;
        };
        ck == chunk_bytes
            && ak == a
            && bk == b
            && off_a.checked_add((k as i32) * step) == Some(oak)
            && off_b.checked_add((k as i32) * step) == Some(obk)
    };
    if chunk_bytes == 16 {
        if check_chunk(1) && swap_bases_disjoint(lower, body, sig, entry, a, off_a, b, off_b, 32) {
            return Some((8, a, off_a, b, off_b, 32));
        }
        return None;
    }
    if check_chunk(1) && check_chunk(2) && check_chunk(3) && swap_bases_disjoint(lower, body, sig, entry, a, off_a, b, off_b, 32) {
        return Some((16, a, off_a, b, off_b, 32));
    }
    if check_chunk(1) && swap_bases_disjoint(lower, body, sig, entry, a, off_a, b, off_b, 16) {
        return Some((8, a, off_a, b, off_b, 16));
    }
    None
}
