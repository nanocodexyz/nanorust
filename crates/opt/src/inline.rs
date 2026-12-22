use nanorust_ir::{
    Block, BlockCall, Body, Callee, FuncId, Inst, InstData, JumpTable, Linkage, Module, ParamKind, StackSlot, Value, ValueDef,
};
use nanorust_sim_core::{Canary, armed};
use std::cell::RefCell;
use std::collections::VecDeque;

pub const INLINE_COST_MAX: u32 = 80;
pub const INLINE_HINT_COST_MAX: u32 = 200;
pub const INLINE_ALWAYS_COST_MAX: u32 = 4_000;
pub const INLINE_SITE_COST_FACTOR: u32 = 2;
pub const INLINE_SLOT_ARG_BONUS: u32 = 20;
pub const INLINE_SRET_SLOT_BONUS: u32 = 56;
pub const INLINE_CONST_ARG_BONUS: u32 = 36;
pub const INLINE_FUNC_ARG_BONUS: u32 = 40;
pub const INLINE_SINGLE_SITE_COST_MAX: u32 = 360;
pub const INLINE_SINGLE_SITE_SLOT_COST_MAX: u32 = 480;
pub const INLINE_SINGLE_SITE_LOOP_COST_MAX: u32 = 680;
pub const INLINE_SINGLE_SITE_LOOP_SLOT_COST_MAX: u32 = 960;
pub const INLINE_MULTI_SITE_INSTS_MAX: usize = 128;
pub const INLINE_MULTI_SITE_HINT_INSTS_MAX: usize = 280;
pub const INLINE_INVOKE_CALL_PENALTY: u32 = 14;
pub const INLINE_SCC_COST_MAX: u32 = 100;
pub const INLINE_SCC_LOOP_COST_MAX: u32 = 200;
pub const INLINE_SCC_MEMBERS_MAX: usize = 16;
pub const INLINE_SCC_SITES_MAX: usize = 4;
pub const INLINE_COLD_INSTS_MAX: usize = 4;
pub const INLINE_COLD_BLOCK_COST_MAX: u32 = 2;
pub const INLINE_PRUNED_SITE_COST_MAX: u32 = 32;
pub const CALLER_INSTS_MAX: usize = 3_200;
pub const CALLER_ALWAYS_INSTS_MAX: usize = 36_000;
pub const CALLER_GROWTH_FACTOR: usize = 4;
pub const CALLER_GROWTH_SLACK: usize = 700;
pub const INLINE_SPECIALIZE_INSTS_MAX: usize = 256;
pub const INLINE_SPECIALIZE_ROUNDS: usize = 2;
pub const INLINE_SPECIALIZED_COST_MAX: u32 = 48;
pub const INLINE_BIG_CALLER_COST_MAX: u32 = 96;
pub const INLINE_BIG_CALLER_HOT_MAX: usize = 48;
pub const INLINE_BIG_CALLER_GROWTH: usize = 1_600;
pub const INLINE_LARGE_WRAPPER_HOT_MAX: usize = 200;
pub const INLINE_CASCADE_DEPTH_MAX: u8 = 4;
pub const INLINE_CASCADE_BLOCKS_MAX: usize = 512;
pub const INLINE_TINY_FEATURE_LEAF_MAX: usize = 24;
pub const INLINE_TINY_FEATURE_LEAF_SIZE_MAX: usize = 12;

fn is_tiny_feature_leaf(
    callee_function: &nanorust_ir::Function,
    callee_has_loop: bool,
    callee_has_hot_call: bool,
    callee_hot: usize,
    cost: u32,
    callee_slots: u32,
    profile: crate::OptProfile,
) -> bool {
    let has_isa = (callee_function.target_features & !nanorust_ir::features::NO_CX16) != 0;
    if !has_isa || callee_has_loop || callee_has_hot_call || callee_slots > 64 {
        return false;
    }
    let max_insts = if profile.is_size() {
        INLINE_TINY_FEATURE_LEAF_SIZE_MAX
    } else {
        INLINE_TINY_FEATURE_LEAF_MAX
    };
    callee_hot <= max_insts && cost <= max_insts as u32
}

fn block_has_cascade_call(
    module: &Module,
    source: &impl Source,
    caller: FuncId,
    caller_feats: u64,
    unlocked_features: bool,
    body: &Body,
    block: Block,
) -> bool {
    for &inst in &body.blocks[block].insts {
        let inner = match body.insts[inst] {
            InstData::Call {
                callee: Callee::Direct(func),
                ..
            }
            | InstData::Invoke {
                callee: Callee::Direct(func),
                ..
            } => func,
            _ => continue,
        };
        if inner == caller {
            continue;
        }
        let inner_fn = module.func(inner);
        if inner_fn.inline == nanorust_ir::InlineHint::Never {
            continue;
        }
        if inner_fn.target_features & !caller_feats != 0 {
            continue;
        }
        if unlocked_features {
            return true;
        }
        if inner_fn.inline == nanorust_ir::InlineHint::Always {
            return true;
        }
        let inner_cost = source.cost(inner);
        let inner_has_isa = (inner_fn.target_features & !nanorust_ir::features::NO_CX16) != 0;
        if inner_has_isa && inner_cost <= INLINE_TINY_FEATURE_LEAF_MAX as u32 {
            return true;
        }
        if inner_cost <= 16 {
            return true;
        }
        let args = body.inst_args(inst);
        if args.iter().any(|&a| {
            caller_const_of(body, a).is_some()
                || matches!(
                    crate::util::def_data(body, a),
                    Some(InstData::StackAddr { .. } | InstData::FuncAddr { .. })
                )
        }) {
            return true;
        }
    }
    false
}

fn expand_features(mut f: u64) -> u64 {
    use nanorust_ir::features::*;
    if f & (AVX2 | FMA) != 0 {
        f |= AVX;
    }
    if f & AVX != 0 {
        f |= SSE42;
    }
    if f & SSE42 != 0 {
        f |= SSE41;
    }
    if f & SSE41 != 0 {
        f |= SSSE3;
    }
    if f & SSSE3 != 0 {
        f |= SSE3;
    }
    f
}

fn inst_cost(body: &Body, inst: Inst) -> u32 {
    match body.insts[inst] {
        InstData::Iconst { .. } | InstData::Fconst { .. } | InstData::StackAddr { .. } | InstData::Jump { .. } => 0,
        InstData::Call { args, .. } | InstData::TailCall { args, .. } | InstData::Invoke { args, .. } => 3 + args.len() as u32 / 2,
        InstData::Switch { table, .. } => 1 + (body.jump_tables[table].cases.len() as u32) / 2,
        InstData::Memcpy { .. } | InstData::Memmove { .. } => 3,
        InstData::Kernel { kernel, .. } => kernel.info().cost(),
        InstData::Return { .. } => 0,
        InstData::Brif { then_dest, else_dest, .. } => {
            let is_unreach = |call: BlockCall| {
                let insts = &body.blocks[body.block_call(call).block].insts;
                insts.len() == 1 && matches!(body.insts[insts[0]], InstData::Unreachable)
            };
            if is_unreach(then_dest) || is_unreach(else_dest) { 0 } else { 1 }
        }
        _ => 1,
    }
}

fn is_cold_block(body: &Body, block: Block) -> bool {
    if body.blocks[block].cold {
        return true;
    }
    matches!(
        body.terminator(block).map(|inst| body.insts[inst]),
        Some(InstData::Trap | InstData::Unreachable)
    )
}

fn block_cost(body: &Body, block: Block) -> u32 {
    let raw = body.blocks[block]
        .insts
        .iter()
        .fold(0u32, |total, inst| total.saturating_add(inst_cost(body, *inst)));
    if is_cold_block(body, block) {
        let insts = &body.blocks[block].insts;
        let term_trap = body
            .terminator(block)
            .is_some_and(|t| matches!(body.insts[t], InstData::Trap | InstData::Unreachable));
        if insts.len() == 1 && term_trap {
            0
        } else if term_trap {
            if raw <= 12 { 1 } else { (raw / 6).max(1) }
        } else if raw <= 6 {
            raw.min(INLINE_COLD_BLOCK_COST_MAX)
        } else if raw <= 18 {
            INLINE_COLD_BLOCK_COST_MAX
        } else {
            raw / 3
        }
    } else {
        raw
    }
}

fn hot_insts(body: &Body) -> usize {
    let mut total = 0usize;
    for &block in &body.layout {
        if !is_cold_block(body, block) {
            total += body.blocks[block].insts.len();
        }
    }
    total
}

pub fn cost(body: &Body) -> u32 {
    let insts = body
        .layout
        .iter()
        .fold(0u32, |total, block| total.saturating_add(block_cost(body, *block)));
    let sb = slot_bytes(body);
    let slot_pen = if sb > 64 { (sb - 64) / 16 } else { 0 };
    insts.saturating_add(slot_pen)
}

fn caller_const_of(body: &Body, value: Value) -> Option<u128> {
    if let Some(imm) = crate::util::iconst_of(body, value) {
        return Some(imm);
    }
    let resolved = body.resolve(value);
    match crate::util::def_data(body, resolved) {
        Some(InstData::Binary {
            op: nanorust_ir::BinaryOp::Isub,
            args: [lhs, rhs],
        }) => {
            let lhs = body.resolve(lhs);
            let rhs = body.resolve(rhs);
            let mask = body.value_type(resolved).mask();
            if lhs == rhs {
                return Some(0);
            }
            if let Some(InstData::Binary {
                op: nanorust_ir::BinaryOp::Iadd,
                args: [a, b],
            }) = crate::util::def_data(body, lhs)
            {
                let (a, b) = (body.resolve(a), body.resolve(b));
                if a == rhs
                    && let Some(c) = crate::util::iconst_of(body, b)
                {
                    return Some(c & mask);
                }
                if b == rhs
                    && let Some(c) = crate::util::iconst_of(body, a)
                {
                    return Some(c & mask);
                }
            }
            None
        }
        Some(InstData::Cast { op, to, arg }) => {
            let v = caller_const_of(body, arg)?;
            let from = body.value_type(arg);
            match op {
                nanorust_ir::CastOp::Zext => Some(v & from.mask()),
                nanorust_ir::CastOp::Sext => Some((from.sign_extend(v) as u128) & to.mask()),
                nanorust_ir::CastOp::Trunc | nanorust_ir::CastOp::Bitcast => Some(v & to.mask()),
                _ => None,
            }
        }
        _ => None,
    }
}

struct SiteFold {
    cost: u32,
    hot_insts: usize,
    has_hot_call: bool,
    folded_branches: u32,
    const_memops: u32,
}

fn eval_binary_const(ty: nanorust_ir::Type, op: nanorust_ir::BinaryOp, a: u128, b: u128) -> Option<u128> {
    let mask = ty.mask();
    let bits = ty.bits();
    match op {
        nanorust_ir::BinaryOp::Iadd => Some(a.wrapping_add(b) & mask),
        nanorust_ir::BinaryOp::Isub => Some(a.wrapping_sub(b) & mask),
        nanorust_ir::BinaryOp::Imul => Some(a.wrapping_mul(b) & mask),
        nanorust_ir::BinaryOp::Udiv if b != 0 => Some((a & mask) / (b & mask)),
        nanorust_ir::BinaryOp::Urem if b != 0 => Some((a & mask) % (b & mask)),
        nanorust_ir::BinaryOp::Band => Some((a & b) & mask),
        nanorust_ir::BinaryOp::Bor => Some((a | b) & mask),
        nanorust_ir::BinaryOp::Bxor => Some((a ^ b) & mask),
        nanorust_ir::BinaryOp::Ishl => Some(((a & mask) << ((b as u32) & (bits - 1))) & mask),
        nanorust_ir::BinaryOp::Ushr => Some((a & mask) >> ((b as u32) & (bits - 1))),
        nanorust_ir::BinaryOp::Sshr => Some(((ty.sign_extend(a) >> ((b as u32) & (bits - 1))) as u128) & mask),
        _ => None,
    }
}

struct SiteScratch {
    vals_gen: Vec<u32>,
    vals: Vec<u128>,
    base_gen: Vec<u32>,
    base: Vec<Value>,
    pred_count: Vec<u32>,
    seen_gen: Vec<u32>,
    epoch: u32,
    work: VecDeque<Block>,
}

impl SiteScratch {
    const fn new() -> Self {
        Self {
            vals_gen: Vec::new(),
            vals: Vec::new(),
            base_gen: Vec::new(),
            base: Vec::new(),
            pred_count: Vec::new(),
            seen_gen: Vec::new(),
            epoch: 0,
            work: VecDeque::new(),
        }
    }

    fn reset(&mut self, values: usize, blocks: usize) -> u32 {
        if self.vals_gen.len() < values {
            self.vals_gen.resize(values, 0);
            self.vals.resize(values, 0);
            self.base_gen.resize(values, 0);
            self.base.resize(values, Value(0));
        }
        if self.seen_gen.len() < blocks {
            self.seen_gen.resize(blocks, 0);
        }
        self.pred_count.clear();
        self.pred_count.resize(blocks, 0);
        self.epoch = self.epoch.wrapping_add(1);
        if self.epoch == 0 {
            self.vals_gen.fill(0);
            self.base_gen.fill(0);
            self.seen_gen.fill(0);
            self.epoch = 1;
        }
        self.work.clear();
        self.epoch
    }
}

thread_local! {
    static SITE_SCRATCH: RefCell<SiteScratch> = const { RefCell::new(SiteScratch::new()) };
}

fn analyze_site(callee: &Body, caller: &Body, args: &[Value]) -> SiteFold {
    SITE_SCRATCH.with(|cell| {
        let mut sc = cell.borrow_mut();
        let epoch = sc.reset(callee.values.len(), callee.blocks.len());
        let SiteScratch {
            vals_gen,
            vals,
            base_gen,
            base,
            pred_count,
            seen_gen,
            work,
            ..
        } = &mut *sc;
        let entry = callee.entry();
        for (param, arg) in callee.block_params(entry).iter().zip(args.iter()) {
            if let Some(imm) = caller_const_of(caller, *arg) {
                vals_gen[param.index()] = epoch;
                vals[param.index()] = imm;
            }
        }
        for &b in &callee.layout {
            let Some(term) = callee.terminator(b) else { continue };
            match callee.insts[term] {
                InstData::Jump { dest } => {
                    pred_count[callee.block_calls[dest].block.index()] += 1;
                }
                InstData::Brif { then_dest, else_dest, .. } => {
                    pred_count[callee.block_calls[then_dest].block.index()] += 1;
                    pred_count[callee.block_calls[else_dest].block.index()] += 1;
                }
                InstData::Switch { table, .. } => {
                    let data = &callee.jump_tables[table];
                    pred_count[callee.block_calls[data.default].block.index()] += 1;
                    for &(_, dest) in &data.cases {
                        pred_count[callee.block_calls[dest].block.index()] += 1;
                    }
                }
                InstData::Invoke { normal, cleanup, .. } => {
                    pred_count[callee.block_calls[normal].block.index()] += 1;
                    pred_count[callee.block_calls[cleanup].block.index()] += 1;
                }
                _ => {}
            }
        }
        seen_gen[entry.index()] = epoch;
        work.push_back(entry);
        let mut cost: u32 = 0;
        let mut hot_insts: usize = 0;
        let mut folded_hot: usize = 0;
        let mut folded_cost: u32 = 0;
        let mut has_hot_call = false;
        let mut folded_branches: u32 = 0;
        let mut const_memops: u32 = 0;
        while let Some(block) = work.pop_front() {
            let cold = is_cold_block(callee, block);
            cost = cost.saturating_add(block_cost(callee, block));
            if !cold {
                hot_insts += callee.blocks[block].insts.len();
            }
            for &inst in &callee.blocks[block].insts {
                let data = callee.insts[inst];
                let res = callee.inst_results(inst).first().copied();
                match data {
                    InstData::Iconst { imm, .. } => {
                        if let Some(r) = res {
                            vals_gen[r.index()] = epoch;
                            vals[r.index()] = imm;
                        }
                    }
                    InstData::Cast { op, to, arg } => {
                        let arg = callee.resolve(arg);
                        if let Some(r) = res
                            && vals_gen[arg.index()] == epoch
                        {
                            let v = vals[arg.index()];
                            let from = callee.value_type(arg);
                            let out = match op {
                                nanorust_ir::CastOp::Zext => Some(v & from.mask()),
                                nanorust_ir::CastOp::Sext => Some((from.sign_extend(v) as u128) & to.mask()),
                                nanorust_ir::CastOp::Trunc | nanorust_ir::CastOp::Bitcast => Some(v & to.mask()),
                                _ => None,
                            };
                            if let Some(ov) = out {
                                vals_gen[r.index()] = epoch;
                                vals[r.index()] = ov;
                                if !cold {
                                    folded_hot += 1;
                                    folded_cost = folded_cost.saturating_add(inst_cost(callee, inst));
                                }
                            }
                        }
                    }
                    InstData::Binary { op, args: bargs } => {
                        let a0 = callee.resolve(bargs[0]);
                        let a1 = callee.resolve(bargs[1]);
                        let v0 = (vals_gen[a0.index()] == epoch).then(|| vals[a0.index()]);
                        let v1 = (vals_gen[a1.index()] == epoch).then(|| vals[a1.index()]);
                        if let Some(r) = res {
                            if let (Some(av), Some(bv)) = (v0, v1) {
                                if let Some(ov) = eval_binary_const(callee.value_type(a0), op, av, bv) {
                                    vals_gen[r.index()] = epoch;
                                    vals[r.index()] = ov;
                                    if !cold {
                                        folded_hot += 1;
                                        folded_cost = folded_cost.saturating_add(inst_cost(callee, inst));
                                    }
                                }
                            } else if matches!(op, nanorust_ir::BinaryOp::Band | nanorust_ir::BinaryOp::Imul)
                                && (v0 == Some(0) || v1 == Some(0))
                            {
                                vals_gen[r.index()] = epoch;
                                vals[r.index()] = 0;
                            } else if op == nanorust_ir::BinaryOp::Iadd && v1 == Some(0) {
                                let sb = if base_gen[a0.index()] == epoch { base[a0.index()] } else { a0 };
                                base_gen[r.index()] = epoch;
                                base[r.index()] = sb;
                            } else if op == nanorust_ir::BinaryOp::Iadd && v0 == Some(0) {
                                let sb = if base_gen[a1.index()] == epoch { base[a1.index()] } else { a1 };
                                base_gen[r.index()] = epoch;
                                base[r.index()] = sb;
                            } else if op == nanorust_ir::BinaryOp::Isub && v1 == Some(0) {
                                let sb = if base_gen[a0.index()] == epoch { base[a0.index()] } else { a0 };
                                base_gen[r.index()] = epoch;
                                base[r.index()] = sb;
                            }
                        }
                    }
                    InstData::Icmp { cond, args: iargs } => {
                        let a0 = callee.resolve(iargs[0]);
                        let a1 = callee.resolve(iargs[1]);
                        if let Some(r) = res {
                            if vals_gen[a0.index()] == epoch && vals_gen[a1.index()] == epoch {
                                vals_gen[r.index()] = epoch;
                                vals[r.index()] = u128::from(crate::fold::eval_icmp(
                                    callee.value_type(a0),
                                    cond,
                                    vals[a0.index()],
                                    vals[a1.index()],
                                ));
                                if !cold {
                                    folded_hot += 1;
                                    folded_cost = folded_cost.saturating_add(inst_cost(callee, inst));
                                }
                            } else {
                                let b0 = if base_gen[a0.index()] == epoch { base[a0.index()] } else { a0 };
                                let b1 = if base_gen[a1.index()] == epoch { base[a1.index()] } else { a1 };
                                if b0 == b1 {
                                    vals_gen[r.index()] = epoch;
                                    vals[r.index()] = match cond {
                                        nanorust_ir::IntCC::Eq
                                        | nanorust_ir::IntCC::Ule
                                        | nanorust_ir::IntCC::Uge
                                        | nanorust_ir::IntCC::Sle
                                        | nanorust_ir::IntCC::Sge => 1,
                                        nanorust_ir::IntCC::Ne
                                        | nanorust_ir::IntCC::Ult
                                        | nanorust_ir::IntCC::Ugt
                                        | nanorust_ir::IntCC::Slt
                                        | nanorust_ir::IntCC::Sgt => 0,
                                    };
                                }
                            }
                        }
                    }
                    InstData::Select { args: sargs } => {
                        let c = callee.resolve(sargs[0]);
                        let t = callee.resolve(sargs[1]);
                        let f = callee.resolve(sargs[2]);
                        if let Some(r) = res
                            && vals_gen[c.index()] == epoch
                        {
                            let pick = if vals[c.index()] != 0 { t } else { f };
                            if vals_gen[pick.index()] == epoch {
                                vals_gen[r.index()] = epoch;
                                vals[r.index()] = vals[pick.index()];
                            }
                        }
                    }
                    InstData::Memcpy { args: margs, .. } | InstData::Memmove { args: margs, .. } | InstData::Memset { args: margs, .. } => {
                        let len = callee.resolve(margs[2]);
                        if !cold && vals_gen[len.index()] == epoch && vals[len.index()] <= 64 {
                            const_memops = const_memops.saturating_add(1);
                        }
                    }
                    InstData::Call { .. } | InstData::TailCall { .. } | InstData::Invoke { .. } if !cold => {
                        has_hot_call = true;
                    }
                    _ => {}
                }
            }
            let Some(term) = callee.terminator(block) else { continue };
            let term_data = callee.insts[term];
            let term_val = match term_data {
                InstData::Brif { cond, .. } => {
                    let c = callee.resolve(cond).index();
                    (vals_gen[c] == epoch).then(|| vals[c])
                }
                InstData::Switch { arg, .. } => {
                    let a = callee.resolve(arg).index();
                    (vals_gen[a] == epoch).then(|| vals[a])
                }
                _ => None,
            };
            let mut push = |call: BlockCall| {
                let target = callee.block_calls[call].block;
                if pred_count[target.index()] == 1 {
                    let cargs = callee.block_call_args(call);
                    let tparams = callee.block_params(target);
                    for (&tp, &ca) in tparams.iter().zip(cargs.iter()) {
                        let ca = callee.resolve(ca);
                        if vals_gen[ca.index()] == epoch {
                            vals_gen[tp.index()] = epoch;
                            vals[tp.index()] = vals[ca.index()];
                        }
                        if base_gen[ca.index()] == epoch {
                            base_gen[tp.index()] = epoch;
                            base[tp.index()] = base[ca.index()];
                        }
                    }
                }
                if seen_gen[target.index()] != epoch {
                    seen_gen[target.index()] = epoch;
                    work.push_back(target);
                }
            };
            match term_data {
                InstData::Brif { then_dest, else_dest, .. } => match term_val {
                    Some(imm) => {
                        folded_branches = folded_branches.saturating_add(1);
                        if !cold {
                            folded_hot += 1;
                            folded_cost = folded_cost.saturating_add(inst_cost(callee, term));
                        }
                        push(if imm != 0 { then_dest } else { else_dest });
                    }
                    None => {
                        push(then_dest);
                        push(else_dest);
                    }
                },
                InstData::Switch { table, .. } => {
                    let data = &callee.jump_tables[table];
                    match term_val {
                        Some(imm) => {
                            folded_branches = folded_branches.saturating_add(1);
                            let target = data
                                .cases
                                .iter()
                                .find(|&&(val, _)| val == imm)
                                .map_or(data.default, |&(_, dest)| dest);
                            push(target);
                        }
                        None => {
                            push(data.default);
                            for &(_, dest) in &data.cases {
                                push(dest);
                            }
                        }
                    }
                }
                InstData::Jump { dest } => push(dest),
                InstData::Invoke { normal, cleanup, .. } => {
                    push(normal);
                    push(cleanup);
                }
                _ => {}
            }
        }
        SiteFold {
            cost: cost.saturating_sub(folded_cost),
            hot_insts: hot_insts.saturating_sub(folded_hot),
            has_hot_call,
            folded_branches,
            const_memops,
        }
    })
}

fn site_cost(callee: &Body, caller: &Body, args: &[Value], max_bonus_div: u32) -> u32 {
    let const_args = args.iter().filter(|arg| caller_const_of(caller, **arg).is_some()).count() as u32;
    let slot_args = args
        .iter()
        .filter(|arg| matches!(crate::alias::root_of(caller, **arg, 0).0, crate::alias::Root::Slot(_)))
        .count() as u32;
    let func_args = args
        .iter()
        .filter(|arg| {
            matches!(
                crate::util::def_data(caller, **arg),
                Some(InstData::FuncAddr { .. } | InstData::DataAddr { .. })
            )
        })
        .count() as u32;
    let fold = analyze_site(callee, caller, args);
    let total = fold.cost;
    let sb = slot_bytes(callee);
    let slot_pen = if sb > 64 { (sb - 64) / 16 } else { 0 };
    let total = total.saturating_add(slot_pen);
    let bonus = slot_args
        .saturating_mul(INLINE_SLOT_ARG_BONUS)
        .saturating_add(const_args.saturating_mul(INLINE_CONST_ARG_BONUS))
        .saturating_add(func_args.saturating_mul(INLINE_FUNC_ARG_BONUS))
        .saturating_add(fold.const_memops.saturating_mul(24))
        .saturating_add(fold.folded_branches.saturating_mul(12));
    total.saturating_sub(bonus.min(total / max_bonus_div))
}

fn site_hot_insts(callee: &Body, caller: &Body, args: &[Value]) -> usize {
    analyze_site(callee, caller, args).hot_insts
}

fn specialized_cost(module: &Module, callee: &Body, caller: &Body, args: &[Value]) -> u32 {
    let mut body = callee.clone();
    let entry = body.entry();
    let params = body.block_params(entry).to_vec();
    let mut repl = crate::util::Repl::new(&body);
    let mut consts: Vec<Inst> = Vec::new();
    for (&param, &arg) in params.iter().zip(args) {
        let Some(imm) = crate::util::iconst_of(caller, arg) else { continue };
        let ty = body.value_type(param);
        let inst = body.make_inst(InstData::Iconst { ty, imm }, &[ty]);
        repl.set(param, body.inst_results(inst)[0]);
        consts.push(inst);
    }
    for block in body.layout.clone() {
        for index in 0..body.blocks[block].insts.len() {
            let inst = body.blocks[block].insts[index];
            repl.rewrite_inst(&mut body, inst);
        }
    }
    body.blocks[entry].insts.splice(0..0, consts);
    crate::run_function_pass(module, &mut body, crate::Pass::Fold, &[]);
    crate::run_function_pass(module, &mut body, crate::Pass::Cfg, &[]);
    if crate::unroll::run_full(&mut body, crate::unroll::EARLY_UNROLLED_INSTS_MAX) {
        for _ in 0..INLINE_SPECIALIZE_ROUNDS {
            let changed = crate::run_function_pass(module, &mut body, crate::Pass::Fold, &[])
                | crate::run_function_pass(module, &mut body, crate::Pass::Sroa, &[])
                | crate::run_function_pass(module, &mut body, crate::Pass::Cond, &[])
                | crate::run_function_pass(module, &mut body, crate::Pass::Cfg, &[])
                | crate::run_function_pass(module, &mut body, crate::Pass::Dce, &[]);
            if !changed {
                break;
            }
        }
    }
    cost(&body)
}

pub fn resume_func(module: &Module) -> Option<FuncId> {
    module
        .funcs
        .iter()
        .enumerate()
        .find(|(_, function)| {
            function.name == "_Unwind_Resume"
                && function.linkage == Linkage::Import
                && function.sig.params.len() == 1
                && function.sig.params[0].ty == nanorust_ir::Type::Ptr
                && function.sig.returns.is_empty()
        })
        .map(|(index, _)| FuncId(index as u32))
}

pub(crate) fn is_no_alloc_shim_symbol(name: &str) -> bool {
    crate::alias::is_alloc_shim_marker(name)
}

fn is_trivial_resume(body: &Body, target: Block, resume: FuncId) -> bool {
    let mut cur = target;
    let params = body.block_params(cur);
    if params.is_empty() {
        return false;
    }
    let mut exn = params[0];
    for _ in 0..4 {
        let data = &body.blocks[cur];
        if data.catch {
            return false;
        }
        let insts = &data.insts;
        if insts.len() == 1 {
            let InstData::Jump { dest } = body.insts[insts[0]] else {
                return false;
            };
            let call = body.block_call(dest);
            let args = body.list(call.args);
            let next_exn = match body.values[exn].def {
                ValueDef::Param(owner, _) if owner == cur => {
                    let Some(pos) = args.iter().position(|arg| *arg == exn) else {
                        return false;
                    };
                    body.block_params(call.block)[pos]
                }
                _ => exn,
            };
            cur = call.block;
            exn = next_exn;
            continue;
        }
        if insts.len() == 2 {
            let InstData::Call {
                callee: Callee::Direct(callee),
                args,
            } = body.insts[insts[0]]
            else {
                return false;
            };
            let list = body.list(args);
            return callee == resume
                && list.len() == 1
                && list[0] == exn
                && matches!(body.insts[insts[1]], InstData::Trap | InstData::Unreachable);
        }
        return false;
    }
    false
}

pub(crate) fn is_known_nounwind_extern(name: &str) -> bool {
    if matches!(
        name,
        "memcpy"
            | "memmove"
            | "memset"
            | "memcmp"
            | "bcmp"
            | "strlen"
            | "strnlen"
            | "memchr"
            | "memrchr"
            | "abort"
            | "malloc"
            | "calloc"
            | "realloc"
            | "free"
            | "posix_memalign"
            | "aligned_alloc"
            | "sqrt"
            | "sqrtf"
            | "floor"
            | "floorf"
            | "ceil"
            | "ceilf"
            | "trunc"
            | "truncf"
            | "round"
            | "roundf"
            | "fabs"
            | "fabsf"
            | "fma"
            | "fmaf"
            | "sin"
            | "sinf"
            | "cos"
            | "cosf"
            | "tan"
            | "tanf"
            | "exp"
            | "expf"
            | "exp2"
            | "exp2f"
            | "log"
            | "logf"
            | "log2"
            | "log2f"
            | "log10"
            | "log10f"
            | "pow"
            | "powf"
            | "fmod"
            | "fmodf"
            | "copysign"
            | "copysignf"
            | "__rdl_alloc"
            | "__rdl_alloc_zeroed"
            | "__rdl_dealloc"
            | "__rdl_realloc"
            | "__rust_alloc"
            | "__rust_alloc_zeroed"
            | "__rust_dealloc"
            | "__rust_realloc"
            | "__rust_no_alloc_shim_is_unstable_v2"
            | "___rdl_alloc"
            | "___rdl_alloc_zeroed"
            | "___rdl_dealloc"
            | "___rdl_realloc"
            | "___rust_alloc"
            | "___rust_alloc_zeroed"
            | "___rust_dealloc"
            | "___rust_realloc"
            | "___rust_no_alloc_shim_is_unstable_v2"
    ) {
        return true;
    }
    if name.starts_with("__nanorust_x86_") {
        return true;
    }
    if name.contains("7___rustc")
        && (name.ends_with("11___rdl_alloc")
            || name.ends_with("18___rdl_alloc_zeroed")
            || name.ends_with("13___rdl_dealloc")
            || name.ends_with("13___rdl_realloc")
            || name.ends_with("12___rust_alloc")
            || name.ends_with("19___rust_alloc_zeroed")
            || name.ends_with("14___rust_dealloc")
            || name.ends_with("14___rust_realloc")
            || name.ends_with("35___rust_no_alloc_shim_is_unstable_v2"))
    {
        return true;
    }
    if name.contains("4core9panicking")
        && (name.ends_with("14panic_nounwind")
            || name.ends_with("18panic_nounwind_fmt")
            || name.ends_with("26panic_nounwind_nobacktrace")
            || name.ends_with("16panic_in_cleanup")
            || name.ends_with("19panic_cannot_unwind")
            || name.contains("14panic_nounwind")
            || name.contains("18panic_nounwind_fmt")
            || name.contains("26panic_nounwind_nobacktrace")
            || name.contains("16panic_in_cleanup")
            || name.contains("19panic_cannot_unwind"))
    {
        return true;
    }
    false
}

fn body_is_nounwind(body: &Body, nounwind: &[bool]) -> bool {
    if body.layout.is_empty() || is_stub(body) {
        return true;
    }
    let mut seen = vec![false; body.blocks.len()];
    let entry = body.entry();
    seen[entry.index()] = true;
    let mut stack = vec![entry];
    while let Some(block) = stack.pop() {
        for &inst in &body.blocks[block].insts {
            match body.insts[inst] {
                InstData::Call {
                    callee: Callee::Direct(func),
                    ..
                }
                | InstData::TailCall {
                    callee: Callee::Direct(func),
                    ..
                } => {
                    if !nounwind.get(func.index()).copied().unwrap_or(false) {
                        return false;
                    }
                }
                InstData::Call {
                    callee: Callee::Indirect(_),
                    ..
                }
                | InstData::TailCall {
                    callee: Callee::Indirect(_),
                    ..
                } => return false,
                InstData::Invoke {
                    callee, normal, cleanup, ..
                } => {
                    let nb = body.block_call(normal).block;
                    if !seen[nb.index()] {
                        seen[nb.index()] = true;
                        stack.push(nb);
                    }
                    let callee_nw = matches!(callee, Callee::Direct(func) if nounwind.get(func.index()).copied().unwrap_or(false));
                    if !callee_nw {
                        let cb = body.block_call(cleanup).block;
                        if !seen[cb.index()] {
                            seen[cb.index()] = true;
                            stack.push(cb);
                        }
                    }
                }
                data if data.is_terminator() => {
                    crate::cfg::for_each_successor(body, inst, |call| {
                        let target = body.block_call(call).block;
                        if !seen[target.index()] {
                            seen[target.index()] = true;
                            stack.push(target);
                        }
                    });
                }
                _ => {}
            }
        }
    }
    true
}

pub fn compute_nounwind(module: &Module) -> Vec<bool> {
    compute_nounwind_with_external(module, &[])
}

pub fn compute_nounwind_with_external(module: &Module, ext_nounwind: &[bool]) -> Vec<bool> {
    let count = module.funcs.len();
    let mut nounwind = vec![false; count];
    let mut callers: Vec<Vec<usize>> = vec![Vec::new(); count];
    for (index, function) in module.funcs.iter().enumerate() {
        if let Some(body) = &function.body {
            nounwind[index] = true;
            for &block in &body.layout {
                for &inst in &body.blocks[block].insts {
                    if let InstData::Call {
                        callee: Callee::Direct(target),
                        ..
                    }
                    | InstData::TailCall {
                        callee: Callee::Direct(target),
                        ..
                    }
                    | InstData::Invoke {
                        callee: Callee::Direct(target),
                        ..
                    } = body.insts[inst]
                    {
                        callers[target.index()].push(index);
                    }
                }
            }
        } else {
            nounwind[index] = ext_nounwind.get(index).copied().unwrap_or(false) || is_known_nounwind_extern(&function.name);
        }
    }
    for list in &mut callers {
        list.sort_unstable();
        list.dedup();
    }
    let mut work: Vec<usize> = Vec::new();
    for (index, function) in module.funcs.iter().enumerate() {
        if !nounwind[index] {
            continue;
        }
        let Some(body) = &function.body else {
            continue;
        };
        if !body_is_nounwind(body, &nounwind) {
            nounwind[index] = false;
            work.push(index);
        }
    }
    while let Some(changed) = work.pop() {
        for &caller in &callers[changed] {
            if !nounwind[caller] {
                continue;
            }
            let Some(body) = &module.funcs[FuncId::new(caller)].body else {
                continue;
            };
            if !body_is_nounwind(body, &nounwind) {
                nounwind[caller] = false;
                work.push(caller);
            }
        }
    }
    nounwind
}

pub fn simplify_invokes(body: &mut Body, resume: Option<FuncId>, nounwind: &[bool]) -> bool {
    if !body
        .layout
        .iter()
        .any(|&b| body.terminator(b).is_some_and(|t| matches!(body.insts[t], InstData::Invoke { .. })))
    {
        return false;
    }
    let mut changed = false;
    for li in 0..body.layout.len() {
        let block = body.layout[li];
        let Some(term) = body.terminator(block) else {
            continue;
        };
        let InstData::Invoke {
            callee,
            args,
            normal,
            cleanup,
        } = body.insts[term]
        else {
            continue;
        };
        let callee_nw = matches!(callee, Callee::Direct(func) if nounwind.get(func.index()).copied().unwrap_or(false));
        let trivial_resume = resume.is_some_and(|r| is_trivial_resume(body, body.block_call(cleanup).block, r));
        if !callee_nw && !trivial_resume {
            continue;
        }
        body.insts[term] = InstData::Call { callee, args };
        let jump = body.make_inst(InstData::Jump { dest: normal }, &[]);
        body.blocks[block].insts.push(jump);
        changed = true;
    }
    if changed {
        crate::util::remove_unreachable(body);
    }
    changed
}

fn module_has_invoke(module: &Module) -> bool {
    for function in &module.funcs {
        let Some(body) = &function.body else {
            continue;
        };
        for &block in &body.layout {
            if body
                .terminator(block)
                .is_some_and(|t| matches!(body.insts[t], InstData::Invoke { .. }))
            {
                return true;
            }
        }
    }
    false
}

fn lower_nounwind_invokes_inner(module: &mut Module, resume: Option<FuncId>, nounwind: &[bool], threads: usize) -> bool {
    if threads <= 1 || module.funcs.len() < 32 {
        let mut any = false;
        for function in &mut module.funcs {
            let Some(body) = &mut function.body else {
                continue;
            };
            if is_stub(body) {
                continue;
            }
            if simplify_invokes(body, resume, nounwind) {
                crate::dce::run(body);
                crate::cfgopt::run(body);
                crate::compact::run(body);
                any = true;
            }
        }
        return any;
    }
    let mut work: Vec<usize> = Vec::new();
    for (idx, function) in module.funcs.iter().enumerate() {
        if let Some(body) = &function.body
            && !is_stub(body)
            && body
                .layout
                .iter()
                .any(|&b| body.terminator(b).is_some_and(|t| matches!(body.insts[t], InstData::Invoke { .. })))
        {
            work.push(idx);
        }
    }
    if work.is_empty() {
        return false;
    }
    if work.len() < 8 {
        let mut any = false;
        for idx in work {
            if let Some(body) = &mut module.funcs[FuncId::new(idx)].body
                && simplify_invokes(body, resume, nounwind)
            {
                crate::dce::run(body);
                crate::cfgopt::run(body);
                crate::compact::run(body);
                any = true;
            }
        }
        return any;
    }
    let cells: Vec<std::cell::UnsafeCell<Option<Body>>> =
        module.funcs.iter_mut().map(|f| std::cell::UnsafeCell::new(f.body.take())).collect();
    struct SyncCells(Vec<std::cell::UnsafeCell<Option<Body>>>);
    unsafe impl Sync for SyncCells {}
    let sync_cells = SyncCells(cells);
    let next = std::sync::atomic::AtomicUsize::new(0);
    let any = std::sync::atomic::AtomicBool::new(false);
    let workers = threads.min(work.len());
    let work_ref = work.as_slice();
    let cells_ref = &sync_cells;
    std::thread::scope(|scope| {
        for _ in 0..workers {
            scope.spawn(|| {
                let mut local_any = false;
                loop {
                    let pos = next.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                    if pos >= work_ref.len() {
                        break;
                    }
                    let idx = work_ref[pos];
                    let body = unsafe { (&mut *cells_ref.0[idx].get()).as_mut().expect("invoke body") };
                    if simplify_invokes(body, resume, nounwind) {
                        crate::dce::run(body);
                        crate::cfgopt::run(body);
                        crate::compact::run(body);
                        local_any = true;
                    }
                }
                if local_any {
                    any.store(true, std::sync::atomic::Ordering::Relaxed);
                }
            });
        }
    });
    for (function, cell) in module.funcs.iter_mut().zip(sync_cells.0) {
        function.body = cell.into_inner();
    }
    any.load(std::sync::atomic::Ordering::Relaxed)
}

pub(crate) fn lower_nounwind_invokes_with_external(module: &mut Module, ext_nounwind: &[bool]) -> bool {
    lower_nounwind_invokes_with_external_threads(module, ext_nounwind, 1)
}

pub(crate) fn lower_nounwind_invokes_with_external_threads(module: &mut Module, ext_nounwind: &[bool], threads: usize) -> bool {
    if !module_has_invoke(module) {
        return false;
    }
    let nounwind = compute_nounwind_with_external(module, ext_nounwind);
    let resume = resume_func(module);
    lower_nounwind_invokes_inner(module, resume, &nounwind, threads)
}

pub(crate) fn lower_nounwind_invokes_keep(module: &mut Module, ext_nounwind: &[bool]) -> (bool, Vec<bool>) {
    lower_nounwind_invokes_keep_threads(module, ext_nounwind, 1)
}

pub(crate) fn lower_nounwind_invokes_keep_threads(module: &mut Module, ext_nounwind: &[bool], threads: usize) -> (bool, Vec<bool>) {
    let nounwind = compute_nounwind_with_external(module, ext_nounwind);
    if !module_has_invoke(module) {
        return (false, nounwind);
    }
    let resume = resume_func(module);
    let any = lower_nounwind_invokes_inner(module, resume, &nounwind, threads);
    if any {
        (true, compute_nounwind_with_external(module, ext_nounwind))
    } else {
        (false, nounwind)
    }
}

fn has_any_call(body: &Body) -> bool {
    for &block in &body.layout {
        for &inst in &body.blocks[block].insts {
            if matches!(
                body.insts[inst],
                InstData::Call { .. } | InstData::TailCall { .. } | InstData::Invoke { .. }
            ) {
                return true;
            }
        }
    }
    false
}

fn hot_call_count(body: &Body) -> u32 {
    let mut count = 0u32;
    for &block in &body.layout {
        if is_cold_block(body, block) {
            continue;
        }
        for &inst in &body.blocks[block].insts {
            if matches!(
                body.insts[inst],
                InstData::Call { .. } | InstData::TailCall { .. } | InstData::Invoke { .. }
            ) {
                count = count.saturating_add(1);
            }
        }
    }
    count
}

fn has_loop(body: &Body) -> bool {
    if body.layout.len() <= 1 {
        return false;
    }
    let cfg = crate::cfg::borrow_cfg(body);
    for &header in &cfg.rpo {
        for &pred in cfg.preds(header) {
            if cfg.dominates(header, pred) {
                return true;
            }
        }
    }
    false
}

fn has_tail_call(body: &Body) -> bool {
    for &block in &body.layout {
        if let Some(term) = body.terminator(block)
            && matches!(body.insts[term], InstData::TailCall { .. })
        {
            return true;
        }
    }
    false
}

fn is_diverging(body: &Body) -> bool {
    for &block in &body.layout {
        if let Some(term) = body.terminator(block)
            && matches!(body.insts[term], InstData::Return { .. } | InstData::TailCall { .. })
        {
            return false;
        }
    }
    true
}

fn slot_bytes(body: &Body) -> u32 {
    let mut total = 0u32;
    for slot in &body.slots {
        total = total.saturating_add(slot.size);
    }
    total
}

fn calls_self(body: &Body, func: FuncId) -> bool {
    self_call_count(body, func) > 0
}

fn self_call_count(body: &Body, func: FuncId) -> usize {
    let mut count = 0usize;
    for &block in &body.layout {
        for &inst in &body.blocks[block].insts {
            if body.callee_of(inst) == Some(Callee::Direct(func)) {
                count += 1;
            }
        }
    }
    count
}

fn count_unwinding_calls(body: &Body, nounwind: &[bool]) -> (u32, u32) {
    let mut hot = 0u32;
    let mut cold = 0u32;
    for &block in &body.layout {
        let block_cold = is_cold_block(body, block);
        for &inst in &body.blocks[block].insts {
            let unwinds = match body.insts[inst] {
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
                } => !nounwind.get(func.index()).copied().unwrap_or(false),
                InstData::Call {
                    callee: Callee::Indirect(_),
                    ..
                }
                | InstData::TailCall {
                    callee: Callee::Indirect(_),
                    ..
                }
                | InstData::Invoke {
                    callee: Callee::Indirect(_),
                    ..
                } => true,
                _ => false,
            };
            if unwinds {
                if block_cold {
                    cold = cold.saturating_add(1);
                } else {
                    hot = hot.saturating_add(1);
                }
            }
        }
    }
    (hot, cold)
}

fn has_unwind(body: &Body) -> bool {
    body.layout.iter().any(|block| {
        body.blocks[*block].catch
            || body.blocks[*block]
                .insts
                .iter()
                .any(|inst| matches!(body.insts[*inst], InstData::Invoke { .. }))
    })
}

fn can_inline_unwind(callee: &Body, resume: Option<FuncId>) -> bool {
    for block in &callee.layout {
        let data = &callee.blocks[*block];
        if data.catch {
            return false;
        }
        for (pos, inst) in data.insts.iter().enumerate() {
            if let InstData::Call {
                callee: Callee::Direct(func),
                args,
            } = callee.insts[*inst]
                && Some(func) == resume
            {
                let list = callee.list(args);
                if list.len() != 1
                    || !callee.inst_results(*inst).is_empty()
                    || callee.value_type(list[0]) != nanorust_ir::Type::Ptr
                    || pos + 2 != data.insts.len()
                    || !matches!(callee.insts[data.insts[pos + 1]], InstData::Trap | InstData::Unreachable)
                {
                    return false;
                }
            }
        }
    }
    true
}

fn fill_reachable_blocks(body: &Body, seen: &mut Vec<bool>, stack: &mut Vec<Block>) {
    seen.clear();
    seen.resize(body.blocks.len(), false);
    if body.layout.is_empty() {
        return;
    }
    let entry = body.entry();
    stack.clear();
    stack.push(entry);
    seen[entry.index()] = true;
    while let Some(block) = stack.pop() {
        let Some(term) = body.terminator(block) else { continue };
        crate::cfg::for_each_successor(body, term, &mut |call: BlockCall| {
            let target = body.block_calls[call].block;
            if !seen[target.index()] {
                seen[target.index()] = true;
                stack.push(target);
            }
        });
    }
}

pub struct CallGraph {
    pub order: Vec<Vec<FuncId>>,
    pub scc: Vec<u32>,
    pub sites: Vec<u32>,
    pub address_taken: Vec<bool>,
}

fn direct_callees_into(body: &Body, out: &mut Vec<FuncId>) {
    for block in &body.layout {
        for inst in &body.blocks[*block].insts {
            if let Some(Callee::Direct(func)) = body.callee_of(*inst) {
                out.push(func);
            }
        }
    }
}

pub fn call_graph(module: &Module) -> CallGraph {
    let count = module.funcs.len();
    let mut edge_start = vec![0u32; count + 1];
    let mut edge_targets: Vec<FuncId> = Vec::with_capacity(count * 2);
    let mut sites = vec![0u32; count];
    let mut address_taken = vec![false; count];
    for data in &module.datas {
        if let Some(nanorust_ir::DataInit::Bytes { relocs, .. }) = &data.init {
            for reloc in relocs {
                if let nanorust_ir::SymbolRef::Func(func) = reloc.target {
                    address_taken[func.index()] = true;
                }
            }
        }
    }
    for (index, function) in module.funcs.iter().enumerate() {
        let start = edge_targets.len();
        edge_start[index] = start as u32;
        if let Some(body) = &function.body {
            for block in &body.layout {
                for inst in &body.blocks[*block].insts {
                    if let Some(Callee::Direct(callee)) = body.callee_of(*inst) {
                        sites[callee.index()] += 1;
                        edge_targets.push(callee);
                    } else if let InstData::FuncAddr { func } = body.insts[*inst] {
                        address_taken[func.index()] = true;
                    }
                }
            }
            if edge_targets.len() > start + 1 {
                edge_targets[start..].sort_unstable();
                let mut write = start + 1;
                for read in (start + 1)..edge_targets.len() {
                    if edge_targets[read] != edge_targets[write - 1] {
                        edge_targets[write] = edge_targets[read];
                        write += 1;
                    }
                }
                edge_targets.truncate(write);
            }
        }
    }
    edge_start[count] = edge_targets.len() as u32;
    let mut tarjan = Tarjan {
        edge_start: &edge_start,
        edge_targets: &edge_targets,
        index: vec![u32::MAX; count],
        low: vec![0; count],
        on_stack: vec![false; count],
        stack: Vec::new(),
        work: Vec::new(),
        next: 0,
        order: Vec::new(),
        scc: vec![u32::MAX; count],
    };
    for func in 0..count {
        if tarjan.index[func] == u32::MAX {
            tarjan.visit(func);
        }
    }
    CallGraph {
        order: tarjan.order,
        scc: tarjan.scc,
        sites,
        address_taken,
    }
}

struct Tarjan<'a> {
    edge_start: &'a [u32],
    edge_targets: &'a [FuncId],
    index: Vec<u32>,
    low: Vec<u32>,
    on_stack: Vec<bool>,
    stack: Vec<usize>,
    work: Vec<(usize, usize)>,
    next: u32,
    order: Vec<Vec<FuncId>>,
    scc: Vec<u32>,
}

impl Tarjan<'_> {
    fn visit(&mut self, root: usize) {
        self.work.clear();
        self.work.push((root, 0));
        self.index[root] = self.next;
        self.low[root] = self.next;
        self.next += 1;
        self.stack.push(root);
        self.on_stack[root] = true;
        while let Some((node, child)) = self.work.pop() {
            let start = self.edge_start[node] as usize;
            let end = self.edge_start[node + 1] as usize;
            if start + child < end {
                self.work.push((node, child + 1));
                let next = self.edge_targets[start + child].index();
                if self.index[next] == u32::MAX {
                    self.index[next] = self.next;
                    self.low[next] = self.next;
                    self.next += 1;
                    self.stack.push(next);
                    self.on_stack[next] = true;
                    self.work.push((next, 0));
                } else if self.on_stack[next] {
                    self.low[node] = self.low[node].min(self.index[next]);
                }
                continue;
            }
            if let Some((parent, _)) = self.work.last() {
                let parent = *parent;
                self.low[parent] = self.low[parent].min(self.low[node]);
            }
            if self.low[node] == self.index[node] {
                let id = self.order.len() as u32;
                let mut members = Vec::new();
                loop {
                    let member = self.stack.pop().expect("tarjan stack");
                    self.on_stack[member] = false;
                    self.scc[member] = id;
                    members.push(FuncId::new(member));
                    if member == node {
                        break;
                    }
                }
                members.sort();
                self.order.push(members);
            }
        }
    }
}

trait Source {
    fn body(&self, func: FuncId) -> Option<&Body>;
    fn cost(&self, func: FuncId) -> u32;
    fn was_devirt(&self, _func: FuncId) -> bool {
        false
    }
}

struct InModule<'a> {
    module: &'a Module,
    costs: &'a [u32],
    devirt: &'a [bool],
}

impl Source for InModule<'_> {
    fn body(&self, func: FuncId) -> Option<&Body> {
        self.module.func(func).body.as_ref()
    }

    fn cost(&self, func: FuncId) -> u32 {
        self.costs[func.index()]
    }

    fn was_devirt(&self, func: FuncId) -> bool {
        self.devirt.get(func.index()).copied().unwrap_or(false)
    }
}

struct Finished<'a> {
    done: &'a [std::sync::OnceLock<(Body, u32)>],
    devirt: &'a [std::sync::atomic::AtomicBool],
}

impl Source for Finished<'_> {
    fn body(&self, func: FuncId) -> Option<&Body> {
        self.done[func.index()].get().map(|(body, _)| body)
    }

    fn cost(&self, func: FuncId) -> u32 {
        self.done[func.index()].get().map_or(u32::MAX, |(_, cost)| *cost)
    }

    fn was_devirt(&self, func: FuncId) -> bool {
        self.devirt
            .get(func.index())
            .is_some_and(|flag| flag.load(std::sync::atomic::Ordering::Acquire))
    }
}

struct SccSnap {
    entries: Vec<(FuncId, Body, u32)>,
}

impl SccSnap {
    const fn new() -> Self {
        Self { entries: Vec::new() }
    }

    fn get(&self, func: FuncId) -> Option<(&Body, u32)> {
        self.entries
            .binary_search_by_key(&func, |e| e.0)
            .ok()
            .map(|idx| (&self.entries[idx].1, self.entries[idx].2))
    }

    fn contains_key(&self, func: FuncId) -> bool {
        self.entries.binary_search_by_key(&func, |e| e.0).is_ok()
    }
}

struct WithScc<'a, S: Source> {
    base: &'a S,
    scc: &'a SccSnap,
}

impl<S: Source> Source for WithScc<'_, S> {
    fn body(&self, func: FuncId) -> Option<&Body> {
        self.base.body(func).or_else(|| self.scc.get(func).map(|(b, _)| b))
    }

    fn cost(&self, func: FuncId) -> u32 {
        if let Some((_, c)) = self.scc.get(func) {
            c
        } else {
            self.base.cost(func)
        }
    }

    fn was_devirt(&self, func: FuncId) -> bool {
        self.base.was_devirt(func)
    }
}

fn has_direct_call(body: &Body) -> bool {
    for block in &body.layout {
        for inst in &body.blocks[*block].insts {
            if matches!(
                body.insts[*inst],
                InstData::Call {
                    callee: Callee::Direct(_),
                    ..
                } | InstData::TailCall {
                    callee: Callee::Direct(_),
                    ..
                } | InstData::Invoke {
                    callee: Callee::Direct(_),
                    ..
                }
            ) {
                return true;
            }
        }
    }
    false
}

fn indirect_calls(body: &Body) -> usize {
    let mut count = 0usize;
    for block in &body.layout {
        for inst in &body.blocks[*block].insts {
            if matches!(
                body.insts[*inst],
                InstData::Call {
                    callee: Callee::Indirect(_),
                    ..
                } | InstData::TailCall {
                    callee: Callee::Indirect(_),
                    ..
                } | InstData::Invoke {
                    callee: Callee::Indirect(_),
                    ..
                }
            ) {
                count += 1;
            }
        }
    }
    count
}

fn fill_loop_block_sizes(
    body: &Body,
    require_direct: bool,
    loop_size: &mut Vec<u32>,
    visited: &mut Vec<bool>,
    members: &mut Vec<Block>,
    work: &mut Vec<Block>,
) {
    loop_size.clear();
    loop_size.resize(body.blocks.len(), 0);
    if body.layout.len() <= 1 || (require_direct && !has_direct_call(body)) {
        return;
    }
    let cfg = crate::cfg::borrow_cfg(body);
    visited.clear();
    visited.resize(body.blocks.len(), false);
    for &header in &cfg.rpo {
        members.clear();
        work.clear();
        for &pred in cfg.preds(header) {
            if cfg.dominates(header, pred) {
                work.push(pred);
            }
        }
        if work.is_empty() {
            continue;
        }
        visited[header.index()] = true;
        members.push(header);
        while let Some(block) = work.pop() {
            if visited[block.index()] {
                continue;
            }
            visited[block.index()] = true;
            members.push(block);
            for &pred in cfg.preds(block) {
                if !visited[pred.index()] {
                    work.push(pred);
                }
            }
        }
        let mut lsize = 0u32;
        for &b in members.iter() {
            if !is_cold_block(body, b) {
                lsize = lsize.saturating_add(body.blocks[b].insts.len() as u32);
            }
        }
        let lsize = lsize.max(1);
        for &b in members.iter() {
            visited[b.index()] = false;
            let slot = &mut loop_size[b.index()];
            if *slot == 0 || lsize < *slot {
                *slot = lsize;
            }
        }
    }
}

const IC_CAND_COST_MAX: u32 = 48;
const IC_MAX_CARDINALITY: usize = 4;
const IC_CANDS_PER_SITE_MAX: usize = 2;
const IC_SITES_PER_FUNC_MAX: usize = 2;
const IC_CALLER_BLOCKS_MAX: usize = 128;

fn vtable_load_offset(body: &Body, mut value: Value) -> Option<u32> {
    value = body.resolve(value);
    let InstData::Load {
        ty: nanorust_ir::Type::Ptr,
        flags,
        offset,
        addr,
    } = crate::util::def_data(body, value)?
    else {
        return None;
    };
    if flags.volatile {
        return None;
    }
    let mut total = i64::from(offset);
    let base = body.resolve(addr);
    if let Some(InstData::Binary {
        op: nanorust_ir::BinaryOp::Iadd,
        args,
    }) = crate::util::def_data(body, base)
    {
        if let Some(imm) = crate::util::iconst_of(body, body.resolve(args[1])) {
            total += nanorust_ir::Type::Ptr.sign_extend(imm) as i64;
        } else if let Some(imm) = crate::util::iconst_of(body, body.resolve(args[0])) {
            total += nanorust_ir::Type::Ptr.sign_extend(imm) as i64;
        }
    }
    u32::try_from(total).ok()
}

fn guard_indirect_site(body: &mut Body, block: Block, position: usize, candidates: &[FuncId], out_blocks: &mut Vec<Block>) {
    assert!(!candidates.is_empty() && candidates.len() <= IC_CANDS_PER_SITE_MAX);
    let call_inst = body.blocks[block].insts[position];
    let InstData::Call {
        callee: Callee::Indirect(sig),
        args,
    } = body.insts[call_inst]
    else {
        unreachable!("guarded site is an indirect call");
    };
    let orig_args: Vec<Value> = body.list(args).to_vec();
    assert!(!orig_args.is_empty());
    let fn_ptr = orig_args[0];
    let direct_args = &orig_args[1..];
    let results: Vec<Value> = body.inst_results(call_inst).to_vec();
    let res_types: Vec<nanorust_ir::Type> = results.iter().map(|&v| body.value_type(v)).collect();
    let cold = body.blocks[block].cold;

    let merge = body.make_block();
    body.blocks[merge].cold = cold;
    let tail: Vec<Inst> = body.blocks[block].insts.split_off(position + 1);
    body.blocks[block].insts.pop();
    for (index, &result) in results.iter().enumerate() {
        body.values[result].def = ValueDef::Param(merge, index as u32);
        body.blocks[merge].params.push(result);
    }
    body.blocks[merge].insts = tail;

    let fallback = body.make_block();
    body.blocks[fallback].cold = cold;
    let fb_args = body.make_list(&orig_args);
    let fb_call = body.append_inst(
        fallback,
        InstData::Call {
            callee: Callee::Indirect(sig),
            args: fb_args,
        },
        &res_types,
    );
    let fb_res: Vec<Value> = body.inst_results(fb_call).to_vec();
    let fb_dest = body.make_block_call(merge, &fb_res);
    body.append_inst(fallback, InstData::Jump { dest: fb_dest }, &[]);

    let mut cur_check = block;
    for (ci, &cand) in candidates.iter().enumerate() {
        let hit = body.make_block();
        body.blocks[hit].cold = cold;
        let hit_args = body.make_list(direct_args);
        let hit_call = body.append_inst(
            hit,
            InstData::Call {
                callee: Callee::Direct(cand),
                args: hit_args,
            },
            &res_types,
        );
        let hit_res: Vec<Value> = body.inst_results(hit_call).to_vec();
        let hit_dest = body.make_block_call(merge, &hit_res);
        body.append_inst(hit, InstData::Jump { dest: hit_dest }, &[]);

        let miss = if ci + 1 < candidates.len() {
            let m = body.make_block();
            body.blocks[m].cold = cold;
            m
        } else {
            fallback
        };
        let cand_addr_inst = body.append_inst(cur_check, InstData::FuncAddr { func: cand }, &[nanorust_ir::Type::Ptr]);
        let cand_addr = body.inst_results(cand_addr_inst)[0];
        let eq_inst = body.append_inst(
            cur_check,
            InstData::Icmp {
                cond: nanorust_ir::IntCC::Eq,
                args: [fn_ptr, cand_addr],
            },
            &[nanorust_ir::Type::I8],
        );
        let eq_val = body.inst_results(eq_inst)[0];
        let then_dest = body.make_block_call(hit, &[]);
        let else_dest = body.make_block_call(miss, &[]);
        body.append_inst(
            cur_check,
            InstData::Brif {
                cond: eq_val,
                then_dest,
                else_dest,
            },
            &[],
        );
        out_blocks.push(hit);
        if ci + 1 < candidates.len() {
            out_blocks.push(miss);
            cur_check = miss;
        }
    }
    out_blocks.push(fallback);
    out_blocks.push(merge);
}

fn specialize_indirect_calls(module: &mut Module, costs: &[u32], cold_funcs: &[bool], devirt: &mut Vec<FuncId>, devirt_flags: &mut [bool]) {
    let has_candidate_caller = module.funcs.iter().enumerate().any(|(idx, f)| {
        !f.cold
            && !cold_funcs.get(idx).copied().unwrap_or(false)
            && f.body
                .as_ref()
                .is_some_and(|b| b.layout.len() > 1 && b.blocks.len() <= IC_CALLER_BLOCKS_MAX && indirect_calls(b) > 0)
    });
    if !has_candidate_caller {
        return;
    }
    let mut vtable_entries: Vec<(u32, FuncId)> = Vec::new();
    let mut addr_taken: Vec<FuncId> = Vec::new();
    for data in &module.datas {
        if data.mutable || data.tls {
            continue;
        }
        if let Some(nanorust_ir::DataInit::Bytes { relocs, .. }) = &data.init {
            for reloc in relocs {
                if reloc.addend == 0
                    && let nanorust_ir::SymbolRef::Func(func) = reloc.target
                {
                    vtable_entries.push((reloc.offset, func));
                    addr_taken.push(func);
                }
            }
        }
    }
    for function in &module.funcs {
        let Some(body) = &function.body else { continue };
        for &b in &body.layout {
            for &inst in &body.blocks[b].insts {
                if let InstData::FuncAddr { func } = body.insts[inst] {
                    addr_taken.push(func);
                }
            }
        }
    }
    if addr_taken.is_empty() {
        return;
    }
    vtable_entries.sort_unstable();
    vtable_entries.dedup();
    addr_taken.sort_unstable();
    addr_taken.dedup();

    let mut loop_sizes: Vec<u32> = Vec::new();
    let mut loop_visited: Vec<bool> = Vec::new();
    let mut loop_members: Vec<Block> = Vec::new();
    let mut loop_work: Vec<Block> = Vec::new();
    let mut eligible: Vec<(u32, FuncId)> = Vec::new();
    let mut chosen: Vec<FuncId> = Vec::new();
    let mut inserted_blocks: Vec<Block> = Vec::new();

    for idx in 0..module.funcs.len() {
        let func = FuncId::new(idx);
        if module.funcs[FuncId::new(idx)].cold || cold_funcs.get(idx).copied().unwrap_or(false) {
            continue;
        }
        let Some(body_ref) = &module.funcs[FuncId::new(idx)].body else {
            continue;
        };
        if body_ref.layout.len() <= 1 || body_ref.blocks.len() > IC_CALLER_BLOCKS_MAX || indirect_calls(body_ref) == 0 {
            continue;
        }
        let caller_features = expand_features(module.funcs[FuncId::new(idx)].target_features);
        let mut body = module.funcs[FuncId::new(idx)].body.take().expect("checked");
        fill_loop_block_sizes(&body, false, &mut loop_sizes, &mut loop_visited, &mut loop_members, &mut loop_work);
        let mut sites_done = 0usize;
        let mut li = 0usize;
        while li < body.layout.len() && sites_done < IC_SITES_PER_FUNC_MAX {
            let block = body.layout[li];
            if body.blocks[block].cold || loop_sizes.get(block.index()).copied().unwrap_or(0) == 0 {
                li += 1;
                continue;
            }
            let mut found_site: Option<(usize, Vec<FuncId>)> = None;
            for (pos, &inst) in body.blocks[block].insts.iter().enumerate() {
                let InstData::Call {
                    callee: Callee::Indirect(sig_id),
                    args,
                } = body.insts[inst]
                else {
                    continue;
                };
                let arg_list = body.list(args);
                let Some(&fn_ptr) = arg_list.first() else { continue };
                if body.value_type(fn_ptr) != nanorust_ir::Type::Ptr {
                    continue;
                }
                if matches!(crate::util::def_data(&body, body.resolve(fn_ptr)), Some(InstData::FuncAddr { .. })) {
                    continue;
                }
                let call_sig = module.sig(sig_id);
                let vtable_off = vtable_load_offset(&body, fn_ptr);
                let mut total_matches = 0usize;
                eligible.clear();
                let mut consider = |cand: FuncId| -> bool {
                    if !crate::fold::sigs_abi_compat(&module.func(cand).sig, call_sig) {
                        return true;
                    }
                    total_matches += 1;
                    if total_matches > IC_MAX_CARDINALITY {
                        return false;
                    }
                    if cand == func {
                        return true;
                    }
                    let cidx = cand.index();
                    if module.funcs[FuncId::new(cidx)].cold || cold_funcs.get(cidx).copied().unwrap_or(false) {
                        return true;
                    }
                    let Some(cbody) = &module.funcs[FuncId::new(cidx)].body else {
                        return true;
                    };
                    if module.funcs[FuncId::new(cidx)].inline == nanorust_ir::InlineHint::Never
                        || is_stub(cbody)
                        || !signature_inlinable(module, cand)
                        || calls_self(cbody, cand)
                    {
                        return true;
                    }
                    let ccost = costs.get(cidx).copied().unwrap_or(u32::MAX);
                    if ccost > IC_CAND_COST_MAX {
                        return true;
                    }
                    let cfeat = expand_features(module.funcs[FuncId::new(cidx)].target_features);
                    if (cfeat & !caller_features) != 0 {
                        return true;
                    }
                    eligible.push((ccost, cand));
                    true
                };
                if let Some(off) = vtable_off {
                    let start = vtable_entries.partition_point(|&(o, _)| o < off);
                    for &(o, cand) in &vtable_entries[start..] {
                        if o != off {
                            break;
                        }
                        if !consider(cand) {
                            break;
                        }
                    }
                } else {
                    for &cand in &addr_taken {
                        if !consider(cand) {
                            break;
                        }
                    }
                }
                if (1..=IC_MAX_CARDINALITY).contains(&total_matches) && !eligible.is_empty() {
                    eligible.sort_unstable();
                    chosen.clear();
                    for &(_, cand) in eligible.iter().take(IC_CANDS_PER_SITE_MAX) {
                        chosen.push(cand);
                    }
                    found_site = Some((pos, chosen.clone()));
                    break;
                }
            }
            if let Some((pos, cands)) = found_site {
                inserted_blocks.clear();
                guard_indirect_site(&mut body, block, pos, &cands, &mut inserted_blocks);
                let merge = *inserted_blocks.last().expect("merge block");
                let lsz = loop_sizes[block.index()];
                if merge.index() >= loop_sizes.len() {
                    loop_sizes.resize(merge.index() + 1, 0);
                }
                for &nb in &inserted_blocks {
                    if nb.index() >= loop_sizes.len() {
                        loop_sizes.resize(nb.index() + 1, 0);
                    }
                    loop_sizes[nb.index()] = lsz;
                }
                let insert_at = li + 1;
                body.layout.splice(insert_at..insert_at, inserted_blocks.iter().copied());
                li = insert_at + inserted_blocks.len() - 1;
                sites_done += 1;
            } else {
                li += 1;
            }
        }
        module.funcs[FuncId::new(idx)].body = Some(body);
        if sites_done > 0 {
            devirt_flags[idx] = true;
            devirt.push(func);
        }
    }
}

fn signature_inlinable(module: &Module, callee: FuncId) -> bool {
    let function = module.func(callee);
    matches!(function.linkage, Linkage::Local | Linkage::Export | Linkage::Weak)
        && function.sig.variadic.is_none()
        && function.sig.call_conv == nanorust_ir::CallConv::C
        && function
            .sig
            .params
            .iter()
            .all(|param| !matches!(param.kind, ParamKind::ByVal { .. }))
}

pub type EarlyMut<'a> = &'a mut dyn FnMut(&Module, FuncId, &mut Body, &[bool]);
pub type EarlySync<'a> = &'a (dyn Fn(&Module, FuncId, &mut Body, &[bool]) + Sync);

pub fn run(module: &mut Module, early: EarlyMut<'_>) {
    run_with_profile(module, crate::OptProfile::Speed, early);
}

pub fn run_with_profile(module: &mut Module, profile: crate::OptProfile, early: EarlyMut<'_>) {
    run_with_profile_and_facts(module, profile, &[], &[], early);
}

pub(crate) fn run_with_profile_and_facts(
    module: &mut Module,
    profile: crate::OptProfile,
    ext_nounwind: &[bool],
    cold_funcs: &[bool],
    early: EarlyMut<'_>,
) {
    let owned_cold;
    let cold_funcs = if cold_funcs.len() == module.funcs.len() {
        cold_funcs
    } else {
        owned_cold = crate::cfgopt::compute_cold_funcs(module);
        &owned_cold
    };
    let graph = call_graph(module);
    let resume = resume_func(module);
    let nounwind = compute_nounwind_with_external(module, ext_nounwind);
    let mut costs: Vec<u32> = module
        .funcs
        .iter()
        .map(|function| function.body.as_ref().map_or(u32::MAX, cost))
        .collect();
    let mut devirt: Vec<FuncId> = Vec::new();
    let mut devirt_flags: Vec<bool> = vec![false; module.funcs.len()];
    for scc in &graph.order {
        let mut scc_snap = SccSnap::new();
        if scc.len() > 1 && scc.len() <= INLINE_SCC_MEMBERS_MAX {
            for &func in scc {
                if signature_inlinable(module, func)
                    && costs[func.index()] <= INLINE_SCC_LOOP_COST_MAX
                    && let Some(body) = &module.funcs[func].body
                {
                    scc_snap.entries.push((func, body.clone(), costs[func.index()]));
                }
            }
        }
        for &func in scc {
            let Some(mut body) = module.funcs[func].body.take() else {
                continue;
            };
            let base = InModule {
                module,
                costs: &costs,
                devirt: &devirt_flags,
            };
            let wrapped = WithScc {
                base: &base,
                scc: &scc_snap,
            };
            let (_, inlined_devirt) = inline_into(
                module, &graph, &wrapped, &scc_snap, func, &mut body, resume, &nounwind, cold_funcs, profile,
            );
            let ind_before = indirect_calls(&body);
            early(module, func, &mut body, &nounwind);
            if inlined_devirt || (ind_before > 0 && indirect_calls(&body) < ind_before) {
                devirt_flags[func.index()] = true;
                devirt.push(func);
            }
            costs[func.index()] = cost(&body);
            module.funcs[func].body = Some(body);
        }
    }
    if !profile.is_size() {
        specialize_indirect_calls(module, &costs, cold_funcs, &mut devirt, &mut devirt_flags);
    }
    for _ in 0..2 {
        if devirt.is_empty() {
            break;
        }
        devirt.sort_unstable();
        devirt.dedup();
        let empty_scc = SccSnap::new();
        let mut updated: Vec<(FuncId, Body, bool)> = Vec::new();
        for &func in &devirt {
            let Some(mut body) = module.funcs[func].body.clone() else {
                continue;
            };
            let base = InModule {
                module,
                costs: &costs,
                devirt: &devirt_flags,
            };
            let (changed, _) = inline_into(
                module, &graph, &base, &empty_scc, func, &mut body, resume, &nounwind, cold_funcs, profile,
            );
            if changed {
                let ind_before = indirect_calls(&body);
                early(module, func, &mut body, &nounwind);
                let more = ind_before > 0 && indirect_calls(&body) < ind_before;
                updated.push((func, body, more));
            }
        }
        let mut next_devirt = Vec::new();
        for (func, body, more) in updated {
            costs[func.index()] = cost(&body);
            module.funcs[func].body = Some(body);
            if more {
                next_devirt.push(func);
            }
        }
        devirt = next_devirt;
    }
}

type SccMembers = Vec<(FuncId, Option<Body>)>;

pub(crate) fn run_parallel_with_profile_and_facts(
    module: &mut Module,
    threads: usize,
    profile: crate::OptProfile,
    ext_nounwind: &[bool],
    cold_funcs: &[bool],
    early: EarlySync<'_>,
) {
    let owned_cold;
    let cold_funcs = if cold_funcs.len() == module.funcs.len() {
        cold_funcs
    } else {
        owned_cold = crate::cfgopt::compute_cold_funcs(module);
        &owned_cold
    };
    use std::sync::atomic::{AtomicU32, AtomicUsize, Ordering};
    assert!(threads >= 1);
    let resume = resume_func(module);
    let (graph, nounwind) = if threads > 1 && module.funcs.len() >= 64 {
        std::thread::scope(|scope| {
            let shared: &Module = module;
            let nw_handle = scope.spawn(|| compute_nounwind_with_external(shared, ext_nounwind));
            let cg = call_graph(shared);
            let nw = nw_handle.join().expect("nounwind thread");
            (cg, nw)
        })
    } else {
        (call_graph(module), compute_nounwind_with_external(module, ext_nounwind))
    };
    let scc_count = graph.order.len();
    let pending: Vec<AtomicU32> = (0..scc_count).map(|_| AtomicU32::new(0)).collect();
    let mut dependents: Vec<Vec<u32>> = vec![Vec::new(); scc_count];
    let mut callees: Vec<u32> = Vec::new();
    let mut dc: Vec<FuncId> = Vec::new();
    for (scc, members) in graph.order.iter().enumerate() {
        callees.clear();
        for func in members {
            let Some(body) = &module.funcs[*func].body else {
                continue;
            };
            dc.clear();
            direct_callees_into(body, &mut dc);
            for &callee in &dc {
                let other = graph.scc[callee.index()];
                if other as usize != scc {
                    callees.push(other);
                }
            }
        }
        callees.sort_unstable();
        callees.dedup();
        pending[scc].store(callees.len() as u32, Ordering::Relaxed);
        for &other in &callees {
            dependents[other as usize].push(scc as u32);
        }
    }
    let tasks: Vec<std::sync::Mutex<SccMembers>> = graph
        .order
        .iter()
        .map(|members| std::sync::Mutex::new(members.iter().map(|func| (*func, module.funcs[*func].body.take())).collect()))
        .collect();
    let done: Vec<std::sync::OnceLock<(Body, u32)>> = (0..module.funcs.len()).map(|_| std::sync::OnceLock::new()).collect();
    let devirt_flags: Vec<std::sync::atomic::AtomicBool> =
        (0..module.funcs.len()).map(|_| std::sync::atomic::AtomicBool::new(false)).collect();
    let ready: std::sync::Mutex<Vec<u32>> = std::sync::Mutex::new(
        (0..scc_count as u32)
            .rev()
            .filter(|scc| pending[*scc as usize].load(Ordering::Relaxed) == 0)
            .collect(),
    );
    struct PanicGuard<'a> {
        ready: &'a std::sync::Mutex<Vec<u32>>,
        wake: &'a std::sync::Condvar,
        poisoned: &'a std::sync::atomic::AtomicBool,
        armed: bool,
    }
    impl Drop for PanicGuard<'_> {
        fn drop(&mut self) {
            if self.armed {
                self.poisoned.store(true, Ordering::Release);
                let _queue = self.ready.lock().unwrap_or_else(std::sync::PoisonError::into_inner);
                self.wake.notify_all();
            }
        }
    }
    let wake = std::sync::Condvar::new();
    let remaining = AtomicUsize::new(scc_count);
    let poisoned = std::sync::atomic::AtomicBool::new(false);
    {
        let shared: &Module = module;
        let source = Finished {
            done: &done,
            devirt: &devirt_flags,
        };
        let graph_ref = &graph;
        let run = || {
            let mut guard = PanicGuard {
                ready: &ready,
                wake: &wake,
                poisoned: &poisoned,
                armed: true,
            };
            loop {
                let scc = {
                    let mut queue = ready.lock().unwrap_or_else(std::sync::PoisonError::into_inner);
                    loop {
                        if poisoned.load(Ordering::Acquire) {
                            break None;
                        }
                        if let Some(scc) = queue.pop() {
                            break Some(scc);
                        }
                        if remaining.load(Ordering::Acquire) == 0 {
                            break None;
                        }
                        queue = wake.wait(queue).unwrap_or_else(std::sync::PoisonError::into_inner);
                    }
                };
                let Some(scc) = scc else {
                    guard.armed = false;
                    wake.notify_all();
                    return;
                };
                let mut members = std::mem::take(&mut *tasks[scc as usize].lock().expect("each task has one owner"));
                let mut scc_snap = SccSnap::new();
                if members.len() > 1 && members.len() <= INLINE_SCC_MEMBERS_MAX {
                    for (func, body) in &members {
                        if let Some(body) = body
                            && signature_inlinable(shared, *func)
                        {
                            let c = cost(body);
                            if c <= INLINE_SCC_LOOP_COST_MAX {
                                scc_snap.entries.push((*func, body.clone(), c));
                            }
                        }
                    }
                }
                let wrapped = WithScc {
                    base: &source,
                    scc: &scc_snap,
                };
                for (func, body) in members.iter_mut() {
                    let Some(body) = body else {
                        continue;
                    };
                    let (_, inlined_devirt) = inline_into(
                        shared, graph_ref, &wrapped, &scc_snap, *func, body, resume, &nounwind, cold_funcs, profile,
                    );
                    let ind_before = indirect_calls(body);
                    early(shared, *func, body, &nounwind);
                    if inlined_devirt || (ind_before > 0 && indirect_calls(body) < ind_before) {
                        devirt_flags[func.index()].store(true, Ordering::Release);
                    }
                }
                for (func, body) in members {
                    if let Some(body) = body {
                        let body_cost = if nanorust_sim_core::armed(nanorust_sim_core::Canary::OptParallelStaleCost) {
                            0
                        } else {
                            cost(&body)
                        };
                        assert!(done[func.index()].set((body, body_cost)).is_ok(), "each function finishes once");
                    }
                }
                let mut newly = Vec::new();
                for dependent in &dependents[scc as usize] {
                    if pending[*dependent as usize].fetch_sub(1, Ordering::AcqRel) == 1 {
                        newly.push(*dependent);
                    }
                }
                let left = remaining.fetch_sub(1, Ordering::AcqRel) - 1;
                assert!(left < scc_count);
                let mut queue = ready.lock().unwrap_or_else(std::sync::PoisonError::into_inner);
                queue.extend(newly);
                drop(queue);
                let _ = left;
                wake.notify_all();
            }
        };
        if threads == 1 {
            run();
        } else {
            std::thread::scope(|scope| {
                for _ in 0..threads.min(scc_count.max(1)) {
                    scope.spawn(run);
                }
            });
        }
    }
    for (index, slot) in done.into_iter().enumerate() {
        if let Some((body, _)) = slot.into_inner() {
            module.funcs[FuncId::new(index)].body = Some(body);
        }
    }
    let mut devirt_bools: Vec<bool> = devirt_flags.into_iter().map(std::sync::atomic::AtomicBool::into_inner).collect();
    let mut devirt: Vec<FuncId> = devirt_bools
        .iter()
        .enumerate()
        .filter_map(|(index, &flag)| flag.then_some(FuncId::new(index)))
        .collect();
    if !profile.is_size() {
        let barrier_costs: Vec<u32> = module
            .funcs
            .iter()
            .map(|function| function.body.as_ref().map_or(u32::MAX, cost))
            .collect();
        specialize_indirect_calls(module, &barrier_costs, cold_funcs, &mut devirt, &mut devirt_bools);
    }
    for _ in 0..2 {
        if devirt.is_empty() {
            break;
        }
        devirt.sort_unstable();
        devirt.dedup();
        let costs: Vec<u32> = module
            .funcs
            .iter()
            .map(|function| function.body.as_ref().map_or(u32::MAX, cost))
            .collect();
        let empty_scc = SccSnap::new();
        let results: Vec<std::sync::Mutex<Option<(Body, bool)>>> = (0..devirt.len()).map(|_| std::sync::Mutex::new(None)).collect();
        let next = AtomicUsize::new(0);
        {
            let shared: &Module = module;
            let source = InModule {
                module: shared,
                costs: &costs,
                devirt: &devirt_bools,
            };
            let work = || loop {
                let pos = next.fetch_add(1, Ordering::Relaxed);
                let Some(&func) = devirt.get(pos) else {
                    break;
                };
                let Some(mut body) = shared.funcs[func].body.clone() else {
                    continue;
                };
                if inline_into(
                    shared, &graph, &source, &empty_scc, func, &mut body, resume, &nounwind, cold_funcs, profile,
                )
                .0
                {
                    let ind_before = indirect_calls(&body);
                    early(shared, func, &mut body, &nounwind);
                    let more = ind_before > 0 && indirect_calls(&body) < ind_before;
                    *results[pos].lock().expect("unique slot") = Some((body, more));
                }
            };
            if threads == 1 || devirt.len() == 1 {
                work();
            } else {
                std::thread::scope(|scope| {
                    for _ in 0..threads.min(devirt.len()) {
                        scope.spawn(work);
                    }
                });
            }
        }
        let mut next_devirt = Vec::new();
        for (func, slot) in devirt.into_iter().zip(results) {
            if let Some((body, more)) = slot.into_inner().expect("unique slot") {
                module.funcs[func].body = Some(body);
                if more {
                    next_devirt.push(func);
                }
            }
        }
        devirt = next_devirt;
    }
}

#[allow(clippy::too_many_arguments)]
fn inline_into(
    module: &Module,
    graph: &CallGraph,
    source: &impl Source,
    scc_snap: &SccSnap,
    caller: FuncId,
    body: &mut Body,
    resume: Option<FuncId>,
    nounwind: &[bool],
    cold_funcs: &[bool],
    profile: crate::OptProfile,
) -> (bool, bool) {
    simplify_invokes(body, resume, nounwind);
    if !has_direct_call(body) {
        return (false, false);
    }
    crate::cfgopt::mark_cold_with_flags(module, body, cold_funcs);
    let mut did_inline = false;
    let mut inlined_devirt = false;
    let original = crate::util::placed_insts(body);
    let caller_max = match profile {
        crate::OptProfile::Speed => CALLER_INSTS_MAX,
        crate::OptProfile::Size => 1_100,
        crate::OptProfile::SizeMin => 600,
    };
    let growth_slack = match profile {
        crate::OptProfile::Speed => CALLER_GROWTH_SLACK,
        crate::OptProfile::Size => 180,
        crate::OptProfile::SizeMin => 90,
    };
    let growth_factor = if profile.is_size() { 2 } else { CALLER_GROWTH_FACTOR };
    let budget = (original * growth_factor).max(original + growth_slack).min(caller_max);
    let mut size = original;
    let mut caller_slots = slot_bytes(body);
    INLINE_SCRATCH.with(|cell| {
        let mut sc = cell.borrow_mut();
        sc.reset_caller();
        let InlineScratch {
            reachable,
            reach_stack,
            loop_sizes,
            callee_loop_sizes,
            loop_visited,
            loop_members,
            loop_work,
            work,
            layout_children,
            layout_start,
            layout_end,
            layout_touched,
            old_layout,
            cold_roots,
            layout_stack,
            cascade_buf,
            clone: csc,
        } = &mut *sc;
        fill_reachable_blocks(body, reachable, reach_stack);
        fill_loop_block_sizes(body, true, loop_sizes, loop_visited, loop_members, loop_work);
        let mut scc_inlined = 0usize;
        let mut cascade_pushed = 0usize;
        let caller_feats = expand_features(module.func(caller).target_features);
        work.clear();
        for &b in body.layout.iter().rev() {
            if body.blocks[b].cold {
                work.push((b, 0));
            }
        }
        for &b in body.layout.iter().rev() {
            if !body.blocks[b].cold && loop_sizes.get(b.index()).copied().unwrap_or(0) == 0 {
                work.push((b, 0));
            }
        }
        for &b in body.layout.iter().rev() {
            if !body.blocks[b].cold && loop_sizes.get(b.index()).copied().unwrap_or(0) > 0 {
                work.push((b, 0));
            }
        }
        while let Some((block, depth)) = work.pop() {
            if !reachable.get(block.index()).copied().unwrap_or(false) {
                continue;
            }
            let mut position = 0;
            while position < body.blocks[block].insts.len() {
                let inst = body.blocks[block].insts[position];
                let data = body.insts[inst];
                let (callee, is_invoke, caller_cleanup_catch) = match data {
                    InstData::Call {
                        callee: Callee::Direct(func),
                        ..
                    } => (func, false, false),
                    InstData::Invoke {
                        callee: Callee::Direct(func),
                        cleanup,
                        ..
                    } => (func, true, body.blocks[body.block_call(cleanup).block].catch),
                    _ => {
                        position += 1;
                        continue;
                    }
                };
                let args = body.inst_args(inst);
                let same_scc = graph.scc[callee.index()] == graph.scc[caller.index()];
                if same_scc && scc_inlined >= INLINE_SCC_SITES_MAX {
                    position += 1;
                    continue;
                }
                let block_loop_size = loop_sizes.get(block.index()).copied().unwrap_or(0);
                if !should_inline(
                    module,
                    graph,
                    source,
                    scc_snap,
                    caller,
                    callee,
                    is_invoke,
                    caller_cleanup_catch,
                    resume,
                    nounwind,
                    cold_funcs,
                    body.blocks[block].cold,
                    block_loop_size,
                    size,
                    caller_slots,
                    profile,
                    body,
                    &args,
                ) {
                    position += 1;
                    continue;
                }
                let callee_body = source.body(callee).expect("inlinable callee has a body");
                let added = crate::util::placed_insts(callee_body);
                let added_hot = hot_insts(callee_body);
                let callee_cost = source.cost(callee);
                let tiny_callee = (added_hot <= 14 && callee_cost <= 16)
                    || (!profile.is_size()
                        && !has_loop(callee_body)
                        && hot_call_count(callee_body) == 0
                        && callee_cost <= 22
                        && added_hot <= 40
                        && slot_bytes(callee_body) <= 16);
                let single_local = graph.sites[callee.index()] == 1
                    && !graph.address_taken[callee.index()]
                    && module.func(callee).linkage == Linkage::Local;
                let callee_hot_calls = hot_call_count(callee_body);
                let callee_has_sret = module.func(callee).sig.params.first().is_some_and(|p| p.kind == ParamKind::Sret);
                let sret_slot_arg = callee_has_sret
                    && args
                        .first()
                        .is_some_and(|&a| matches!(crate::alias::root_of(body, a, 0).0, crate::alias::Root::Slot(_)));
                let has_slot_arg_here = args
                    .iter()
                    .any(|&a| matches!(crate::alias::root_of(body, a, 0).0, crate::alias::Root::Slot(_)));
                let callee_hint = module.func(callee).inline;
                let callee_is_loop = has_loop(callee_body);
                let callee_sites = graph.sites[callee.index()];
                let callee_const_args = args.iter().filter(|a| caller_const_of(body, **a).is_some()).count();
                let callee_noalias_agg = module
                    .func(callee)
                    .sig
                    .params
                    .iter()
                    .any(|p| matches!(p.kind, ParamKind::Sret) || matches!(p.kind, ParamKind::NoAlias { bytes } if bytes >= 16));
                let small_loop_callee = !profile.is_size()
                    && callee_hot_calls == 0
                    && ((!callee_is_loop
                        && (block_loop_size > 0 || has_slot_arg_here || sret_slot_arg)
                        && callee_cost <= INLINE_BIG_CALLER_COST_MAX
                        && added_hot <= INLINE_BIG_CALLER_HOT_MAX)
                        || (block_loop_size > 0
                            && callee_hint == nanorust_ir::InlineHint::Hint
                            && (!callee_is_loop || (block_loop_size <= 120 && (single_local || callee_sites <= 2)))
                            && callee_cost <= 128
                            && added_hot <= 96
                            && slot_bytes(callee_body) <= 64));
                let unattr_round_ok = callee_hint == nanorust_ir::InlineHint::Hint
                    || (callee_hint == nanorust_ir::InlineHint::None
                        && callee_sites <= 96
                        && (has_slot_arg_here || sret_slot_arg || (callee_noalias_agg && callee_const_args > 0)));
                let leaf_hint_round = !profile.is_size()
                    && unattr_round_ok
                    && callee_hot_calls == 0
                    && callee_cost <= 160
                    && added_hot <= 128
                    && slot_bytes(callee_body) <= 128
                    && (!callee_is_loop
                        || (callee_hint == nanorust_ir::InlineHint::Hint
                            && (block_loop_size == 0 || (block_loop_size <= 120 && (single_local || callee_sites <= 2)))
                            && callee_cost <= 128
                            && added_hot <= 96
                            && slot_bytes(callee_body) <= 64));
                let large_sret_wrapper =
                    !profile.is_size() && single_local && sret_slot_arg && added_hot <= INLINE_LARGE_WRAPPER_HOT_MAX && !callee_is_loop;
                let const_arg_count = args.iter().filter(|a| caller_const_of(body, **a).is_some()).count();
                let eff_if_const = if const_arg_count > 0 && callee_hint != nanorust_ir::InlineHint::Never && callee_hot_calls <= 1 {
                    let eff = site_hot_insts(callee_body, body, &args);
                    if eff + 6 <= added_hot { Some(eff) } else { None }
                } else {
                    None
                };
                let const_folded_tiny = !callee_is_loop && eff_if_const.is_some_and(|eff| eff <= 8);
                let const_folded_callee = !profile.is_size()
                    && eff_if_const.is_some_and(|eff| eff <= INLINE_BIG_CALLER_HOT_MAX || (has_slot_arg_here && eff <= 64));
                let tiny_feature_leaf = is_tiny_feature_leaf(
                    module.func(callee),
                    callee_is_loop,
                    callee_hot_calls > 0,
                    added_hot,
                    callee_cost,
                    slot_bytes(callee_body),
                    profile,
                );
                let cap = if callee_hint == nanorust_ir::InlineHint::Always || tiny_callee || tiny_feature_leaf || const_folded_tiny {
                    CALLER_ALWAYS_INSTS_MAX
                } else if profile.is_size() && single_local && added_hot <= 260 && slot_bytes(callee_body) <= 256 {
                    (original + 900).min(6_000)
                } else {
                    let mut c = budget;
                    if small_loop_callee
                        || large_sret_wrapper
                        || const_folded_callee
                        || (!profile.is_size()
                            && single_local
                            && (has_slot_arg_here || sret_slot_arg || block_loop_size > 0)
                            && added_hot <= 480)
                    {
                        c = c.max((original + INLINE_BIG_CALLER_GROWTH).min(CALLER_ALWAYS_INSTS_MAX));
                    }
                    if leaf_hint_round {
                        c = c.max(12_000);
                    }
                    c
                };
                if added > 1 && size + added > cap {
                    position += 1;
                    continue;
                }
                size += added;
                caller_slots = caller_slots.saturating_add(slot_bytes(callee_body));
                if same_scc {
                    scc_inlined += 1;
                }
                did_inline = true;
                if source.was_devirt(callee) {
                    inlined_devirt = true;
                }
                let child_start = layout_children.len() as u32;
                let (cont, cont_reachable) = inline_site(body, block, position, callee_body, resume, nounwind, csc, layout_children);
                let child_end = layout_children.len() as u32;
                if block.index() >= layout_start.len() {
                    let n = block.index() + 1;
                    layout_start.resize(n, 0);
                    layout_end.resize(n, 0);
                }
                if layout_start[block.index()] == layout_end[block.index()] {
                    layout_touched.push(block.index());
                }
                layout_start[block.index()] = child_start;
                layout_end[block.index()] = child_end;
                let need_len = body.blocks.len();
                if reachable.len() < need_len {
                    reachable.resize(need_len, false);
                }
                if loop_sizes.len() < need_len {
                    loop_sizes.resize(need_len, 0);
                }
                let added_loop_hot = eff_if_const.unwrap_or(added_hot);
                let inherited_loop_size = if block_loop_size > 0 {
                    block_loop_size.saturating_add(added_loop_hot as u32)
                } else {
                    0
                };
                if cont_reachable {
                    reachable[cont.index()] = true;
                    loop_sizes[cont.index()] = inherited_loop_size;
                }
                cascade_buf.clear();
                let cs = child_start as usize;
                let ce = child_end as usize;
                assert!(ce > cs && layout_children[ce - 1] == cont, "inline_site ends with cont");
                if !same_scc
                    && depth < INLINE_CASCADE_DEPTH_MAX
                    && cascade_pushed < INLINE_CASCADE_BLOCKS_MAX
                    && cs + 1 < ce
                    && has_direct_call(callee_body)
                {
                    let callee_feats = expand_features(module.func(callee).target_features);
                    let unlocked_features = (caller_feats & !callee_feats) != 0;
                    for &child in &layout_children[cs..ce - 1] {
                        if cascade_pushed + cascade_buf.len() >= INLINE_CASCADE_BLOCKS_MAX {
                            break;
                        }
                        if block_has_cascade_call(module, source, caller, caller_feats, unlocked_features, body, child) {
                            cascade_buf.push(child);
                        }
                    }
                    if !cascade_buf.is_empty() {
                        if block_loop_size == 0 && callee_is_loop {
                            fill_loop_block_sizes(callee_body, false, callee_loop_sizes, loop_visited, loop_members, loop_work);
                            for &src_block in &callee_body.layout {
                                if csc.callee_reach[src_block.index()] {
                                    let dst_block = csc.blocks[src_block.index()];
                                    loop_sizes[dst_block.index()] = callee_loop_sizes[src_block.index()];
                                }
                            }
                            let mut cur_loop = 0u32;
                            for &child in &layout_children[cs..ce - 1] {
                                let ls = loop_sizes[child.index()];
                                if ls > 0 {
                                    cur_loop = ls;
                                } else if cur_loop > 0 && !csc.new_blocks.contains(&child) {
                                    loop_sizes[child.index()] = cur_loop;
                                }
                            }
                        } else {
                            for &child in cascade_buf.iter() {
                                loop_sizes[child.index()] = inherited_loop_size;
                            }
                        }
                        for &child in cascade_buf.iter() {
                            reachable[child.index()] = true;
                        }
                        cascade_pushed += cascade_buf.len();
                    }
                }
                let next_depth = depth + 1;
                for &child in cascade_buf.iter().rev() {
                    if body.blocks[child].cold {
                        work.push((child, next_depth));
                    }
                }
                if cont_reachable && body.blocks[cont].cold {
                    work.push((cont, depth));
                }
                for &child in cascade_buf.iter().rev() {
                    if !body.blocks[child].cold && loop_sizes[child.index()] == 0 {
                        work.push((child, next_depth));
                    }
                }
                if cont_reachable && !body.blocks[cont].cold && loop_sizes[cont.index()] == 0 {
                    work.push((cont, depth));
                }
                if cont_reachable && !body.blocks[cont].cold && loop_sizes[cont.index()] > 0 {
                    work.push((cont, depth));
                }
                for &child in cascade_buf.iter().rev() {
                    if !body.blocks[child].cold && loop_sizes[child.index()] > 0 {
                        work.push((child, next_depth));
                    }
                }
                break;
            }
        }
        if did_inline {
            old_layout.clear();
            old_layout.extend_from_slice(&body.layout);
            body.layout.clear();
            body.layout.reserve(body.blocks.len().saturating_sub(body.layout.capacity()));
            let new_layout = &mut body.layout;
            cold_roots.clear();
            layout_stack.clear();
            for &root in old_layout.iter().rev() {
                layout_stack.push(root);
            }
            while let Some(b) = layout_stack.pop() {
                new_layout.push(b);
                let parent_cold = body.blocks[b].cold;
                if b.index() < layout_start.len() {
                    let s = layout_start[b.index()] as usize;
                    let e = layout_end[b.index()] as usize;
                    let children = &layout_children[s..e];
                    if !parent_cold {
                        for &child in children {
                            if body.blocks[child].cold {
                                cold_roots.push(child);
                            }
                        }
                        for &child in children.iter().rev() {
                            if !body.blocks[child].cold {
                                layout_stack.push(child);
                            }
                        }
                    } else {
                        for &child in children.iter().rev() {
                            layout_stack.push(child);
                        }
                    }
                }
            }
            if !cold_roots.is_empty() {
                for &root in cold_roots.iter().rev() {
                    layout_stack.push(root);
                }
                while let Some(b) = layout_stack.pop() {
                    new_layout.push(b);
                    if b.index() < layout_start.len() {
                        let s = layout_start[b.index()] as usize;
                        let e = layout_end[b.index()] as usize;
                        for &child in layout_children[s..e].iter().rev() {
                            layout_stack.push(child);
                        }
                    }
                }
            }
        }
        (did_inline, inlined_devirt)
    })
}

#[allow(clippy::too_many_arguments)]
fn should_inline(
    module: &Module,
    graph: &CallGraph,
    source: &impl Source,
    scc_snap: &SccSnap,
    caller: FuncId,
    callee: FuncId,
    is_invoke: bool,
    caller_cleanup_catch: bool,
    resume: Option<FuncId>,
    nounwind: &[bool],
    cold_funcs: &[bool],
    cold: bool,
    caller_loop_size: u32,
    caller_size: usize,
    caller_slots: u32,
    profile: crate::OptProfile,
    caller_body: &Body,
    args: &[Value],
) -> bool {
    let in_loop = caller_loop_size > 0;
    if callee == caller || !signature_inlinable(module, callee) {
        return false;
    }
    let same_scc = graph.scc[callee.index()] == graph.scc[caller.index()];
    if same_scc && (cold || !scc_snap.contains_key(callee)) {
        return false;
    }
    let Some(callee_body) = source.body(callee) else {
        return false;
    };
    let (caller_function, callee_function) = (module.func(caller), module.func(callee));
    if callee_function.target_features & !expand_features(caller_function.target_features) != 0
        || callee_function.inline == nanorust_ir::InlineHint::Never
        || has_tail_call(callee_body)
    {
        return false;
    }
    if callee_function.inline != nanorust_ir::InlineHint::Always && is_diverging(callee_body) {
        return false;
    }
    if is_invoke && has_unwind(callee_body) && (caller_cleanup_catch || !can_inline_unwind(callee_body, resume)) {
        return false;
    }
    let total_insts = crate::util::placed_insts(callee_body);
    let callee_hot = hot_insts(callee_body);
    if cold_funcs
        .get(callee.index())
        .copied()
        .unwrap_or_else(|| callee_function.cold || crate::cfgopt::is_cold_symbol(&callee_function.name))
        && callee_function.inline != nanorust_ir::InlineHint::Always
        && (total_insts > INLINE_COLD_INSTS_MAX || has_any_call(callee_body))
    {
        return false;
    }
    if cold && callee_function.inline != nanorust_ir::InlineHint::Always {
        return total_insts <= INLINE_COLD_INSTS_MAX && !has_any_call(callee_body);
    }
    let raw_cost = source.cost(callee);
    let sites = graph.sites[callee.index()];
    let single = sites == 1 && !graph.address_taken[callee.index()] && module.func(callee).linkage == Linkage::Local;
    let invoke_penalty = if is_invoke {
        let (hot_unwind, cold_unwind) = count_unwinding_calls(callee_body, nounwind);
        if !single && !in_loop && hot_unwind >= 3 && callee_function.inline != nanorust_ir::InlineHint::Always {
            return false;
        }
        hot_unwind
            .saturating_mul(INLINE_INVOKE_CALL_PENALTY)
            .saturating_add(cold_unwind.min(2).saturating_mul(4))
    } else {
        0
    };
    let cost = raw_cost.saturating_add(invoke_penalty);
    if same_scc {
        let scc_limit = match profile {
            crate::OptProfile::Speed => {
                if in_loop {
                    INLINE_SCC_LOOP_COST_MAX
                } else {
                    INLINE_SCC_COST_MAX
                }
            }
            crate::OptProfile::Size => {
                if in_loop {
                    32
                } else {
                    20
                }
            }
            crate::OptProfile::SizeMin => 14,
        };
        return cost <= scc_limit;
    }
    let callee_slots = slot_bytes(callee_body);
    let callee_hot_calls = hot_call_count(callee_body);
    let callee_has_hot_call = callee_hot_calls > 0;
    let caller_is_drop = caller_function.name.contains("drop_in_place")
        || caller_function.name.contains("drop_glue")
        || caller_function.name.contains("Dying")
        || caller_function.name.contains("Drop");
    let callee_is_drop = callee_function.name.contains("drop_in_place")
        || callee_function.name.contains("drop_glue")
        || callee_function.name.contains("4Drop4drop")
        || callee_function.name.contains("Dying");
    let slow_cold_helper = callee_function.name.contains("small_sort")
        || callee_function.name.contains("smallsort")
        || callee_function.name.contains("driftsort")
        || callee_function.name.contains("do_reserve_and_handle")
        || callee_function.name.contains("grow_one")
        || callee_function.name.contains("grow_amortized")
        || callee_function.name.contains("finish_grow")
        || callee_function.name.contains("reserve_rehash")
        || callee_function.name.contains("handle_error")
        || callee_function.name.contains("handle_alloc_error")
        || callee_function.name.contains("lock_contended")
        || callee_function.name.contains("is_zero_slow_path")
        || callee_function.name.contains("invalid_type")
        || callee_function.name.contains("invalid_length")
        || callee_function.name.contains("peek_error")
        || callee_function.name.contains("parse_escape");
    if slow_cold_helper
        && callee_function.inline != nanorust_ir::InlineHint::Always
        && total_insts > if in_loop { 32 } else { 20 }
        && has_any_call(callee_body)
    {
        return false;
    }
    if callee_is_drop && !caller_is_drop && callee_function.inline != nanorust_ir::InlineHint::Always {
        match profile {
            crate::OptProfile::Size => {
                if has_any_call(callee_body) && total_insts > 24 {
                    return false;
                }
            }
            crate::OptProfile::SizeMin => {
                if has_any_call(callee_body) && total_insts > 16 {
                    return false;
                }
            }
            crate::OptProfile::Speed => {
                let bloated_drop = if in_loop {
                    (callee_hot_calls >= 2 && total_insts > 72) || total_insts > 110
                } else {
                    (callee_hot_calls >= 2 && total_insts > 48) || total_insts > 72
                };
                if bloated_drop && has_any_call(callee_body) {
                    return false;
                }
            }
        }
    }
    if callee_function.inline != nanorust_ir::InlineHint::Always {
        let callee_self_calls = self_call_count(callee_body, callee);
        if callee_self_calls >= 2 || (callee_self_calls == 1 && (in_loop || callee_hot > 24 || profile != crate::OptProfile::Speed)) {
            return false;
        }
    }
    if profile == crate::OptProfile::Speed
        && callee_function.inline == nanorust_ir::InlineHint::Hint
        && !armed(Canary::InlinePrunedSiteIgnored)
        && args.iter().any(|&arg| crate::util::iconst_of(caller_body, arg).is_some())
    {
        if site_cost(callee_body, caller_body, args, 1).saturating_add(invoke_penalty) <= INLINE_PRUNED_SITE_COST_MAX {
            return true;
        }
        if !armed(Canary::InlineSpecializedSiteIgnored)
            && total_insts <= INLINE_SPECIALIZE_INSTS_MAX
            && crate::has_cycle(callee_body)
            && specialized_cost(module, callee_body, caller_body, args).saturating_add(invoke_penalty) <= INLINE_SPECIALIZED_COST_MAX
        {
            return true;
        }
    }
    let recursive_caller = graph.order[graph.scc[caller.index()] as usize].len() > 1 || calls_self(caller_body, caller);
    let has_slot_arg = args.iter().any(|&a| {
        matches!(crate::util::def_data(caller_body, a), Some(InstData::StackAddr { .. }))
            || matches!(
                crate::util::def_data(caller_body, a),
                Some(InstData::Binary { op: nanorust_ir::BinaryOp::Iadd | nanorust_ir::BinaryOp::Isub, args: inner })
                    if matches!(crate::util::def_data(caller_body, inner[0]), Some(InstData::StackAddr { .. }))
            )
    });
    let has_sret_slot_arg = callee_function.sig.params.first().is_some_and(|p| p.kind == ParamKind::Sret)
        && args
            .first()
            .is_some_and(|&a| matches!(crate::alias::root_of(caller_body, a, 0).0, crate::alias::Root::Slot(_)));
    let callee_has_loop = has_loop(callee_body);
    if is_tiny_feature_leaf(
        callee_function,
        callee_has_loop,
        callee_has_hot_call,
        callee_hot,
        cost,
        callee_slots,
        profile,
    ) {
        return true;
    }
    if callee_function.inline != nanorust_ir::InlineHint::Always {
        let thin_sret_wrapper =
            single && has_sret_slot_arg && callee_hot <= INLINE_LARGE_WRAPPER_HOT_MAX && !callee_has_loop && !recursive_caller;
        if in_loop {
            let (slot_min, slot_sum, single_slot_max) = if !callee_has_hot_call && profile == crate::OptProfile::Speed {
                (128, 512, 256)
            } else {
                (64, 256, 128)
            };
            if callee_slots >= slot_min
                && caller_slots.saturating_add(callee_slots) > slot_sum
                && (!single || callee_slots >= single_slot_max)
                && !thin_sret_wrapper
            {
                return false;
            }
        } else if (!single || recursive_caller)
            && callee_slots >= 96
            && caller_slots.saturating_add(callee_slots)
                > if !recursive_caller && !callee_has_hot_call && has_slot_arg && sites <= 2 && profile == crate::OptProfile::Speed {
                    2_048
                } else {
                    448
                }
            && (!single || caller_slots.saturating_add(callee_slots) > 640)
            && !thin_sret_wrapper
        {
            return false;
        }
    }
    let const_args = args.iter().filter(|a| caller_const_of(caller_body, **a).is_some()).count();
    let site_fold = if const_args > 0 {
        Some(analyze_site(callee_body, caller_body, args))
    } else {
        None
    };
    let eff_hot = site_fold.as_ref().map_or(callee_hot, |f| f.hot_insts);
    let eff_has_hot_call = site_fold.as_ref().map_or(callee_has_hot_call, |f| f.has_hot_call);
    let const_folded_branches = site_fold.as_ref().map_or(0, |f| f.folded_branches);
    let const_memops = site_fold.as_ref().map_or(0, |f| f.const_memops);
    let site_hot = if const_args > 0 && eff_hot + 6 <= callee_hot {
        eff_hot
    } else {
        callee_hot
    };
    let const_folded_tiny = const_args > 0 && eff_hot <= 8 && !callee_has_loop && callee_hot_calls <= 1 && eff_hot + 6 <= callee_hot;
    if callee_function.inline != nanorust_ir::InlineHint::Always {
        match profile {
            crate::OptProfile::Size => {
                if callee_has_loop && (!single || cost > 110) {
                    return false;
                }
                if !const_folded_tiny {
                    if caller_size > 1_000 && !single && cost > 24 {
                        return false;
                    }
                    if caller_size > 550 && !single && cost > if in_loop { 36 } else { 24 } {
                        return false;
                    }
                    if !single {
                        let size_inst_cap = if callee_hot_calls >= 2 {
                            if sites >= 16 {
                                14
                            } else if sites >= 8 {
                                18
                            } else if sites >= 4 {
                                24
                            } else {
                                36
                            }
                        } else if sites >= 16 {
                            18
                        } else if sites >= 8 {
                            24
                        } else if sites >= 4 {
                            32
                        } else {
                            44
                        };
                        if site_hot > size_inst_cap {
                            return false;
                        }
                    }
                }
            }
            crate::OptProfile::SizeMin => {
                if callee_has_loop && (!single || cost > 64) {
                    return false;
                }
                if !const_folded_tiny {
                    if caller_size > 400 && !single && cost > 10 {
                        return false;
                    }
                    if !single {
                        let size_min_cap = if sites >= 4 { 10 } else { 14 };
                        if site_hot > size_min_cap {
                            return false;
                        }
                    }
                }
            }
            crate::OptProfile::Speed => {
                if in_loop && callee_has_loop {
                    let leaf_loop_cap = if !callee_has_hot_call && caller_loop_size <= 120 {
                        if callee_function.inline == nanorust_ir::InlineHint::Hint && sites <= 2 && callee_slots <= 64 {
                            96
                        } else if sites <= 2 {
                            64
                        } else {
                            40
                        }
                    } else {
                        40
                    };
                    if !single && cost > leaf_loop_cap {
                        return false;
                    }
                    let single_slot_override = (has_slot_arg || has_sret_slot_arg) && cost <= 480;
                    let single_loop_block = if single_slot_override {
                        false
                    } else if !callee_has_hot_call {
                        caller_loop_size > 240 && cost > 320
                    } else {
                        caller_loop_size > 32 && cost > 160
                    };
                    if single && single_loop_block {
                        return false;
                    }
                }
                let sroa_const_leaf = !callee_has_loop
                    && !eff_has_hot_call
                    && (has_slot_arg || has_sret_slot_arg)
                    && const_args > 0
                    && (const_folded_branches > 0 || eff_hot + 6 <= callee_hot)
                    && callee_slots <= 64
                    && sites <= 16;
                if in_loop {
                    let in_loop_hot = if const_args > 0 { eff_hot } else { callee_hot };
                    let next_loop = caller_loop_size.saturating_add(in_loop_hot as u32);
                    if !single && !sroa_const_leaf && caller_loop_size > 180 && in_loop_hot > 32 && next_loop > 360 {
                        return false;
                    }
                    let (loop_limit, hot_limit) = if sroa_const_leaf {
                        (1_024, 96)
                    } else if single {
                        (1_024, 320)
                    } else if !callee_has_hot_call && callee_function.inline == nanorust_ir::InlineHint::Hint {
                        (768, 64)
                    } else {
                        (480, 48)
                    };
                    if next_loop > loop_limit && in_loop_hot > hot_limit {
                        return false;
                    }
                }
                let const_folded_small = const_args > 0
                    && eff_hot <= INLINE_BIG_CALLER_HOT_MAX
                    && !callee_has_loop
                    && callee_hot_calls <= 1
                    && eff_hot + 6 <= callee_hot;
                let callee_noalias_agg = callee_function
                    .sig
                    .params
                    .iter()
                    .any(|p| matches!(p.kind, ParamKind::Sret) || matches!(p.kind, ParamKind::NoAlias { bytes } if bytes >= 16));
                let unattr_round_ok = callee_function.inline == nanorust_ir::InlineHint::Hint
                    || (callee_function.inline == nanorust_ir::InlineHint::None
                        && sites <= 96
                        && (has_slot_arg || has_sret_slot_arg || (callee_noalias_agg && const_args > 0)));
                let leaf_hint_small = unattr_round_ok
                    && !eff_has_hot_call
                    && cost <= 160
                    && eff_hot <= 128
                    && callee_slots <= 128
                    && (!callee_has_loop
                        || (callee_function.inline == nanorust_ir::InlineHint::Hint
                            && (!in_loop || (caller_loop_size <= 120 && (single || sites <= 2)))
                            && cost <= 128
                            && eff_hot <= 96
                            && callee_slots <= 64))
                    && (in_loop || caller_size < 12_000);
                let small_callee_bypass = (!callee_has_loop
                    && !callee_has_hot_call
                    && cost <= INLINE_BIG_CALLER_COST_MAX
                    && callee_hot <= INLINE_BIG_CALLER_HOT_MAX
                    && (in_loop || has_slot_arg || has_sret_slot_arg))
                    || const_folded_small
                    || leaf_hint_small;
                if caller_size > 2_000
                    && (cost > 48 || callee_hot > 32 || callee_has_loop)
                    && !small_callee_bypass
                    && !(single && in_loop && (has_slot_arg || has_sret_slot_arg) && cost <= 480)
                {
                    return false;
                }
                let med_loop_cap = if !callee_has_hot_call && sites <= 4 { 110 } else { 64 };
                if caller_size > 1_200
                    && callee_has_loop
                    && cost > med_loop_cap
                    && !leaf_hint_small
                    && !(single && (has_slot_arg || has_sret_slot_arg) && cost <= 480)
                {
                    return false;
                }
            }
        }
    }
    if profile == crate::OptProfile::Speed {
        if !single && !in_loop {
            let inst_cap = match callee_function.inline {
                nanorust_ir::InlineHint::None => Some(if sites >= 6 {
                    let callee_noalias_agg = callee_function
                        .sig
                        .params
                        .iter()
                        .any(|p| matches!(p.kind, ParamKind::Sret) || matches!(p.kind, ParamKind::NoAlias { bytes } if bytes >= 16));
                    if !callee_has_loop
                        && !eff_has_hot_call
                        && callee_slots <= 128
                        && sites <= 96
                        && (has_slot_arg || has_sret_slot_arg || (callee_noalias_agg && const_args > 0))
                    {
                        128
                    } else if sites >= 32 {
                        36
                    } else {
                        80
                    }
                } else {
                    INLINE_MULTI_SITE_INSTS_MAX
                }),
                nanorust_ir::InlineHint::Hint => Some(if sites >= 8 {
                    if const_args > 0 && (const_folded_branches > 0 || const_memops > 0) {
                        192
                    } else {
                        128
                    }
                } else {
                    INLINE_MULTI_SITE_HINT_INSTS_MAX
                }),
                nanorust_ir::InlineHint::Always | nanorust_ir::InlineHint::Never => None,
            };
            if let Some(cap) = inst_cap {
                let mut eff_cap = if has_sret_slot_arg && sites < 6 { cap + 80 } else { cap };
                if sites <= 2 && !recursive_caller && !callee_has_hot_call && has_slot_arg && const_args > 0 && caller_slots >= 128 {
                    eff_cap = eff_cap.max(480);
                }
                if site_hot > eff_cap {
                    return false;
                }
            }
            if callee_slots >= 128 && recursive_caller {
                return false;
            }
        } else if !single && in_loop && sites >= 4 && callee_has_hot_call {
            let loop_cap = match callee_function.inline {
                nanorust_ir::InlineHint::None => Some(140),
                nanorust_ir::InlineHint::Hint => Some(220),
                nanorust_ir::InlineHint::Always | nanorust_ir::InlineHint::Never => None,
            };
            if let Some(cap) = loop_cap
                && site_hot > cap
            {
                return false;
            }
        }
    }
    let base_limit = match callee_function.inline {
        nanorust_ir::InlineHint::Always => INLINE_ALWAYS_COST_MAX,
        nanorust_ir::InlineHint::Hint => match profile {
            crate::OptProfile::Speed => INLINE_HINT_COST_MAX,
            crate::OptProfile::Size => 64,
            crate::OptProfile::SizeMin => 12,
        },
        nanorust_ir::InlineHint::None => match profile {
            crate::OptProfile::Speed => INLINE_COST_MAX,
            crate::OptProfile::Size => 28,
            crate::OptProfile::SizeMin => 10,
        },
        nanorust_ir::InlineHint::Never => return false,
    };
    let mut limit = match profile {
        crate::OptProfile::Size => {
            if const_folded_tiny {
                return true;
            }
            let arg_bonus = (args.len() as u32).min(4);
            let small_bonus = if !callee_has_loop && callee_hot_calls <= 1 && site_hot <= 16 {
                6
            } else {
                0
            };
            let loop_bonus = if in_loop && !callee_has_loop && !callee_has_hot_call && sites <= 2 && site_hot <= 28 {
                16
            } else {
                0
            };
            let leaf_bonus = if !callee_has_hot_call && site_hot <= 24 { 8 } else { 0 };
            let const_fold_bonus = if const_args > 0 && eff_hot + 6 <= callee_hot {
                ((callee_hot - eff_hot) as u32).min(base_limit)
            } else {
                0
            };
            base_limit
                .saturating_add(arg_bonus)
                .saturating_add(small_bonus)
                .saturating_add(loop_bonus)
                .saturating_add(leaf_bonus)
                .saturating_add(const_fold_bonus)
        }
        crate::OptProfile::SizeMin => {
            if const_folded_tiny {
                return true;
            }
            let arg_bonus = (args.len() as u32).min(4);
            let small_bonus = if !callee_has_loop && callee_hot_calls <= 1 && site_hot <= 12 {
                4
            } else {
                0
            };
            base_limit.saturating_add(arg_bonus).saturating_add(small_bonus)
        }
        crate::OptProfile::Speed => {
            let const_fold_bonus = if const_args > 0 && (eff_hot + 6 <= callee_hot || const_folded_branches > 0 || const_memops > 0) {
                let saved = callee_hot.saturating_sub(eff_hot) as u32;
                let extra = const_memops
                    .saturating_mul(24)
                    .saturating_add(const_folded_branches.saturating_mul(16));
                let cap_bonus = if callee_function.inline == nanorust_ir::InlineHint::Hint
                    || ((has_slot_arg || has_sret_slot_arg) && const_folded_branches > 0)
                {
                    base_limit
                } else {
                    base_limit / 2
                };
                saved.saturating_add(extra).min(cap_bonus)
            } else {
                0
            };
            if in_loop {
                if !single && sites >= 6 && eff_has_hot_call && callee_function.inline != nanorust_ir::InlineHint::Always {
                    base_limit.saturating_add(const_fold_bonus)
                } else if callee_function.inline == nanorust_ir::InlineHint::Hint && !single && eff_has_hot_call {
                    base_limit.saturating_add(60).saturating_add(const_fold_bonus)
                } else {
                    base_limit.saturating_mul(2).saturating_add(const_fold_bonus)
                }
            } else if !single && sites >= 6 && eff_has_hot_call && callee_function.inline != nanorust_ir::InlineHint::Always {
                (base_limit.saturating_mul(2) / 3).saturating_add(const_fold_bonus)
            } else {
                base_limit.saturating_add(const_fold_bonus)
            }
        }
    };
    let mut single_limit = match profile {
        crate::OptProfile::Size => 200,
        crate::OptProfile::SizeMin => 100,
        crate::OptProfile::Speed => {
            if in_loop && has_slot_arg {
                INLINE_SINGLE_SITE_LOOP_SLOT_COST_MAX
            } else if in_loop {
                INLINE_SINGLE_SITE_LOOP_COST_MAX
            } else if has_slot_arg {
                INLINE_SINGLE_SITE_SLOT_COST_MAX
            } else {
                INLINE_SINGLE_SITE_COST_MAX
            }
        }
    };
    if callee_has_loop {
        let loop_single_cap = match profile {
            crate::OptProfile::Speed => {
                if !callee_has_hot_call {
                    480
                } else if has_slot_arg || has_sret_slot_arg || in_loop {
                    640
                } else {
                    160
                }
            }
            crate::OptProfile::Size => 110,
            crate::OptProfile::SizeMin => 64,
        };
        single_limit = single_limit.min(loop_single_cap);
    }
    if profile == crate::OptProfile::Speed && callee_function.inline != nanorust_ir::InlineHint::Always {
        let const_folded_small2 = const_args > 0
            && eff_hot <= INLINE_BIG_CALLER_HOT_MAX
            && !callee_has_loop
            && callee_hot_calls <= 1
            && eff_hot + 6 <= callee_hot;
        let callee_noalias_agg2 = callee_function
            .sig
            .params
            .iter()
            .any(|p| matches!(p.kind, ParamKind::Sret) || matches!(p.kind, ParamKind::NoAlias { bytes } if bytes >= 16));
        let unattr_round_ok2 = callee_function.inline == nanorust_ir::InlineHint::Hint
            || (callee_function.inline == nanorust_ir::InlineHint::None
                && sites <= 96
                && (has_slot_arg || has_sret_slot_arg || (callee_noalias_agg2 && const_args > 0)));
        let leaf_hint_small2 = unattr_round_ok2
            && !eff_has_hot_call
            && cost <= 160
            && eff_hot <= 128
            && callee_slots <= 128
            && (!callee_has_loop
                || (callee_function.inline == nanorust_ir::InlineHint::Hint
                    && (!in_loop || (caller_loop_size <= 120 && (single || sites <= 2)))
                    && cost <= 128
                    && eff_hot <= 96
                    && callee_slots <= 64))
            && (in_loop || caller_size < 12_000);
        let big_caller_small_bypass = (!callee_has_loop
            && !callee_has_hot_call
            && cost <= INLINE_BIG_CALLER_COST_MAX
            && callee_hot <= INLINE_BIG_CALLER_HOT_MAX
            && (in_loop || has_slot_arg || has_sret_slot_arg))
            || const_folded_small2
            || leaf_hint_small2;
        if caller_size > 1_600 && !big_caller_small_bypass {
            limit /= 2;
            single_limit = single_limit.min(180);
        } else if caller_size > 900 && !big_caller_small_bypass {
            limit = (limit * 3) / 4;
            single_limit = single_limit.min(360);
        }
    }
    if cost <= limit {
        return true;
    }
    if single && cost <= single_limit {
        return true;
    }
    if !single
        && profile == crate::OptProfile::Speed
        && sites <= 2
        && !in_loop
        && !recursive_caller
        && !callee_has_hot_call
        && has_slot_arg
        && const_args > 0
        && caller_slots >= 128
        && cost <= single_limit
    {
        return true;
    }
    let (sret_bonus, max_bonus_div) = match profile {
        crate::OptProfile::Speed => (if has_sret_slot_arg { INLINE_SRET_SLOT_BONUS } else { 0 }, 2),
        crate::OptProfile::Size => (if has_sret_slot_arg { 12 } else { 0 }, 4),
        crate::OptProfile::SizeMin => (if has_sret_slot_arg { 6 } else { 0 }, 8),
    };
    cost <= limit.saturating_mul(INLINE_SITE_COST_FACTOR).saturating_add(sret_bonus)
        && site_cost(callee_body, caller_body, args, max_bonus_div)
            .saturating_add(invoke_penalty)
            .saturating_sub(sret_bonus)
            <= limit
}

struct CloneScratch {
    args: Vec<Value>,
    cargs: Vec<Value>,
    results: Vec<Value>,
    values: Vec<Value>,
    blocks: Vec<Block>,
    slots: Vec<StackSlot>,
    callee_reach: Vec<bool>,
    callee_reach_stack: Vec<Block>,
    new_blocks: Vec<Block>,
    pending: Vec<(Inst, Inst)>,
    types_buf: Vec<nanorust_ir::Type>,
    val_buf: Vec<Value>,
    jump_args: Vec<Value>,
}

impl CloneScratch {
    const fn new() -> Self {
        Self {
            args: Vec::new(),
            cargs: Vec::new(),
            results: Vec::new(),
            values: Vec::new(),
            blocks: Vec::new(),
            slots: Vec::new(),
            callee_reach: Vec::new(),
            callee_reach_stack: Vec::new(),
            new_blocks: Vec::new(),
            pending: Vec::new(),
            types_buf: Vec::new(),
            val_buf: Vec::new(),
            jump_args: Vec::new(),
        }
    }
}

struct InlineScratch {
    reachable: Vec<bool>,
    reach_stack: Vec<Block>,
    loop_sizes: Vec<u32>,
    callee_loop_sizes: Vec<u32>,
    loop_visited: Vec<bool>,
    loop_members: Vec<Block>,
    loop_work: Vec<Block>,
    work: Vec<(Block, u8)>,
    layout_children: Vec<Block>,
    layout_start: Vec<u32>,
    layout_end: Vec<u32>,
    layout_touched: Vec<usize>,
    old_layout: Vec<Block>,
    cold_roots: Vec<Block>,
    layout_stack: Vec<Block>,
    cascade_buf: Vec<Block>,
    clone: CloneScratch,
}

impl InlineScratch {
    const fn new() -> Self {
        Self {
            reachable: Vec::new(),
            reach_stack: Vec::new(),
            loop_sizes: Vec::new(),
            callee_loop_sizes: Vec::new(),
            loop_visited: Vec::new(),
            loop_members: Vec::new(),
            loop_work: Vec::new(),
            work: Vec::new(),
            layout_children: Vec::new(),
            layout_start: Vec::new(),
            layout_end: Vec::new(),
            layout_touched: Vec::new(),
            old_layout: Vec::new(),
            cold_roots: Vec::new(),
            layout_stack: Vec::new(),
            cascade_buf: Vec::new(),
            clone: CloneScratch::new(),
        }
    }

    fn reset_caller(&mut self) {
        self.layout_children.clear();
        for bi in self.layout_touched.drain(..) {
            self.layout_start[bi] = 0;
            self.layout_end[bi] = 0;
        }
    }
}

thread_local! {
    static INLINE_SCRATCH: RefCell<InlineScratch> = const { RefCell::new(InlineScratch::new()) };
}

struct Cloner<'a> {
    src: &'a Body,
    values: &'a [Value],
    blocks: &'a [Block],
    slots: &'a [StackSlot],
}

impl Cloner<'_> {
    #[inline(always)]
    fn value(&self, value: Value) -> Value {
        let mapped = self.values[value.index()];
        assert!(mapped.0 != u32::MAX, "value cloned before its definition");
        mapped
    }

    fn list(&self, dst: &mut Body, list: nanorust_ir::ValueList, buf: &mut Vec<Value>) -> nanorust_ir::ValueList {
        buf.clear();
        for &value in self.src.list(list) {
            buf.push(self.value(value));
        }
        dst.make_list(buf)
    }

    fn call(&self, dst: &mut Body, call: BlockCall, buf: &mut Vec<Value>) -> BlockCall {
        let data = self.src.block_call(call);
        buf.clear();
        for &value in self.src.list(data.args) {
            buf.push(self.value(value));
        }
        dst.make_block_call(self.blocks[data.block.index()], buf)
    }

    fn table(&self, dst: &mut Body, table: JumpTable, buf: &mut Vec<Value>) -> JumpTable {
        let data = &self.src.jump_tables[table];
        let mut cases = Vec::with_capacity(data.cases.len());
        for &(key, call) in &data.cases {
            cases.push((key, self.call(dst, call, buf)));
        }
        let default = self.call(dst, data.default, buf);
        dst.make_jump_table(cases, default)
    }
}

#[allow(clippy::too_many_arguments)]
fn inline_site(
    body: &mut Body,
    block: Block,
    position: usize,
    callee: &Body,
    resume: Option<FuncId>,
    nounwind: &[bool],
    sc: &mut CloneScratch,
    out_inserted: &mut Vec<Block>,
) -> (Block, bool) {
    let call_inst = body.blocks[block].insts[position];
    let call_data = body.insts[call_inst];
    sc.args.clear();
    sc.cargs.clear();
    let (normal, cleanup_target) = match call_data {
        InstData::Call { args, .. } => {
            sc.args.extend_from_slice(body.list(args));
            (None, None)
        }
        InstData::Invoke { args, normal, cleanup, .. } => {
            let target = body.block_call(cleanup).block;
            sc.cargs.extend_from_slice(body.block_call_args(cleanup));
            sc.args.extend_from_slice(body.list(args));
            (Some(normal), Some(target))
        }
        _ => unreachable!("inline site is a call"),
    };
    sc.results.clear();
    sc.results.extend_from_slice(body.inst_results(call_inst));
    let cont = body.make_block();
    body.blocks[cont].cold = body.blocks[block].cold;
    let tail: Vec<Inst> = body.blocks[block].insts.split_off(position + 1);
    body.blocks[block].insts.pop();
    for (index, &result) in sc.results.iter().enumerate() {
        body.values[result].def = ValueDef::Param(cont, index as u32);
        body.blocks[cont].params.push(result);
    }
    match normal {
        None => body.blocks[cont].insts = tail,
        Some(normal) => {
            assert!(tail.is_empty(), "invoke ends its block");
            let jump = body.make_inst(InstData::Jump { dest: normal }, &[]);
            body.blocks[cont].insts.push(jump);
        }
    }
    sc.values.clear();
    sc.values.resize(callee.values.len(), Value(u32::MAX));
    sc.blocks.clear();
    sc.blocks.resize(callee.blocks.len(), Block(u32::MAX));
    sc.slots.clear();
    for slot in &callee.slots {
        sc.slots.push(body.make_slot(slot.size, slot.align));
    }
    let entry = callee.entry();
    if armed(Canary::OptInline) && sc.args.len() >= 2 && body.value_type(sc.args[0]) == body.value_type(sc.args[1]) {
        sc.args.swap(0, 1);
    }
    for (param, &arg) in callee.block_params(entry).iter().zip(&sc.args) {
        sc.values[param.index()] = arg;
    }
    let caller_cold = body.blocks[block].cold;
    fill_reachable_blocks(callee, &mut sc.callee_reach, &mut sc.callee_reach_stack);
    sc.new_blocks.clear();
    for src_block in &callee.layout {
        if !sc.callee_reach[src_block.index()] {
            continue;
        }
        let dst_block = body.make_block();
        body.blocks[dst_block].cold = caller_cold || callee.blocks[*src_block].cold;
        body.blocks[dst_block].catch = callee.blocks[*src_block].catch;
        sc.blocks[src_block.index()] = dst_block;
        sc.new_blocks.push(dst_block);
        if *src_block != entry {
            for param in callee.block_params(*src_block) {
                let value = body.append_block_param(dst_block, callee.value_type(*param));
                sc.values[param.index()] = value;
            }
        }
    }
    sc.pending.clear();
    let mut has_return = false;
    for src_block in &callee.layout {
        if !sc.callee_reach[src_block.index()] {
            continue;
        }
        let dst_block = sc.blocks[src_block.index()];
        for src_inst in &callee.blocks[*src_block].insts {
            let src_res = callee.inst_results(*src_inst);
            sc.types_buf.clear();
            for &value in src_res {
                sc.types_buf.push(callee.value_type(value));
            }
            let dst_inst = body.make_inst(InstData::Unreachable, &sc.types_buf);
            let dst_res = body.inst_results(dst_inst);
            for (i, &src_value) in src_res.iter().enumerate() {
                sc.values[src_value.index()] = dst_res[i];
            }
            body.blocks[dst_block].insts.push(dst_inst);
            sc.pending.push((*src_inst, dst_inst));
        }
    }
    let cloner = Cloner {
        src: callee,
        values: &sc.values,
        blocks: &sc.blocks,
        slots: &sc.slots,
    };
    for &(src_inst, dst_inst) in &sc.pending {
        let mut data = callee.insts[src_inst];
        Body::map_direct_args(&mut data, |value| cloner.value(value));
        let data = match data {
            InstData::StackAddr { slot, offset } => InstData::StackAddr {
                slot: cloner.slots[slot.index()],
                offset,
            },
            InstData::Call { callee, args } => InstData::Call {
                callee,
                args: cloner.list(body, args, &mut sc.val_buf),
            },
            InstData::TailCall { callee, args } => InstData::TailCall {
                callee,
                args: cloner.list(body, args, &mut sc.val_buf),
            },
            InstData::Invoke {
                callee,
                args,
                normal,
                cleanup,
            } => InstData::Invoke {
                callee,
                args: cloner.list(body, args, &mut sc.val_buf),
                normal: cloner.call(body, normal, &mut sc.val_buf),
                cleanup: cloner.call(body, cleanup, &mut sc.val_buf),
            },
            InstData::Arm { op, args } => InstData::Arm {
                op,
                args: cloner.list(body, args, &mut sc.val_buf),
            },
            InstData::Kernel { kernel, args } => InstData::Kernel {
                kernel,
                args: cloner.list(body, args, &mut sc.val_buf),
            },
            InstData::X86 { op, imm, args } => InstData::X86 {
                op,
                imm,
                args: cloner.list(body, args, &mut sc.val_buf),
            },
            InstData::Shuffle { args, mask } => InstData::Shuffle {
                args,
                mask: body.make_shuffle(callee.shuffles[mask as usize]),
            },
            InstData::Jump { dest } => InstData::Jump {
                dest: cloner.call(body, dest, &mut sc.val_buf),
            },
            InstData::Brif {
                cond,
                then_dest,
                else_dest,
            } => InstData::Brif {
                cond,
                then_dest: cloner.call(body, then_dest, &mut sc.val_buf),
                else_dest: cloner.call(body, else_dest, &mut sc.val_buf),
            },
            InstData::Switch { arg, table } => InstData::Switch {
                arg,
                table: cloner.table(body, table, &mut sc.val_buf),
            },
            InstData::Return { args } => {
                has_return = true;
                sc.val_buf.clear();
                for &value in callee.list(args) {
                    sc.val_buf.push(cloner.value(value));
                }
                InstData::Jump {
                    dest: body.make_block_call(cont, &sc.val_buf),
                }
            }
            InstData::Iconst { ty, imm } if armed(Canary::OptInline) => InstData::Iconst {
                ty,
                imm: (imm ^ 1) & ty.mask(),
            },
            other => other,
        };
        body.insts[dst_inst] = data;
    }
    if let Some(cleanup_target) = cleanup_target {
        for &dst_block in &sc.new_blocks {
            let has_call = body.blocks[dst_block]
                .insts
                .iter()
                .any(|inst| matches!(body.insts[*inst], InstData::Call { .. }));
            if !has_call {
                out_inserted.push(dst_block);
                continue;
            }
            let insts = std::mem::take(&mut body.blocks[dst_block].insts);
            let cold = body.blocks[dst_block].cold;
            let mut cur = dst_block;
            out_inserted.push(cur);
            for inst in insts {
                if let InstData::Call { callee, args } = body.insts[inst] {
                    if let Callee::Direct(func) = callee {
                        if Some(func) == resume {
                            let exn = body.list(args)[0];
                            sc.jump_args.clear();
                            sc.jump_args.push(exn);
                            sc.jump_args.extend_from_slice(&sc.cargs);
                            let dest = body.make_block_call(cleanup_target, &sc.jump_args);
                            body.insts[inst] = InstData::Jump { dest };
                            body.blocks[cur].insts.push(inst);
                            break;
                        }
                        if nounwind.get(func.index()).copied().unwrap_or(false) {
                            body.blocks[cur].insts.push(inst);
                            continue;
                        }
                    }
                    let after = body.make_block();
                    body.blocks[after].cold = cold;
                    let normal = body.make_block_call(after, &[]);
                    let cleanup = body.make_block_call(cleanup_target, &sc.cargs);
                    body.insts[inst] = InstData::Invoke {
                        callee,
                        args,
                        normal,
                        cleanup,
                    };
                    body.blocks[cur].insts.push(inst);
                    cur = after;
                    out_inserted.push(cur);
                } else {
                    body.blocks[cur].insts.push(inst);
                }
            }
        }
        out_inserted.push(cont);
    } else {
        out_inserted.extend_from_slice(&sc.new_blocks);
        out_inserted.push(cont);
    }
    let dest = body.make_block_call(sc.blocks[entry.index()], &[]);
    let jump = body.make_inst(InstData::Jump { dest }, &[]);
    body.blocks[block].insts.push(jump);
    (cont, has_return)
}

pub fn is_stub(body: &Body) -> bool {
    body.layout.len() == 1 && body.blocks[body.layout[0]].insts.len() == 1 && {
        let inst = body.blocks[body.layout[0]].insts[0];
        matches!(body.insts[inst], InstData::Unreachable)
    }
}

pub fn strip_noop_calls(module: &mut Module) -> bool {
    let count = module.funcs.len();
    let mut is_noop = vec![false; count];
    let mut any_noop = false;
    for (idx, func) in module.funcs.iter().enumerate() {
        if !func.sig.returns.is_empty() {
            continue;
        }
        if func.linkage == Linkage::Import && func.sig.params.is_empty() && is_no_alloc_shim_symbol(&func.name) {
            is_noop[idx] = true;
            any_noop = true;
            continue;
        }
        if !matches!(func.linkage, Linkage::Local | Linkage::Export | Linkage::Weak) || func.inline == nanorust_ir::InlineHint::Never {
            continue;
        }
        let Some(body) = &func.body else { continue };
        let entry = body.entry();
        let insts = &body.blocks[entry].insts;
        if insts.len() == 1
            && let InstData::Return { args } = body.insts[insts[0]]
            && body.list(args).is_empty()
        {
            is_noop[idx] = true;
            any_noop = true;
        }
    }
    if !any_noop {
        return false;
    }
    let mut changed = false;
    for func in &mut module.funcs {
        let Some(body) = &mut func.body else { continue };
        let mut fn_changed = false;
        let mut invoke_changed = false;
        for &block in &body.layout {
            let insts = &mut body.blocks[block].insts;
            let mut w = 0usize;
            for r in 0..insts.len() {
                let inst = insts[r];
                match body.insts[inst] {
                    InstData::Call {
                        callee: Callee::Direct(cid),
                        ..
                    } if is_noop[cid.index()] => {
                        fn_changed = true;
                        continue;
                    }
                    InstData::Invoke {
                        callee: Callee::Direct(cid),
                        normal,
                        ..
                    } if is_noop[cid.index()] => {
                        body.insts[inst] = InstData::Jump { dest: normal };
                        fn_changed = true;
                        invoke_changed = true;
                    }
                    _ => {}
                }
                insts[w] = inst;
                w += 1;
            }
            insts.truncate(w);
        }
        if fn_changed {
            if invoke_changed {
                crate::util::remove_unreachable(body);
            }
            crate::dce::run(body);
            changed = true;
        }
    }
    changed
}

pub fn strip_dead_locals(module: &mut Module) {
    let func_count = module.funcs.len();
    let data_count = module.datas.len();
    let has_global_asm = module.funcs.iter().any(|f| f.name.starts_with("__nanorust_global_asm."));
    let mut live_funcs = vec![false; func_count];
    let mut live_datas = vec![false; data_count];
    let mut work: Vec<nanorust_ir::SymbolRef> = Vec::new();
    for (index, function) in module.funcs.iter().enumerate() {
        if (function.linkage != Linkage::Local && function.linkage != Linkage::Import)
            || (has_global_asm && function.linkage == Linkage::Local)
        {
            live_funcs[index] = true;
            work.push(nanorust_ir::SymbolRef::Func(FuncId::new(index)));
        }
    }
    for (index, data) in module.datas.iter().enumerate() {
        if data.linkage != Linkage::Import {
            live_datas[index] = true;
            work.push(nanorust_ir::SymbolRef::Data(nanorust_ir::DataId::new(index)));
        }
    }
    while let Some(item) = work.pop() {
        match item {
            nanorust_ir::SymbolRef::Func(func) => {
                let Some(body) = &module.funcs[func].body else {
                    continue;
                };
                for &block in &body.layout {
                    for &inst in &body.blocks[block].insts {
                        match body.insts[inst] {
                            InstData::Call {
                                callee: Callee::Direct(f), ..
                            }
                            | InstData::TailCall {
                                callee: Callee::Direct(f), ..
                            }
                            | InstData::Invoke {
                                callee: Callee::Direct(f), ..
                            }
                            | InstData::FuncAddr { func: f } => {
                                if !live_funcs[f.index()] {
                                    live_funcs[f.index()] = true;
                                    work.push(nanorust_ir::SymbolRef::Func(f));
                                }
                            }
                            InstData::DataAddr { data, .. } | InstData::TlsAddr { data } if !live_datas[data.index()] => {
                                live_datas[data.index()] = true;
                                work.push(nanorust_ir::SymbolRef::Data(data));
                            }
                            _ => {}
                        }
                    }
                }
            }
            nanorust_ir::SymbolRef::Data(data) => match &module.datas[data].init {
                Some(nanorust_ir::DataInit::Bytes { relocs, .. }) => {
                    for reloc in relocs {
                        match reloc.target {
                            nanorust_ir::SymbolRef::Func(f) => {
                                if !live_funcs[f.index()] {
                                    live_funcs[f.index()] = true;
                                    work.push(nanorust_ir::SymbolRef::Func(f));
                                }
                            }
                            nanorust_ir::SymbolRef::Data(d) => {
                                if !live_datas[d.index()] {
                                    live_datas[d.index()] = true;
                                    work.push(nanorust_ir::SymbolRef::Data(d));
                                }
                            }
                        }
                    }
                }
                Some(nanorust_ir::DataInit::Alias(target)) if !live_datas[target.index()] => {
                    live_datas[target.index()] = true;
                    work.push(nanorust_ir::SymbolRef::Data(*target));
                }
                _ => {}
            },
        }
    }
    for (index, function) in module.funcs.iter_mut().enumerate() {
        if function.linkage != Linkage::Local || live_funcs[index] {
            continue;
        }
        function.body = None;
        function.linkage = Linkage::Import;
    }
}

fn make_stub(sig: &nanorust_ir::Signature) -> Body {
    let mut stub = Body::default();
    let entry = stub.make_block();
    stub.layout.push(entry);
    for ty in sig.param_types() {
        stub.append_block_param(entry, ty);
    }
    stub.append_inst(entry, InstData::Unreachable, &[]);
    stub
}

fn strip_lto_suffix(name: &str) -> Option<&str> {
    if !name.starts_with("_R") && !name.starts_with("_ZN") {
        return None;
    }
    if let Some(pos) = name.rfind(".lto") {
        let rest = &name[pos + 4..];
        let mut parts = rest.split('.');
        if let (Some(a), Some(b), None) = (parts.next(), parts.next(), parts.next())
            && !a.is_empty()
            && !b.is_empty()
            && a.bytes().all(|c| c.is_ascii_digit())
            && b.bytes().all(|c| c.is_ascii_digit())
        {
            return Some(&name[..pos]);
        }
    }
    Some(name)
}

fn fnv_mix(h: &mut u64, v: u64) {
    *h ^= v;
    *h = h.wrapping_mul(0x100000001b3);
}

fn fnv_hash_any<T: std::hash::Hash>(val: &T) -> u64 {
    struct Fnv(u64);
    impl std::hash::Hasher for Fnv {
        fn finish(&self) -> u64 {
            self.0
        }
        fn write(&mut self, bytes: &[u8]) {
            for &b in bytes {
                self.0 ^= u64::from(b);
                self.0 = self.0.wrapping_mul(0x100000001b3);
            }
        }
    }
    let mut f = Fnv(0xcbf29ce484222325);
    std::hash::Hash::hash(val, &mut f);
    std::hash::Hasher::finish(&f)
}

fn body_fingerprint(function: &nanorust_ir::Function, self_id: FuncId, body: &Body) -> u64 {
    let mut h: u64 = 0xcbf29ce484222325;
    fnv_mix(&mut h, function.target_features);
    fnv_mix(&mut h, u64::from(function.cold));
    fnv_mix(&mut h, fnv_hash_any(&function.sig));
    fnv_mix(&mut h, body.layout.len() as u64);
    let mut block_ord = vec![u32::MAX; body.blocks.len()];
    for (ord, &block) in body.layout.iter().enumerate() {
        block_ord[block.index()] = ord as u32;
    }
    let mut val_ord = vec![u32::MAX; body.values.len()];
    let mut next_val = 0u32;
    for &block in &body.layout {
        let data = &body.blocks[block];
        fnv_mix(&mut h, u64::from(data.cold));
        fnv_mix(&mut h, u64::from(data.catch));
        let params = body.block_params(block);
        fnv_mix(&mut h, params.len() as u64);
        for &p in params {
            val_ord[p.index()] = next_val;
            next_val += 1;
            fnv_mix(&mut h, body.value_type(p) as u64);
        }
        fnv_mix(&mut h, data.insts.len() as u64);
        for &inst in &data.insts {
            for &r in body.inst_results(inst) {
                val_ord[r.index()] = next_val;
                next_val += 1;
                fnv_mix(&mut h, body.value_type(r) as u64);
            }
        }
    }
    let mut slot_ord = vec![u32::MAX; body.slots.len()];
    let mut next_slot = 0u32;
    let map_f = |f: FuncId| -> u64 { if f == self_id { u64::MAX } else { u64::from(f.0) } };
    for &block in &body.layout {
        for &inst in &body.blocks[block].insts {
            let d = body.insts[inst];
            fnv_mix(&mut h, fnv_hash_any(&std::mem::discriminant(&d)));
            match d {
                InstData::Iconst { ty, imm } => {
                    fnv_mix(&mut h, ty as u64);
                    fnv_mix(&mut h, imm as u64 ^ ((imm >> 64) as u64));
                }
                InstData::Fconst { ty, bits } => {
                    fnv_mix(&mut h, ty as u64);
                    fnv_mix(&mut h, bits);
                }
                InstData::StackAddr { slot, offset } => {
                    let s = slot_ord[slot.index()];
                    let s = if s == u32::MAX {
                        let id = next_slot;
                        next_slot += 1;
                        slot_ord[slot.index()] = id;
                        let sd = body.slots[slot];
                        fnv_mix(&mut h, u64::from(sd.size));
                        fnv_mix(&mut h, u64::from(sd.align));
                        id
                    } else {
                        s
                    };
                    fnv_mix(&mut h, u64::from(s));
                    fnv_mix(&mut h, offset as u64);
                }
                InstData::FuncAddr { func } => fnv_mix(&mut h, map_f(func)),
                InstData::DataAddr { data, offset } => {
                    fnv_mix(&mut h, u64::from(data.0));
                    fnv_mix(&mut h, offset as u64);
                }
                InstData::TlsAddr { data } => fnv_mix(&mut h, u64::from(data.0)),
                InstData::Call { callee, args } | InstData::TailCall { callee, args } => {
                    match callee {
                        Callee::Direct(f) => fnv_mix(&mut h, map_f(f)),
                        Callee::Indirect(sig) => fnv_mix(&mut h, u64::from(sig.0) ^ 0x55aa55aa),
                    }
                    for &a in body.list(args) {
                        fnv_mix(&mut h, u64::from(val_ord[a.index()]));
                    }
                }
                InstData::Invoke {
                    callee,
                    args,
                    normal,
                    cleanup,
                } => {
                    match callee {
                        Callee::Direct(f) => fnv_mix(&mut h, map_f(f)),
                        Callee::Indirect(sig) => fnv_mix(&mut h, u64::from(sig.0) ^ 0x55aa55aa),
                    }
                    for &a in body.list(args) {
                        fnv_mix(&mut h, u64::from(val_ord[a.index()]));
                    }
                    fnv_mix(&mut h, u64::from(block_ord[body.block_call(normal).block.index()]));
                    fnv_mix(&mut h, u64::from(block_ord[body.block_call(cleanup).block.index()]));
                }
                _ => {
                    for a in body.inst_args(inst) {
                        fnv_mix(&mut h, u64::from(val_ord[a.index()]));
                    }
                }
            }
        }
    }
    h
}

fn funcs_structurally_equal(
    fa: &nanorust_ir::Function,
    id_a: FuncId,
    fb: &nanorust_ir::Function,
    id_b: FuncId,
    match_inline: bool,
) -> bool {
    if fa.sig != fb.sig || fa.target_features != fb.target_features || fa.cold != fb.cold || (match_inline && fa.inline != fb.inline) {
        return false;
    }
    let (Some(a), Some(b)) = (&fa.body, &fb.body) else {
        return false;
    };
    if a.layout.len() != b.layout.len() {
        return false;
    }
    let mut b_ord_a = vec![u32::MAX; a.blocks.len()];
    let mut b_ord_b = vec![u32::MAX; b.blocks.len()];
    for (ord, (&ba, &bb)) in a.layout.iter().zip(b.layout.iter()).enumerate() {
        b_ord_a[ba.index()] = ord as u32;
        b_ord_b[bb.index()] = ord as u32;
    }
    let mut v_ord_a = vec![u32::MAX; a.values.len()];
    let mut v_ord_b = vec![u32::MAX; b.values.len()];
    let mut next_v = 0u32;
    for (&ba, &bb) in a.layout.iter().zip(b.layout.iter()) {
        let da = &a.blocks[ba];
        let db = &b.blocks[bb];
        if da.cold != db.cold || da.catch != db.catch || da.insts.len() != db.insts.len() {
            return false;
        }
        let pa = a.block_params(ba);
        let pb = b.block_params(bb);
        if pa.len() != pb.len() {
            return false;
        }
        for (&va, &vb) in pa.iter().zip(pb.iter()) {
            if a.value_type(va) != b.value_type(vb) {
                return false;
            }
            v_ord_a[va.index()] = next_v;
            v_ord_b[vb.index()] = next_v;
            next_v += 1;
        }
        for (&ia, &ib) in da.insts.iter().zip(db.insts.iter()) {
            let ra = a.inst_results(ia);
            let rb = b.inst_results(ib);
            if ra.len() != rb.len() {
                return false;
            }
            for (&va, &vb) in ra.iter().zip(rb.iter()) {
                if a.value_type(va) != b.value_type(vb) {
                    return false;
                }
                v_ord_a[va.index()] = next_v;
                v_ord_b[vb.index()] = next_v;
                next_v += 1;
            }
        }
    }
    let mut s_ord_a = vec![u32::MAX; a.slots.len()];
    let mut s_ord_b = vec![u32::MAX; b.slots.len()];
    let mut next_s = 0u32;
    let eq_val = |va: Value, vb: Value| v_ord_a[va.index()] == v_ord_b[vb.index()] && v_ord_a[va.index()] != u32::MAX;
    let eq_list = |la: nanorust_ir::ValueList, lb: nanorust_ir::ValueList| {
        let sa = a.list(la);
        let sb = b.list(lb);
        sa.len() == sb.len() && sa.iter().zip(sb.iter()).all(|(&va, &vb)| eq_val(va, vb))
    };
    let eq_bc = |ca: BlockCall, cb: BlockCall| {
        let ba = a.block_call(ca);
        let bb = b.block_call(cb);
        b_ord_a[ba.block.index()] == b_ord_b[bb.block.index()] && b_ord_a[ba.block.index()] != u32::MAX && eq_list(ba.args, bb.args)
    };
    let eq_func = |fa_id: FuncId, fb_id: FuncId| {
        if fa_id == id_a && fb_id == id_b {
            true
        } else {
            fa_id != id_a && fb_id != id_b && fa_id == fb_id
        }
    };
    let eq_callee = |ca: Callee, cb: Callee| match (ca, cb) {
        (Callee::Direct(x), Callee::Direct(y)) => eq_func(x, y),
        (Callee::Indirect(x), Callee::Indirect(y)) => x == y,
        _ => false,
    };
    for (&ba, &bb) in a.layout.iter().zip(b.layout.iter()) {
        let da = &a.blocks[ba];
        let db = &b.blocks[bb];
        for (&ia, &ib) in da.insts.iter().zip(db.insts.iter()) {
            let x = a.insts[ia];
            let y = b.insts[ib];
            let same = match (x, y) {
                (InstData::Iconst { ty: t1, imm: x }, InstData::Iconst { ty: t2, imm: y }) => t1 == t2 && x == y,
                (InstData::Fconst { ty: t1, bits: x }, InstData::Fconst { ty: t2, bits: y }) => t1 == t2 && x == y,
                (InstData::Binary { op: o1, args: a1 }, InstData::Binary { op: o2, args: a2 }) => {
                    o1 == o2 && eq_val(a1[0], a2[0]) && eq_val(a1[1], a2[1])
                }
                (InstData::Unary { op: o1, arg: a1 }, InstData::Unary { op: o2, arg: a2 }) => o1 == o2 && eq_val(a1, a2),
                (InstData::Icmp { cond: c1, args: a1 }, InstData::Icmp { cond: c2, args: a2 }) => {
                    c1 == c2 && eq_val(a1[0], a2[0]) && eq_val(a1[1], a2[1])
                }
                (InstData::Fcmp { cond: c1, args: a1 }, InstData::Fcmp { cond: c2, args: a2 }) => {
                    c1 == c2 && eq_val(a1[0], a2[0]) && eq_val(a1[1], a2[1])
                }
                (InstData::Overflow { op: o1, args: a1 }, InstData::Overflow { op: o2, args: a2 }) => {
                    o1 == o2 && eq_val(a1[0], a2[0]) && eq_val(a1[1], a2[1])
                }
                (InstData::Cast { op: o1, to: t1, arg: a1 }, InstData::Cast { op: o2, to: t2, arg: a2 }) => {
                    o1 == o2 && t1 == t2 && eq_val(a1, a2)
                }
                (InstData::Select { args: a1 }, InstData::Select { args: a2 }) => {
                    eq_val(a1[0], a2[0]) && eq_val(a1[1], a2[1]) && eq_val(a1[2], a2[2])
                }
                (InstData::StackAddr { slot: s1, offset: o1 }, InstData::StackAddr { slot: s2, offset: o2 }) => {
                    if o1 != o2 {
                        false
                    } else {
                        let k1 = s_ord_a[s1.index()];
                        let k2 = s_ord_b[s2.index()];
                        if k1 == u32::MAX && k2 == u32::MAX {
                            if a.slots[s1] != b.slots[s2] {
                                false
                            } else {
                                s_ord_a[s1.index()] = next_s;
                                s_ord_b[s2.index()] = next_s;
                                next_s += 1;
                                true
                            }
                        } else {
                            k1 == k2
                        }
                    }
                }
                (InstData::FuncAddr { func: f1 }, InstData::FuncAddr { func: f2 }) => eq_func(f1, f2),
                (InstData::DataAddr { data: d1, offset: o1 }, InstData::DataAddr { data: d2, offset: o2 }) => d1 == d2 && o1 == o2,
                (InstData::TlsAddr { data: d1 }, InstData::TlsAddr { data: d2 }) => d1 == d2,
                (
                    InstData::Load {
                        ty: t1,
                        flags: f1,
                        offset: o1,
                        addr: a1,
                    },
                    InstData::Load {
                        ty: t2,
                        flags: f2,
                        offset: o2,
                        addr: a2,
                    },
                ) => t1 == t2 && f1 == f2 && o1 == o2 && eq_val(a1, a2),
                (
                    InstData::Store {
                        flags: f1,
                        offset: o1,
                        args: a1,
                    },
                    InstData::Store {
                        flags: f2,
                        offset: o2,
                        args: a2,
                    },
                ) => f1 == f2 && o1 == o2 && eq_val(a1[0], a2[0]) && eq_val(a1[1], a2[1]),
                (
                    InstData::AtomicLoad {
                        ty: t1,
                        order: o1,
                        addr: a1,
                    },
                    InstData::AtomicLoad {
                        ty: t2,
                        order: o2,
                        addr: a2,
                    },
                ) => t1 == t2 && o1 == o2 && eq_val(a1, a2),
                (InstData::AtomicStore { order: o1, args: a1 }, InstData::AtomicStore { order: o2, args: a2 }) => {
                    o1 == o2 && eq_val(a1[0], a2[0]) && eq_val(a1[1], a2[1])
                }
                (
                    InstData::AtomicRmw {
                        ty: t1,
                        op: op1,
                        order: o1,
                        args: a1,
                    },
                    InstData::AtomicRmw {
                        ty: t2,
                        op: op2,
                        order: o2,
                        args: a2,
                    },
                ) => t1 == t2 && op1 == op2 && o1 == o2 && eq_val(a1[0], a2[0]) && eq_val(a1[1], a2[1]),
                (
                    InstData::AtomicCas {
                        ty: t1,
                        success: s1,
                        failure: f1,
                        args: a1,
                    },
                    InstData::AtomicCas {
                        ty: t2,
                        success: s2,
                        failure: f2,
                        args: a2,
                    },
                ) => t1 == t2 && s1 == s2 && f1 == f2 && eq_val(a1[0], a2[0]) && eq_val(a1[1], a2[1]) && eq_val(a1[2], a2[2]),
                (InstData::Fence { order: o1 }, InstData::Fence { order: o2 }) => o1 == o2,
                (InstData::Memcpy { args: a1 }, InstData::Memcpy { args: a2 })
                | (InstData::Memmove { args: a1 }, InstData::Memmove { args: a2 })
                | (InstData::Memset { args: a1 }, InstData::Memset { args: a2 }) => {
                    eq_val(a1[0], a2[0]) && eq_val(a1[1], a2[1]) && eq_val(a1[2], a2[2])
                }
                (InstData::Call { callee: c1, args: a1 }, InstData::Call { callee: c2, args: a2 })
                | (InstData::TailCall { callee: c1, args: a1 }, InstData::TailCall { callee: c2, args: a2 }) => {
                    eq_callee(c1, c2) && eq_list(a1, a2)
                }
                (
                    InstData::Invoke {
                        callee: c1,
                        args: a1,
                        normal: n1,
                        cleanup: cl1,
                    },
                    InstData::Invoke {
                        callee: c2,
                        args: a2,
                        normal: n2,
                        cleanup: cl2,
                    },
                ) => eq_callee(c1, c2) && eq_list(a1, a2) && eq_bc(n1, n2) && eq_bc(cl1, cl2),
                (InstData::Jump { dest: d1 }, InstData::Jump { dest: d2 }) => eq_bc(d1, d2),
                (
                    InstData::Brif {
                        cond: c1,
                        then_dest: t1,
                        else_dest: e1,
                    },
                    InstData::Brif {
                        cond: c2,
                        then_dest: t2,
                        else_dest: e2,
                    },
                ) => eq_val(c1, c2) && eq_bc(t1, t2) && eq_bc(e1, e2),
                (InstData::Switch { arg: a1, table: t1 }, InstData::Switch { arg: a2, table: t2 }) => {
                    if !eq_val(a1, a2) {
                        false
                    } else {
                        let jt1 = &a.jump_tables[t1];
                        let jt2 = &b.jump_tables[t2];
                        jt1.cases.len() == jt2.cases.len()
                            && eq_bc(jt1.default, jt2.default)
                            && jt1
                                .cases
                                .iter()
                                .zip(jt2.cases.iter())
                                .all(|((k1, c1), (k2, c2))| k1 == k2 && eq_bc(*c1, *c2))
                    }
                }
                (InstData::Return { args: v1 }, InstData::Return { args: v2 }) => eq_list(v1, v2),
                (InstData::Trap, InstData::Trap) | (InstData::Unreachable, InstData::Unreachable) => true,
                (
                    InstData::Vector {
                        op: o1,
                        lanes: l1,
                        args: a1,
                    },
                    InstData::Vector {
                        op: o2,
                        lanes: l2,
                        args: a2,
                    },
                ) => o1 == o2 && l1 == l2 && eq_val(a1[0], a2[0]) && eq_val(a1[1], a2[1]),
                (
                    InstData::VectorShift {
                        op: o1,
                        lanes: l1,
                        args: a1,
                    },
                    InstData::VectorShift {
                        op: o2,
                        lanes: l2,
                        args: a2,
                    },
                ) => o1 == o2 && l1 == l2 && eq_val(a1[0], a2[0]) && eq_val(a1[1], a2[1]),
                (InstData::Splat { lanes: l1, arg: a1 }, InstData::Splat { lanes: l2, arg: a2 }) => l1 == l2 && eq_val(a1, a2),
                (
                    InstData::ExtractLane {
                        lanes: l1,
                        lane: n1,
                        arg: a1,
                    },
                    InstData::ExtractLane {
                        lanes: l2,
                        lane: n2,
                        arg: a2,
                    },
                ) => l1 == l2 && n1 == n2 && eq_val(a1, a2),
                (
                    InstData::InsertLane {
                        lanes: l1,
                        lane: n1,
                        args: a1,
                    },
                    InstData::InsertLane {
                        lanes: l2,
                        lane: n2,
                        args: a2,
                    },
                ) => l1 == l2 && n1 == n2 && eq_val(a1[0], a2[0]) && eq_val(a1[1], a2[1]),
                (InstData::Shuffle { args: a1, mask: m1 }, InstData::Shuffle { args: a2, mask: m2 }) => {
                    a.shuffles[m1 as usize] == b.shuffles[m2 as usize] && eq_val(a1[0], a2[0]) && eq_val(a1[1], a2[1])
                }
                (InstData::Movemask { lanes: l1, arg: a1 }, InstData::Movemask { lanes: l2, arg: a2 }) => l1 == l2 && eq_val(a1, a2),
                (
                    InstData::VectorReduce {
                        op: o1,
                        lanes: l1,
                        arg: a1,
                    },
                    InstData::VectorReduce {
                        op: o2,
                        lanes: l2,
                        arg: a2,
                    },
                ) => o1 == o2 && l1 == l2 && eq_val(a1, a2),
                (InstData::X86 { op: o1, imm: i1, args: a1 }, InstData::X86 { op: o2, imm: i2, args: a2 }) => {
                    o1 == o2 && i1 == i2 && eq_list(a1, a2)
                }
                (InstData::Arm { op: o1, args: a1 }, InstData::Arm { op: o2, args: a2 }) => o1 == o2 && eq_list(a1, a2),
                (InstData::Kernel { kernel: k1, args: a1 }, InstData::Kernel { kernel: k2, args: a2 }) => k1 == k2 && eq_list(a1, a2),
                _ => false,
            };
            if !same {
                return false;
            }
        }
    }
    true
}

pub fn dedup_local_funcs(module: &mut Module, match_inline: bool) -> bool {
    dedup_local_funcs_threads(module, match_inline, 1)
}

pub(crate) fn dedup_local_funcs_threads(module: &mut Module, match_inline: bool, threads: usize) -> bool {
    let count = module.funcs.len();
    if count < 2 {
        return false;
    }
    let mut any_merged = false;
    let mut addr_taken = vec![false; count];
    let mut buckets: Vec<(u64, usize)> = Vec::new();
    let mut remap: Vec<FuncId> = Vec::with_capacity(count);
    let mut reps: Vec<usize> = Vec::new();
    for _round in 0..3 {
        addr_taken.fill(false);
        for data in &module.datas {
            if let Some(nanorust_ir::DataInit::Bytes { relocs, .. }) = &data.init {
                for reloc in relocs {
                    if let nanorust_ir::SymbolRef::Func(func) = reloc.target {
                        addr_taken[func.index()] = true;
                    }
                }
            }
        }
        buckets.clear();
        if threads <= 1 || count < 512 {
            for function in &module.funcs {
                let Some(body) = &function.body else {
                    continue;
                };
                if is_stub(body) {
                    continue;
                }
                for &block in &body.layout {
                    for &inst in &body.blocks[block].insts {
                        if let InstData::FuncAddr { func } = body.insts[inst] {
                            addr_taken[func.index()] = true;
                        }
                    }
                }
            }
            for (index, function) in module.funcs.iter().enumerate() {
                if function.linkage != Linkage::Local {
                    continue;
                }
                let Some(body) = &function.body else {
                    continue;
                };
                if is_stub(body) {
                    continue;
                }
                if addr_taken[index] && strip_lto_suffix(&function.name).is_none() {
                    continue;
                }
                let fp = body_fingerprint(function, FuncId::new(index), body);
                buckets.push((fp, index));
            }
        } else {
            let taken_atomic: Vec<std::sync::atomic::AtomicBool> =
                addr_taken.iter().map(|&v| std::sync::atomic::AtomicBool::new(v)).collect();
            let next = std::sync::atomic::AtomicUsize::new(0);
            let workers = threads.min(count.div_ceil(16));
            let chunk = (count / (workers * 4)).clamp(8, 64);
            let funcs_ref = module.funcs.as_slice();
            let taken_ref = taken_atomic.as_slice();
            let mut local_fps: Vec<Vec<(u64, usize)>> = Vec::with_capacity(workers);
            std::thread::scope(|scope| {
                let handles: Vec<_> = (0..workers)
                    .map(|_| {
                        scope.spawn(|| {
                            let mut fps: Vec<(u64, usize)> = Vec::new();
                            loop {
                                let start = next.fetch_add(chunk, std::sync::atomic::Ordering::Relaxed);
                                if start >= count {
                                    break;
                                }
                                let end = (start + chunk).min(count);
                                for (index, function) in funcs_ref.raw[start..end].iter().enumerate() {
                                    let index = start + index;
                                    let Some(body) = &function.body else {
                                        continue;
                                    };
                                    if is_stub(body) {
                                        continue;
                                    }
                                    for &block in &body.layout {
                                        for &inst in &body.blocks[block].insts {
                                            if let InstData::FuncAddr { func } = body.insts[inst] {
                                                taken_ref[func.index()].store(true, std::sync::atomic::Ordering::Relaxed);
                                            }
                                        }
                                    }
                                    if function.linkage == Linkage::Local {
                                        let fp = body_fingerprint(function, FuncId::new(index), body);
                                        fps.push((fp, index));
                                    }
                                }
                            }
                            fps
                        })
                    })
                    .collect();
                for h in handles {
                    local_fps.push(h.join().expect("dedup worker panicked"));
                }
            });
            for (i, a) in taken_atomic.into_iter().enumerate() {
                addr_taken[i] = a.into_inner();
            }
            for fps in local_fps {
                for (fp, index) in fps {
                    if !addr_taken[index] || strip_lto_suffix(&module.funcs[FuncId::new(index)].name).is_some() {
                        buckets.push((fp, index));
                    }
                }
            }
        }
        buckets.sort_unstable();
        remap.clear();
        remap.extend((0..count).map(FuncId::new));
        let mut merged_any_round = false;
        let mut start = 0;
        while start < buckets.len() {
            let fp = buckets[start].0;
            let mut end = start + 1;
            while end < buckets.len() && buckets[end].0 == fp {
                end += 1;
            }
            if end - start >= 2 {
                reps.clear();
                for &(_, idx) in &buckets[start..end] {
                    let mut found = None;
                    for &rep in &reps {
                        let allow = (!addr_taken[rep] && !addr_taken[idx])
                            || (strip_lto_suffix(&module.funcs[FuncId::new(rep)].name).is_some()
                                && strip_lto_suffix(&module.funcs[FuncId::new(rep)].name)
                                    == strip_lto_suffix(&module.funcs[FuncId::new(idx)].name));
                        if allow
                            && funcs_structurally_equal(
                                &module.funcs[FuncId::new(rep)],
                                FuncId::new(rep),
                                &module.funcs[FuncId::new(idx)],
                                FuncId::new(idx),
                                match_inline,
                            )
                        {
                            found = Some(rep);
                            break;
                        }
                    }
                    if let Some(rep) = found {
                        remap[idx] = FuncId::new(rep);
                        merged_any_round = true;
                    } else {
                        reps.push(idx);
                    }
                }
            }
            start = end;
        }
        if !merged_any_round {
            break;
        }
        any_merged = true;
        for (index, function) in module.funcs.iter_mut().enumerate() {
            let Some(body) = &mut function.body else {
                continue;
            };
            if remap[index] != FuncId::new(index) {
                *body = make_stub(&function.sig);
                continue;
            }
            if is_stub(body) {
                continue;
            }
            for inst in &mut body.insts {
                match inst {
                    InstData::Call {
                        callee: Callee::Direct(target),
                        ..
                    }
                    | InstData::TailCall {
                        callee: Callee::Direct(target),
                        ..
                    }
                    | InstData::Invoke {
                        callee: Callee::Direct(target),
                        ..
                    }
                    | InstData::FuncAddr { func: target } => {
                        *target = remap[target.index()];
                    }
                    _ => {}
                }
            }
        }
        for data in &mut module.datas {
            if let Some(nanorust_ir::DataInit::Bytes { relocs, .. }) = &mut data.init {
                for reloc in relocs {
                    if let nanorust_ir::SymbolRef::Func(target) = &mut reloc.target {
                        *target = remap[target.index()];
                    }
                }
            }
        }
    }
    any_merged
}
