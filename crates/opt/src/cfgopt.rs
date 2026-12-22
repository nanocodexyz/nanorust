use crate::cfg::{Cfg, NO_BLOCK};
use crate::util::{Repl, iconst_of, remove_unreachable, set_call};
use nanorust_index::{DenseBitSet, IndexVec};
use nanorust_ir::{BinaryOp, Block, BlockCall, Body, CastOp, InstData, IntCC, StackSlot, Type, Value, ValueDef};
use nanorust_sim_core::{Canary, armed};

pub const ROUNDS_MAX: u32 = 8;
pub const THREAD_ROUNDS_MAX: u32 = 48;
pub const THREAD_INSTS_MAX: usize = 16;
pub const THREAD_COPIES_MAX: usize = 192;
pub const FACT_DEPTH_MAX: u32 = 8;
pub const DEDUP_PARAMS_MAX: usize = 64;
const SPEC_PATH_BLOCKS_MAX: usize = 24;
const SPEC_PAGE_BYTES_MAX: i64 = 4096;
const SPEC_DOM_STEPS_MAX: usize = 8;
const CHAIN_DEPTH_MAX: usize = 4;
const CHAIN_BLOCKS_MAX: usize = 8;
const CHAIN_INSTS_MAX: usize = 12;
const CHAIN_LOADS_MAX: usize = 4;

pub(crate) fn is_cold_symbol(name: &str) -> bool {
    if matches!(name, "_Unwind_Resume" | "abort" | "rust_panic" | "rust_oom") {
        return true;
    }
    if name.contains("panic")
        && (name.contains("panicking")
            || name.contains("panic_bounds_check")
            || name.contains("panic_fmt")
            || name.contains("panic_str")
            || name.contains("panic_explicit")
            || name.contains("panic_nounwind")
            || name.contains("panic_cold")
            || name.contains("panic_const")
            || name.contains("panic_in_cleanup")
            || name.contains("panic_cannot_unwind")
            || name.contains("begin_panic")
            || name.contains("__rust_start_panic")
            || name.contains("panic_misaligned")
            || name.contains("panic_null")
            || name.contains("panic_invalid")
            || name.contains("panic_in_drop")
            || name.contains("panic_display")
            || name.contains("panic_info"))
    {
        return true;
    }
    if name.contains("fail")
        && (name.contains("assert_failed")
            || name.contains("assert_matches_failed")
            || name.contains("slice_index_fail")
            || name.contains("slice_start_index_len_fail")
            || name.contains("slice_end_index_len_fail")
            || name.contains("slice_index_order_fail")
            || name.contains("slice_error_fail")
            || name.contains("unwrap_failed")
            || name.contains("expect_failed"))
    {
        return true;
    }
    if name.contains("overflow")
        && (name.contains("capacity_overflow")
            || name.contains("arithmetic_overflow")
            || name.contains("index_overflow")
            || name.contains("shift_overflow"))
    {
        return true;
    }
    if name.contains("mismatch") && (name.contains("len_mismatch") || name.contains("size_mismatch") || name.contains("type_mismatch")) {
        return true;
    }
    if name.contains("error") && (name.contains("handle_alloc_error") || name.contains("handle_error") || name.contains("none_error")) {
        return true;
    }
    if name.contains("grow") && (name.contains("grow_amortized") || name.contains("grow_one") || name.contains("finish_grow")) {
        return true;
    }
    if name.contains("reserve")
        && (name.contains("do_reserve_and_handle") || name.contains("reserve_rehash") || name.contains("try_reserve_exact"))
    {
        return true;
    }
    if name.contains("_by_zero") && (name.contains("division_by_zero") || name.contains("remainder_by_zero")) {
        return true;
    }
    if name.contains("unwind") && (name.contains("rust_begin_unwind") || name.contains("resume_unwind")) {
        return true;
    }
    name.contains("abort_internal")
        || name.contains("cold_path")
        || name.contains("try_allocate_guard_page")
        || (name.contains("RangeError") && name.contains("report"))
}

pub(crate) fn compute_cold_funcs(module: &nanorust_ir::Module) -> Vec<bool> {
    module.funcs.iter().map(|f| f.cold || is_cold_symbol(&f.name)).collect()
}

struct ColdScratch {
    cold: DenseBitSet<Block>,
    hot_reach: DenseBitSet<Block>,
    queue: Vec<Block>,
}

impl ColdScratch {
    const fn new() -> Self {
        Self {
            cold: DenseBitSet::new(),
            hot_reach: DenseBitSet::new(),
            queue: Vec::new(),
        }
    }
}

struct SinkScratch {
    pred_count: IndexVec<Block, u32>,
    total_uses: IndexVec<Value, u32>,
    def_block: Vec<u32>,
    same_uses: Vec<u32>,
    out_lca: Vec<u32>,
    c_uses: IndexVec<Value, u32>,
    c_stamp: IndexVec<Value, u32>,
    epoch: u32,
    sunk: Vec<nanorust_ir::Inst>,
    keep: Vec<nanorust_ir::Inst>,
}

impl SinkScratch {
    const fn new() -> Self {
        Self {
            pred_count: IndexVec::new(),
            total_uses: IndexVec::new(),
            def_block: Vec::new(),
            same_uses: Vec::new(),
            out_lca: Vec::new(),
            c_uses: IndexVec::new(),
            c_stamp: IndexVec::new(),
            epoch: 0,
            sunk: Vec::new(),
            keep: Vec::new(),
        }
    }
}

thread_local! {
    static COLD_SCRATCH: std::cell::RefCell<ColdScratch> = const { std::cell::RefCell::new(ColdScratch::new()) };
    static SINK_SCRATCH: std::cell::RefCell<SinkScratch> = const { std::cell::RefCell::new(SinkScratch::new()) };
}

pub(crate) fn mark_cold_with_flags(module: &nanorust_ir::Module, body: &mut Body, cold_funcs: &[bool]) -> bool {
    if body.layout.len() <= 1 {
        return false;
    }
    let entry = body.entry();
    COLD_SCRATCH.with(|cell| {
        let mut sc = cell.borrow_mut();
        let n = body.blocks.len();
        sc.cold.clear_to(n);
        let mut any_cold = false;
        for &block in &body.layout {
            let bdata = &body.blocks[block];
            if let Some(&term) = bdata.insts.last()
                && let InstData::Invoke { cleanup, .. } = body.insts[term]
            {
                let cb = body.block_call(cleanup).block;
                if cb != entry {
                    sc.cold.insert(cb);
                    any_cold = true;
                }
            }
            if block == entry {
                continue;
            }
            if bdata.cold || bdata.catch {
                sc.cold.insert(block);
                any_cold = true;
                continue;
            }
            for &inst in &bdata.insts {
                match body.insts[inst] {
                    InstData::Trap | InstData::Unreachable => {
                        sc.cold.insert(block);
                        any_cold = true;
                        break;
                    }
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
                    } if (module.func(func).inline != nanorust_ir::InlineHint::Always
                        || armed(Canary::ColdAlwaysInlineMarksCaller)
                        || is_cold_symbol(&module.func(func).name))
                        && cold_funcs
                            .get(func.index())
                            .copied()
                            .unwrap_or_else(|| module.func(func).cold || is_cold_symbol(&module.func(func).name)) =>
                    {
                        sc.cold.insert(block);
                        any_cold = true;
                        break;
                    }
                    _ => {}
                }
            }
        }
        if !any_cold {
            return false;
        }
        loop {
            let mut progress = false;
            for &block in body.layout.iter().rev() {
                if block == entry || sc.cold.contains(block) {
                    continue;
                }
                let Some(term) = body.terminator(block) else {
                    continue;
                };
                if matches!(body.insts[term], InstData::Return { .. } | InstData::TailCall { .. }) {
                    continue;
                }
                let mut has_succ = false;
                let mut all_cold = true;
                crate::cfg::for_each_successor(body, term, |call| {
                    let target = body.block_call(call).block;
                    has_succ = true;
                    if !sc.cold.contains(target) {
                        all_cold = false;
                    }
                });
                if has_succ && all_cold {
                    sc.cold.insert(block);
                    progress = true;
                }
            }
            if !progress {
                break;
            }
        }
        sc.hot_reach.clear_to(n);
        sc.queue.clear();
        sc.hot_reach.insert(entry);
        sc.queue.push(entry);
        while let Some(block) = sc.queue.pop() {
            if let Some(term) = body.terminator(block) {
                crate::cfg::for_each_successor(body, term, |call| {
                    let target = body.block_call(call).block;
                    if !sc.cold.contains(target) && sc.hot_reach.insert(target) {
                        sc.queue.push(target);
                    }
                });
            }
        }
        let mut changed = false;
        for &block in &body.layout {
            if block != entry && (sc.cold.contains(block) || !sc.hot_reach.contains(block)) && !body.blocks[block].cold {
                body.blocks[block].cold = true;
                changed = true;
            }
        }
        changed
    })
}

pub fn sink_to_cold(body: &mut Body) -> bool {
    sink_impl(body, false)
}

pub fn sink_to_succ(body: &mut Body) -> bool {
    sink_impl(body, true)
}

fn sink_impl(body: &mut Body, allow_hot: bool) -> bool {
    if body.layout.len() <= 1 {
        return false;
    }
    if !allow_hot && !body.layout.iter().skip(1).any(|b| body.blocks[*b].cold) {
        return false;
    }
    let entry = body.entry();
    SINK_SCRATCH.with(|cell| {
        let mut sc = cell.borrow_mut();
        let nb = body.blocks.len();
        sc.pred_count.clear();
        sc.pred_count.resize(nb, 0);
        for &block in &body.layout {
            if let Some(term) = body.terminator(block) {
                crate::cfg::for_each_successor(body, term, |call| {
                    sc.pred_count[body.block_calls[call].block] += 1;
                });
            }
        }
        let mut has_pair = false;
        for &block in &body.layout {
            if body.blocks[block].cold || body.blocks[block].insts.len() < 2 {
                continue;
            }
            let Some(term) = body.terminator(block) else {
                continue;
            };
            if !matches!(body.insts[term], InstData::Brif { .. } | InstData::Switch { .. }) {
                continue;
            }
            crate::cfg::for_each_successor(body, term, |call| {
                let target = body.block_calls[call].block;
                if target != block
                    && target != entry
                    && (allow_hot || body.blocks[target].cold)
                    && !body.blocks[target].catch
                    && sc.pred_count[target] == 1
                {
                    has_pair = true;
                }
            });
            if has_pair {
                break;
            }
        }
        if !has_pair {
            return false;
        }
        let cfg = allow_hot.then(|| crate::cfg::borrow_cfg(body));
        let nv = body.values.len();
        sc.total_uses.clear();
        sc.total_uses.resize(nv, 0);
        if let Some(cfg) = cfg.as_deref() {
            sc.def_block.clear();
            sc.def_block.resize(nv, u32::MAX);
            sc.same_uses.clear();
            sc.same_uses.resize(nv, 0);
            sc.out_lca.clear();
            sc.out_lca.resize(nv, u32::MAX);
            for &block in &cfg.rpo {
                let b0 = block.0;
                let bd = &body.blocks[block];
                for &p in &bd.params {
                    sc.def_block[p.index()] = b0;
                }
                for &inst in &bd.insts {
                    for &r in body.inst_results(inst) {
                        sc.def_block[r.index()] = b0;
                    }
                }
            }
            for &block in &cfg.rpo {
                let b0 = block.0;
                for &inst in &body.blocks[block].insts {
                    body.for_each_arg(inst, |v| {
                        let vi = v.index();
                        sc.total_uses[Value::new(vi)] = sc.total_uses[Value::new(vi)].saturating_add(1);
                        if sc.def_block[vi] == b0 {
                            sc.same_uses[vi] = sc.same_uses[vi].saturating_add(1);
                        } else {
                            let cur = sc.out_lca[vi];
                            sc.out_lca[vi] = if cur == u32::MAX { b0 } else { cfg.lca(Block(cur), block).0 };
                        }
                    });
                }
            }
        } else {
            for &block in &body.layout {
                for &inst in &body.blocks[block].insts {
                    body.for_each_arg(inst, |v| {
                        sc.total_uses[v] = sc.total_uses[v].saturating_add(1);
                    });
                }
            }
        }
        if sc.c_uses.len() < nv {
            sc.c_uses.resize(nv, 0);
            sc.c_stamp.resize(nv, 0);
        }
        let mut changed = false;
        let layout_len = body.layout.len();
        for li in 0..layout_len {
            let block = body.layout[li];
            if body.blocks[block].cold || body.blocks[block].insts.len() < 2 {
                continue;
            }
            let Some(term) = body.terminator(block) else {
                continue;
            };
            if !matches!(body.insts[term], InstData::Brif { .. } | InstData::Switch { .. }) {
                continue;
            }
            let mut targets = [NO_BLOCK; 4];
            let mut tlen = 0usize;
            crate::cfg::for_each_successor(body, term, |call| {
                let target = body.block_calls[call].block;
                if target != block
                    && target != entry
                    && (allow_hot || body.blocks[target].cold)
                    && !body.blocks[target].catch
                    && sc.pred_count[target] == 1
                    && tlen < targets.len()
                    && !targets[..tlen].contains(&target)
                {
                    targets[tlen] = target;
                    tlen += 1;
                }
            });
            for &target in &targets[..tlen] {
                if body.blocks[block].insts.len() < 2 {
                    break;
                }
                let target_cold = body.blocks[target].cold;
                sc.epoch = sc.epoch.wrapping_add(1);
                if sc.epoch == 0 {
                    sc.c_stamp.raw.fill(0);
                    sc.epoch = 1;
                }
                let epoch = sc.epoch;
                if let Some(cfg) = cfg.as_deref()
                    && !cfg.reachable(target)
                {
                    continue;
                }
                for &inst in &body.blocks[target].insts {
                    body.for_each_arg(inst, |v| {
                        if sc.c_stamp[v] != epoch {
                            sc.c_stamp[v] = epoch;
                            sc.c_uses[v] = 1;
                        } else {
                            sc.c_uses[v] = sc.c_uses[v].saturating_add(1);
                        }
                    });
                }
                sc.sunk.clear();
                sc.keep.clear();
                let insts_len = body.blocks[block].insts.len();
                let term_inst = body.blocks[block].insts[insts_len - 1];
                for pos in (0..insts_len - 1).rev() {
                    let inst = body.blocks[block].insts[pos];
                    let data = body.insts[inst];
                    let results = body.inst_results(inst);
                    let hot_ok = if target_cold {
                        true
                    } else if matches!(data, InstData::Iconst { .. } | InstData::Fconst { .. } | InstData::StackAddr { .. }) {
                        false
                    } else {
                        let mut new_live = 0usize;
                        let mut seen = [Value(u32::MAX); 4];
                        let mut seen_len = 0usize;
                        let mut too_many = false;
                        body.for_each_arg(inst, |v| {
                            if matches!(
                                crate::util::def_data(body, v),
                                Some(InstData::Iconst { .. } | InstData::Fconst { .. })
                            ) {
                                return;
                            }
                            let vi = v.index();
                            if sc.c_stamp[Value::new(vi)] == epoch {
                                return;
                            }
                            if !seen[..seen_len].contains(&v) {
                                if seen_len < seen.len() {
                                    seen[seen_len] = v;
                                    seen_len += 1;
                                    new_live += 1;
                                } else {
                                    too_many = true;
                                }
                            }
                        });
                        !too_many && new_live <= results.len()
                    };
                    let sinkable = !results.is_empty()
                        && hot_ok
                        && crate::util::is_pure(&data)
                        && !crate::util::can_trap(body, &data)
                        && results.iter().all(|r| {
                            let ri = r.index();
                            if sc.total_uses[Value::new(ri)] == 0 {
                                return false;
                            }
                            if let Some(cfg) = cfg.as_deref() {
                                sc.same_uses[ri] == 0 && sc.out_lca[ri] != u32::MAX && cfg.dominates(target, Block(sc.out_lca[ri]))
                            } else {
                                sc.c_stamp[Value::new(ri)] == epoch && sc.c_uses[Value::new(ri)] == sc.total_uses[Value::new(ri)]
                            }
                        });
                    if sinkable {
                        sc.sunk.push(inst);
                        if let Some(cfg) = cfg.as_deref() {
                            for &r in results {
                                sc.def_block[r.index()] = target.0;
                            }
                            body.for_each_arg(inst, |v| {
                                let vi = v.index();
                                if sc.c_stamp[Value::new(vi)] != epoch {
                                    sc.c_stamp[Value::new(vi)] = epoch;
                                    sc.c_uses[Value::new(vi)] = 1;
                                } else {
                                    sc.c_uses[Value::new(vi)] = sc.c_uses[Value::new(vi)].saturating_add(1);
                                }
                                if sc.def_block[vi] == block.0 {
                                    sc.same_uses[vi] = sc.same_uses[vi].saturating_sub(1);
                                    let cur = sc.out_lca[vi];
                                    sc.out_lca[vi] = if cur == u32::MAX { target.0 } else { cfg.lca(Block(cur), target).0 };
                                }
                            });
                        } else {
                            body.for_each_arg(inst, |v| {
                                let vi = v.index();
                                if sc.c_stamp[Value::new(vi)] != epoch {
                                    sc.c_stamp[Value::new(vi)] = epoch;
                                    sc.c_uses[Value::new(vi)] = 1;
                                } else {
                                    sc.c_uses[Value::new(vi)] = sc.c_uses[Value::new(vi)].saturating_add(1);
                                }
                            });
                        }
                    } else {
                        sc.keep.push(inst);
                    }
                }
                if !sc.sunk.is_empty() {
                    changed = true;
                    sc.keep.reverse();
                    sc.keep.push(term_inst);
                    let b_insts = &mut body.blocks[block].insts;
                    b_insts.clear();
                    b_insts.extend_from_slice(&sc.keep);
                    sc.sunk.reverse();
                    let t_insts = &mut body.blocks[target].insts;
                    let old_len = t_insts.len();
                    let add_len = sc.sunk.len();
                    t_insts.reserve(add_len);
                    t_insts.extend_from_slice(&sc.sunk);
                    t_insts.rotate_right(add_len);
                    debug_assert_eq!(t_insts.len(), old_len + add_len);
                }
            }
        }
        changed
    })
}

fn is_bool_val(body: &Body, v: Value, depth: u8) -> bool {
    if depth == 0 {
        return false;
    }
    let v = body.resolve(v);
    match body.values[v].def {
        ValueDef::Result(inst, idx) => match body.insts[inst] {
            InstData::Icmp { .. } | InstData::Fcmp { .. } => true,
            InstData::Overflow { .. } => idx == 1,
            InstData::Iconst { imm, .. } => imm <= 1,
            InstData::Binary {
                op: BinaryOp::Band | BinaryOp::Bor | BinaryOp::Bxor,
                args,
            } => is_bool_val(body, args[0], depth - 1) && is_bool_val(body, args[1], depth - 1),
            _ => false,
        },
        _ => false,
    }
}

fn unwrap_logic_not(
    body: &Body,
    block: Block,
    use_count: &[u32],
    def_block: &[Block],
    mut v: Value,
    mut invert: bool,
    dead: &mut Vec<nanorust_ir::Inst>,
) -> (Value, bool) {
    loop {
        let rv = body.resolve(v);
        let ValueDef::Result(inst, 0) = body.values[rv].def else {
            break;
        };
        if def_block[rv.index()] != block || use_count[rv.index()] != 1 {
            break;
        }
        match body.insts[inst] {
            InstData::Icmp {
                cond: cc @ (IntCC::Eq | IntCC::Ne),
                args,
            } => {
                let other = if crate::util::iconst_of(body, args[1]) == Some(0) {
                    Some(args[0])
                } else if crate::util::iconst_of(body, args[0]) == Some(0) {
                    Some(args[1])
                } else {
                    None
                };
                if let Some(inner) = other {
                    let inner_r = body.resolve(inner);
                    let inner_ty = body.value_type(inner_r);
                    let inner_is_logic = matches!(
                        crate::util::def_data(body, inner_r),
                        Some(
                            InstData::Binary {
                                op: BinaryOp::Bor | BinaryOp::Band | BinaryOp::Bxor,
                                ..
                            } | InstData::Icmp { .. }
                                | InstData::Fcmp { .. }
                        )
                    );
                    if inner_ty == Type::I8 || (inner_ty.is_int() && inner_ty != Type::I128 && inner_is_logic) {
                        if cc == IntCC::Eq {
                            invert = !invert;
                        }
                        dead.push(inst);
                        v = inner_r;
                        continue;
                    }
                }
                break;
            }
            InstData::Binary { op: BinaryOp::Bxor, args } => {
                let other = if crate::util::iconst_of(body, args[1]) == Some(1) {
                    Some(args[0])
                } else if crate::util::iconst_of(body, args[0]) == Some(1) {
                    Some(args[1])
                } else {
                    None
                };
                if let Some(inner) = other
                    && is_bool_val(body, inner, 8)
                {
                    invert = !invert;
                    dead.push(inst);
                    v = body.resolve(inner);
                    continue;
                }
                break;
            }
            _ => break,
        }
    }
    (body.resolve(v), invert)
}

#[allow(clippy::too_many_arguments)]
fn collect_brif_leaves(
    body: &Body,
    block: Block,
    use_count: &[u32],
    def_block: &[Block],
    val: Value,
    invert: bool,
    want_or: bool,
    leaves: &mut Vec<(Value, bool)>,
    dead: &mut Vec<nanorust_ir::Inst>,
) {
    let saved_dead = dead.len();
    let (v, inv) = unwrap_logic_not(body, block, use_count, def_block, val, invert, dead);
    if let ValueDef::Result(inst, 0) = body.values[v].def
        && def_block[v.index()] == block
        && use_count[v.index()] == 1
        && let InstData::Binary { op, args } = body.insts[inst]
        && match op {
            BinaryOp::Bor => !inv == want_or,
            BinaryOp::Band => inv == want_or && is_bool_val(body, args[0], 8) && is_bool_val(body, args[1], 8),
            _ => false,
        }
    {
        dead.push(inst);
        collect_brif_leaves(body, block, use_count, def_block, args[0], inv, want_or, leaves, dead);
        collect_brif_leaves(body, block, use_count, def_block, args[1], inv, want_or, leaves, dead);
        return;
    }
    if dead.len() > saved_dead {
        leaves.push((v, inv));
    } else {
        leaves.push((body.resolve(val), invert));
    }
}

pub fn split_brif_logic(body: &mut Body) -> bool {
    if body.layout.len() <= 1 {
        return false;
    }
    let has_logic_brif = body.layout.iter().any(|&b| {
        if body.blocks[b].cold || body.blocks[b].catch {
            return false;
        }
        let Some(term) = body.terminator(b) else {
            return false;
        };
        let InstData::Brif { cond, .. } = body.insts[term] else {
            return false;
        };
        matches!(
            crate::util::def_data(body, cond),
            Some(
                InstData::Binary {
                    op: BinaryOp::Bor | BinaryOp::Band | BinaryOp::Bxor,
                    ..
                } | InstData::Icmp {
                    cond: IntCC::Eq | IntCC::Ne,
                    ..
                }
            )
        )
    });
    if !has_logic_brif {
        return false;
    }
    let nb = body.blocks.len();
    let mut in_loop = vec![false; nb];
    {
        let cfg = crate::cfg::borrow_cfg(body);
        let mut work = Vec::new();
        for &b in &cfg.rpo {
            let bo = cfg.order[b];
            if let Some(term) = body.terminator(b) {
                crate::cfg::for_each_successor(body, term, |call| {
                    let target = body.block_calls[call].block;
                    let ti = target.index();
                    if cfg.reachable(target) && cfg.order[Block::new(ti)] <= bo {
                        in_loop[ti] = true;
                        if !in_loop[b.index()] {
                            in_loop[b.index()] = true;
                            work.push(b);
                        }
                        while let Some(cur) = work.pop() {
                            if cur == target {
                                continue;
                            }
                            for &pred in cfg.preds(cur) {
                                let pi = pred.index();
                                if cfg.reachable(pred) && cfg.order[Block::new(pi)] >= cfg.order[Block::new(ti)] && !in_loop[pi] {
                                    in_loop[pi] = true;
                                    work.push(pred);
                                }
                            }
                        }
                    }
                });
            }
        }
    }
    let nv = body.values.len();
    let mut use_count = vec![0u32; nv];
    let mut def_block = vec![Block(u32::MAX); nv];
    for &b in &body.layout {
        for &inst in &body.blocks[b].insts {
            for &r in body.inst_results(inst) {
                def_block[r.index()] = b;
            }
            body.for_each_arg(inst, |v| {
                let ri = body.resolve(v).index();
                use_count[ri] = use_count[ri].saturating_add(1);
            });
        }
    }
    let mut changed = false;
    let blocks = body.layout.clone();
    let mut leaves = Vec::new();
    let mut dead = Vec::new();
    for block in blocks {
        if body.blocks[block].cold || body.blocks[block].catch {
            continue;
        }
        let Some(term) = body.terminator(block) else {
            continue;
        };
        let InstData::Brif {
            cond,
            then_dest,
            else_dest,
        } = body.insts[term]
        else {
            continue;
        };
        leaves.clear();
        dead.clear();
        let (root_v, root_inv) = unwrap_logic_not(body, block, &use_count, &def_block, cond, false, &mut dead);
        let ValueDef::Result(root_inst, 0) = body.values[root_v].def else {
            continue;
        };
        if def_block[root_v.index()] != block || use_count[root_v.index()] != 1 {
            continue;
        }
        let InstData::Binary { op, args } = body.insts[root_inst] else {
            continue;
        };
        let is_or = match op {
            BinaryOp::Bor => !root_inv,
            BinaryOp::Band if is_bool_val(body, args[0], 8) && is_bool_val(body, args[1], 8) => root_inv,
            _ => continue,
        };
        dead.push(root_inst);
        collect_brif_leaves(
            body,
            block,
            &use_count,
            &def_block,
            args[0],
            root_inv,
            is_or,
            &mut leaves,
            &mut dead,
        );
        collect_brif_leaves(
            body,
            block,
            &use_count,
            &def_block,
            args[1],
            root_inv,
            is_or,
            &mut leaves,
            &mut dead,
        );
        if leaves.len() < 2 {
            continue;
        }
        let (sc_dest, cont_dest) = if is_or { (then_dest, else_dest) } else { (else_dest, then_dest) };
        let sc_block = body.block_call(sc_dest).block;
        let cont_block = body.block_call(cont_dest).block;
        let is_loop_bypass = in_loop[block.index()]
            && !is_or
            && !body.block_call_args(sc_dest).is_empty()
            && cont_block.index() < in_loop.len()
            && in_loop[cont_block.index()]
            && body.blocks[cont_block].params.is_empty();
        let should_split = is_cold_dest(body, sc_dest)
            || leaves.len() >= 3
            || is_loop_bypass
            || (in_loop[block.index()]
                && sc_block.index() < in_loop.len()
                && cont_block.index() < in_loop.len()
                && !in_loop[sc_block.index()]
                && in_loop[cont_block.index()]);
        if !should_split {
            continue;
        }
        let sc_args: Vec<Value> = body.list(body.block_call(sc_dest).args).to_vec();
        let mut moved_insts: Vec<Option<nanorust_ir::Inst>> = vec![None; leaves.len()];
        let mut moved_set: Vec<nanorust_ir::Inst> = Vec::new();
        for (idx, &(lv, _)) in leaves.iter().enumerate().skip(1) {
            if let ValueDef::Result(li, 0) = body.values[lv].def
                && def_block[lv.index()] == block
                && use_count[lv.index()] == 1
                && matches!(body.insts[li], InstData::Icmp { .. } | InstData::Fcmp { .. })
                && !dead.contains(&li)
                && !moved_set.contains(&li)
            {
                moved_insts[idx] = Some(li);
                moved_set.push(li);
            }
        }
        let mut new_blocks = Vec::with_capacity(leaves.len() - 1);
        for _ in 1..leaves.len() {
            new_blocks.push(body.make_block());
        }
        body.blocks[block]
            .insts
            .retain(|inst| *inst != term && !dead.contains(inst) && !moved_set.contains(inst));
        let (first_val, first_inv) = leaves[0];
        let first_next = body.make_block_call(new_blocks[0], &[]);
        let (t0, e0) = if is_or ^ first_inv {
            (sc_dest, first_next)
        } else {
            (first_next, sc_dest)
        };
        body.insts[term] = InstData::Brif {
            cond: first_val,
            then_dest: t0,
            else_dest: e0,
        };
        body.blocks[block].insts.push(term);
        for k in 1..leaves.len() {
            let nb_k = new_blocks[k - 1];
            if let Some(mi) = moved_insts[k] {
                body.blocks[nb_k].insts.push(mi);
            }
            let (lv, linv) = leaves[k];
            let sc_call = body.make_block_call(sc_block, &sc_args);
            let next_call = if k + 1 < leaves.len() {
                body.make_block_call(new_blocks[k], &[])
            } else {
                cont_dest
            };
            let (tk, ek) = if is_or ^ linv { (sc_call, next_call) } else { (next_call, sc_call) };
            body.append_inst(
                nb_k,
                InstData::Brif {
                    cond: lv,
                    then_dest: tk,
                    else_dest: ek,
                },
                &[],
            );
        }
        if let Some(pos) = body.layout.iter().position(|&b| b == block) {
            for (i, &nb_k) in new_blocks.iter().enumerate() {
                body.layout.insert(pos + 1 + i, nb_k);
            }
        }
        changed = true;
    }
    changed
}

pub fn tco(module: &nanorust_ir::Module, func: nanorust_ir::FuncId, body: &mut Body) -> bool {
    if crate::inline::is_stub(body) {
        return false;
    }
    let sig = &module.func(func).sig;
    if sig.variadic.is_some() || sig.params.iter().any(|p| matches!(p.kind, nanorust_ir::ParamKind::ByVal { .. })) {
        return false;
    }
    let entry_block = body.entry();
    for &block in &body.layout {
        if let Some(term) = body.terminator(block)
            && let InstData::Invoke { normal, .. } = body.insts[term]
            && body.block_call(normal).block == entry_block
        {
            return false;
        }
    }
    let mut sites: Vec<Block> = Vec::new();
    for &block in &body.layout {
        let insts = &body.blocks[block].insts;
        if insts.len() < 2 {
            continue;
        }
        let ret = insts[insts.len() - 1];
        let call = insts[insts.len() - 2];
        let InstData::Return { args: ret_args } = body.insts[ret] else {
            continue;
        };
        let InstData::Call {
            callee: nanorust_ir::Callee::Direct(callee),
            ..
        } = body.insts[call]
        else {
            continue;
        };
        if callee == func && body.list(ret_args) == body.inst_results(call) {
            sites.push(block);
        }
    }
    if sites.is_empty() {
        return false;
    }
    if !body.slots.is_empty() {
        let cfg = crate::cfg::borrow_cfg(body);
        if !crate::alias::escaped_slots(body, &cfg).is_empty() {
            return false;
        }
    }
    let old_entry = body.entry();
    let pre_entry = body.make_block();
    let param_types: Vec<Type> = body.block_params(old_entry).iter().map(|&p| body.value_type(p)).collect();
    let pre_params: Vec<Value> = param_types.iter().map(|&ty| body.append_block_param(pre_entry, ty)).collect();
    let to_loop = body.make_block_call(old_entry, &pre_params);
    body.append_inst(pre_entry, InstData::Jump { dest: to_loop }, &[]);
    body.layout.insert(0, pre_entry);
    for block in sites {
        let _ret = body.blocks[block].insts.pop().expect("return");
        let call = body.blocks[block].insts.pop().expect("call");
        let InstData::Call { args, .. } = body.insts[call] else {
            unreachable!("verified self call");
        };
        let call_args: Vec<Value> = body.list(args).to_vec();
        let dest = body.make_block_call(old_entry, &call_args);
        body.append_inst(block, InstData::Jump { dest }, &[]);
    }
    true
}

pub fn run(body: &mut Body) -> bool {
    run_with(None, body, &[], false, true)
}

pub fn run_with_facts(module: &nanorust_ir::Module, body: &mut Body, noalias: &[Option<u32>]) -> bool {
    run_with(Some(module), body, noalias, false, true)
}

pub fn run_for_size(module: &nanorust_ir::Module, body: &mut Body, noalias: &[Option<u32>]) -> bool {
    run_with(Some(module), body, noalias, false, false)
}

pub fn thread_pass(body: &mut Body) -> bool {
    run_with(None, body, &[], true, true)
}

pub fn thread_pass_for_size(body: &mut Body) -> bool {
    run_with(None, body, &[], true, false)
}

struct CfgOptScratch {
    edges_in: Vec<usize>,
    is_cand: Vec<bool>,
    arm_candidates: Vec<Block>,
    used_elsewhere: Vec<bool>,
    val_owner: Vec<u32>,
    consumed: Vec<bool>,
    layout_buf: Vec<Block>,
    incoming: crate::util::Incoming,
    threaded: Vec<Block>,
    mutated_calls: Vec<bool>,
    read_targets: Vec<bool>,
    trap_flags: Vec<u8>,
    trap_remap: Vec<Option<Block>>,
    fp_params: Vec<Value>,
    fp_keep: DenseBitSet<usize>,
    fp_args: Vec<Value>,
    decisions: Vec<Decision>,
    orig_insts: Vec<nanorust_ir::Inst>,
    orig_ranges: Vec<(usize, usize)>,
    apply_edge_args: Vec<Value>,
    apply_target_args: Vec<Value>,
    apply_map: Vec<(Value, Value)>,
    apply_types: Vec<Type>,
    apply_mapped: Vec<Value>,
    apply_params: Vec<Value>,
    demote_local_stamp: Vec<u32>,
    demote_esc_stamp: Vec<u32>,
    demote_epoch: u32,
    demote_escaping: Vec<Value>,
    demote_slot_of: Vec<u32>,
    demote_out: Vec<nanorust_ir::Inst>,
    demote_used: Vec<Value>,
    demote_map: Vec<(Value, Value)>,
    demote_calls: Vec<BlockCall>,
    demote_slots: Vec<(Value, StackSlot)>,
    demote_layout: Vec<Block>,
}

impl CfgOptScratch {
    fn new() -> Self {
        Self {
            edges_in: Vec::new(),
            is_cand: Vec::new(),
            arm_candidates: Vec::new(),
            used_elsewhere: Vec::new(),
            val_owner: Vec::new(),
            consumed: Vec::new(),
            layout_buf: Vec::new(),
            incoming: crate::util::Incoming::new(),
            threaded: Vec::new(),
            mutated_calls: Vec::new(),
            read_targets: Vec::new(),
            trap_flags: Vec::new(),
            trap_remap: Vec::new(),
            fp_params: Vec::new(),
            fp_keep: DenseBitSet::new_empty(0),
            fp_args: Vec::new(),
            decisions: Vec::new(),
            orig_insts: Vec::new(),
            orig_ranges: Vec::new(),
            apply_edge_args: Vec::new(),
            apply_target_args: Vec::new(),
            apply_map: Vec::new(),
            apply_types: Vec::new(),
            apply_mapped: Vec::new(),
            apply_params: Vec::new(),
            demote_local_stamp: Vec::new(),
            demote_esc_stamp: Vec::new(),
            demote_epoch: 0,
            demote_escaping: Vec::new(),
            demote_slot_of: Vec::new(),
            demote_out: Vec::new(),
            demote_used: Vec::new(),
            demote_map: Vec::new(),
            demote_calls: Vec::new(),
            demote_slots: Vec::new(),
            demote_layout: Vec::new(),
        }
    }
}

struct PooledCfgOptScratch {
    scratch: Option<CfgOptScratch>,
}

impl std::ops::Deref for PooledCfgOptScratch {
    type Target = CfgOptScratch;

    fn deref(&self) -> &CfgOptScratch {
        self.scratch.as_ref().expect("pooled cfgopt scratch")
    }
}

impl std::ops::DerefMut for PooledCfgOptScratch {
    fn deref_mut(&mut self) -> &mut CfgOptScratch {
        self.scratch.as_mut().expect("pooled cfgopt scratch")
    }
}

impl Drop for PooledCfgOptScratch {
    fn drop(&mut self) {
        if let Some(scratch) = self.scratch.take() {
            CFGOPT_POOL.with(|pool| {
                let mut pool = pool.borrow_mut();
                if pool.len() < 4 {
                    pool.push(scratch);
                }
            });
        }
    }
}

thread_local! {
    static CFGOPT_POOL: std::cell::RefCell<Vec<CfgOptScratch>> = const { std::cell::RefCell::new(Vec::new()) };
}

fn borrow_cfgopt_scratch() -> PooledCfgOptScratch {
    let scratch = CFGOPT_POOL.with(|pool| pool.borrow_mut().pop()).unwrap_or_else(CfgOptScratch::new);
    PooledCfgOptScratch { scratch: Some(scratch) }
}

fn run_with(module: Option<&nanorust_ir::Module>, body: &mut Body, noalias: &[Option<u32>], repair: bool, allow_thread: bool) -> bool {
    let mut sc = borrow_cfgopt_scratch();
    let mut changed = remove_unreachable(body);
    let mut edges_valid = false;
    let mut incoming_valid = false;
    let mut cfg_cache: Option<crate::cfg::PooledCfg> = None;
    let rounds_max = if repair { THREAD_ROUNDS_MAX } else { ROUNDS_MAX };
    for round_idx in 0..rounds_max {
        let mut round = false;
        if (!repair || round_idx == 0) && if_convert(module, body, noalias, &mut sc, &mut cfg_cache, &mut edges_valid) {
            round = true;
            edges_valid = false;
            incoming_valid = false;
            cfg_cache = None;
            remove_unreachable(body);
        }
        {
            let mut demoted_round = false;
            let slots_before = body.slots.len();
            if has_forwarders(body, allow_thread) {
                let tm = thread_mode(
                    body,
                    repair,
                    allow_thread,
                    &mut demoted_round,
                    &mut sc,
                    &mut cfg_cache,
                    &mut incoming_valid,
                );
                if tm {
                    round = true;
                    edges_valid = false;
                    incoming_valid = false;
                    cfg_cache = None;
                    remove_unreachable(body);
                    if demoted_round {
                        crate::sroa::promote_slots_from(body, slots_before);
                        crate::dce::run(body);
                    }
                }
            }
        }
        if round_idx > 0 && !round {
            break;
        }
        if merge(body, &mut sc, &mut edges_valid) {
            round = true;
            edges_valid = false;
            incoming_valid = false;
            cfg_cache = None;
        }
        if !round {
            break;
        }
        changed = true;
    }
    if repair && changed && if_convert(module, body, noalias, &mut sc, &mut cfg_cache, &mut edges_valid) {
        edges_valid = false;
        incoming_valid = false;
        cfg_cache = None;
        remove_unreachable(body);
    }
    drop(cfg_cache);
    if forward_params(body, &mut sc, &mut incoming_valid) {
        changed = true;
        edges_valid = false;
    }
    if fold_eq_chains_to_switch(body, &mut sc, &mut edges_valid) {
        changed = true;
        edges_valid = false;
        remove_unreachable(body);
    }
    if widen_unsigned_narrow_switches(body) {
        changed = true;
    }
    if !repair && fold_switch_to_linear_select(body, &mut sc, &mut edges_valid) {
        changed = true;
        edges_valid = false;
        remove_unreachable(body);
    }
    if !repair && fold_switch_to_linear_range(body, &mut sc, &mut edges_valid) {
        changed = true;
        edges_valid = false;
        remove_unreachable(body);
    }
    if !repair && allow_thread && fold_switch_to_branchless(body, &mut sc, &mut edges_valid) {
        changed = true;
        edges_valid = false;
        remove_unreachable(body);
    }
    let _ = edges_valid;
    if dedup_cold_traps(body, &mut sc) {
        changed = true;
        remove_unreachable(body);
    }
    if repair_invoke_normal_edges_with(body, &mut sc) {
        changed = true;
    }
    if module.is_some() && !repair && allow_thread && crate::vecopt::run_fp_slp(body, noalias) {
        changed = true;
    }
    changed
}

pub fn repair_invoke_normal_edges(body: &mut Body) -> bool {
    let mut sc = borrow_cfgopt_scratch();
    repair_invoke_normal_edges_with(body, &mut sc)
}

fn repair_invoke_normal_edges_with(body: &mut Body, sc: &mut CfgOptScratch) -> bool {
    let has_invoke = body.layout.iter().any(|&block| {
        body.terminator(block)
            .is_some_and(|term| matches!(body.insts[term], InstData::Invoke { .. }))
    });
    if !has_invoke {
        return false;
    }
    fill_edge_counts(body, &mut sc.edges_in);
    let mut changed = false;
    sc.layout_buf.clear();
    sc.layout_buf.extend_from_slice(&body.layout);
    for idx in 0..sc.layout_buf.len() {
        let block = sc.layout_buf[idx];
        let Some(term) = body.terminator(block) else {
            continue;
        };
        let InstData::Invoke { normal, cleanup, .. } = body.insts[term] else {
            continue;
        };
        let target = body.block_call(normal).block;
        let same_as_cleanup = target == body.block_call(cleanup).block;
        let needs_split = target == block || same_as_cleanup || sc.edges_in[target.index()] > 1;
        if !needs_split {
            continue;
        }
        let args: Vec<Value> = body.block_call_args(normal).to_vec();
        let trampoline = body.make_block();
        let jump_call = body.make_block_call(target, &args);
        body.append_inst(trampoline, InstData::Jump { dest: jump_call }, &[]);
        let new_normal = body.make_block_call(trampoline, &[]);
        if let InstData::Invoke { normal: ref mut slot, .. } = body.insts[term] {
            *slot = new_normal;
        }
        let pos = body
            .layout
            .iter()
            .position(|&candidate| candidate == block)
            .map_or(body.layout.len(), |pos| pos + 1);
        body.layout.insert(pos, trampoline);
        changed = true;
    }
    changed
}

fn dedup_cold_traps(body: &mut Body, sc: &mut CfgOptScratch) -> bool {
    if body.layout.len() < 3 {
        return false;
    }
    let entry = body.entry();
    let mut trap_like = 0usize;
    for &block in &body.layout {
        if block == entry {
            continue;
        }
        let insts = &body.blocks[block].insts;
        if insts.len() <= 2
            && let Some(&last) = insts.last()
            && matches!(body.insts[last], InstData::Trap | InstData::Unreachable)
        {
            trap_like += 1;
            if trap_like >= 2 {
                break;
            }
        }
    }
    if trap_like < 2 {
        return false;
    }
    let n = body.blocks.len();
    sc.trap_flags.clear();
    sc.trap_flags.resize(n, 0);
    for &block in &body.layout {
        let Some(term) = body.terminator(block) else {
            continue;
        };
        match body.insts[term] {
            InstData::Invoke { normal, cleanup, .. } => {
                sc.trap_flags[body.block_call(normal).block.index()] |= 4;
                sc.trap_flags[body.block_call(cleanup).block.index()] |= 1;
            }
            _ => {
                crate::cfg::for_each_successor(body, term, |call| {
                    sc.trap_flags[body.block_call(call).block.index()] |= 2;
                });
            }
        }
    }
    #[derive(Clone, Copy, PartialEq, Eq)]
    enum TrapKind {
        Trap,
        Unreachable,
        CallNoArgs(u32, bool),
        CallParam0(u32, bool),
    }
    #[derive(Clone, Copy, PartialEq, Eq)]
    struct TrapKey {
        is_cleanup: bool,
        is_normal: bool,
        catch: bool,
        cold: bool,
        param_len: u8,
        params: [Type; 4],
        kind: TrapKind,
    }
    let mut canonical: Vec<(TrapKey, Block)> = Vec::new();
    sc.trap_remap.clear();
    sc.trap_remap.resize(n, None);
    let mut any = false;
    for &block in &body.layout {
        if block == entry || (sc.trap_flags[block.index()] & 4) != 0 {
            continue;
        }
        let data = &body.blocks[block];
        let insts = &data.insts;
        let params = body.block_params(block);
        if params.len() > 4 {
            continue;
        }
        let kind = if insts.len() == 1 {
            match body.insts[insts[0]] {
                InstData::Trap => TrapKind::Trap,
                InstData::Unreachable => TrapKind::Unreachable,
                _ => continue,
            }
        } else if insts.len() == 2 {
            let is_trap = match body.insts[insts[1]] {
                InstData::Trap => true,
                InstData::Unreachable => false,
                _ => continue,
            };
            let InstData::Call {
                callee: nanorust_ir::Callee::Direct(func),
                args,
            } = body.insts[insts[0]]
            else {
                continue;
            };
            let list = body.list(args);
            if list.is_empty() {
                TrapKind::CallNoArgs(func.0, is_trap)
            } else if list.len() == 1 && !params.is_empty() && list[0] == params[0] {
                TrapKind::CallParam0(func.0, is_trap)
            } else {
                continue;
            }
        } else {
            continue;
        };
        let mut ptypes = [Type::I8; 4];
        for (i, &v) in params.iter().enumerate() {
            ptypes[i] = body.value_type(v);
        }
        let flags = sc.trap_flags[block.index()];
        let key = TrapKey {
            is_cleanup: (flags & 1) != 0,
            is_normal: (flags & 2) != 0,
            catch: data.catch,
            cold: data.cold,
            param_len: params.len() as u8,
            params: ptypes,
            kind,
        };
        if let Some(&(_, first)) = canonical.iter().find(|(k, _)| *k == key) {
            sc.trap_remap[block.index()] = Some(first);
            any = true;
        } else {
            canonical.push((key, block));
        }
    }
    if !any {
        return false;
    }
    for call in &mut body.block_calls {
        if let Some(target) = sc.trap_remap[call.block.index()] {
            call.block = target;
        }
    }
    true
}

fn select_supported(ty: Type) -> bool {
    matches!(ty, Type::I8 | Type::I16 | Type::I32 | Type::I64 | Type::Ptr | Type::F32 | Type::F64)
}

fn peel_ptr_offset(body: &Body, mut addr: Value, mut offset: i64) -> Option<(Value, i64)> {
    for _ in 0..8 {
        match crate::util::def_data(body, addr) {
            Some(InstData::Binary { op: BinaryOp::Iadd, args }) => {
                if let Some(k) = iconst_of(body, args[1]) {
                    offset = offset.checked_add(k as i64)?;
                    addr = args[0];
                    continue;
                }
                if let Some(k) = iconst_of(body, args[0]) {
                    offset = offset.checked_add(k as i64)?;
                    addr = args[1];
                    continue;
                }
            }
            Some(InstData::Binary { op: BinaryOp::Isub, args }) => {
                if let Some(k) = iconst_of(body, args[1]) {
                    offset = offset.checked_sub(k as i64)?;
                    addr = args[0];
                    continue;
                }
            }
            _ => {}
        }
        break;
    }
    Some((addr, offset))
}

fn load_range(body: &Body, addr: Value, offset: i64, ty: Type) -> Option<(Value, i64, i64)> {
    let (base, start) = peel_ptr_offset(body, addr, offset)?;
    let end = start.checked_add(i64::from(ty.bytes()))?;
    Some((base, start, end))
}

pub(crate) fn is_spec_barrier(data: InstData) -> bool {
    matches!(
        data,
        InstData::Call { .. }
            | InstData::TailCall { .. }
            | InstData::Invoke { .. }
            | InstData::AtomicLoad { .. }
            | InstData::AtomicStore { .. }
            | InstData::AtomicRmw { .. }
            | InstData::AtomicCas { .. }
            | InstData::Fence { .. }
            | InstData::Trap
            | InstData::Unreachable
            | InstData::Arm { .. }
            | InstData::X86 { .. }
    ) || matches!(
        data,
        InstData::Load { flags, .. } | InstData::Store { flags, .. } if flags.volatile
    )
}

fn is_spec_barrier_or_trap(data: InstData) -> bool {
    is_spec_barrier(data)
        || matches!(
            data,
            InstData::Binary {
                op: BinaryOp::Sdiv | BinaryOp::Udiv | BinaryOp::Srem | BinaryOp::Urem,
                ..
            }
        )
}

fn inst_read_range(body: &Body, data: InstData) -> Option<(Value, i64, i64)> {
    match data {
        InstData::Load { ty, flags, addr, offset } if !flags.volatile => load_range(body, addr, i64::from(offset), ty),
        InstData::Memcpy { args } | InstData::Memmove { args } => {
            let len = iconst_of(body, args[2])?;
            if len == 0 {
                return None;
            }
            let len_i64 = i64::try_from(len).ok()?;
            let (base, start) = peel_ptr_offset(body, args[1], 0)?;
            let end = start.checked_add(len_i64)?;
            Some((base, start, end))
        }
        _ => None,
    }
}

fn block_covers_load_before_barrier(body: &Body, blk: Block, base: Value, start: i64, end: i64) -> bool {
    let mut min_s = i64::MAX;
    let mut max_e = i64::MIN;
    for &inst in &body.blocks[blk].insts {
        let data = body.insts[inst];
        if is_spec_barrier_or_trap(data) {
            break;
        }
        if let Some((b, s, e)) = inst_read_range(body, data)
            && b == base
        {
            if s <= start && end <= e {
                return true;
            }
            if s < min_s {
                min_s = s;
            }
            if e > max_e {
                max_e = e;
            }
        }
    }
    min_s <= start && end <= max_e && max_e.checked_sub(min_s).is_some_and(|span| span <= SPEC_PAGE_BYTES_MAX)
}

fn block_read_bounds_after_barrier(body: &Body, blk: Block, base: Value, start: i64, end: i64) -> (bool, Option<(i64, i64)>, bool) {
    let mut saw_barrier = false;
    let mut min_s = i64::MAX;
    let mut max_e = i64::MIN;
    let mut any = false;
    for &inst in body.blocks[blk].insts.iter().rev() {
        let data = body.insts[inst];
        if is_spec_barrier(data) {
            saw_barrier = true;
            break;
        }
        if let Some((b, s, e)) = inst_read_range(body, data)
            && b == base
        {
            if s <= start && end <= e {
                return (true, Some((s, e)), false);
            }
            any = true;
            if s < min_s {
                min_s = s;
            }
            if e > max_e {
                max_e = e;
            }
        }
    }
    let bounds = if any { Some((min_s, max_e)) } else { None };
    (false, bounds, saw_barrier)
}

fn block_has_spec_barrier(body: &Body, blk: Block) -> bool {
    body.blocks[blk].insts.iter().any(|&inst| is_spec_barrier(body.insts[inst]))
}

thread_local! {
    static SPEC_BARRIER_SCRATCH: std::cell::RefCell<(Vec<Block>, Vec<Block>)> = const { std::cell::RefCell::new((Vec::new(), Vec::new())) };
}

pub(crate) fn paths_have_spec_barrier(body: &Body, cfg: &Cfg, dom: Block, preds: impl Iterator<Item = Block>) -> bool {
    SPEC_BARRIER_SCRATCH.with(|cell| {
        let mut guard = cell.borrow_mut();
        let (visited, stack) = &mut *guard;
        visited.clear();
        stack.clear();
        for b in preds {
            if b != dom {
                stack.push(b);
            }
        }
        while let Some(b) = stack.pop() {
            if visited.contains(&b) {
                continue;
            }
            if visited.len() >= SPEC_PATH_BLOCKS_MAX || block_has_spec_barrier(body, b) {
                return true;
            }
            visited.push(b);
            for &p in cfg.preds(b) {
                if p != dom && !visited.contains(&p) {
                    stack.push(p);
                }
            }
        }
        false
    })
}

fn dom_known_nonzero(body: &Body, cfg: &Cfg, value: Value, pred: Block) -> bool {
    let mut cur = pred;
    for _ in 0..4 {
        let preds = cfg.preds(cur);
        if preds.len() == 1 {
            let p = preds[0];
            if let Some(term) = body.terminator(p) {
                let mut edge_call = None;
                let mut count = 0usize;
                crate::cfg::for_each_successor(body, term, |call| {
                    if body.block_call(call).block == cur {
                        edge_call = Some(call);
                        count += 1;
                    }
                });
                if count == 1
                    && let Some(call) = edge_call
                    && matches!(
                        edge_known(body, p, call, cur, value),
                        Some(Known::NonZero) | Some(Known::Const(1..))
                    )
                {
                    return true;
                }
            }
        }
        let Some(idom) = cfg.idom_of(cur) else { break };
        if idom == cur {
            break;
        }
        cur = idom;
    }
    false
}

fn peel_scaled_index(body: &Body, base: Value) -> Option<(Value, Value, i64)> {
    let Some(InstData::Binary { op: BinaryOp::Iadd, args }) = crate::util::def_data(body, base) else {
        return None;
    };
    for &(arr_base, scaled) in &[(args[0], args[1]), (args[1], args[0])] {
        match crate::util::def_data(body, scaled) {
            Some(InstData::Binary {
                op: BinaryOp::Imul,
                args: margs,
            }) => {
                for &(idx_raw, stride_val) in &[(margs[0], margs[1]), (margs[1], margs[0])] {
                    if let Some(stride_u) = iconst_of(body, stride_val)
                        && let Ok(stride) = i64::try_from(stride_u)
                        && stride > 0
                    {
                        let idx = match crate::util::def_data(body, idx_raw) {
                            Some(InstData::Cast {
                                op: CastOp::Bitcast,
                                to: Type::Ptr,
                                arg,
                            }) => arg,
                            _ => idx_raw,
                        };
                        return Some((arr_base, idx, stride));
                    }
                }
            }
            Some(InstData::Binary {
                op: BinaryOp::Ishl,
                args: sargs,
            }) => {
                if let Some(sh) = iconst_of(body, sargs[1])
                    && sh < 62
                {
                    let stride = 1i64 << sh;
                    let idx = match crate::util::def_data(body, sargs[0]) {
                        Some(InstData::Cast {
                            op: CastOp::Bitcast,
                            to: Type::Ptr,
                            arg,
                        }) => arg,
                        _ => sargs[0],
                    };
                    return Some((arr_base, idx, stride));
                }
            }
            _ => {}
        }
    }
    None
}

fn edge_proves_ult(body: &Body, from: Block, edge_call: BlockCall, arg: Value, bound: Value) -> bool {
    let Some(term) = body.terminator(from) else {
        return false;
    };
    let InstData::Brif {
        cond,
        then_dest,
        else_dest,
    } = body.insts[term]
    else {
        return false;
    };
    let is_then = edge_call == then_dest;
    let is_else = edge_call == else_dest;
    if is_then == is_else {
        return false;
    }
    if iconst_of(body, arg) == Some(0) {
        if is_then && cond == bound {
            return true;
        }
        if let Some(InstData::Icmp { cond: fc, args: fargs }) = crate::util::def_data(body, cond) {
            let eff = if is_then { fc } else { crate::fold::invert_cond(fc) };
            if eff == IntCC::Ne
                && ((fargs[0] == bound && iconst_of(body, fargs[1]) == Some(0))
                    || (fargs[1] == bound && iconst_of(body, fargs[0]) == Some(0)))
            {
                return true;
            }
            if (eff == IntCC::Ugt && fargs[0] == bound && iconst_of(body, fargs[1]) == Some(0))
                || (eff == IntCC::Ult && fargs[1] == bound && iconst_of(body, fargs[0]) == Some(0))
            {
                return true;
            }
        }
    }
    if let Some(InstData::Icmp { cond: fc, args: fargs }) = crate::util::def_data(body, cond) {
        let eff = if is_then { fc } else { crate::fold::invert_cond(fc) };
        if (eff == IntCC::Ult && fargs[0] == arg && fargs[1] == bound) || (eff == IntCC::Ugt && fargs[0] == bound && fargs[1] == arg) {
            return true;
        }
    }
    false
}

fn idx_proven_ult_bound(body: &Body, cfg: &Cfg, idx: Value, bound: Value) -> bool {
    let ValueDef::Param(idx_blk, param_idx) = body.values[idx].def else {
        return false;
    };
    let preds = cfg.preds(idx_blk);
    if preds.is_empty() || preds.len() > 8 {
        return false;
    }
    for &p in preds {
        let Some(term) = body.terminator(p) else {
            return false;
        };
        let mut saw_edge = false;
        let mut all_ok = true;
        crate::cfg::for_each_successor(body, term, |call| {
            let bc = body.block_call(call);
            if bc.block == idx_blk {
                saw_edge = true;
                let args = body.list(bc.args);
                let p_usize = param_idx as usize;
                if p_usize >= args.len() || !edge_proves_ult(body, p, call, args[p_usize], bound) {
                    all_ok = false;
                }
            }
        });
        if !saw_edge || !all_ok {
            return false;
        }
    }
    true
}

fn dom_covers_indexed_slice_load(body: &Body, noalias: &[Option<u32>], cfg: &Cfg, pred: Block, base: Value, start: i64, end: i64) -> bool {
    let Some((arr_base, idx, stride)) = peel_scaled_index(body, base) else {
        return false;
    };
    if start < 0 || end > stride {
        return false;
    }
    let ValueDef::Param(pblk, pidx) = body.values[arr_base].def else {
        return false;
    };
    if pblk != body.entry() || noalias.get(pidx as usize).copied().flatten().is_none() {
        return false;
    }
    let mut cur = pred;
    for _ in 0..SPEC_DOM_STEPS_MAX {
        let Some(idom) = cfg.idom_of(cur) else { break };
        if idom == cur {
            break;
        }
        if paths_have_spec_barrier(body, cfg, idom, cfg.preds(pred).iter().copied()) {
            break;
        }
        let mut saw_barrier = false;
        for &inst in body.blocks[idom].insts.iter().rev() {
            let data = body.insts[inst];
            if is_spec_barrier(data) {
                saw_barrier = true;
                break;
            }
            if let Some((rb, rs, _re)) = inst_read_range(body, data)
                && rs >= 0
                && let Some((r_arr, bound, r_stride)) = peel_scaled_index(body, rb)
                && r_arr == arr_base
                && r_stride == stride
                && bound != idx
                && idx_proven_ult_bound(body, cfg, idx, bound)
            {
                return true;
            }
        }
        if saw_barrier {
            break;
        }
        cur = idom;
    }
    false
}

fn dom_covers_or_derefs(body: &Body, cfg: &Cfg, pred: Block, base: Value, start: i64, end: i64) -> (bool, bool, bool) {
    let (exact, pred_bounds, pred_barrier) = block_read_bounds_after_barrier(body, pred, base, start, end);
    if exact {
        return (true, true, false);
    }
    let mut any_deref = pred_bounds.is_some();
    let (mut min_s, mut max_e) = pred_bounds.unwrap_or((i64::MAX, i64::MIN));
    if pred_barrier {
        let hull = any_deref && min_s <= start && end <= max_e && max_e.checked_sub(min_s).is_some_and(|span| span <= SPEC_PAGE_BYTES_MAX);
        return (hull, any_deref, false);
    }
    let entry = body.entry();
    let mut reached_entry = pred == entry;
    let mut cur = pred;
    for _ in 0..SPEC_DOM_STEPS_MAX {
        if cur == entry {
            reached_entry = true;
            break;
        }
        let Some(idom) = cfg.idom_of(cur) else { break };
        if idom == cur {
            break;
        }
        if paths_have_spec_barrier(body, cfg, idom, cfg.preds(pred).iter().copied()) {
            break;
        }
        let (dom_exact, dom_bounds, dom_barrier) = block_read_bounds_after_barrier(body, idom, base, start, end);
        if dom_exact {
            return (true, true, false);
        }
        if let Some((s, e)) = dom_bounds {
            any_deref = true;
            if s < min_s {
                min_s = s;
            }
            if e > max_e {
                max_e = e;
            }
        }
        if dom_barrier {
            break;
        }
        if idom == entry {
            reached_entry = true;
            break;
        }
        cur = idom;
    }
    let hull = any_deref && min_s <= start && end <= max_e && max_e.checked_sub(min_s).is_some_and(|span| span <= SPEC_PAGE_BYTES_MAX);
    (hull, any_deref, reached_entry)
}

#[allow(clippy::too_many_arguments)]
fn safe_speculate_load(
    module: Option<&nanorust_ir::Module>,
    body: &Body,
    noalias: &[Option<u32>],
    cfg: &mut Option<crate::cfg::PooledCfg>,
    pred: Block,
    merge: Block,
    flags: nanorust_ir::MemFlags,
    addr: Value,
    offset: i64,
    ty: Type,
) -> bool {
    if flags.volatile {
        return false;
    }
    let Some((base, total_off)) = peel_ptr_offset(body, addr, offset) else {
        return false;
    };
    let size = i64::from(ty.bytes());
    let static_ok = match crate::util::def_data(body, base) {
        Some(InstData::StackAddr { slot, offset: base_off }) => {
            let Some(start) = i64::from(base_off).checked_add(total_off) else {
                return false;
            };
            start >= 0 && start.checked_add(size).is_some_and(|end| end <= i64::from(body.slots[slot].size))
        }
        Some(InstData::DataAddr { data, offset: base_off }) => {
            let Some(module) = module else { return false };
            let obj = module.data(module.resolve_data_alias(data));
            let Some(init) = obj.init.as_ref() else { return false };
            if obj.mutable || obj.tls {
                return false;
            }
            let Some(start) = i64::from(base_off).checked_add(total_off) else {
                return false;
            };
            start >= 0 && start.checked_add(size).is_some_and(|end| (end as u64) <= init.size())
        }
        _ => false,
    };
    if static_ok {
        return true;
    }
    let Some(end) = total_off.checked_add(size) else {
        return false;
    };
    if merge != pred && block_covers_load_before_barrier(body, merge, base, total_off, end) {
        return true;
    }
    let cfg_ref = cfg.get_or_insert_with(|| crate::cfg::borrow_cfg(body));
    let (covered, any_deref, reached_entry) = dom_covers_or_derefs(body, cfg_ref, pred, base, total_off, end);
    if covered {
        return true;
    }
    if reached_entry
        && total_off >= 0
        && let ValueDef::Param(pblk, pidx) = body.values[base].def
        && pblk == body.entry()
        && let Some(bytes) = noalias.get(pidx as usize).copied().flatten()
        && bytes > 0
        && end <= i64::from(bytes)
        && (any_deref || dom_known_nonzero(body, cfg_ref, base, pred))
    {
        return true;
    }
    any_deref && dom_covers_indexed_slice_load(body, noalias, cfg_ref, pred, base, total_off, end)
}

#[allow(clippy::too_many_arguments)]
fn safe_speculate_inst(
    module: Option<&nanorust_ir::Module>,
    body: &Body,
    noalias: &[Option<u32>],
    cfg: &mut Option<crate::cfg::PooledCfg>,
    pred: Block,
    merge: Block,
    data: InstData,
) -> Option<bool> {
    match data {
        InstData::Iconst { .. }
        | InstData::Fconst { .. }
        | InstData::StackAddr { .. }
        | InstData::FuncAddr { .. }
        | InstData::DataAddr { .. }
        | InstData::Icmp { .. }
        | InstData::Fcmp { .. }
        | InstData::Select { .. }
        | InstData::Unary { .. } => Some(false),
        InstData::Cast { .. } => Some(false),
        InstData::Binary { op, .. } => {
            if matches!(
                op,
                BinaryOp::Sdiv | BinaryOp::Udiv | BinaryOp::Srem | BinaryOp::Urem | BinaryOp::Fdiv | BinaryOp::Frem
            ) {
                None
            } else {
                Some(false)
            }
        }
        InstData::Load { ty, flags, addr, offset } => {
            if safe_speculate_load(module, body, noalias, cfg, pred, merge, flags, addr, i64::from(offset), ty) {
                Some(true)
            } else {
                None
            }
        }
        _ => None,
    }
}

#[allow(clippy::too_many_arguments)]
fn simple_jump_arm(
    module: Option<&nanorust_ir::Module>,
    body: &Body,
    noalias: &[Option<u32>],
    cfg: &mut Option<crate::cfg::PooledCfg>,
    pred: Block,
    edges_in: &[usize],
    used_elsewhere: &[bool],
    block: Block,
) -> Option<(Block, Vec<Value>, usize, usize)> {
    if block == body.entry()
        || edges_in[block.index()] != 1
        || body.blocks[block].cold
        || body.blocks[block].catch
        || !body.blocks[block].params.is_empty()
        || used_elsewhere[block.index()]
    {
        return None;
    }
    let insts = &body.blocks[block].insts;
    let (term, rest) = insts.split_last()?;
    if rest.len() > 3 {
        return None;
    }
    let InstData::Jump { dest } = body.insts[*term] else {
        return None;
    };
    let call = body.block_call(dest);
    let target = call.block;
    let mut loads = 0usize;
    for &inst in rest {
        let is_load = safe_speculate_inst(module, body, noalias, cfg, pred, target, body.insts[inst])?;
        if is_load {
            loads += 1;
            if loads > 2 {
                return None;
            }
        }
    }
    Some((target, body.list(call.args).to_vec(), rest.len(), loads))
}

fn is_min_max_select(body: &Body, cond: Value, va: Value, vb: Value) -> bool {
    let Some(InstData::Icmp { cond: cc, args }) = crate::util::def_data(body, cond) else {
        return false;
    };
    if !matches!(
        cc,
        IntCC::Ult | IntCC::Ule | IntCC::Ugt | IntCC::Uge | IntCC::Slt | IntCC::Sle | IntCC::Sgt | IntCC::Sge
    ) {
        return false;
    }
    let same = |u: Value, v: Value| -> bool { u == v || (iconst_of(body, u).is_some() && iconst_of(body, u) == iconst_of(body, v)) };
    (same(args[0], va) && same(args[1], vb)) || (same(args[0], vb) && same(args[1], va))
}

fn selects_ok(body: &Body, cond: Value, a: &[Value], b: &[Value], allow_any_single: bool) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let mut diffs = 0usize;
    let mut all_const = true;
    let mut last_pair: Option<(Value, Value)> = None;
    for (&va, &vb) in a.iter().zip(b) {
        if va != vb {
            let ty = body.value_type(va);
            if ty != body.value_type(vb) || !select_supported(ty) {
                return false;
            }
            if iconst_of(body, va).is_none() || iconst_of(body, vb).is_none() {
                all_const = false;
            }
            diffs += 1;
            if diffs > 2 {
                return false;
            }
            last_pair = Some((va, vb));
        }
    }
    let cond_is_ord = matches!(
        crate::util::def_data(body, cond),
        Some(InstData::Icmp {
            cond: IntCC::Ult | IntCC::Ule | IntCC::Ugt | IntCC::Uge | IntCC::Slt | IntCC::Sle | IntCC::Sgt | IntCC::Sge,
            ..
        })
    );
    let two_way_ok = diffs == 2
        && allow_any_single
        && (all_const
            || (cond_is_ord
                && a.iter()
                    .zip(b)
                    .all(|(&va, &vb)| va == vb || body.value_type(va).is_int() || body.value_type(va) == Type::Ptr)));
    match (diffs, last_pair) {
        (0, _) => true,
        (1, Some((va, vb))) => allow_any_single || is_min_max_select(body, cond, va, vb),
        (2, _) => two_way_ok,
        _ => false,
    }
}

fn hoist_arm_insts(body: &mut Body, dst: Block, arm: Block) {
    let len = body.blocks[arm].insts.len();
    if len <= 1 {
        return;
    }
    let moved: Vec<_> = body.blocks[arm].insts.drain(..len - 1).collect();
    body.blocks[dst].insts.extend(moved);
}

fn safe_short_circuit_inst(data: InstData) -> bool {
    match data {
        InstData::Iconst { .. } | InstData::Icmp { .. } | InstData::Select { .. } | InstData::Cast { .. } => true,
        InstData::Unary { op, .. } => !op.is_float(),
        InstData::Binary { op, .. } => matches!(
            op,
            BinaryOp::Iadd
                | BinaryOp::Isub
                | BinaryOp::Band
                | BinaryOp::Bor
                | BinaryOp::Bxor
                | BinaryOp::Ishl
                | BinaryOp::Ushr
                | BinaryOp::Sshr
        ),
        _ => false,
    }
}

fn is_cold_dest(body: &Body, call: BlockCall) -> bool {
    let b = body.block_call(call).block;
    body.blocks[b].cold
        || matches!(
            body.terminator(b).map(|i| body.insts[i]),
            Some(InstData::Trap | InstData::Unreachable)
        )
}

fn simple_brif_arm(body: &Body, edges_in: &[usize], used_elsewhere: &[bool], block: Block) -> Option<(Value, BlockCall, BlockCall, bool)> {
    if block == body.entry()
        || edges_in[block.index()] != 1
        || body.blocks[block].cold
        || body.blocks[block].catch
        || !body.blocks[block].params.is_empty()
        || used_elsewhere[block.index()]
    {
        return None;
    }
    let insts = &body.blocks[block].insts;
    let (term, rest) = insts.split_last()?;
    if rest.len() > 2 {
        let non_const = rest.iter().filter(|&&i| !matches!(body.insts[i], InstData::Iconst { .. })).count();
        let has_bool_logic = rest.iter().any(|&i| {
            matches!(
                body.insts[i],
                InstData::Binary {
                    op: BinaryOp::Band | BinaryOp::Bor,
                    ..
                }
            ) && body.inst_results(i).first().is_some_and(|&r| body.value_type(r) == Type::I8)
        });
        if has_bool_logic || non_const > 3 || rest.len() > 6 {
            return None;
        }
    }
    for &inst in rest {
        if !safe_short_circuit_inst(body.insts[inst]) {
            return None;
        }
    }
    let InstData::Brif {
        cond,
        then_dest,
        else_dest,
    } = body.insts[*term]
    else {
        return None;
    };
    let tb = body.block_call(then_dest).block;
    let eb = body.block_call(else_dest).block;
    if tb == block || eb == block || tb == eb {
        return None;
    }
    Some((cond, then_dest, else_dest, rest.is_empty()))
}

fn same_block_call(body: &Body, a: BlockCall, b: BlockCall) -> bool {
    let ca = body.block_call(a);
    let cb = body.block_call(b);
    ca.block == cb.block && body.list(ca.args) == body.list(cb.args)
}

fn cond_to_bool(body: &mut Body, block: Block, cond: Value, invert: bool) -> Value {
    if let Some(InstData::Icmp { cond: cc, args }) = crate::util::def_data(body, cond) {
        if !invert {
            return cond;
        }
        let inv = body.append_inst(
            block,
            InstData::Icmp {
                cond: crate::fold::invert_cond(cc),
                args,
            },
            &[Type::I8],
        );
        return body.inst_results(inv)[0];
    }
    if !invert && matches!(crate::util::def_data(body, cond), Some(InstData::Fcmp { .. })) {
        return cond;
    }
    let ty = body.value_type(cond);
    let zero_inst = body.append_inst(block, InstData::Iconst { ty, imm: 0 }, &[ty]);
    let zero = body.inst_results(zero_inst)[0];
    let cc = if invert { IntCC::Eq } else { IntCC::Ne };
    let cmp = body.append_inst(
        block,
        InstData::Icmp {
            cond: cc,
            args: [cond, zero],
        },
        &[Type::I8],
    );
    body.inst_results(cmp)[0]
}

#[allow(clippy::too_many_arguments)]
fn emit_short_circuit_brif(
    body: &mut Body,
    block: Block,
    mid: Block,
    c1: Value,
    inv1: bool,
    c2: Value,
    inv2: bool,
    use_or: bool,
    then_dest: BlockCall,
    else_dest: BlockCall,
) {
    let _term = body.blocks[block].insts.pop().expect("brif terminator");
    hoist_arm_insts(body, block, mid);
    let b1 = cond_to_bool(body, block, c1, inv1);
    let b2 = cond_to_bool(body, block, c2, inv2);
    let op = if use_or { BinaryOp::Bor } else { BinaryOp::Band };
    let comb = body.append_inst(block, InstData::Binary { op, args: [b1, b2] }, &[Type::I8]);
    let comb_val = body.inst_results(comb)[0];
    body.append_inst(
        block,
        InstData::Brif {
            cond: comb_val,
            then_dest,
            else_dest,
        },
        &[],
    );
}

fn emit_select_jump(
    body: &mut Body,
    block: Block,
    hoist: [Option<Block>; 2],
    cond: Value,
    target: Block,
    then_args: &[Value],
    else_args: &[Value],
) {
    let _term = body.blocks[block].insts.pop().expect("brif terminator");
    for arm in hoist.into_iter().flatten() {
        hoist_arm_insts(body, block, arm);
    }
    let mut out_args: Vec<Value> = Vec::with_capacity(then_args.len());
    for (&va, &vb) in then_args.iter().zip(else_args) {
        if va == vb {
            out_args.push(va);
        } else {
            let ty = body.value_type(va);
            let sel = body.append_inst(block, InstData::Select { args: [cond, va, vb] }, &[ty]);
            out_args.push(body.inst_results(sel)[0]);
        }
    }
    let dest = body.make_block_call(target, &out_args);
    body.append_inst(block, InstData::Jump { dest }, &[]);
}

fn is_bool_diff(body: &Body, a: &[Value], b: &[Value]) -> bool {
    a.iter().zip(b).any(|(&va, &vb)| va != vb && body.value_type(va) == Type::I8)
}

fn jump_target_if_plausible(body: &Body, edges_in: &[usize], entry: Block, block: Block) -> Option<Block> {
    if block == entry || edges_in[block.index()] != 1 {
        return None;
    }
    let data = &body.blocks[block];
    if data.cold || data.catch || !data.params.is_empty() {
        return None;
    }
    let (term, rest) = data.insts.split_last()?;
    if rest.len() > 3 {
        return None;
    }
    match body.insts[*term] {
        InstData::Jump { dest } => Some(body.block_call(dest).block),
        _ => None,
    }
}

fn brif_matches_if_plausible(body: &Body, edges_in: &[usize], entry: Block, block: Block, match_call: BlockCall) -> bool {
    if block == entry || edges_in[block.index()] != 1 {
        return false;
    }
    let data = &body.blocks[block];
    if data.cold || data.catch || !data.params.is_empty() {
        return false;
    }
    let Some((term, rest)) = data.insts.split_last() else {
        return false;
    };
    if rest.len() > 2 {
        let non_const = rest.iter().filter(|&&i| !matches!(body.insts[i], InstData::Iconst { .. })).count();
        let has_bool_logic = rest.iter().any(|&i| {
            matches!(
                body.insts[i],
                InstData::Binary {
                    op: BinaryOp::Band | BinaryOp::Bor,
                    ..
                }
            ) && body.inst_results(i).first().is_some_and(|&r| body.value_type(r) == Type::I8)
        });
        if has_bool_logic || non_const > 3 || rest.len() > 6 {
            return false;
        }
    }
    let InstData::Brif { then_dest, else_dest, .. } = body.insts[*term] else {
        return false;
    };
    let tb = body.block_call(then_dest).block;
    let eb = body.block_call(else_dest).block;
    if tb == block || eb == block || tb == eb {
        return false;
    }
    same_block_call(body, then_dest, match_call) || same_block_call(body, else_dest, match_call)
}

fn clear_block_inline(body: &mut Body, block: Block) {
    let data = &mut body.blocks[block];
    for value in data.params.drain(..) {
        body.values[value].def = ValueDef::Unused;
    }
    data.insts.clear();
}

enum ChainNode {
    Direct(Vec<Value>),
    Leaf {
        block: Block,
        args: Vec<Value>,
    },
    Branch {
        block: Option<Block>,
        cond: Value,
        then_node: Box<ChainNode>,
        else_node: Box<ChainNode>,
    },
}

struct ChainBudget {
    blocks: Vec<Block>,
    insts: usize,
    loads: usize,
    branches: usize,
}

fn chain_arm_plausible(body: &Body, edges_in: &[usize], entry: Block, block: Block) -> bool {
    if block == entry || edges_in[block.index()] != 1 {
        return false;
    }
    let data = &body.blocks[block];
    if data.cold || data.catch || !data.params.is_empty() {
        return false;
    }
    let Some((term, rest)) = data.insts.split_last() else {
        return false;
    };
    if rest.len() > CHAIN_INSTS_MAX {
        return false;
    }
    matches!(body.insts[*term], InstData::Jump { .. } | InstData::Brif { .. })
}

fn find_chain_merge(
    body: &Body,
    edges_in: &[usize],
    consumed: &[bool],
    root: Block,
    call: BlockCall,
    depth: usize,
    seen: &mut Vec<Block>,
) -> Option<Block> {
    let b = body.block_call(call).block;
    if b == root {
        return None;
    }
    if depth == 0 || b == body.entry() || edges_in[b.index()] != 1 || consumed[b.index()] || seen.contains(&b) {
        return Some(b);
    }
    let data = &body.blocks[b];
    if data.cold || data.catch || !data.params.is_empty() {
        return Some(b);
    }
    let (term, rest) = data.insts.split_last()?;
    if rest.len() > CHAIN_INSTS_MAX {
        return Some(b);
    }
    match body.insts[*term] {
        InstData::Jump { dest } => Some(body.block_call(dest).block),
        InstData::Brif { then_dest, else_dest, .. } => {
            seen.push(b);
            let m = find_chain_merge(body, edges_in, consumed, root, then_dest, depth - 1, seen)
                .or_else(|| find_chain_merge(body, edges_in, consumed, root, else_dest, depth - 1, seen));
            seen.pop();
            m
        }
        _ => None,
    }
}

#[allow(clippy::too_many_arguments)]
fn parse_chain_node(
    module: Option<&nanorust_ir::Module>,
    body: &Body,
    noalias: &[Option<u32>],
    cfg: &mut Option<crate::cfg::PooledCfg>,
    edges_in: &[usize],
    consumed: &[bool],
    root: Block,
    merge: Block,
    call: BlockCall,
    depth: usize,
    budget: &mut ChainBudget,
) -> Option<ChainNode> {
    let bc = body.block_call(call);
    if bc.block == merge {
        return Some(ChainNode::Direct(body.list(bc.args).to_vec()));
    }
    if depth == 0 || budget.blocks.len() >= CHAIN_BLOCKS_MAX {
        return None;
    }
    let b = bc.block;
    if b == root || b == body.entry() || edges_in[b.index()] != 1 || consumed[b.index()] || budget.blocks.contains(&b) {
        return None;
    }
    let data = &body.blocks[b];
    if data.cold || data.catch || !data.params.is_empty() {
        return None;
    }
    let (term, rest) = data.insts.split_last()?;
    if budget.insts + rest.len() > CHAIN_INSTS_MAX {
        return None;
    }
    let mut arm_loads = 0usize;
    for &inst in rest {
        let is_load = safe_speculate_inst(module, body, noalias, cfg, root, merge, body.insts[inst])?;
        if is_load {
            arm_loads += 1;
            if budget.loads + arm_loads > CHAIN_LOADS_MAX {
                return None;
            }
        }
    }
    budget.blocks.push(b);
    budget.insts += rest.len();
    budget.loads += arm_loads;
    match body.insts[*term] {
        InstData::Jump { dest } => {
            let dc = body.block_call(dest);
            if dc.block != merge {
                return None;
            }
            Some(ChainNode::Leaf {
                block: b,
                args: body.list(dc.args).to_vec(),
            })
        }
        InstData::Brif {
            cond,
            then_dest,
            else_dest,
        } => {
            budget.branches += 1;
            let then_node = parse_chain_node(
                module,
                body,
                noalias,
                cfg,
                edges_in,
                consumed,
                root,
                merge,
                then_dest,
                depth - 1,
                budget,
            )?;
            let else_node = parse_chain_node(
                module,
                body,
                noalias,
                cfg,
                edges_in,
                consumed,
                root,
                merge,
                else_dest,
                depth - 1,
                budget,
            )?;
            Some(ChainNode::Branch {
                block: Some(b),
                cond,
                then_node: Box::new(then_node),
                else_node: Box::new(else_node),
            })
        }
        _ => None,
    }
}

fn collect_chain_leaves<'a>(node: &'a ChainNode, out: &mut Vec<&'a [Value]>) {
    match node {
        ChainNode::Direct(args) | ChainNode::Leaf { args, .. } => out.push(args.as_slice()),
        ChainNode::Branch { then_node, else_node, .. } => {
            collect_chain_leaves(then_node, out);
            collect_chain_leaves(else_node, out);
        }
    }
}

fn chain_selects_ok(body: &Body, node: &ChainNode, budget: &ChainBudget) -> bool {
    let mut leaves: Vec<&[Value]> = Vec::new();
    collect_chain_leaves(node, &mut leaves);
    if leaves.len() < 2 {
        return false;
    }
    let arity = leaves[0].len();
    if leaves.iter().any(|args| args.len() != arity) {
        return false;
    }
    let mut diffs = 0usize;
    let mut diff_ty: Option<Type> = None;
    for pos in 0..arity {
        let first = leaves[0][pos];
        let ty = body.value_type(first);
        let mut differs = false;
        for args in &leaves[1..] {
            if args[pos] != first {
                if body.value_type(args[pos]) != ty || !select_supported(ty) {
                    return false;
                }
                differs = true;
            }
        }
        if differs {
            diffs += 1;
            if diffs > 1 {
                return false;
            }
            diff_ty = Some(ty);
        }
    }
    match diff_ty {
        None => budget.insts <= 6 && budget.loads <= 2,
        Some(Type::I8) => budget.insts <= CHAIN_INSTS_MAX && budget.loads <= CHAIN_LOADS_MAX,
        Some(_) => (budget.branches >= 1 && budget.insts <= 6 && budget.loads <= 2) || (budget.insts <= 4 && budget.loads <= 1),
    }
}

fn emit_chain_node(body: &mut Body, root: Block, node: &ChainNode) -> Vec<Value> {
    match node {
        ChainNode::Direct(args) => args.clone(),
        ChainNode::Leaf { block, args } => {
            hoist_arm_insts(body, root, *block);
            args.clone()
        }
        ChainNode::Branch {
            block,
            cond,
            then_node,
            else_node,
        } => {
            if let Some(b) = *block {
                hoist_arm_insts(body, root, b);
            }
            let t_args = emit_chain_node(body, root, then_node);
            let e_args = emit_chain_node(body, root, else_node);
            assert_eq!(t_args.len(), e_args.len());
            let mut out = Vec::with_capacity(t_args.len());
            for (&va, &vb) in t_args.iter().zip(&e_args) {
                if va == vb {
                    out.push(va);
                } else {
                    let ty = body.value_type(va);
                    let sel = body.append_inst(root, InstData::Select { args: [*cond, va, vb] }, &[ty]);
                    out.push(body.inst_results(sel)[0]);
                }
            }
            out
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn try_flatten_chain(
    module: Option<&nanorust_ir::Module>,
    body: &mut Body,
    noalias: &[Option<u32>],
    cfg: &mut Option<crate::cfg::PooledCfg>,
    edges_in: &[usize],
    consumed: &mut [bool],
    root: Block,
    cond: Value,
    then_dest: BlockCall,
    else_dest: BlockCall,
) -> bool {
    let mut seen = Vec::new();
    let m1 = find_chain_merge(body, edges_in, consumed, root, then_dest, CHAIN_DEPTH_MAX, &mut seen);
    seen.clear();
    let m2 = find_chain_merge(body, edges_in, consumed, root, else_dest, CHAIN_DEPTH_MAX, &mut seen);
    let mut candidates = [None, None];
    let mut cand_len = 0usize;
    for m in [m1, m2].into_iter().flatten() {
        if m != root && !body.blocks[m].cold && !body.blocks[m].catch && !candidates[..cand_len].contains(&Some(m)) {
            candidates[cand_len] = Some(m);
            cand_len += 1;
        }
    }
    for merge in candidates[..cand_len].iter().copied().flatten() {
        let mut budget = ChainBudget {
            blocks: Vec::new(),
            insts: 0,
            loads: 0,
            branches: 0,
        };
        let Some(then_node) = parse_chain_node(
            module,
            body,
            noalias,
            cfg,
            edges_in,
            consumed,
            root,
            merge,
            then_dest,
            CHAIN_DEPTH_MAX,
            &mut budget,
        ) else {
            continue;
        };
        let Some(else_node) = parse_chain_node(
            module,
            body,
            noalias,
            cfg,
            edges_in,
            consumed,
            root,
            merge,
            else_dest,
            CHAIN_DEPTH_MAX,
            &mut budget,
        ) else {
            continue;
        };
        if budget.blocks.is_empty() {
            continue;
        }
        let tree = ChainNode::Branch {
            block: None,
            cond,
            then_node: Box::new(then_node),
            else_node: Box::new(else_node),
        };
        if !chain_selects_ok(body, &tree, &budget) {
            continue;
        }
        *cfg = None;
        let _term = body.blocks[root].insts.pop().expect("brif terminator");
        let out_args = emit_chain_node(body, root, &tree);
        let dest = body.make_block_call(merge, &out_args);
        body.append_inst(root, InstData::Jump { dest }, &[]);
        for b in budget.blocks {
            consumed[b.index()] = true;
            clear_block_inline(body, b);
        }
        return true;
    }
    false
}

fn if_convert(
    module: Option<&nanorust_ir::Module>,
    body: &mut Body,
    noalias: &[Option<u32>],
    sc: &mut CfgOptScratch,
    cfg_cache: &mut Option<crate::cfg::PooledCfg>,
    edges_valid: &mut bool,
) -> bool {
    if body.layout.len() <= 1 {
        return false;
    }
    if !*edges_valid {
        fill_edge_counts(body, &mut sc.edges_in);
        *edges_valid = true;
    }
    let n = body.blocks.len();
    let entry = body.entry();
    sc.arm_candidates.clear();
    sc.is_cand.clear();
    sc.is_cand.resize(n, false);
    let mut has_same_dest = false;
    let mut has_chain_cand = false;
    for &block in &body.layout {
        let Some(term) = body.terminator(block) else { continue };
        if let InstData::Brif { then_dest, else_dest, .. } = body.insts[term] {
            let tb = body.block_call(then_dest).block;
            let eb = body.block_call(else_dest).block;
            if tb == eb {
                has_same_dest = true;
                continue;
            }
            if tb == block || eb == block {
                continue;
            }
            if !has_chain_cand && (chain_arm_plausible(body, &sc.edges_in, entry, tb) || chain_arm_plausible(body, &sc.edges_in, entry, eb))
            {
                has_chain_cand = true;
            }
            let tj = jump_target_if_plausible(body, &sc.edges_in, entry, tb);
            let ej = jump_target_if_plausible(body, &sc.edges_in, entry, eb);
            let diamond = tj.is_some() && tj == ej && tj != Some(block);
            let need_tb = (tj == Some(eb) && !body.blocks[eb].cold)
                || (diamond && !body.blocks[tj.unwrap()].cold)
                || brif_matches_if_plausible(body, &sc.edges_in, entry, tb, else_dest);
            let need_eb = (ej == Some(tb) && !body.blocks[tb].cold)
                || (diamond && !body.blocks[ej.unwrap()].cold)
                || brif_matches_if_plausible(body, &sc.edges_in, entry, eb, then_dest);
            if need_tb && !sc.is_cand[tb.index()] {
                sc.is_cand[tb.index()] = true;
                sc.arm_candidates.push(tb);
            }
            if need_eb && !sc.is_cand[eb.index()] {
                sc.is_cand[eb.index()] = true;
                sc.arm_candidates.push(eb);
            }
        }
    }
    if sc.arm_candidates.is_empty() && !has_same_dest && !has_chain_cand {
        return false;
    }
    if !sc.arm_candidates.is_empty() {
        values_used_elsewhere_into(body, &sc.arm_candidates, &mut sc.used_elsewhere, &mut sc.val_owner);
    } else {
        sc.used_elsewhere.clear();
        sc.used_elsewhere.resize(n, false);
    }
    let mut changed = false;
    let mut any_removed = false;
    sc.consumed.clear();
    sc.consumed.resize(n, false);
    sc.layout_buf.clear();
    sc.layout_buf.extend_from_slice(&body.layout);
    for i in 0..sc.layout_buf.len() {
        let block = sc.layout_buf[i];
        if sc.consumed[block.index()] {
            continue;
        }
        let Some(term) = body.terminator(block) else { continue };
        let InstData::Brif {
            cond,
            then_dest,
            else_dest,
        } = body.insts[term]
        else {
            continue;
        };
        let tc = body.block_call(then_dest);
        let ec = body.block_call(else_dest);
        let tb = tc.block;
        let eb = ec.block;
        if tb == eb {
            let t_args = body.list(tc.args).to_vec();
            let e_args = body.list(ec.args).to_vec();
            if selects_ok(body, cond, &t_args, &e_args, true) {
                *cfg_cache = None;
                emit_select_jump(body, block, [None, None], cond, tb, &t_args, &e_args);
                changed = true;
            }
            continue;
        }
        if tb == block || eb == block {
            continue;
        }
        let t_arm = (sc.is_cand[tb.index()] && !sc.consumed[tb.index()])
            .then(|| simple_jump_arm(module, body, noalias, cfg_cache, block, &sc.edges_in, &sc.used_elsewhere, tb))
            .flatten();
        let e_arm = (sc.is_cand[eb.index()] && !sc.consumed[eb.index()])
            .then(|| simple_jump_arm(module, body, noalias, cfg_cache, block, &sc.edges_in, &sc.used_elsewhere, eb))
            .flatten();
        if let Some((t_target, t_args, t_len, t_loads)) = &t_arm
            && *t_target == eb
            && !body.blocks[eb].cold
        {
            let e_args = body.list(ec.args).to_vec();
            let bool_diff = is_bool_diff(body, t_args, &e_args);
            let loads_ok = *t_loads <= 1 || bool_diff;
            let allow_any = (*t_loads == 0 && *t_len <= 1) || (*t_len > 0 && bool_diff);
            if loads_ok && selects_ok(body, cond, t_args, &e_args, allow_any) {
                *cfg_cache = None;
                emit_select_jump(body, block, [Some(tb), None], cond, eb, t_args, &e_args);
                sc.consumed[tb.index()] = true;
                clear_block_inline(body, tb);
                any_removed = true;
                changed = true;
                continue;
            }
        }
        if let Some((e_target, e_args, e_len, e_loads)) = &e_arm
            && *e_target == tb
            && !body.blocks[tb].cold
        {
            let t_args = body.list(tc.args).to_vec();
            let bool_diff = is_bool_diff(body, &t_args, e_args);
            let loads_ok = *e_loads <= 1 || bool_diff;
            let allow_any = (*e_loads == 0 && *e_len <= 1) || (*e_len > 0 && bool_diff);
            if loads_ok && selects_ok(body, cond, &t_args, e_args, allow_any) {
                *cfg_cache = None;
                emit_select_jump(body, block, [None, Some(eb)], cond, tb, &t_args, e_args);
                sc.consumed[eb.index()] = true;
                clear_block_inline(body, eb);
                any_removed = true;
                changed = true;
                continue;
            }
        }
        if let (Some((t_target, t_args, t_len, t_loads)), Some((e_target, e_args, e_len, e_loads))) = (t_arm, e_arm)
            && t_target == e_target
            && t_target != block
            && !body.blocks[t_target].cold
            && t_len + e_len <= 6
        {
            let const_only = |b: Block| {
                body.blocks[b]
                    .insts
                    .iter()
                    .rev()
                    .skip(1)
                    .all(|&i| matches!(body.insts[i], InstData::Iconst { .. } | InstData::Fconst { .. }))
            };
            let bool_diff = is_bool_diff(body, &t_args, &e_args);
            let loads_ok = (t_loads <= 1 && e_loads <= 1) || (t_loads + e_loads <= 2 && bool_diff);
            let allow_any = (t_loads == 0
                && e_loads == 0
                && ((t_len <= 1 && e_len <= 1) || (t_len <= 2 && e_len <= 2 && const_only(tb) && const_only(eb))))
                || (t_len + e_len > 0 && bool_diff);
            if loads_ok && selects_ok(body, cond, &t_args, &e_args, allow_any) {
                *cfg_cache = None;
                emit_select_jump(body, block, [Some(tb), Some(eb)], cond, t_target, &t_args, &e_args);
                sc.consumed[tb.index()] = true;
                sc.consumed[eb.index()] = true;
                clear_block_inline(body, tb);
                clear_block_inline(body, eb);
                any_removed = true;
                changed = true;
                continue;
            }
        }
        if has_chain_cand
            && (chain_arm_plausible(body, &sc.edges_in, entry, tb) || chain_arm_plausible(body, &sc.edges_in, entry, eb))
            && try_flatten_chain(
                module,
                body,
                noalias,
                cfg_cache,
                &sc.edges_in,
                &mut sc.consumed,
                block,
                cond,
                then_dest,
                else_dest,
            )
        {
            any_removed = true;
            changed = true;
            continue;
        }
        if sc.is_cand[tb.index()]
            && !sc.consumed[tb.index()]
            && let Some((c2, m_then, m_else, mid_empty)) = simple_brif_arm(body, &sc.edges_in, &sc.used_elsewhere, tb)
        {
            if same_block_call(body, m_else, else_dest) && (mid_empty || !is_cold_dest(body, m_then) || is_cold_dest(body, else_dest)) {
                *cfg_cache = None;
                emit_short_circuit_brif(body, block, tb, cond, false, c2, false, false, m_then, else_dest);
                sc.consumed[tb.index()] = true;
                clear_block_inline(body, tb);
                any_removed = true;
                changed = true;
                continue;
            }
            if same_block_call(body, m_then, else_dest) && (mid_empty || !is_cold_dest(body, m_else) || is_cold_dest(body, else_dest)) {
                *cfg_cache = None;
                emit_short_circuit_brif(body, block, tb, cond, false, c2, true, false, m_else, else_dest);
                sc.consumed[tb.index()] = true;
                clear_block_inline(body, tb);
                any_removed = true;
                changed = true;
                continue;
            }
        }
        if sc.is_cand[eb.index()]
            && !sc.consumed[eb.index()]
            && let Some((c2, m_then, m_else, mid_empty)) = simple_brif_arm(body, &sc.edges_in, &sc.used_elsewhere, eb)
        {
            if same_block_call(body, m_then, then_dest) && (mid_empty || !is_cold_dest(body, m_else) || is_cold_dest(body, then_dest)) {
                *cfg_cache = None;
                emit_short_circuit_brif(body, block, eb, cond, false, c2, false, true, then_dest, m_else);
                sc.consumed[eb.index()] = true;
                clear_block_inline(body, eb);
                any_removed = true;
                changed = true;
                continue;
            }
            if same_block_call(body, m_else, then_dest) && (mid_empty || !is_cold_dest(body, m_then) || is_cold_dest(body, then_dest)) {
                *cfg_cache = None;
                emit_short_circuit_brif(body, block, eb, cond, true, c2, false, false, m_then, then_dest);
                sc.consumed[eb.index()] = true;
                clear_block_inline(body, eb);
                any_removed = true;
                changed = true;
                continue;
            }
        }
    }
    if any_removed {
        let consumed = &sc.consumed;
        body.layout.retain(|b| !consumed[b.index()]);
    }
    changed
}

fn candidate(body: &Body, block: Block) -> bool {
    let insts = &body.blocks[block].insts;
    let Some((term, rest)) = insts.split_last() else { return false };
    if rest.len() > THREAD_INSTS_MAX {
        return false;
    }
    match body.insts[*term] {
        InstData::Jump { .. } => rest.is_empty(),
        InstData::Brif { .. } | InstData::Switch { .. } => rest.iter().all(|inst| threadable(&body.insts[*inst])),
        _ => false,
    }
}

fn has_forwarders(body: &Body, allow_dup: bool) -> bool {
    let entry = body.entry();
    body.layout.iter().any(|&block| {
        if block == entry || body.blocks[block].catch {
            return false;
        }
        if !allow_dup && body.blocks[block].insts.len() != 1 {
            return false;
        }
        candidate(body, block)
    })
}

fn param_index(body: &Body, block: Block, value: Value) -> Option<usize> {
    match body.values[value].def {
        ValueDef::Param(owner, index) if owner == block => Some(index as usize),
        _ => None,
    }
}

fn values_used_elsewhere_into(body: &Body, blocks: &[Block], used: &mut Vec<bool>, owner: &mut Vec<u32>) {
    used.clear();
    used.resize(body.blocks.len(), false);
    if blocks.is_empty() {
        return;
    }
    let mut any_def = false;
    for &b in blocks {
        let data = &body.blocks[b];
        if !data.params.is_empty() || data.insts.len() > 1 {
            any_def = true;
            break;
        }
    }
    if !any_def {
        return;
    }
    if owner.len() < body.values.len() {
        owner.resize(body.values.len(), u32::MAX);
    }
    let mut def_count = 0usize;
    for &b in blocks {
        let data = &body.blocks[b];
        for &p in &data.params {
            owner[p.index()] = b.0;
            def_count += 1;
        }
        for &inst in &data.insts {
            for &r in body.inst_results(inst) {
                owner[r.index()] = b.0;
                def_count += 1;
            }
        }
    }
    if def_count == 0 {
        return;
    }
    for &block in &body.layout {
        let cur = block.0;
        for &inst in &body.blocks[block].insts {
            body.for_each_arg(inst, |v| {
                let o = owner[v.index()];
                if o != u32::MAX && o != cur {
                    used[o as usize] = true;
                }
            });
        }
    }
    for &b in blocks {
        let data = &body.blocks[b];
        for &p in &data.params {
            owner[p.index()] = u32::MAX;
        }
        for &inst in &data.insts {
            for &r in body.inst_results(inst) {
                owner[r.index()] = u32::MAX;
            }
        }
    }
}

fn local_result(body: &Body, block: Block, value: Value) -> bool {
    match body.values[value].def {
        ValueDef::Result(inst, _) => body.blocks[block].insts.contains(&inst),
        _ => false,
    }
}

fn known_bits_of(body: &Body, value: Value, depth: u32) -> (u128, u128) {
    if depth >= FACT_DEPTH_MAX {
        return (0, 0);
    }
    let ty = body.value_type(value);
    if !ty.is_int() {
        return (0, 0);
    }
    let mask = ty.mask();
    let Some(data) = crate::util::def_data(body, value) else {
        return (0, 0);
    };
    match data {
        InstData::Iconst { imm, .. } => (imm & mask, (!imm) & mask),
        InstData::Binary { op: BinaryOp::Band, args } => {
            let (a1, a0) = known_bits_of(body, args[0], depth + 1);
            let (b1, b0) = known_bits_of(body, args[1], depth + 1);
            ((a1 & b1) & mask, (a0 | b0) & mask)
        }
        InstData::Binary { op: BinaryOp::Bor, args } => {
            let (a1, a0) = known_bits_of(body, args[0], depth + 1);
            let (b1, b0) = known_bits_of(body, args[1], depth + 1);
            ((a1 | b1) & mask, (a0 & b0) & mask)
        }
        InstData::Binary { op: BinaryOp::Bxor, args } => {
            let (a1, a0) = known_bits_of(body, args[0], depth + 1);
            let (b1, b0) = known_bits_of(body, args[1], depth + 1);
            (((a1 & b0) | (a0 & b1)) & mask, ((a1 & b1) | (a0 & b0)) & mask)
        }
        InstData::Binary { op: BinaryOp::Ishl, args } => {
            if let Some(k) = iconst_of(body, args[1]) {
                let bits = ty.bits();
                let shift = ((k & body.value_type(args[1]).mask()) % u128::from(bits)) as u32;
                let (a1, a0) = known_bits_of(body, args[0], depth + 1);
                let low_zeros = if shift == 0 { 0 } else { (1u128 << shift) - 1 };
                ((a1.wrapping_shl(shift)) & mask, (a0.wrapping_shl(shift) | low_zeros) & mask)
            } else {
                (0, 0)
            }
        }
        InstData::Binary { op: BinaryOp::Ushr, args } => {
            if let Some(k) = iconst_of(body, args[1]) {
                let bits = ty.bits();
                let shift = ((k & body.value_type(args[1]).mask()) % u128::from(bits)) as u32;
                let (a1, a0) = known_bits_of(body, args[0], depth + 1);
                let hi_zeros = mask ^ (mask >> shift);
                ((a1 >> shift) & mask, ((a0 >> shift) | hi_zeros) & mask)
            } else {
                (0, 0)
            }
        }
        InstData::Cast { op: CastOp::Zext, arg, .. } => {
            let from = body.value_type(arg);
            if !from.is_int() {
                return (0, 0);
            }
            let (a1, a0) = known_bits_of(body, arg, depth + 1);
            (a1 & from.mask(), (a0 & from.mask()) | (mask ^ from.mask()))
        }
        InstData::Cast {
            op: CastOp::Trunc, arg, ..
        } => {
            let (a1, a0) = known_bits_of(body, arg, depth + 1);
            (a1 & mask, a0 & mask)
        }
        _ => (0, 0),
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Known {
    Const(u128),
    NonZero,
}

fn known_nonzero(
    body: &Body,
    inc: &crate::util::Incoming,
    cfg_slot: Option<&mut Option<crate::cfg::PooledCfg>>,
    value: Value,
    from: Block,
) -> bool {
    let Some(cfg_slot) = cfg_slot else { return false };
    let is_ptr = body.value_type(value) == Type::Ptr;
    if matches!(
        crate::util::def_data(body, value),
        Some(InstData::StackAddr { .. } | InstData::DataAddr { .. } | InstData::FuncAddr { .. })
    ) {
        return true;
    }
    let entry = body.entry();
    let mut block = from;
    for _ in 0..FACT_DEPTH_MAX {
        if is_ptr {
            let insts = &body.blocks[block].insts;
            if insts.len() <= 128 {
                for inst in insts {
                    match body.insts[*inst] {
                        InstData::Load { addr, .. } if addr == value => return true,
                        InstData::Store { args, .. } if args[1] == value => return true,
                        _ => {}
                    }
                }
            }
        }
        let preds = &inc[block];
        if block == entry {
            return false;
        }
        if preds.len() == 1 {
            let pred = preds[0].from;
            if pred == block {
                return false;
            }
            if let Some(term) = body.terminator(pred)
                && let InstData::Brif {
                    cond,
                    then_dest,
                    else_dest,
                } = body.insts[term]
                && cond == value
                && body.block_call(then_dest).block == block
                && body.block_call(else_dest).block != block
            {
                return true;
            }
            block = pred;
            continue;
        }
        let cfg = cfg_slot.get_or_insert_with(|| crate::cfg::borrow_cfg(body));
        match cfg.idom_of(block) {
            Some(up) => block = up,
            None => return false,
        }
    }
    false
}

fn cond_implies(known: IntCC, query: IntCC) -> Option<bool> {
    if known == query {
        return Some(true);
    }
    if known == crate::fold::invert_cond(query) {
        return Some(false);
    }
    match (known, query) {
        (IntCC::Eq, IntCC::Ule | IntCC::Uge | IntCC::Sle | IntCC::Sge) => Some(true),
        (IntCC::Eq, IntCC::Ult | IntCC::Ugt | IntCC::Slt | IntCC::Sgt) => Some(false),
        (IntCC::Ult, IntCC::Ule | IntCC::Ne) => Some(true),
        (IntCC::Ult, IntCC::Ugt | IntCC::Eq) => Some(false),
        (IntCC::Ugt, IntCC::Uge | IntCC::Ne) => Some(true),
        (IntCC::Ugt, IntCC::Ult | IntCC::Eq) => Some(false),
        (IntCC::Slt, IntCC::Sle | IntCC::Ne) => Some(true),
        (IntCC::Slt, IntCC::Sgt | IntCC::Eq) => Some(false),
        (IntCC::Sgt, IntCC::Sge | IntCC::Ne) => Some(true),
        (IntCC::Sgt, IntCC::Slt | IntCC::Eq) => Some(false),
        _ => None,
    }
}

fn edge_known(body: &Body, from: Block, edge_call: BlockCall, block: Block, value: Value) -> Option<Known> {
    let term = body.terminator(from)?;
    match body.insts[term] {
        InstData::Brif {
            cond,
            then_dest,
            else_dest,
        } => {
            let is_then = edge_call == then_dest;
            let is_else = edge_call == else_dest;
            if is_then == is_else {
                return None;
            }
            if value == cond {
                return Some(if is_then { Known::NonZero } else { Known::Const(0) });
            }
            if let Some(InstData::Icmp { cond: fc, args: fargs }) = crate::util::def_data(body, cond) {
                let eff = if is_then { fc } else { crate::fold::invert_cond(fc) };
                if eff == IntCC::Eq {
                    if fargs[0] == value
                        && let Some(k) = iconst_of(body, fargs[1])
                    {
                        return Some(Known::Const(k));
                    }
                    if fargs[1] == value
                        && let Some(k) = iconst_of(body, fargs[0])
                    {
                        return Some(Known::Const(k));
                    }
                } else if eff == IntCC::Ne {
                    if fargs[0] == value && iconst_of(body, fargs[1]) == Some(0) {
                        return Some(Known::NonZero);
                    }
                    if fargs[1] == value && iconst_of(body, fargs[0]) == Some(0) {
                        return Some(Known::NonZero);
                    }
                }
                if let Some(InstData::Icmp { cond: vc, args: vargs }) = crate::util::def_data(body, value) {
                    if vargs == fargs
                        && let Some(res) = cond_implies(eff, vc)
                    {
                        return Some(Known::Const(u128::from(res)));
                    }
                    if vargs[0] == fargs[1]
                        && vargs[1] == fargs[0]
                        && let Some(res) = cond_implies(crate::fold::swap_cond(eff), vc)
                    {
                        return Some(Known::Const(u128::from(res)));
                    }
                }
            }
            None
        }
        InstData::Switch { arg, table } => {
            if value != arg {
                return None;
            }
            let jt = &body.jump_tables[table];
            if body.block_call(jt.default).block == block {
                return None;
            }
            let mut found: Option<u128> = None;
            for &(key, call) in &jt.cases {
                if call == edge_call {
                    if found.is_some() {
                        return None;
                    }
                    found = Some(key);
                }
            }
            found.map(Known::Const)
        }
        _ => None,
    }
}

fn cond_implies_icmp(body: &Body, cond: Value, truth: bool, query: IntCC, lhs: Value, rhs: Value, depth: u32) -> Option<bool> {
    if depth > 4 {
        return None;
    }
    match crate::util::def_data(body, cond)? {
        InstData::Icmp { cond: fc, args: fargs } => {
            let eff = if truth { fc } else { crate::fold::invert_cond(fc) };
            if fargs[0] == lhs && fargs[1] == rhs {
                if let Some(res) = cond_implies(eff, query) {
                    return Some(res);
                }
            } else if fargs[0] == rhs
                && fargs[1] == lhs
                && let Some(res) = cond_implies(crate::fold::swap_cond(eff), query)
            {
                return Some(res);
            }
            if eff == IntCC::Ne && iconst_of(body, fargs[1]) == Some(0) {
                return cond_implies_icmp(body, fargs[0], true, query, lhs, rhs, depth + 1);
            }
            if eff == IntCC::Ne && iconst_of(body, fargs[0]) == Some(0) {
                return cond_implies_icmp(body, fargs[1], true, query, lhs, rhs, depth + 1);
            }
            if eff == IntCC::Eq && iconst_of(body, fargs[1]) == Some(0) {
                return cond_implies_icmp(body, fargs[0], false, query, lhs, rhs, depth + 1);
            }
            if eff == IntCC::Eq && iconst_of(body, fargs[0]) == Some(0) {
                return cond_implies_icmp(body, fargs[1], false, query, lhs, rhs, depth + 1);
            }
            None
        }
        InstData::Binary { op: BinaryOp::Band, args } if truth => cond_implies_icmp(body, args[0], true, query, lhs, rhs, depth + 1)
            .or_else(|| cond_implies_icmp(body, args[1], true, query, lhs, rhs, depth + 1)),
        InstData::Binary { op: BinaryOp::Bor, args } if !truth => cond_implies_icmp(body, args[0], false, query, lhs, rhs, depth + 1)
            .or_else(|| cond_implies_icmp(body, args[1], false, query, lhs, rhs, depth + 1)),
        InstData::Binary { op: BinaryOp::Bxor, args } => {
            if iconst_of(body, args[1]) == Some(1) {
                cond_implies_icmp(body, args[0], !truth, query, lhs, rhs, depth + 1)
            } else if iconst_of(body, args[0]) == Some(1) {
                cond_implies_icmp(body, args[1], !truth, query, lhs, rhs, depth + 1)
            } else {
                None
            }
        }
        InstData::Cast {
            op: CastOp::Zext | CastOp::Trunc,
            arg,
            ..
        } => cond_implies_icmp(body, arg, truth, query, lhs, rhs, depth + 1),
        _ => None,
    }
}

fn edge_known_icmp(
    body: &Body,
    inc: &crate::util::Incoming,
    mut from: Block,
    mut edge_call: BlockCall,
    query: IntCC,
    mut lhs: Value,
    mut rhs: Value,
) -> Option<bool> {
    let entry = body.entry();
    for _ in 0..4 {
        if let Some(term) = body.terminator(from)
            && let InstData::Brif {
                cond,
                then_dest,
                else_dest,
            } = body.insts[term]
        {
            let is_then = edge_call == then_dest;
            let is_else = edge_call == else_dest;
            if is_then != is_else
                && let Some(res) = cond_implies_icmp(body, cond, is_then, query, lhs, rhs, 0)
            {
                return Some(res);
            }
        }
        if from == entry || body.blocks[from].catch {
            break;
        }
        let preds = &inc[from];
        if preds.len() != 1 {
            break;
        }
        let pe = preds[0];
        if pe.from == from || pe.invoke {
            break;
        }
        let pargs = body.block_call_args(pe.call);
        if let Some(idx) = param_index(body, from, lhs) {
            lhs = pargs[idx];
        } else if local_result(body, from, lhs) {
            break;
        }
        if let Some(idx) = param_index(body, from, rhs) {
            rhs = pargs[idx];
        } else if local_result(body, from, rhs) {
            break;
        }
        if lhs == rhs {
            return cond_implies(IntCC::Eq, query);
        }
        from = pe.from;
        edge_call = pe.call;
    }
    None
}

#[allow(clippy::too_many_arguments)]
fn incoming(
    body: &Body,
    inc: &crate::util::Incoming,
    mut cfg: Option<&mut Option<crate::cfg::PooledCfg>>,
    block: Block,
    value: Value,
    edge_args: &[Value],
    edge: &crate::util::Edge,
    depth: u32,
    need_nonzero: bool,
) -> Option<Known> {
    if depth > FACT_DEPTH_MAX {
        return None;
    }
    let from_edge = match param_index(body, block, value) {
        Some(index) => Some(edge_args[index]),
        None if !local_result(body, block, value) => Some(value),
        None => None,
    };
    if let Some(value) = from_edge {
        if let Some(imm) = iconst_of(body, value) {
            return Some(Known::Const(imm));
        }
        if let Some(k) = edge_known(body, edge.from, edge.call, block, value) {
            return Some(k);
        }
        if need_nonzero && body.value_type(value).is_int() && known_nonzero(body, inc, cfg.as_deref_mut(), value, edge.from) {
            return Some(Known::NonZero);
        }
        return None;
    }
    match crate::util::def_data(body, value)? {
        InstData::Icmp { cond, args } => {
            let map_arg = |v: Value| -> Option<Value> {
                match param_index(body, block, v) {
                    Some(index) => Some(edge_args[index]),
                    None if !local_result(body, block, v) => Some(v),
                    None => None,
                }
            };
            if let (Some(ea), Some(eb)) = (map_arg(args[0]), map_arg(args[1])) {
                if ea == eb
                    && let Some(res) = cond_implies(IntCC::Eq, cond)
                {
                    return Some(Known::Const(u128::from(res)));
                }
                if let Some(res) = edge_known_icmp(body, inc, edge.from, edge.call, cond, ea, eb) {
                    return Some(Known::Const(u128::from(res)));
                }
            }
            let eq_ne = matches!(cond, IntCC::Eq | IntCC::Ne);
            let a = incoming(body, inc, cfg.as_deref_mut(), block, args[0], edge_args, edge, depth + 1, eq_ne);
            let b = match a {
                Some(_) => incoming(body, inc, cfg.as_deref_mut(), block, args[1], edge_args, edge, depth + 1, eq_ne),
                None => param_index(body, block, args[1])
                    .and_then(|index| iconst_of(body, edge_args[index]))
                    .map(Known::Const),
            };
            let ty = body.value_type(args[0]);
            let constant = |known: Option<Known>| match known {
                Some(Known::Const(k)) => Some(k),
                _ => None,
            };
            let (ka, kb) = match (constant(a), constant(b)) {
                (Some(k), None) if armed(Canary::OptThreadExtremeIgnoresOrder) => (None, Some(k)),
                pair => pair,
            };
            if let Some(r) = crate::fold::icmp_extreme(ty, cond, ka, kb) {
                return Some(Known::Const(u128::from(r)));
            }
            match (a?, b?, cond) {
                (Known::NonZero, Known::Const(0), IntCC::Eq) | (Known::Const(0), Known::NonZero, IntCC::Eq) => Some(Known::Const(0)),
                (Known::NonZero, Known::Const(0), IntCC::Ne) | (Known::Const(0), Known::NonZero, IntCC::Ne) => Some(Known::Const(1)),
                _ => None,
            }
        }
        InstData::Select { args } => match incoming(body, inc, cfg.as_deref_mut(), block, args[0], edge_args, edge, depth + 1, true) {
            Some(Known::Const(0)) => incoming(
                body,
                inc,
                cfg.as_deref_mut(),
                block,
                args[2],
                edge_args,
                edge,
                depth + 1,
                need_nonzero,
            ),
            Some(Known::Const(_)) | Some(Known::NonZero) => incoming(
                body,
                inc,
                cfg.as_deref_mut(),
                block,
                args[1],
                edge_args,
                edge,
                depth + 1,
                need_nonzero,
            ),
            None => {
                let t = incoming(
                    body,
                    inc,
                    cfg.as_deref_mut(),
                    block,
                    args[1],
                    edge_args,
                    edge,
                    depth + 1,
                    need_nonzero,
                )?;
                let f = incoming(
                    body,
                    inc,
                    cfg.as_deref_mut(),
                    block,
                    args[2],
                    edge_args,
                    edge,
                    depth + 1,
                    need_nonzero,
                )?;
                if t == f { Some(t) } else { None }
            }
        },
        InstData::Cast { op, to, arg } => {
            let from_ty = body.value_type(arg);
            let nz = need_nonzero && matches!(op, CastOp::Zext | CastOp::Sext);
            if let Some(inner) = incoming(body, inc, cfg.as_deref_mut(), block, arg, edge_args, edge, depth + 1, nz) {
                return match (op, inner) {
                    (CastOp::Zext, Known::Const(v)) => Some(Known::Const(v & to.mask())),
                    (CastOp::Sext, Known::Const(v)) => Some(Known::Const(from_ty.sign_extend(v) as u128 & to.mask())),
                    (CastOp::Trunc, Known::Const(v)) => Some(Known::Const(v & to.mask())),
                    (CastOp::Bitcast, Known::Const(v)) if from_ty.is_int() && to.is_int() => Some(Known::Const(v & to.mask())),
                    (CastOp::Zext | CastOp::Sext, Known::NonZero) => Some(Known::NonZero),
                    _ => None,
                };
            }
            if op == CastOp::Trunc && from_ty.is_int() && to.is_int() {
                let edge_val = match param_index(body, block, arg) {
                    Some(index) => Some(edge_args[index]),
                    None if !local_result(body, block, arg) => Some(arg),
                    None => None,
                };
                if let Some(ev) = edge_val {
                    let (ones, zeros) = known_bits_of(body, ev, 0);
                    let tmask = to.mask();
                    if ((ones | zeros) & tmask) == tmask {
                        return Some(Known::Const(ones & tmask));
                    }
                }
            }
            None
        }
        InstData::Binary { op, args } => {
            let nz = need_nonzero && op == BinaryOp::Bor;
            let a = incoming(body, inc, cfg.as_deref_mut(), block, args[0], edge_args, edge, depth + 1, nz)?;
            let b = incoming(body, inc, cfg.as_deref_mut(), block, args[1], edge_args, edge, depth + 1, nz)?;
            match (a, b) {
                (Known::Const(x), Known::Const(y)) => {
                    crate::fold::eval_binary(body.value_type(args[0]), body.value_type(args[1]), op, x, y).map(Known::Const)
                }
                (Known::NonZero, _) | (_, Known::NonZero) if op == BinaryOp::Bor => Some(Known::NonZero),
                _ => None,
            }
        }
        InstData::Unary { op, arg } => match incoming(body, inc, cfg, block, arg, edge_args, edge, depth + 1, false)? {
            Known::Const(x) => crate::fold::eval_unary(body.value_type(value), op, x).map(Known::Const),
            Known::NonZero => None,
        },
        _ => None,
    }
}

#[derive(Clone, Copy)]
struct Decision {
    block: Block,
    call: BlockCall,
    target: BlockCall,
}

fn thread_mode(
    body: &mut Body,
    repair: bool,
    allow_dup: bool,
    demoted_any: &mut bool,
    sc: &mut CfgOptScratch,
    cfg_cache: &mut Option<crate::cfg::PooledCfg>,
    incoming_valid: &mut bool,
) -> bool {
    if !*incoming_valid {
        sc.incoming.rebuild(body);
        *incoming_valid = true;
    }
    let entry = body.entry();
    sc.decisions.clear();
    for &block in &body.layout {
        if block == entry || body.blocks[block].catch {
            continue;
        }
        if !candidate(body, block) {
            continue;
        }
        let insts = &body.blocks[block].insts;
        let Some((term, rest)) = insts.split_last() else { continue };
        let only_terminator = rest.is_empty();
        if !allow_dup && !only_terminator {
            continue;
        }
        if rest.iter().any(|inst| !threadable(&body.insts[*inst])) {
            continue;
        }
        let data = body.insts[*term];
        for edge in &sc.incoming[block] {
            if edge.invoke || edge.from == block || sc.decisions.len() >= THREAD_COPIES_MAX {
                continue;
            }
            let edge_args = body.block_call_args(edge.call);
            let target = match data {
                InstData::Jump { dest } if only_terminator => Some(dest),
                InstData::Brif {
                    cond,
                    then_dest,
                    else_dest,
                } => {
                    let cfg_arg = if repair { Some(&mut *cfg_cache) } else { None };
                    match incoming(body, &sc.incoming, cfg_arg, block, cond, edge_args, edge, 0, true) {
                        Some(Known::Const(imm)) => Some(if (imm != 0) != armed(Canary::OptThread) {
                            then_dest
                        } else {
                            else_dest
                        }),
                        Some(Known::NonZero) => Some(if armed(Canary::OptThread) { else_dest } else { then_dest }),
                        None => None,
                    }
                }
                InstData::Switch { arg, table } => match incoming(body, &sc.incoming, None, block, arg, edge_args, edge, 0, false) {
                    Some(Known::Const(key)) => {
                        let jt = &body.jump_tables[table];
                        Some(match jt.cases.binary_search_by_key(&key, |case| case.0) {
                            Ok(index) => jt.cases[index].1,
                            Err(_) => jt.default,
                        })
                    }
                    _ => None,
                },
                _ => None,
            };
            let Some(target) = target else { continue };
            if body.block_call(target).block == block {
                continue;
            }
            sc.decisions.push(Decision {
                block,
                call: edge.call,
                target,
            });
        }
    }
    if sc.decisions.is_empty() {
        return false;
    }
    sc.threaded.clear();
    sc.threaded.extend(sc.decisions.iter().map(|decision| decision.block));
    sc.threaded.sort_unstable();
    sc.threaded.dedup();
    values_used_elsewhere_into(body, &sc.threaded, &mut sc.used_elsewhere, &mut sc.val_owner);
    sc.decisions.retain(|decision| {
        let block = decision.block;
        let insts = &body.blocks[block].insts;
        let jump_only = insts.len() == 1 && matches!(body.insts[insts[0]], InstData::Jump { .. });
        !sc.used_elsewhere[block.index()] || (repair && !jump_only)
    });
    let has_non_escaping = sc.decisions.iter().any(|decision| !sc.used_elsewhere[decision.block.index()]);
    let demote_block = if has_non_escaping {
        sc.decisions.retain(|decision| !sc.used_elsewhere[decision.block.index()]);
        None
    } else if let Some(first) = sc
        .decisions
        .iter()
        .find(|decision| sc.used_elsewhere[decision.block.index()])
        .map(|decision| decision.block)
    {
        sc.decisions.retain(|decision| decision.block == first);
        Some(first)
    } else {
        None
    };
    sc.mutated_calls.clear();
    sc.mutated_calls.resize(body.block_calls.len(), false);
    sc.read_targets.clear();
    sc.read_targets.resize(body.block_calls.len(), false);
    sc.decisions.retain(|decision| {
        let call = decision.call.index();
        let target = decision.target.index();
        if call == target || sc.mutated_calls[call] || sc.mutated_calls[target] || sc.read_targets[call] {
            return false;
        }
        sc.mutated_calls[call] = true;
        sc.read_targets[target] = true;
        true
    });
    let changed = !sc.decisions.is_empty();
    sc.demote_slots.clear();
    let demoted_blk = if let Some(dblock) = demote_block
        && changed
    {
        demote_into(body, dblock, sc);
        Some(dblock)
    } else {
        None
    };
    sc.orig_insts.clear();
    sc.orig_ranges.clear();
    for di in 0..sc.decisions.len() {
        let block = sc.decisions[di].block;
        let start = sc.orig_insts.len();
        sc.orig_insts.extend_from_slice(&body.blocks[block].insts);
        sc.orig_ranges.push((start, sc.orig_insts.len()));
    }
    for di in 0..sc.decisions.len() {
        let decision = sc.decisions[di];
        let (s, e) = sc.orig_ranges[di];
        let slots: &[(Value, StackSlot)] = if demoted_blk == Some(decision.block) {
            &sc.demote_slots
        } else {
            &[]
        };
        apply_with_scratch(
            body,
            &decision,
            &sc.orig_insts[s..e],
            slots,
            &mut sc.apply_edge_args,
            &mut sc.apply_target_args,
            &mut sc.apply_map,
            &mut sc.apply_types,
            &mut sc.apply_mapped,
            &mut sc.apply_params,
        );
    }
    *demoted_any |= demoted_blk.is_some();
    changed
}

fn threadable(data: &InstData) -> bool {
    crate::util::is_pure(data) || matches!(data, InstData::Load { flags, .. } if !flags.volatile)
}

fn demote_into(body: &mut Body, block: Block, sc: &mut CfgOptScratch) {
    let nv = body.values.len();
    if sc.demote_local_stamp.len() < nv {
        sc.demote_local_stamp.resize(nv, 0);
        sc.demote_esc_stamp.resize(nv, 0);
        sc.demote_slot_of.resize(nv, u32::MAX);
    }
    sc.demote_epoch = sc.demote_epoch.wrapping_add(1);
    if sc.demote_epoch == 0 {
        sc.demote_local_stamp.fill(0);
        sc.demote_esc_stamp.fill(0);
        sc.demote_epoch = 1;
    }
    let epoch = sc.demote_epoch;
    for &p in &body.blocks[block].params {
        sc.demote_local_stamp[p.index()] = epoch;
    }
    for inst in &body.blocks[block].insts {
        for &r in body.inst_results(*inst) {
            sc.demote_local_stamp[r.index()] = epoch;
        }
    }
    sc.demote_escaping.clear();
    for other in &body.layout {
        if *other == block {
            continue;
        }
        for inst in &body.blocks[*other].insts {
            body.for_each_arg(*inst, |value| {
                let vi = value.index();
                if vi < nv && sc.demote_local_stamp[vi] == epoch && sc.demote_esc_stamp[vi] != epoch {
                    sc.demote_esc_stamp[vi] = epoch;
                    sc.demote_escaping.push(value);
                }
            });
        }
    }
    sc.demote_slots.clear();
    if sc.demote_escaping.is_empty() {
        return;
    }
    let term = body.blocks[block].insts.pop().expect("block has a terminator");
    for ei in 0..sc.demote_escaping.len() {
        let value = sc.demote_escaping[ei];
        let ty = body.value_type(value);
        let slot = body.make_slot(ty.bytes(), ty.bytes());
        let addr = body.append_inst(block, InstData::StackAddr { slot, offset: 0 }, &[nanorust_ir::Type::Ptr]);
        let addr = body.inst_results(addr)[0];
        body.append_inst(
            block,
            InstData::Store {
                flags: nanorust_ir::MemFlags::aligned(ty.bytes()),
                offset: 0,
                args: [value, addr],
            },
            &[],
        );
        sc.demote_slot_of[value.index()] = slot.0;
        sc.demote_slots.push((value, slot));
    }
    body.blocks[block].insts.push(term);
    sc.demote_layout.clear();
    sc.demote_layout.extend_from_slice(&body.layout);
    for li in 0..sc.demote_layout.len() {
        let other = sc.demote_layout[li];
        if other == block {
            continue;
        }
        let mut touches = false;
        'check_blk: for &inst in &body.blocks[other].insts {
            body.for_each_arg(inst, |value| {
                let vi = value.index();
                if vi < nv && sc.demote_esc_stamp[vi] == epoch {
                    touches = true;
                }
            });
            if touches {
                break 'check_blk;
            }
        }
        if !touches {
            continue;
        }
        let mut insts = std::mem::take(&mut body.blocks[other].insts);
        sc.demote_out.clear();
        sc.demote_out.reserve(insts.len());
        for &inst in &insts {
            sc.demote_used.clear();
            body.for_each_arg(inst, |value| {
                let vi = value.index();
                if vi < nv && sc.demote_esc_stamp[vi] == epoch && !sc.demote_used.contains(&value) {
                    sc.demote_used.push(value);
                }
            });
            sc.demote_map.clear();
            for ui in 0..sc.demote_used.len() {
                let value = sc.demote_used[ui];
                let ty = body.value_type(value);
                let slot = StackSlot(sc.demote_slot_of[value.index()]);
                let addr = body.make_inst(
                    InstData::StackAddr {
                        slot: nanorust_ir::StackSlot(slot.0),
                        offset: 0,
                    },
                    &[nanorust_ir::Type::Ptr],
                );
                sc.demote_out.push(addr);
                let addr = body.inst_results(addr)[0];
                let load = body.make_inst(
                    InstData::Load {
                        ty,
                        flags: nanorust_ir::MemFlags::aligned(ty.bytes()),
                        offset: 0,
                        addr,
                    },
                    &[ty],
                );
                sc.demote_out.push(load);
                sc.demote_map.push((value, body.inst_results(load)[0]));
            }
            if !sc.demote_map.is_empty() {
                let map_slice = sc.demote_map.as_slice();
                let lookup = |v: Value| -> Value {
                    for &(from, to) in map_slice {
                        if v == from {
                            return to;
                        }
                    }
                    v
                };
                let mut data = body.insts[inst];
                Body::map_direct_args(&mut data, lookup);
                body.insts[inst] = data;
                let list_range = match data {
                    InstData::Call { args, .. }
                    | InstData::TailCall { args, .. }
                    | InstData::Invoke { args, .. }
                    | InstData::Return { args }
                    | InstData::Arm { args, .. }
                    | InstData::X86 { args, .. }
                    | InstData::Kernel { args, .. } => Some(args.range()),
                    _ => None,
                };
                if let Some(range) = list_range {
                    for slot in &mut body.pool[range] {
                        *slot = lookup(*slot);
                    }
                }
                if data.is_terminator() {
                    sc.demote_calls.clear();
                    crate::cfg::for_each_successor(body, inst, |c| sc.demote_calls.push(c));
                    for &call in &sc.demote_calls {
                        let range = body.block_calls[call].args.range();
                        for slot in &mut body.pool[range] {
                            *slot = lookup(*slot);
                        }
                    }
                }
            }
            sc.demote_out.push(inst);
        }
        insts.clear();
        insts.extend_from_slice(&sc.demote_out);
        body.blocks[other].insts = insts;
    }
}

#[allow(clippy::too_many_arguments)]
fn apply_with_scratch(
    body: &mut Body,
    decision: &Decision,
    insts: &[nanorust_ir::Inst],
    slots: &[(Value, StackSlot)],
    edge_args: &mut Vec<Value>,
    args: &mut Vec<Value>,
    map: &mut Vec<(Value, Value)>,
    types: &mut Vec<Type>,
    mapped: &mut Vec<Value>,
    params_buf: &mut Vec<Value>,
) {
    let block = decision.block;
    edge_args.clear();
    edge_args.extend_from_slice(body.block_call_args(decision.call));
    let target = body.block_call(decision.target);
    args.clear();
    args.extend_from_slice(body.list(target.args));
    let rest = &insts[..insts.len() - 1];
    let needs_copy = args.iter().any(|value| local_result(body, block, *value)) || !slots.is_empty();
    if !needs_copy {
        mapped.clear();
        let block_params = &body.blocks[block].params;
        for &arg in args.iter() {
            let replaced = block_params.iter().position(|&p| p == arg).map_or(arg, |pos| edge_args[pos]);
            mapped.push(replaced);
        }
        set_call(body, decision.call, target.block, mapped);
        return;
    }
    let copy = body.make_block();
    body.blocks[copy].cold = body.blocks[block].cold;
    map.clear();
    params_buf.clear();
    params_buf.extend_from_slice(&body.blocks[block].params);
    for (&param, &arg) in params_buf.iter().zip(edge_args.iter()) {
        map.push((param, arg));
    }
    for &inst in rest {
        let mut data = body.insts[inst];
        Body::map_direct_args(&mut data, |value| {
            map.iter().find(|(from, _)| *from == value).map_or(value, |(_, to)| *to)
        });
        types.clear();
        for &value in body.inst_results(inst) {
            types.push(body.value_type(value));
        }
        let fresh = body.append_inst(copy, data, types);
        let rlen = body.inst_results(inst).len();
        for ri in 0..rlen {
            let old = body.inst_results(inst)[ri];
            let new = body.inst_results(fresh)[ri];
            map.push((old, new));
        }
    }
    mapped.clear();
    for &value in args.iter() {
        mapped.push(map.iter().find(|(from, _)| *from == value).map_or(value, |(_, to)| *to));
    }
    let dest = body.make_block_call(target.block, mapped);
    body.append_inst(copy, InstData::Jump { dest }, &[]);
    set_call(body, decision.call, copy, &[]);
    let at = body
        .layout
        .iter()
        .position(|candidate| *candidate == block)
        .expect("threaded block placed");
    body.layout.insert(at, copy);
}

fn merge(body: &mut Body, sc: &mut CfgOptScratch, edges_valid: &mut bool) -> bool {
    if body.layout.len() <= 1 {
        return false;
    }
    if !*edges_valid {
        fill_edge_counts(body, &mut sc.edges_in);
        *edges_valid = true;
    }
    let entry = body.entry();
    let has_mergeable = body.layout.iter().any(|&block| {
        body.terminator(block).is_some_and(|term| {
            if let InstData::Jump { dest } = body.insts[term] {
                let next = body.block_calls[dest].block;
                next != block && next != entry && sc.edges_in[next.index()] == 1 && !body.blocks[next].catch
            } else {
                false
            }
        })
    });
    if !has_mergeable {
        return false;
    }
    let mut repl = crate::util::borrow_repl(body);
    let mut changed = false;
    sc.consumed.clear();
    sc.consumed.resize(body.blocks.len(), false);
    sc.layout_buf.clear();
    sc.layout_buf.extend_from_slice(&body.layout);
    for i in 0..sc.layout_buf.len() {
        let block = sc.layout_buf[i];
        if sc.consumed[block.index()] {
            continue;
        }
        while let Some(term) = body.terminator(block) {
            let InstData::Jump { dest } = body.insts[term] else { break };
            let next = body.block_calls[dest].block;
            if next == block || next == entry || sc.edges_in[next.index()] != 1 || body.blocks[next].catch {
                break;
            }
            let params: Vec<Value> = std::mem::take(&mut body.blocks[next].params);
            sc.fp_args.clear();
            sc.fp_args.extend_from_slice(body.block_call_args(dest));
            if armed(Canary::OptCfg)
                && sc.fp_args.len() >= 2
                && body.value_type(sc.fp_args[0]) == body.value_type(sc.fp_args[sc.fp_args.len() - 1])
            {
                let last = sc.fp_args[sc.fp_args.len() - 1];
                sc.fp_args[0] = last;
            }
            for (param, &arg) in params.into_iter().zip(sc.fp_args.iter()) {
                repl.set(param, arg);
                body.values[param].def = ValueDef::Unused;
            }
            body.blocks[block].insts.pop();
            let moved = std::mem::take(&mut body.blocks[next].insts);
            body.blocks[block].insts.extend(moved);
            sc.consumed[next.index()] = true;
            sc.edges_in[next.index()] = 0;
            changed = true;
        }
    }
    if changed {
        let consumed = &sc.consumed;
        body.layout.retain(|b| !consumed[b.index()]);
        repl.apply(body);
    }
    changed
}

fn fill_edge_counts(body: &Body, counts: &mut Vec<usize>) {
    counts.clear();
    counts.resize(body.blocks.len(), 0);
    for block in &body.layout {
        let Some(term) = body.terminator(*block) else { continue };
        crate::cfg::for_each_successor(body, term, |call| {
            counts[body.block_calls[call].block.index()] += 1;
        });
    }
}

fn forward_params(body: &mut Body, sc: &mut CfgOptScratch, incoming_valid: &mut bool) -> bool {
    let entry = body.entry();
    let has_non_entry_params = body
        .layout
        .iter()
        .any(|&block| block != entry && !body.blocks[block].params.is_empty());
    if !has_non_entry_params {
        return false;
    }
    if !*incoming_valid {
        sc.incoming.rebuild(body);
        *incoming_valid = true;
    }
    let mut repl = crate::util::borrow_repl(body);
    let mut changed = false;
    sc.layout_buf.clear();
    sc.layout_buf.extend_from_slice(&body.layout);
    for i in 0..sc.layout_buf.len() {
        let block = sc.layout_buf[i];
        let edges = &sc.incoming[block];
        if block == entry || edges.is_empty() || edges.iter().any(|edge| edge.cleanup) || body.blocks[block].params.is_empty() {
            continue;
        }
        sc.fp_params.clear();
        sc.fp_params.extend_from_slice(&body.blocks[block].params);
        sc.fp_keep = DenseBitSet::new_filled(sc.fp_params.len());
        for (index, &param) in sc.fp_params.iter().enumerate() {
            let mut unique: Option<Value> = None;
            let mut single = true;
            for edge in edges {
                let arg = repl.get(body.block_call_args(edge.call)[index]);
                if arg == param {
                    continue;
                }
                match unique {
                    None => unique = Some(arg),
                    Some(value) if value == arg => {}
                    Some(_) => {
                        single = false;
                        break;
                    }
                }
            }
            if let (true, Some(value)) = (single, unique) {
                repl.set(param, value);
                sc.fp_keep.remove(index);
            }
        }
        if sc.fp_params.len() <= DEDUP_PARAMS_MAX {
            for later in 0..sc.fp_params.len() {
                if !sc.fp_keep.contains(later) {
                    continue;
                }
                for earlier in 0..later {
                    if !sc.fp_keep.contains(earlier) || body.value_type(sc.fp_params[earlier]) != body.value_type(sc.fp_params[later]) {
                        continue;
                    }
                    let pair = [sc.fp_params[earlier], sc.fp_params[later]];
                    let same = edges.iter().all(|edge| {
                        let args = body.block_call_args(edge.call);
                        let first = repl.get(args[earlier]);
                        let second = repl.get(args[later]);
                        first == second || (pair.contains(&first) && pair.contains(&second))
                    });
                    if same {
                        repl.set(sc.fp_params[later], sc.fp_params[earlier]);
                        sc.fp_keep.remove(later);
                        break;
                    }
                }
            }
        }
        if sc.fp_keep.count() == sc.fp_params.len() {
            continue;
        }
        changed = true;
        for edge in edges {
            sc.fp_args.clear();
            for (index, &value) in body.block_call_args(edge.call).iter().enumerate() {
                if sc.fp_keep.contains(index) {
                    sc.fp_args.push(value);
                }
            }
            let list = body.make_list(&sc.fp_args);
            body.block_calls[edge.call].args = list;
        }
        crate::util::remove_params(body, block, &sc.fp_keep);
    }
    if changed {
        repl.apply(body);
    }
    changed
}

struct ConstSinkScratch {
    val_lca: IndexVec<Value, Block>,
    in_loop: DenseBitSet<Block>,
    work: Vec<Block>,
    moves: Vec<(Block, nanorust_ir::Inst)>,
    keep: Vec<nanorust_ir::Inst>,
}

impl ConstSinkScratch {
    const fn new() -> Self {
        Self {
            val_lca: IndexVec::new(),
            in_loop: DenseBitSet::new(),
            work: Vec::new(),
            moves: Vec::new(),
            keep: Vec::new(),
        }
    }
}

thread_local! {
    static CONST_SINK_SCRATCH: std::cell::RefCell<ConstSinkScratch> = const { std::cell::RefCell::new(ConstSinkScratch::new()) };
}

fn mark_loop_blocks(body: &Body, cfg: &Cfg, in_loop: &mut DenseBitSet<Block>, work: &mut Vec<Block>, blocks: usize) {
    in_loop.clear_to(blocks);
    work.clear();
    for &b in &cfg.rpo {
        let bo = cfg.order[b];
        if let Some(term) = body.terminator(b) {
            crate::cfg::for_each_successor(body, term, |call| {
                let target = body.block_calls[call].block;
                if cfg.reachable(target) && cfg.order[target] <= bo {
                    in_loop.insert(target);
                    if in_loop.insert(b) {
                        work.push(b);
                    }
                    while let Some(cur) = work.pop() {
                        if cur == target {
                            continue;
                        }
                        for &pred in cfg.preds(cur) {
                            if cfg.reachable(pred) && cfg.order[pred] >= cfg.order[target] && in_loop.insert(pred) {
                                work.push(pred);
                            }
                        }
                    }
                }
            });
        }
    }
}

fn dom_lca(cfg: &Cfg, mut a: Block, mut b: Block) -> Block {
    while a != b {
        if cfg.order[a] > cfg.order[b] {
            a = cfg.idom_of(a).unwrap_or(a);
        } else {
            b = cfg.idom_of(b).unwrap_or(b);
        }
    }
    a
}

pub fn sink_constants(body: &mut Body) -> bool {
    if body.layout.len() <= 1 {
        return false;
    }
    let entry = body.entry();
    let has_entry_const = body.blocks[entry]
        .insts
        .iter()
        .any(|inst| matches!(body.insts[*inst], InstData::Iconst { .. } | InstData::Fconst { .. }));
    if !has_entry_const {
        return false;
    }
    let cfg = crate::cfg::borrow_cfg(body);
    CONST_SINK_SCRATCH.with(|cell| {
        let mut guard = cell.borrow_mut();
        let sc = &mut *guard;
        let nb = body.blocks.len();
        let nv = body.values.len();
        sc.val_lca.clear();
        sc.val_lca.resize(nv, NO_BLOCK);
        mark_loop_blocks(body, &cfg, &mut sc.in_loop, &mut sc.work, nb);
        for &b in &cfg.rpo {
            for &inst in &body.blocks[b].insts {
                body.for_each_arg(inst, |v| {
                    let cur = sc.val_lca[v];
                    sc.val_lca[v] = if cur == NO_BLOCK {
                        b
                    } else if cur == b {
                        cur
                    } else {
                        dom_lca(&cfg, cur, b)
                    };
                });
            }
        }
        sc.moves.clear();
        sc.keep.clear();
        let entry_insts = std::mem::take(&mut body.blocks[entry].insts);
        for inst in entry_insts {
            if matches!(body.insts[inst], InstData::Iconst { .. } | InstData::Fconst { .. }) {
                let res = body.inst_results(inst)[0];
                let lca = sc.val_lca[res];
                if lca != NO_BLOCK && lca != entry {
                    let mut target = lca;
                    while target != entry && (sc.in_loop.contains(target) || body.blocks[target].catch) {
                        target = cfg.idom_of(target).unwrap_or(entry);
                    }
                    if target != entry {
                        sc.moves.push((target, inst));
                        continue;
                    }
                }
            }
            sc.keep.push(inst);
        }
        body.blocks[entry].insts = std::mem::take(&mut sc.keep);
        if sc.moves.is_empty() {
            return false;
        }
        let mut i = sc.moves.len();
        while i > 0 {
            i -= 1;
            let (target, inst) = sc.moves[i];
            body.blocks[target].insts.insert(0, inst);
        }
        true
    })
}

struct CmpSinkScratch {
    def_block: IndexVec<Value, Block>,
    kept: DenseBitSet<Value>,
    in_loop: DenseBitSet<Block>,
    work: Vec<Block>,
    sinks: Vec<(Value, Block)>,
}

impl CmpSinkScratch {
    const fn new() -> Self {
        Self {
            def_block: IndexVec::new(),
            kept: DenseBitSet::new(),
            in_loop: DenseBitSet::new(),
            work: Vec::new(),
            sinks: Vec::new(),
        }
    }
}

thread_local! {
    static CMP_SINK_SCRATCH: std::cell::RefCell<CmpSinkScratch> = const { std::cell::RefCell::new(CmpSinkScratch::new()) };
}

pub fn sink_compares(body: &mut Body) -> bool {
    if body.layout.len() <= 1 {
        return false;
    }
    let cfg = crate::cfg::borrow_cfg(body);
    CMP_SINK_SCRATCH.with(|cell| {
        let mut guard = cell.borrow_mut();
        let sc = &mut *guard;
        let nv = body.values.len();
        sc.def_block.clear();
        sc.def_block.resize(nv, NO_BLOCK);
        let mut any = false;
        for &b in &cfg.rpo {
            for &inst in &body.blocks[b].insts {
                if let InstData::Icmp { args, .. } = body.insts[inst]
                    && body.value_type(args[0]).is_int()
                    && body.value_type(args[0]) != Type::I128
                {
                    sc.def_block[body.inst_results(inst)[0]] = b;
                    any = true;
                }
            }
        }
        if !any {
            return false;
        }
        mark_loop_blocks(body, &cfg, &mut sc.in_loop, &mut sc.work, body.blocks.len());
        sc.kept.clear_to(nv);
        sc.sinks.clear();
        for &b in &body.layout {
            let stays = !cfg.reachable(b) || sc.in_loop.contains(b) || body.blocks[b].catch;
            for &inst in &body.blocks[b].insts {
                body.for_each_arg(inst, |value| {
                    let def = sc.def_block[value];
                    if def == NO_BLOCK {
                        return;
                    }
                    if def == b || stays {
                        sc.kept.insert(value);
                    } else if sc.sinks.last() != Some(&(value, b)) {
                        sc.sinks.push((value, b));
                    }
                });
            }
        }
        if sc.sinks.is_empty() {
            return false;
        }
        sc.sinks.sort_unstable();
        sc.sinks.dedup();
        let after_use = armed(Canary::OptSinkCompareAfterUse);
        let mut repl = Repl::new(body);
        for &(value, block) in &sc.sinks {
            let ValueDef::Result(def, _) = body.values[value].def else {
                continue;
            };
            let Some(first) = body.blocks[block].insts.iter().position(|&inst| {
                let mut uses = false;
                body.for_each_arg(inst, |arg| uses |= arg == value);
                uses
            }) else {
                continue;
            };
            let position = if after_use { first + 1 } else { first };
            let copy = body.make_inst(body.insts[def], &[body.value_type(value)]);
            body.blocks[block].insts.insert(position, copy);
            repl.set(value, body.inst_results(copy)[0]);
            for at in first..body.blocks[block].insts.len() {
                let inst = body.blocks[block].insts[at];
                if inst != copy {
                    repl.rewrite_inst(body, inst);
                }
            }
            repl.unset(value);
        }
        for index in 0..sc.sinks.len() {
            let value = sc.sinks[index].0;
            if sc.kept.contains(value) || (index > 0 && sc.sinks[index - 1].0 == value) {
                continue;
            }
            if let ValueDef::Result(def, _) = body.values[value].def {
                let home = sc.def_block[value];
                body.blocks[home].insts.retain(|&inst| inst != def);
            }
        }
        true
    })
}

fn switchable_int_ty(ty: Type) -> bool {
    matches!(ty, Type::I8 | Type::I16 | Type::I32 | Type::I64)
}

fn extract_eq_const_cmp(body: &Body, cond: Value, want_eq: bool) -> Option<(Value, u128)> {
    let InstData::Icmp { cond: cc, args } = crate::util::def_data(body, cond)? else {
        return None;
    };
    let expected = if want_eq { IntCC::Eq } else { IntCC::Ne };
    if cc != expected {
        return None;
    }
    let a = body.resolve(args[0]);
    let b = body.resolve(args[1]);
    let ty = body.value_type(a);
    if !switchable_int_ty(ty) {
        return None;
    }
    if let Some(k) = crate::util::iconst_of(body, b) {
        Some((a, k & ty.mask()))
    } else {
        crate::util::iconst_of(body, a).map(|k| (b, k & ty.mask()))
    }
}

fn collect_eq_tree(body: &Body, val: Value, want_eq: bool, depth: u32, out_arg: &mut Option<Value>, out_keys: &mut Vec<u128>) -> bool {
    if depth > 32 || out_keys.len() >= 64 {
        return false;
    }
    let val = body.resolve(val);
    if let Some((arg, k)) = extract_eq_const_cmp(body, val, want_eq) {
        if let Some(prev) = *out_arg {
            if prev != arg {
                return false;
            }
        } else {
            *out_arg = Some(arg);
        }
        out_keys.push(k);
        return true;
    }
    let combine = if want_eq { BinaryOp::Bor } else { BinaryOp::Band };
    if let Some(InstData::Binary { op, args }) = crate::util::def_data(body, val)
        && op == combine
    {
        return collect_eq_tree(body, args[0], want_eq, depth + 1, out_arg, out_keys)
            && collect_eq_tree(body, args[1], want_eq, depth + 1, out_arg, out_keys);
    }
    false
}

fn extract_brif_eq_set(
    body: &Body,
    cond: Value,
    then_dest: BlockCall,
    else_dest: BlockCall,
) -> Option<(Value, Vec<u128>, BlockCall, BlockCall)> {
    let mut arg = None;
    let mut keys = Vec::new();
    if collect_eq_tree(body, cond, true, 0, &mut arg, &mut keys)
        && let Some(a) = arg
    {
        return Some((a, keys, then_dest, else_dest));
    }
    arg = None;
    keys.clear();
    if collect_eq_tree(body, cond, false, 0, &mut arg, &mut keys)
        && let Some(a) = arg
    {
        return Some((a, keys, else_dest, then_dest));
    }
    None
}

fn block_defines_any_call_arg(body: &Body, block: Block, call: BlockCall) -> bool {
    let args = body.block_call_args(call);
    if args.is_empty() {
        return false;
    }
    let insts = &body.blocks[block].insts;
    for &arg in args {
        let resolved = body.resolve(arg);
        if let ValueDef::Result(def_inst, _) = body.values[resolved].def
            && insts.contains(&def_inst)
        {
            return true;
        }
    }
    false
}

fn pure_eq_chain_block(body: &Body, block: Block) -> bool {
    let insts = &body.blocks[block].insts;
    let Some((_, rest)) = insts.split_last() else {
        return false;
    };
    if rest.len() > 24 {
        return false;
    }
    rest.iter().all(|&i| {
        matches!(
            body.insts[i],
            InstData::Iconst { .. }
                | InstData::Icmp { .. }
                | InstData::Binary {
                    op: BinaryOp::Bor | BinaryOp::Band,
                    ..
                }
        )
    })
}

fn fold_eq_chains_to_switch(body: &mut Body, sc: &mut CfgOptScratch, edges_valid: &mut bool) -> bool {
    if body.layout.len() <= 1 {
        return false;
    }
    let has_brif = body.layout.iter().any(|&block| {
        body.terminator(block)
            .is_some_and(|term| matches!(body.insts[term], InstData::Brif { .. }))
    });
    if !has_brif {
        return false;
    }
    if !*edges_valid {
        fill_edge_counts(body, &mut sc.edges_in);
        *edges_valid = true;
    }
    let entry = body.entry();
    let mut used_computed = false;
    sc.consumed.clear();
    sc.consumed.resize(body.blocks.len(), false);
    sc.layout_buf.clear();
    sc.layout_buf.extend_from_slice(&body.layout);
    let mut changed = false;
    let mut any_removed = false;
    for i in 0..sc.layout_buf.len() {
        let block = sc.layout_buf[i];
        if sc.consumed[block.index()] {
            continue;
        }
        let Some(term) = body.terminator(block) else {
            continue;
        };
        let InstData::Brif {
            cond,
            then_dest,
            else_dest,
        } = body.insts[term]
        else {
            continue;
        };
        let Some((arg, first_keys, first_hit, mut cur_next)) = extract_brif_eq_set(body, cond, then_dest, else_dest) else {
            continue;
        };
        {
            let first_next = body.block_call(cur_next);
            let nb = first_next.block;
            if !body.list(first_next.args).is_empty()
                || nb == entry
                || nb == block
                || sc.consumed[nb.index()]
                || sc.edges_in[nb.index()] != 1
                || !body.blocks[nb].params.is_empty()
                || body.blocks[nb].cold
                || body.blocks[nb].catch
                || !pure_eq_chain_block(body, nb)
            {
                continue;
            }
        }
        let ty = body.value_type(arg);
        let mask = ty.mask();
        let mut map: std::collections::BTreeMap<u128, BlockCall> = std::collections::BTreeMap::new();
        for k in first_keys {
            map.entry(k & mask).or_insert(first_hit);
        }
        let mut absorbed: Vec<Block> = Vec::new();
        let mut seen = std::collections::BTreeSet::new();
        seen.insert(block);
        while absorbed.len() < 64 {
            let next_call = body.block_call(cur_next);
            if !body.list(next_call.args).is_empty() {
                break;
            }
            let nb = next_call.block;
            if nb == entry
                || sc.consumed[nb.index()]
                || !seen.insert(nb)
                || sc.edges_in[nb.index()] != 1
                || !body.blocks[nb].params.is_empty()
                || body.blocks[nb].cold
                || body.blocks[nb].catch
                || !pure_eq_chain_block(body, nb)
            {
                break;
            }
            if !used_computed {
                sc.arm_candidates.clear();
                for &b in &body.layout {
                    if b != entry
                        && !sc.consumed[b.index()]
                        && sc.edges_in[b.index()] == 1
                        && body.blocks[b].params.is_empty()
                        && !body.blocks[b].cold
                        && !body.blocks[b].catch
                        && pure_eq_chain_block(body, b)
                    {
                        sc.arm_candidates.push(b);
                    }
                }
                values_used_elsewhere_into(body, &sc.arm_candidates, &mut sc.used_elsewhere, &mut sc.val_owner);
                used_computed = true;
            }
            if sc.used_elsewhere[nb.index()] {
                break;
            }
            let Some(nterm) = body.terminator(nb) else {
                break;
            };
            match body.insts[nterm] {
                InstData::Brif {
                    cond: ncond,
                    then_dest: nt,
                    else_dest: ne,
                } => {
                    let Some((narg, nkeys, nhit, nnext)) = extract_brif_eq_set(body, ncond, nt, ne) else {
                        break;
                    };
                    if narg != arg || block_defines_any_call_arg(body, nb, nhit) || block_defines_any_call_arg(body, nb, nnext) {
                        break;
                    }
                    for k in nkeys {
                        map.entry(k & mask).or_insert(nhit);
                    }
                    absorbed.push(nb);
                    cur_next = nnext;
                }
                InstData::Switch { arg: sarg, table } => {
                    if body.resolve(sarg) != arg {
                        break;
                    }
                    let tdata = body.jump_tables[table].clone();
                    if block_defines_any_call_arg(body, nb, tdata.default)
                        || tdata.cases.iter().any(|(_, c)| block_defines_any_call_arg(body, nb, *c))
                    {
                        break;
                    }
                    for (k, c) in tdata.cases {
                        map.entry(k & mask).or_insert(c);
                    }
                    absorbed.push(nb);
                    cur_next = tdata.default;
                    break;
                }
                _ => break,
            }
        }
        let default_dest = cur_next;
        let mut cases: Vec<(u128, BlockCall)> = Vec::with_capacity(map.len());
        let mut uniq_calls: Vec<BlockCall> = Vec::new();
        let mut used_ids: Vec<BlockCall> = Vec::with_capacity(map.len());
        for (k, call) in map {
            if same_block_call(body, call, default_dest) {
                continue;
            }
            if !uniq_calls.iter().any(|&existing| same_block_call(body, existing, call)) {
                uniq_calls.push(call);
            }
            let dest = if used_ids.contains(&call) || call == default_dest {
                let target = body.block_call(call).block;
                let args: Vec<Value> = body.block_call_args(call).to_vec();
                body.make_block_call(target, &args)
            } else {
                call
            };
            used_ids.push(dest);
            cases.push((k, dest));
        }
        let count = cases.len() as u64;
        if count < 3 {
            continue;
        }
        let ulow = cases[0].0;
        let uhigh = cases[cases.len() - 1].0;
        let uspan = uhigh - ulow + 1;
        let all_same = uniq_calls.len() == 1;
        let bitmask_ok =
            all_same && (uspan <= 64 || (uspan <= 128 && count >= 4)) && i32::try_from(ulow as i64).is_ok() && ulow <= i32::MAX as u128;
        let table_ok = !absorbed.is_empty()
            && (count >= 8
                || (count >= 4 && {
                    let signed_ok = {
                        let low = ty.sign_extend(ulow);
                        let high = ty.sign_extend(uhigh);
                        high >= low
                            && ((high - low) as u128) < u128::from(count) * 4
                            && ((high - low) as u128) < 256
                            && i32::try_from(low).is_ok()
                    };
                    let unsigned_ok = matches!(ty, Type::I8 | Type::I16) && uspan <= u128::from(count) * 4 && uspan <= 256;
                    signed_ok || unsigned_ok
                }));
        if !bitmask_ok && !table_ok {
            continue;
        }
        let table = body.make_jump_table(cases, default_dest);
        body.insts[term] = InstData::Switch { arg, table };
        for nb in absorbed {
            sc.consumed[nb.index()] = true;
            clear_block_inline(body, nb);
            any_removed = true;
        }
        changed = true;
    }
    if any_removed {
        let consumed = &sc.consumed;
        body.layout.retain(|b| !consumed[b.index()]);
    }
    changed
}

fn fold_switch_to_linear_select(body: &mut Body, sc: &mut CfgOptScratch, edges_valid: &mut bool) -> bool {
    let has_switch = body
        .layout
        .iter()
        .any(|&b| body.terminator(b).is_some_and(|t| matches!(body.insts[t], InstData::Switch { .. })));
    if !has_switch {
        return false;
    }
    if !*edges_valid {
        fill_edge_counts(body, &mut sc.edges_in);
        *edges_valid = true;
    }
    let entry = body.entry();
    sc.consumed.clear();
    sc.consumed.resize(body.blocks.len(), false);
    sc.layout_buf.clear();
    sc.layout_buf.extend_from_slice(&body.layout);
    let mut changed = false;
    let mut any_removed = false;

    for i in 0..sc.layout_buf.len() {
        let block = sc.layout_buf[i];
        if sc.consumed[block.index()] || body.blocks[block].cold {
            continue;
        }
        let Some(term) = body.terminator(block) else {
            continue;
        };
        let InstData::Switch { arg, table } = body.insts[term] else {
            continue;
        };
        let arg = body.resolve(arg);
        let arg_ty = body.value_type(arg);
        if !matches!(arg_ty, Type::I8 | Type::I16 | Type::I32 | Type::I64) {
            continue;
        }
        let default_call = body.jump_tables[table].default;
        let cases_raw = body.jump_tables[table].cases.clone();
        if cases_raw.len() < 3 || cases_raw.len() > 32 {
            continue;
        }
        let mut switch_in: std::collections::BTreeMap<Block, usize> = std::collections::BTreeMap::new();
        *switch_in.entry(body.block_call(default_call).block).or_insert(0) += 1;
        for &(_, call) in &cases_raw {
            *switch_in.entry(body.block_call(call).block).or_insert(0) += 1;
        }
        let resolve_target = |call: BlockCall| -> Option<(Block, Vec<Value>, Option<Block>)> {
            let bc = body.block_call(call);
            let tb = bc.block;
            let args = body.list(bc.args);
            if args.is_empty()
                && tb != entry
                && tb != block
                && !sc.consumed[tb.index()]
                && !body.blocks[tb].cold
                && !body.blocks[tb].catch
                && body.blocks[tb].params.is_empty()
                && switch_in.get(&tb).copied().unwrap_or(0) == sc.edges_in[tb.index()]
                && switch_arm_is_pure_const_or_inc(body, tb)
            {
                let arm_term = body.terminator(tb)?;
                let InstData::Jump { dest } = body.insts[arm_term] else {
                    return None;
                };
                let mc = body.block_call(dest);
                return Some((mc.block, body.list(mc.args).to_vec(), Some(tb)));
            }
            Some((tb, args.to_vec(), None))
        };
        let Some((def_merge, def_args, def_arm)) = resolve_target(default_call) else {
            continue;
        };
        if def_merge == block || body.blocks[def_merge].cold || def_args.is_empty() {
            continue;
        }
        let mut resolved: Vec<(u128, Vec<Value>, Option<Block>)> = Vec::with_capacity(cases_raw.len());
        let mut merge_ok = true;
        for &(k, call) in &cases_raw {
            let Some((m, margs, marm)) = resolve_target(call) else {
                merge_ok = false;
                break;
            };
            if m != def_merge || margs.len() != def_args.len() {
                merge_ok = false;
                break;
            }
            resolved.push((k, margs, marm));
        }
        if !merge_ok {
            continue;
        }
        let mut arm_blocks: Vec<Block> = Vec::new();
        if let Some(ab) = def_arm {
            arm_blocks.push(ab);
        }
        for (_, _, ab) in &resolved {
            if let Some(ab) = *ab
                && !arm_blocks.contains(&ab)
            {
                arm_blocks.push(ab);
            }
        }
        if !arm_blocks.is_empty() {
            values_used_elsewhere_into(body, &arm_blocks, &mut sc.used_elsewhere, &mut sc.val_owner);
            if arm_blocks.iter().any(|&ab| sc.used_elsewhere[ab.index()]) {
                continue;
            }
        }
        let mut diff_param: Option<usize> = None;
        let mut ok = true;
        for pi in 0..def_args.len() {
            let dv = body.resolve(def_args[pi]);
            if resolved.iter().all(|(_, margs, _)| body.resolve(margs[pi]) == dv) {
                continue;
            }
            if diff_param.is_some() {
                ok = false;
                break;
            }
            diff_param = Some(pi);
        }
        let Some(pi) = diff_param else {
            continue;
        };
        let dv = body.resolve(def_args[pi]);
        let dst_ty = body.value_type(dv);
        if !dst_ty.is_int() || dst_ty == Type::Ptr || dst_ty.bits() < arg_ty.bits() {
            continue;
        }
        let Some(def_imm) = crate::util::iconst_of(body, dv).map(|c| c & dst_ty.mask()) else {
            continue;
        };
        let lo = resolved[0].0;
        let hi = resolved[resolved.len() - 1].0;
        if hi < lo || (hi - lo + 1) != resolved.len() as u128 {
            continue;
        }
        let mut offset: Option<u128> = None;
        for (idx, &(k, ref margs, _)) in resolved.iter().enumerate() {
            if k != lo + idx as u128 {
                ok = false;
                break;
            }
            let Some(imm) = crate::util::iconst_of(body, body.resolve(margs[pi])).map(|c| c & dst_ty.mask()) else {
                ok = false;
                break;
            };
            let cur_off = imm.wrapping_sub(k) & dst_ty.mask();
            match offset {
                None => offset = Some(cur_off),
                Some(prev) if prev != cur_off => {
                    ok = false;
                    break;
                }
                _ => {}
            }
        }
        let (true, Some(off)) = (ok, offset) else {
            continue;
        };
        let saved_term = body.blocks[block].insts.pop().expect("switch terminator");
        let in_range = if lo == 0 {
            let hi_v = body.append_inst(block, InstData::Iconst { ty: arg_ty, imm: hi }, &[arg_ty]);
            let hi_v = body.inst_results(hi_v)[0];
            let cmp = body.append_inst(
                block,
                InstData::Icmp {
                    cond: IntCC::Ule,
                    args: [arg, hi_v],
                },
                &[Type::I8],
            );
            body.inst_results(cmp)[0]
        } else {
            let lo_v = body.append_inst(block, InstData::Iconst { ty: arg_ty, imm: lo }, &[arg_ty]);
            let lo_v = body.inst_results(lo_v)[0];
            let diff = body.append_inst(
                block,
                InstData::Binary {
                    op: BinaryOp::Isub,
                    args: [arg, lo_v],
                },
                &[arg_ty],
            );
            let diff = body.inst_results(diff)[0];
            let span_v = body.append_inst(block, InstData::Iconst { ty: arg_ty, imm: hi - lo }, &[arg_ty]);
            let span_v = body.inst_results(span_v)[0];
            let cmp = body.append_inst(
                block,
                InstData::Icmp {
                    cond: IntCC::Ule,
                    args: [diff, span_v],
                },
                &[Type::I8],
            );
            body.inst_results(cmp)[0]
        };
        let ext = if dst_ty == arg_ty {
            arg
        } else {
            let z = body.append_inst(
                block,
                InstData::Cast {
                    op: CastOp::Zext,
                    to: dst_ty,
                    arg,
                },
                &[dst_ty],
            );
            body.inst_results(z)[0]
        };
        let linear = if off == 0 {
            ext
        } else {
            let off_v = body.append_inst(block, InstData::Iconst { ty: dst_ty, imm: off }, &[dst_ty]);
            let off_v = body.inst_results(off_v)[0];
            let add = body.append_inst(
                block,
                InstData::Binary {
                    op: BinaryOp::Iadd,
                    args: [ext, off_v],
                },
                &[dst_ty],
            );
            body.inst_results(add)[0]
        };
        let def_v = body.append_inst(block, InstData::Iconst { ty: dst_ty, imm: def_imm }, &[dst_ty]);
        let def_v = body.inst_results(def_v)[0];
        let sel = body.append_inst(
            block,
            InstData::Select {
                args: [in_range, linear, def_v],
            },
            &[dst_ty],
        );
        let sel = body.inst_results(sel)[0];
        let mut new_args = def_args.clone();
        new_args[pi] = sel;
        let dest = body.make_block_call(def_merge, &new_args);
        body.blocks[block].insts.push(saved_term);
        body.insts[term] = InstData::Jump { dest };
        for ab in arm_blocks {
            sc.consumed[ab.index()] = true;
            clear_block_inline(body, ab);
            any_removed = true;
        }
        changed = true;
    }
    if any_removed {
        let consumed = &sc.consumed;
        body.layout.retain(|b| !consumed[b.index()]);
    }
    changed
}

fn fold_switch_to_linear_range(body: &mut Body, sc: &mut CfgOptScratch, edges_valid: &mut bool) -> bool {
    let has_switch = body
        .layout
        .iter()
        .any(|&b| body.terminator(b).is_some_and(|t| matches!(body.insts[t], InstData::Switch { .. })));
    if !has_switch {
        return false;
    }
    if !*edges_valid {
        fill_edge_counts(body, &mut sc.edges_in);
        *edges_valid = true;
    }
    let entry = body.entry();
    sc.consumed.clear();
    sc.consumed.resize(body.blocks.len(), false);
    sc.layout_buf.clear();
    sc.layout_buf.extend_from_slice(&body.layout);
    let mut changed = false;
    let mut any_removed = false;

    for i in 0..sc.layout_buf.len() {
        let block = sc.layout_buf[i];
        if sc.consumed[block.index()] || body.blocks[block].cold {
            continue;
        }
        let Some(term) = body.terminator(block) else {
            continue;
        };
        let InstData::Switch { arg, table } = body.insts[term] else {
            continue;
        };
        let arg = body.resolve(arg);
        let arg_ty = body.value_type(arg);
        if !matches!(arg_ty, Type::I8 | Type::I16 | Type::I32 | Type::I64) {
            continue;
        }
        let arg_mask = arg_ty.mask();
        let default_call = body.jump_tables[table].default;
        let default_block = body.block_call(default_call).block;
        let mut cases_raw: Vec<(u128, BlockCall)> = body.jump_tables[table].cases.iter().map(|&(k, c)| (k & arg_mask, c)).collect();
        if cases_raw.len() < 4 {
            continue;
        }
        cases_raw.sort_unstable_by_key(|&(k, _)| k);
        let lo = cases_raw[0].0;
        let hi = cases_raw[cases_raw.len() - 1].0;
        if hi < lo {
            continue;
        }
        let span = hi - lo;
        if span == arg_mask || span + 1 != cases_raw.len() as u128 {
            continue;
        }
        if cases_raw.iter().enumerate().any(|(idx, &(k, _))| k != lo + idx as u128) {
            continue;
        }
        let mut switch_in: std::collections::BTreeMap<Block, usize> = std::collections::BTreeMap::new();
        *switch_in.entry(default_block).or_insert(0) += 1;
        for &(_, call) in &cases_raw {
            *switch_in.entry(body.block_call(call).block).or_insert(0) += 1;
        }
        let resolve_case = |call: BlockCall| -> Option<(Block, Vec<Value>, Option<Block>)> {
            let bc = body.block_call(call);
            let tb = bc.block;
            let args = body.list(bc.args);
            if args.is_empty()
                && tb != entry
                && tb != block
                && tb != default_block
                && !sc.consumed[tb.index()]
                && !body.blocks[tb].cold
                && !body.blocks[tb].catch
                && body.blocks[tb].params.is_empty()
                && switch_in.get(&tb).copied().unwrap_or(0) == sc.edges_in[tb.index()]
                && switch_arm_is_pure_const_or_inc(body, tb)
            {
                let arm_term = body.terminator(tb)?;
                let InstData::Jump { dest } = body.insts[arm_term] else {
                    return None;
                };
                let mc = body.block_call(dest);
                return Some((mc.block, body.list(mc.args).to_vec(), Some(tb)));
            }
            Some((tb, args.to_vec(), None))
        };
        let mut resolved: Vec<(u128, Vec<Value>, Option<Block>)> = Vec::with_capacity(cases_raw.len());
        let mut merge_block: Option<Block> = None;
        let mut n_args = 0usize;
        let mut merge_ok = true;
        for &(k, call) in &cases_raw {
            let Some((m, margs, marm)) = resolve_case(call) else {
                merge_ok = false;
                break;
            };
            match merge_block {
                None => {
                    if m == block || body.blocks[m].cold || margs.len() > 4 {
                        merge_ok = false;
                        break;
                    }
                    merge_block = Some(m);
                    n_args = margs.len();
                }
                Some(prev) if prev != m || margs.len() != n_args => {
                    merge_ok = false;
                    break;
                }
                _ => {}
            }
            resolved.push((k, margs, marm));
        }
        if !merge_ok {
            continue;
        }
        let Some(merge) = merge_block else {
            continue;
        };
        let mut arm_blocks: Vec<Block> = Vec::new();
        for (_, _, ab) in &resolved {
            if let Some(ab) = *ab
                && !arm_blocks.contains(&ab)
            {
                arm_blocks.push(ab);
            }
        }
        if arm_blocks.contains(&merge) {
            continue;
        }
        if !arm_blocks.is_empty() {
            values_used_elsewhere_into(body, &arm_blocks, &mut sc.used_elsewhere, &mut sc.val_owner);
            if arm_blocks.iter().any(|&ab| sc.used_elsewhere[ab.index()]) {
                continue;
            }
        }
        enum RangeArg {
            Const(Type, u128),
            Same(Value),
            Linear(Type, u128),
        }
        let mut plans: Vec<RangeArg> = Vec::with_capacity(n_args);
        let mut plans_ok = true;
        for pi in 0..n_args {
            let v0 = body.resolve(resolved[0].1[pi]);
            let ty = body.value_type(v0);
            if let Some(c0) = crate::util::iconst_of(body, v0).map(|c| c & ty.mask()) {
                if resolved
                    .iter()
                    .all(|(_, margs, _)| crate::util::iconst_of(body, body.resolve(margs[pi])).map(|c| c & ty.mask()) == Some(c0))
                {
                    plans.push(RangeArg::Const(ty, c0));
                    continue;
                }
                if matches!(ty, Type::I8 | Type::I16 | Type::I32 | Type::I64) {
                    let out_base = c0;
                    let is_lin = resolved.iter().all(|&(k, ref margs, _)| {
                        crate::util::iconst_of(body, body.resolve(margs[pi])).map(|c| c & ty.mask())
                            == Some((k - lo).wrapping_add(out_base) & ty.mask())
                    });
                    if is_lin {
                        plans.push(RangeArg::Linear(ty, out_base));
                        continue;
                    }
                }
                plans_ok = false;
                break;
            }
            let in_arm = match body.values[v0].def {
                nanorust_ir::ValueDef::Result(inst, _) => arm_blocks.iter().any(|&ab| body.blocks[ab].insts.contains(&inst)),
                _ => false,
            };
            if !in_arm && resolved.iter().all(|(_, margs, _)| body.resolve(margs[pi]) == v0) {
                plans.push(RangeArg::Same(v0));
                continue;
            }
            plans_ok = false;
            break;
        }
        if !plans_ok {
            continue;
        }
        let saved_term = body.blocks[block].insts.pop().expect("switch terminator");
        let u = if lo == 0 {
            arg
        } else {
            let lo_v = body.append_inst(block, InstData::Iconst { ty: arg_ty, imm: lo }, &[arg_ty]);
            let lo_v = body.inst_results(lo_v)[0];
            let sub = body.append_inst(
                block,
                InstData::Binary {
                    op: BinaryOp::Isub,
                    args: [arg, lo_v],
                },
                &[arg_ty],
            );
            body.inst_results(sub)[0]
        };
        let span_v = body.append_inst(block, InstData::Iconst { ty: arg_ty, imm: span }, &[arg_ty]);
        let span_v = body.inst_results(span_v)[0];
        let in_range = body.append_inst(
            block,
            InstData::Icmp {
                cond: IntCC::Ule,
                args: [u, span_v],
            },
            &[Type::I8],
        );
        let in_range = body.inst_results(in_range)[0];
        let linear_blk = body.make_block();
        sc.consumed.resize(body.blocks.len(), false);
        let mut out_args: Vec<Value> = Vec::with_capacity(n_args);
        for plan in plans {
            match plan {
                RangeArg::Const(ty, c) => {
                    let ci = body.append_inst(linear_blk, InstData::Iconst { ty, imm: c }, &[ty]);
                    out_args.push(body.inst_results(ci)[0]);
                }
                RangeArg::Same(v) => out_args.push(v),
                RangeArg::Linear(ty, out_base) => {
                    let conv = if ty == arg_ty {
                        u
                    } else if ty.bits() < arg_ty.bits() {
                        let c = body.append_inst(
                            linear_blk,
                            InstData::Cast {
                                op: CastOp::Trunc,
                                to: ty,
                                arg: u,
                            },
                            &[ty],
                        );
                        body.inst_results(c)[0]
                    } else {
                        let c = body.append_inst(
                            linear_blk,
                            InstData::Cast {
                                op: CastOp::Zext,
                                to: ty,
                                arg: u,
                            },
                            &[ty],
                        );
                        body.inst_results(c)[0]
                    };
                    let val = if out_base == 0 {
                        conv
                    } else {
                        let ob = body.append_inst(linear_blk, InstData::Iconst { ty, imm: out_base }, &[ty]);
                        let ob = body.inst_results(ob)[0];
                        let add = body.append_inst(
                            linear_blk,
                            InstData::Binary {
                                op: BinaryOp::Iadd,
                                args: [conv, ob],
                            },
                            &[ty],
                        );
                        body.inst_results(add)[0]
                    };
                    out_args.push(val);
                }
            }
        }
        let to_merge = body.make_block_call(merge, &out_args);
        body.append_inst(linear_blk, InstData::Jump { dest: to_merge }, &[]);
        let to_linear = body.make_block_call(linear_blk, &[]);
        body.blocks[block].insts.push(saved_term);
        body.insts[term] = InstData::Brif {
            cond: in_range,
            then_dest: to_linear,
            else_dest: default_call,
        };
        if let Some(pos) = body.layout.iter().position(|&b| b == block) {
            body.layout.insert(pos + 1, linear_blk);
        } else {
            body.layout.push(linear_blk);
        }
        for ab in arm_blocks {
            sc.consumed[ab.index()] = true;
            clear_block_inline(body, ab);
            any_removed = true;
        }
        changed = true;
    }
    if any_removed {
        let consumed = &sc.consumed;
        body.layout.retain(|b| !consumed[b.index()]);
    }
    changed
}

fn widen_unsigned_narrow_switches(body: &mut Body) -> bool {
    let mut changed = false;
    for i in 0..body.layout.len() {
        let block = body.layout[i];
        let Some(term) = body.terminator(block) else {
            continue;
        };
        let InstData::Switch { arg, table } = body.insts[term] else {
            continue;
        };
        let arg = body.resolve(arg);
        let ty = body.value_type(arg);
        if !matches!(ty, Type::I8 | Type::I16) {
            continue;
        }
        let jt = &body.jump_tables[table];
        let count = jt.cases.len() as u64;
        if count < 4 {
            continue;
        }
        let ulow = jt.cases[0].0;
        let uhigh = jt.cases[jt.cases.len() - 1].0;
        let sign_bit = 1u128 << (ty.bits() - 1);
        if !(ulow < sign_bit && uhigh >= sign_bit) {
            continue;
        }
        let uspan = uhigh - ulow + 1;
        if uspan > u128::from(count) * 4 || uspan > 4096 {
            continue;
        }
        if ty == Type::I8 {
            let default = jt.default;
            let mut groups: Vec<BlockCall> = Vec::new();
            for &(_, call) in &jt.cases {
                if same_block_call(body, call, default) {
                    continue;
                }
                if !groups.iter().any(|&g| same_block_call(body, g, call)) {
                    groups.push(call);
                    if groups.len() > 8 {
                        break;
                    }
                }
            }
            if groups.len() <= 8 {
                continue;
            }
        }
        let saved_term = body.blocks[block].insts.pop().expect("switch terminator");
        let wide_inst = body.append_inst(
            block,
            InstData::Cast {
                op: CastOp::Zext,
                to: Type::I32,
                arg,
            },
            &[Type::I32],
        );
        let wide = body.inst_results(wide_inst)[0];
        body.blocks[block].insts.push(saved_term);
        body.insts[term] = InstData::Switch { arg: wide, table };
        changed = true;
    }
    changed
}

fn is_unreachable_target(body: &Body, mut call: BlockCall) -> bool {
    for _ in 0..3 {
        let block = body.block_call(call).block;
        let insts = &body.blocks[block].insts;
        if insts.len() != 1 {
            return false;
        }
        match body.insts[insts[0]] {
            InstData::Unreachable => return true,
            InstData::Jump { dest } => call = dest,
            _ => return false,
        }
    }
    false
}

pub fn fold_unreachable_branches(body: &mut Body) -> bool {
    let mut changed = false;
    let layout_len = body.layout.len();
    for li in 0..layout_len {
        let block = body.layout[li];
        let Some(term) = body.terminator(block) else {
            continue;
        };
        match body.insts[term] {
            InstData::Brif { then_dest, else_dest, .. } => {
                let then_u = is_unreachable_target(body, then_dest);
                let else_u = is_unreachable_target(body, else_dest);
                if then_u && else_u {
                    body.insts[term] = InstData::Unreachable;
                    changed = true;
                } else if then_u {
                    body.insts[term] = InstData::Jump { dest: else_dest };
                    changed = true;
                } else if else_u {
                    body.insts[term] = InstData::Jump { dest: then_dest };
                    changed = true;
                }
            }
            InstData::Switch { arg, table } => {
                let default = body.jump_tables[table].default;
                let cases = body.jump_tables[table].cases.clone();
                let def_u = is_unreachable_target(body, default);
                let mut live: Vec<(u128, BlockCall)> = Vec::with_capacity(cases.len());
                let mut dropped = false;
                for (val, dest) in cases {
                    if is_unreachable_target(body, dest) {
                        dropped = true;
                    } else {
                        live.push((val, dest));
                    }
                }
                if !def_u {
                    if dropped {
                        body.jump_tables[table].cases = live;
                        changed = true;
                    }
                    continue;
                }
                match live.len() {
                    0 => {
                        body.insts[term] = InstData::Unreachable;
                        changed = true;
                    }
                    1 => {
                        body.insts[term] = InstData::Jump { dest: live[0].1 };
                        changed = true;
                    }
                    2 => {
                        let (v0, t0) = live[0];
                        let (v1, t1) = live[1];
                        if v0 == 0 {
                            body.insts[term] = InstData::Brif {
                                cond: arg,
                                then_dest: t1,
                                else_dest: t0,
                            };
                        } else if v1 == 0 {
                            body.insts[term] = InstData::Brif {
                                cond: arg,
                                then_dest: t0,
                                else_dest: t1,
                            };
                        } else {
                            let ty = body.value_type(arg);
                            let saved_term = body.blocks[block].insts.pop().expect("terminator");
                            let k_inst = body.append_inst(block, InstData::Iconst { ty, imm: v0 }, &[ty]);
                            let k_val = body.inst_results(k_inst)[0];
                            let c_inst = body.append_inst(
                                block,
                                InstData::Icmp {
                                    cond: IntCC::Eq,
                                    args: [arg, k_val],
                                },
                                &[Type::I8],
                            );
                            let c_val = body.inst_results(c_inst)[0];
                            body.blocks[block].insts.push(saved_term);
                            body.insts[term] = InstData::Brif {
                                cond: c_val,
                                then_dest: t0,
                                else_dest: t1,
                            };
                        }
                        changed = true;
                    }
                    _ => {
                        let (_, new_def) = live.pop().expect("live cases non-empty");
                        body.jump_tables[table].cases = live;
                        body.jump_tables[table].default = new_def;
                        changed = true;
                    }
                }
            }
            _ => {}
        }
    }
    changed
}

fn switch_arm_is_pure_const_or_inc(body: &Body, arm: Block) -> bool {
    let insts = &body.blocks[arm].insts;
    if insts.is_empty() || insts.len() - 1 > 4 {
        return false;
    }
    for &inst in &insts[..insts.len() - 1] {
        let ok = matches!(
            body.insts[inst],
            InstData::Iconst { .. }
                | InstData::Binary {
                    op: BinaryOp::Iadd | BinaryOp::Isub | BinaryOp::Bor | BinaryOp::Band | BinaryOp::Bxor,
                    ..
                }
                | InstData::Cast { .. }
        );
        if !ok {
            return false;
        }
    }
    matches!(body.insts[insts[insts.len() - 1]], InstData::Jump { .. })
}

fn value_is_inc_one(body: &Body, v: Value, base: Value) -> bool {
    let v = body.resolve(v);
    let base = body.resolve(base);
    match crate::util::def_data(body, v) {
        Some(InstData::Binary {
            op: BinaryOp::Iadd,
            args: [a, b],
        }) => {
            let a = body.resolve(a);
            let b = body.resolve(b);
            (a == base && iconst_of(body, b) == Some(1)) || (b == base && iconst_of(body, a) == Some(1))
        }
        _ => false,
    }
}

fn emit_case_bitmask_hit(body: &mut Body, block: Block, arg: Value, arg64: Value, cases: &[u128]) -> Value {
    let arg_ty = body.value_type(arg);
    if cases.len() == 1 {
        let k = body.append_inst(block, InstData::Iconst { ty: arg_ty, imm: cases[0] }, &[arg_ty]);
        let kv = body.inst_results(k)[0];
        let c = body.append_inst(
            block,
            InstData::Icmp {
                cond: IntCC::Eq,
                args: [arg, kv],
            },
            &[Type::I8],
        );
        return body.inst_results(c)[0];
    }
    if cases.len() == 2 {
        let k0 = body.append_inst(block, InstData::Iconst { ty: arg_ty, imm: cases[0] }, &[arg_ty]);
        let c0 = body.append_inst(
            block,
            InstData::Icmp {
                cond: IntCC::Eq,
                args: [arg, body.inst_results(k0)[0]],
            },
            &[Type::I8],
        );
        let k1 = body.append_inst(block, InstData::Iconst { ty: arg_ty, imm: cases[1] }, &[arg_ty]);
        let c1 = body.append_inst(
            block,
            InstData::Icmp {
                cond: IntCC::Eq,
                args: [arg, body.inst_results(k1)[0]],
            },
            &[Type::I8],
        );
        let r = body.append_inst(
            block,
            InstData::Binary {
                op: BinaryOp::Bor,
                args: [body.inst_results(c0)[0], body.inst_results(c1)[0]],
            },
            &[Type::I8],
        );
        return body.inst_results(r)[0];
    }
    let ulow = cases[0];
    let uhigh = cases[cases.len() - 1];
    let (base_off, span) = if uhigh < 64 { (0u128, uhigh + 1) } else { (ulow, uhigh - ulow + 1) };
    let u = if base_off == 0 {
        arg64
    } else {
        let lo_k = body.append_inst(
            block,
            InstData::Iconst {
                ty: Type::I64,
                imm: base_off,
            },
            &[Type::I64],
        );
        let sub = body.append_inst(
            block,
            InstData::Binary {
                op: BinaryOp::Isub,
                args: [arg64, body.inst_results(lo_k)[0]],
            },
            &[Type::I64],
        );
        body.inst_results(sub)[0]
    };
    let max_k = body.append_inst(
        block,
        InstData::Iconst {
            ty: Type::I64,
            imm: span - 1,
        },
        &[Type::I64],
    );
    let in_r = body.append_inst(
        block,
        InstData::Icmp {
            cond: IntCC::Ule,
            args: [u, body.inst_results(max_k)[0]],
        },
        &[Type::I8],
    );
    let in_r = body.inst_results(in_r)[0];
    let one64 = body.append_inst(block, InstData::Iconst { ty: Type::I64, imm: 1 }, &[Type::I64]);
    let one64 = body.inst_results(one64)[0];
    let bit = if span <= 64 {
        let mut mask = 0u64;
        for &c in cases {
            mask |= 1u64 << ((c - base_off) as u32);
        }
        let mk = body.append_inst(
            block,
            InstData::Iconst {
                ty: Type::I64,
                imm: u128::from(mask),
            },
            &[Type::I64],
        );
        let sh = body.append_inst(
            block,
            InstData::Binary {
                op: BinaryOp::Ushr,
                args: [body.inst_results(mk)[0], u],
            },
            &[Type::I64],
        );
        let b = body.append_inst(
            block,
            InstData::Binary {
                op: BinaryOp::Band,
                args: [body.inst_results(sh)[0], one64],
            },
            &[Type::I64],
        );
        body.inst_results(b)[0]
    } else {
        let mut mask_lo = 0u64;
        let mut mask_hi = 0u64;
        for &c in cases {
            let bit_idx = (c - base_off) as u32;
            if bit_idx < 64 {
                mask_lo |= 1u64 << bit_idx;
            } else {
                mask_hi |= 1u64 << (bit_idx - 64);
            }
        }
        let k64 = body.append_inst(block, InstData::Iconst { ty: Type::I64, imm: 64 }, &[Type::I64]);
        let is_lo = body.append_inst(
            block,
            InstData::Icmp {
                cond: IntCC::Ult,
                args: [u, body.inst_results(k64)[0]],
            },
            &[Type::I8],
        );
        let mlo = body.append_inst(
            block,
            InstData::Iconst {
                ty: Type::I64,
                imm: u128::from(mask_lo),
            },
            &[Type::I64],
        );
        let mhi = body.append_inst(
            block,
            InstData::Iconst {
                ty: Type::I64,
                imm: u128::from(mask_hi),
            },
            &[Type::I64],
        );
        let word = body.append_inst(
            block,
            InstData::Select {
                args: [body.inst_results(is_lo)[0], body.inst_results(mlo)[0], body.inst_results(mhi)[0]],
            },
            &[Type::I64],
        );
        let k63 = body.append_inst(block, InstData::Iconst { ty: Type::I64, imm: 63 }, &[Type::I64]);
        let sh_amt = body.append_inst(
            block,
            InstData::Binary {
                op: BinaryOp::Band,
                args: [u, body.inst_results(k63)[0]],
            },
            &[Type::I64],
        );
        let sh = body.append_inst(
            block,
            InstData::Binary {
                op: BinaryOp::Ushr,
                args: [body.inst_results(word)[0], body.inst_results(sh_amt)[0]],
            },
            &[Type::I64],
        );
        let b = body.append_inst(
            block,
            InstData::Binary {
                op: BinaryOp::Band,
                args: [body.inst_results(sh)[0], one64],
            },
            &[Type::I64],
        );
        body.inst_results(b)[0]
    };
    let bit8 = body.append_inst(
        block,
        InstData::Cast {
            op: CastOp::Trunc,
            to: Type::I8,
            arg: bit,
        },
        &[Type::I8],
    );
    let hit = body.append_inst(
        block,
        InstData::Binary {
            op: BinaryOp::Band,
            args: [in_r, body.inst_results(bit8)[0]],
        },
        &[Type::I8],
    );
    body.inst_results(hit)[0]
}

fn fold_switch_to_branchless(body: &mut Body, sc: &mut CfgOptScratch, edges_valid: &mut bool) -> bool {
    if body.layout.len() <= 2 {
        return false;
    }
    let has_switch = body
        .layout
        .iter()
        .any(|&b| body.terminator(b).is_some_and(|t| matches!(body.insts[t], InstData::Switch { .. })));
    if !has_switch {
        return false;
    }
    if !*edges_valid {
        fill_edge_counts(body, &mut sc.edges_in);
        *edges_valid = true;
    }
    let entry = body.entry();
    sc.consumed.clear();
    sc.consumed.resize(body.blocks.len(), false);
    sc.layout_buf.clear();
    sc.layout_buf.extend_from_slice(&body.layout);
    let mut changed = false;
    let mut any_removed = false;

    for i in 0..sc.layout_buf.len() {
        let block = sc.layout_buf[i];
        if sc.consumed[block.index()] || body.blocks[block].cold {
            continue;
        }
        let Some(term) = body.terminator(block) else {
            continue;
        };
        let InstData::Switch { arg, table } = body.insts[term] else {
            continue;
        };
        let arg = body.resolve(arg);
        let arg_ty = body.value_type(arg);
        if !matches!(arg_ty, Type::I16 | Type::I32 | Type::I64) {
            continue;
        }
        let default_call = body.jump_tables[table].default;
        let cases_raw = body.jump_tables[table].cases.clone();
        if cases_raw.len() < 4 {
            continue;
        }
        let mut groups: Vec<(BlockCall, Vec<u128>)> = Vec::new();
        for (c, call) in cases_raw {
            if same_block_call(body, call, default_call) {
                continue;
            }
            if let Some((_, list)) = groups.iter_mut().find(|(gcall, _)| same_block_call(body, *gcall, call)) {
                list.push(c);
            } else {
                groups.push((call, vec![c]));
            }
        }
        if groups.is_empty() || groups.len() > 4 {
            continue;
        }
        let mut spans_ok = true;
        let mut has_multi_case = false;
        for (_, list) in &mut groups {
            list.sort_unstable();
            list.dedup();
            if list.len() >= 3 {
                has_multi_case = true;
            }
            let ulow = list[0];
            let uhigh = list[list.len() - 1];
            if ulow > u64::MAX as u128 || uhigh - ulow >= 128 {
                spans_ok = false;
                break;
            }
        }
        if !spans_ok || !has_multi_case {
            continue;
        }

        let mut switch_in: std::collections::BTreeMap<Block, usize> = std::collections::BTreeMap::new();
        *switch_in.entry(body.block_call(default_call).block).or_insert(0) += 1;
        for &(c_call, ref list) in &groups {
            *switch_in.entry(body.block_call(c_call).block).or_insert(0) += list.len();
        }

        let resolve_target = |call: BlockCall| -> Option<(Block, Vec<Value>, Option<Block>)> {
            let bc = body.block_call(call);
            let tb = bc.block;
            let args = body.list(bc.args);
            if args.is_empty()
                && tb != entry
                && tb != block
                && !sc.consumed[tb.index()]
                && !body.blocks[tb].cold
                && !body.blocks[tb].catch
                && body.blocks[tb].params.is_empty()
                && switch_in.get(&tb).copied().unwrap_or(0) == sc.edges_in[tb.index()]
                && switch_arm_is_pure_const_or_inc(body, tb)
            {
                let arm_term = body.terminator(tb)?;
                let InstData::Jump { dest } = body.insts[arm_term] else {
                    return None;
                };
                let mc = body.block_call(dest);
                return Some((mc.block, body.list(mc.args).to_vec(), Some(tb)));
            }
            Some((tb, args.to_vec(), None))
        };

        let Some((def_merge, def_args, def_arm)) = resolve_target(default_call) else {
            continue;
        };
        let mut resolved_groups: Vec<(Vec<u128>, Vec<Value>, Option<Block>)> = Vec::with_capacity(groups.len());
        let mut merge_ok = def_merge != block && !body.blocks[def_merge].cold;
        if merge_ok {
            for (gcall, list) in &groups {
                let Some((gm, gargs, garm)) = resolve_target(*gcall) else {
                    merge_ok = false;
                    break;
                };
                if gm != def_merge || gargs.len() != def_args.len() {
                    merge_ok = false;
                    break;
                }
                resolved_groups.push((list.clone(), gargs, garm));
            }
        }
        if !merge_ok || def_args.is_empty() {
            continue;
        }

        let mut arm_blocks: Vec<Block> = Vec::new();
        if let Some(ab) = def_arm {
            arm_blocks.push(ab);
        }
        for (_, _, ab) in &resolved_groups {
            if let Some(ab) = *ab
                && !arm_blocks.contains(&ab)
            {
                arm_blocks.push(ab);
            }
        }
        if !arm_blocks.is_empty() {
            values_used_elsewhere_into(body, &arm_blocks, &mut sc.used_elsewhere, &mut sc.val_owner);
            if arm_blocks.iter().any(|&ab| sc.used_elsewhere[ab.index()]) {
                continue;
            }
        }

        let is_defined_in_arm = |body: &Body, v: Value| -> bool {
            let v = body.resolve(v);
            match body.values[v].def {
                nanorust_ir::ValueDef::Result(inst, _) => arm_blocks.iter().any(|&ab| body.blocks[ab].insts.contains(&inst)),
                nanorust_ir::ValueDef::Param(b, _) => arm_blocks.contains(&b),
                _ => false,
            }
        };

        enum ParamKind {
            Same(Value),
            IncOne { base: Value, groups: Vec<usize> },
            Select { default_v: Value, updates: Vec<(usize, Value)> },
        }

        let mut param_plans: Vec<ParamKind> = Vec::with_capacity(def_args.len());
        let mut diff_count = 0usize;
        let mut plans_ok = true;
        for (pi, &dv_raw) in def_args.iter().enumerate() {
            let dv = body.resolve(dv_raw);
            let ty = body.value_type(dv);
            let mut diffs: Vec<(usize, Value)> = Vec::new();
            for (gi, (_, gargs, _)) in resolved_groups.iter().enumerate() {
                let gv = body.resolve(gargs[pi]);
                if gv != dv {
                    diffs.push((gi, gv));
                }
            }
            if diffs.is_empty() {
                if is_defined_in_arm(body, dv) {
                    plans_ok = false;
                    break;
                }
                param_plans.push(ParamKind::Same(dv));
                continue;
            }
            diff_count += 1;
            if diff_count > 5 || !(ty.is_int() || ty == Type::Ptr) || ty == Type::I128 {
                plans_ok = false;
                break;
            }
            if !is_defined_in_arm(body, dv) && diffs.iter().all(|&(_, gv)| value_is_inc_one(body, gv, dv)) {
                param_plans.push(ParamKind::IncOne {
                    base: dv,
                    groups: diffs.into_iter().map(|(gi, _)| gi).collect(),
                });
                continue;
            }
            let dv_val = if is_defined_in_arm(body, dv) {
                if iconst_of(body, dv).is_some() {
                    dv
                } else {
                    plans_ok = false;
                    break;
                }
            } else {
                dv
            };
            let all_ok = diffs
                .iter()
                .all(|&(_, gv)| !is_defined_in_arm(body, gv) || iconst_of(body, gv).is_some());
            if !all_ok {
                plans_ok = false;
                break;
            }
            param_plans.push(ParamKind::Select {
                default_v: dv_val,
                updates: diffs,
            });
        }
        if !plans_ok || diff_count == 0 {
            continue;
        }

        let _saved_term = body.blocks[block].insts.pop().expect("switch terminator");
        let arg64 = if arg_ty == Type::I64 {
            arg
        } else {
            let z = body.append_inst(
                block,
                InstData::Cast {
                    op: CastOp::Zext,
                    to: Type::I64,
                    arg,
                },
                &[Type::I64],
            );
            body.inst_results(z)[0]
        };
        let mut hits: Vec<Value> = Vec::with_capacity(resolved_groups.len());
        for (list, _, _) in &resolved_groups {
            hits.push(emit_case_bitmask_hit(body, block, arg, arg64, list));
        }

        let materialize_in_block = |body: &mut Body, v: Value, ty: Type| -> Value {
            if is_defined_in_arm(body, v) {
                let k = iconst_of(body, v).expect("checked const");
                let ki = body.append_inst(block, InstData::Iconst { ty, imm: k }, &[ty]);
                body.inst_results(ki)[0]
            } else {
                v
            }
        };

        let mut new_args: Vec<Value> = Vec::with_capacity(def_args.len());
        for (pi, plan) in param_plans.into_iter().enumerate() {
            let ty = body.value_type(def_args[pi]);
            match plan {
                ParamKind::Same(v) => new_args.push(v),
                ParamKind::IncOne { base, groups: gidxs } => {
                    let mut h = hits[gidxs[0]];
                    for &gi in &gidxs[1..] {
                        let o = body.append_inst(
                            block,
                            InstData::Binary {
                                op: BinaryOp::Bor,
                                args: [h, hits[gi]],
                            },
                            &[Type::I8],
                        );
                        h = body.inst_results(o)[0];
                    }
                    let delta = if ty == Type::I8 {
                        h
                    } else {
                        let z = body.append_inst(
                            block,
                            InstData::Cast {
                                op: CastOp::Zext,
                                to: ty,
                                arg: h,
                            },
                            &[ty],
                        );
                        body.inst_results(z)[0]
                    };
                    let sum = body.append_inst(
                        block,
                        InstData::Binary {
                            op: BinaryOp::Iadd,
                            args: [base, delta],
                        },
                        &[ty],
                    );
                    new_args.push(body.inst_results(sum)[0]);
                }
                ParamKind::Select { default_v, updates } => {
                    if updates.len() == 1
                        && ty == Type::I8
                        && iconst_of(body, default_v) == Some(0)
                        && iconst_of(body, updates[0].1) == Some(1)
                    {
                        new_args.push(hits[updates[0].0]);
                    } else {
                        let mut cur = materialize_in_block(body, default_v, ty);
                        for (gi, gv) in updates {
                            let val = materialize_in_block(body, gv, ty);
                            let sel = body.append_inst(
                                block,
                                InstData::Select {
                                    args: [hits[gi], val, cur],
                                },
                                &[ty],
                            );
                            cur = body.inst_results(sel)[0];
                        }
                        new_args.push(cur);
                    }
                }
            }
        }
        let dest = body.make_block_call(def_merge, &new_args);
        body.append_inst(block, InstData::Jump { dest }, &[]);
        for ab in arm_blocks {
            sc.consumed[ab.index()] = true;
            clear_block_inline(body, ab);
            any_removed = true;
        }
        changed = true;
    }
    if any_removed {
        *edges_valid = false;
    }
    changed
}
