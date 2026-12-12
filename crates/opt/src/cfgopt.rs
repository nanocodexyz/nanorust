use crate::cfg::Cfg;
use crate::util::{Repl, iconst_of, incoming_edges, remove_block, remove_unreachable, set_call};
use nanorust_ir::{BinaryOp, Block, BlockCall, Body, CastOp, InstData, IntCC, StackSlot, Type, Value, ValueDef};
use nanorust_sim_core::{Canary, armed};

pub const ROUNDS_MAX: u32 = 8;
pub const THREAD_ROUNDS_MAX: u32 = 48;
pub const THREAD_INSTS_MAX: usize = 16;
pub const THREAD_COPIES_MAX: usize = 192;
pub const FACT_DEPTH_MAX: u32 = 8;
pub const DEDUP_PARAMS_MAX: usize = 64;
const SPEC_PATH_BLOCKS_MAX: usize = 24;

pub(crate) fn is_cold_symbol(name: &str) -> bool {
    name == "_Unwind_Resume"
        || name == "abort"
        || name == "rust_panic"
        || name.contains("panicking")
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
        || name.contains("rust_begin_unwind")
        || name.contains("__rust_start_panic")
        || name.contains("assert_failed")
        || name.contains("assert_matches_failed")
        || name.contains("abort_internal")
        || name.contains("slice_index_fail")
        || name.contains("slice_start_index_len_fail")
        || name.contains("slice_end_index_len_fail")
        || name.contains("slice_index_order_fail")
        || name.contains("slice_error_fail")
        || name.contains("unwrap_failed")
        || name.contains("expect_failed")
        || name.contains("capacity_overflow")
        || name.contains("handle_alloc_error")
        || name.contains("handle_error")
        || name.contains("panic_misaligned")
        || name.contains("panic_null")
        || name.contains("panic_invalid")
        || name.contains("panic_in_drop")
        || name.contains("grow_amortized")
        || name.contains("grow_one")
        || name.contains("finish_grow")
        || name.contains("do_reserve_and_handle")
        || name.contains("reserve_rehash")
        || name.contains("cold_path")
        || name.contains("len_mismatch")
        || name.contains("arithmetic_overflow")
        || name.contains("none_error")
        || name.contains("index_overflow")
        || name.contains("size_mismatch")
        || name.contains("panic_display")
        || name.contains("panic_info")
        || name.contains("resume_unwind")
        || name.contains("type_mismatch")
        || name.contains("division_by_zero")
        || name.contains("remainder_by_zero")
        || name.contains("shift_overflow")
        || name.contains("try_reserve_exact")
        || name.contains("try_allocate_guard_page")
        || name == "rust_oom"
        || (name.contains("RangeError") && name.contains("report"))
}

struct ColdScratch {
    cold: Vec<bool>,
    hot_reach: Vec<bool>,
    queue: Vec<Block>,
}

impl ColdScratch {
    const fn new() -> Self {
        Self {
            cold: Vec::new(),
            hot_reach: Vec::new(),
            queue: Vec::new(),
        }
    }
}

struct SinkScratch {
    pred_count: Vec<u32>,
    total_uses: Vec<u32>,
    c_uses: Vec<u32>,
    c_stamp: Vec<u32>,
    epoch: u32,
    sunk: Vec<nanorust_ir::Inst>,
    keep: Vec<nanorust_ir::Inst>,
}

impl SinkScratch {
    const fn new() -> Self {
        Self {
            pred_count: Vec::new(),
            total_uses: Vec::new(),
            c_uses: Vec::new(),
            c_stamp: Vec::new(),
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

pub fn mark_cold(module: &nanorust_ir::Module, body: &mut Body) -> bool {
    if body.layout.len() <= 1 {
        return false;
    }
    let entry = body.entry();
    COLD_SCRATCH.with(|cell| {
        let mut sc = cell.borrow_mut();
        let n = body.blocks.len();
        sc.cold.clear();
        sc.cold.resize(n, false);
        let mut any_cold = false;
        for &block in &body.layout {
            let bdata = &body.blocks[block.index()];
            if let Some(&term) = bdata.insts.last()
                && let InstData::Invoke { cleanup, .. } = body.insts[term.index()]
            {
                let cb = body.block_call(cleanup).block;
                if cb != entry {
                    sc.cold[cb.index()] = true;
                    any_cold = true;
                }
            }
            if block == entry {
                continue;
            }
            if bdata.cold || bdata.catch {
                sc.cold[block.index()] = true;
                any_cold = true;
                continue;
            }
            for &inst in &bdata.insts {
                match body.insts[inst.index()] {
                    InstData::Trap | InstData::Unreachable => {
                        sc.cold[block.index()] = true;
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
                    } if module.func(func).cold || is_cold_symbol(&module.func(func).name) => {
                        sc.cold[block.index()] = true;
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
                if block == entry || sc.cold[block.index()] {
                    continue;
                }
                let Some(term) = body.terminator(block) else {
                    continue;
                };
                if matches!(body.insts[term.index()], InstData::Return { .. } | InstData::TailCall { .. }) {
                    continue;
                }
                let mut has_succ = false;
                let mut all_cold = true;
                crate::cfg::for_each_successor(body, term, |call| {
                    let target = body.block_call(call).block;
                    has_succ = true;
                    if !sc.cold[target.index()] {
                        all_cold = false;
                    }
                });
                if has_succ && all_cold {
                    sc.cold[block.index()] = true;
                    progress = true;
                }
            }
            if !progress {
                break;
            }
        }
        sc.hot_reach.clear();
        sc.hot_reach.resize(n, false);
        sc.queue.clear();
        sc.hot_reach[entry.index()] = true;
        sc.queue.push(entry);
        while let Some(block) = sc.queue.pop() {
            if let Some(term) = body.terminator(block) {
                crate::cfg::for_each_successor(body, term, |call| {
                    let target = body.block_call(call).block;
                    let ti = target.index();
                    if !sc.cold[ti] && !sc.hot_reach[ti] {
                        sc.hot_reach[ti] = true;
                        sc.queue.push(target);
                    }
                });
            }
        }
        let mut changed = false;
        for &block in &body.layout {
            if block != entry && (sc.cold[block.index()] || !sc.hot_reach[block.index()]) && !body.blocks[block.index()].cold {
                body.blocks[block.index()].cold = true;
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
    if !allow_hot && !body.layout.iter().skip(1).any(|b| body.blocks[b.index()].cold) {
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
                    sc.pred_count[body.block_calls[call.index()].block.index()] += 1;
                });
            }
        }
        let mut has_pair = false;
        for &block in &body.layout {
            if body.blocks[block.index()].cold || body.blocks[block.index()].insts.len() < 2 {
                continue;
            }
            let Some(term) = body.terminator(block) else {
                continue;
            };
            if !matches!(body.insts[term.index()], InstData::Brif { .. } | InstData::Switch { .. }) {
                continue;
            }
            crate::cfg::for_each_successor(body, term, |call| {
                let target = body.block_calls[call.index()].block;
                if target != block
                    && target != entry
                    && (allow_hot || body.blocks[target.index()].cold)
                    && !body.blocks[target.index()].catch
                    && sc.pred_count[target.index()] == 1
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
        let nv = body.values.len();
        sc.total_uses.clear();
        sc.total_uses.resize(nv, 0);
        for &block in &body.layout {
            for &inst in &body.blocks[block.index()].insts {
                body.for_each_arg(inst, |v| {
                    sc.total_uses[v.index()] = sc.total_uses[v.index()].saturating_add(1);
                });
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
            if body.blocks[block.index()].cold || body.blocks[block.index()].insts.len() < 2 {
                continue;
            }
            let Some(term) = body.terminator(block) else {
                continue;
            };
            if !matches!(body.insts[term.index()], InstData::Brif { .. } | InstData::Switch { .. }) {
                continue;
            }
            let mut targets = [Block(u32::MAX); 4];
            let mut tlen = 0usize;
            crate::cfg::for_each_successor(body, term, |call| {
                let target = body.block_calls[call.index()].block;
                if target != block
                    && target != entry
                    && (allow_hot || body.blocks[target.index()].cold)
                    && !body.blocks[target.index()].catch
                    && sc.pred_count[target.index()] == 1
                    && tlen < targets.len()
                    && !targets[..tlen].contains(&target)
                {
                    targets[tlen] = target;
                    tlen += 1;
                }
            });
            for &target in &targets[..tlen] {
                if body.blocks[block.index()].insts.len() < 2 {
                    break;
                }
                let target_cold = body.blocks[target.index()].cold;
                sc.epoch = sc.epoch.wrapping_add(1);
                if sc.epoch == 0 {
                    sc.c_stamp.fill(0);
                    sc.epoch = 1;
                }
                let epoch = sc.epoch;
                for &inst in &body.blocks[target.index()].insts {
                    body.for_each_arg(inst, |v| {
                        let vi = v.index();
                        if sc.c_stamp[vi] != epoch {
                            sc.c_stamp[vi] = epoch;
                            sc.c_uses[vi] = 1;
                        } else {
                            sc.c_uses[vi] = sc.c_uses[vi].saturating_add(1);
                        }
                    });
                }
                sc.sunk.clear();
                sc.keep.clear();
                let insts_len = body.blocks[block.index()].insts.len();
                let term_inst = body.blocks[block.index()].insts[insts_len - 1];
                for pos in (0..insts_len - 1).rev() {
                    let inst = body.blocks[block.index()].insts[pos];
                    let data = body.insts[inst.index()];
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
                            if sc.c_stamp[vi] == epoch {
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
                            sc.total_uses[ri] > 0 && sc.c_stamp[ri] == epoch && sc.c_uses[ri] == sc.total_uses[ri]
                        });
                    if sinkable {
                        sc.sunk.push(inst);
                        body.for_each_arg(inst, |v| {
                            let vi = v.index();
                            if sc.c_stamp[vi] != epoch {
                                sc.c_stamp[vi] = epoch;
                                sc.c_uses[vi] = 1;
                            } else {
                                sc.c_uses[vi] = sc.c_uses[vi].saturating_add(1);
                            }
                        });
                    } else {
                        sc.keep.push(inst);
                    }
                }
                if !sc.sunk.is_empty() {
                    changed = true;
                    sc.keep.reverse();
                    sc.keep.push(term_inst);
                    let b_insts = &mut body.blocks[block.index()].insts;
                    b_insts.clear();
                    b_insts.extend_from_slice(&sc.keep);
                    sc.sunk.reverse();
                    let t_insts = &mut body.blocks[target.index()].insts;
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
    match body.values[v.index()].def {
        ValueDef::Result(inst, idx) => match body.insts[inst.index()] {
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
        let ValueDef::Result(inst, 0) = body.values[rv.index()].def else {
            break;
        };
        if def_block[rv.index()] != block || use_count[rv.index()] != 1 {
            break;
        }
        match body.insts[inst.index()] {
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
    if let ValueDef::Result(inst, 0) = body.values[v.index()].def
        && def_block[v.index()] == block
        && use_count[v.index()] == 1
        && let InstData::Binary { op, args } = body.insts[inst.index()]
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
        if body.blocks[b.index()].cold || body.blocks[b.index()].catch {
            return false;
        }
        let Some(term) = body.terminator(b) else {
            return false;
        };
        let InstData::Brif { cond, .. } = body.insts[term.index()] else {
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
            let bo = cfg.order[b.index()];
            if let Some(term) = body.terminator(b) {
                crate::cfg::for_each_successor(body, term, |call| {
                    let target = body.block_calls[call.index()].block;
                    let ti = target.index();
                    if cfg.reachable(target) && cfg.order[ti] <= bo {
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
                                if cfg.reachable(pred) && cfg.order[pi] >= cfg.order[ti] && !in_loop[pi] {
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
        for &inst in &body.blocks[b.index()].insts {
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
        if body.blocks[block.index()].cold || body.blocks[block.index()].catch {
            continue;
        }
        let Some(term) = body.terminator(block) else {
            continue;
        };
        let InstData::Brif {
            cond,
            then_dest,
            else_dest,
        } = body.insts[term.index()]
        else {
            continue;
        };
        leaves.clear();
        dead.clear();
        let (root_v, root_inv) = unwrap_logic_not(body, block, &use_count, &def_block, cond, false, &mut dead);
        let ValueDef::Result(root_inst, 0) = body.values[root_v.index()].def else {
            continue;
        };
        if def_block[root_v.index()] != block || use_count[root_v.index()] != 1 {
            continue;
        }
        let InstData::Binary { op, args } = body.insts[root_inst.index()] else {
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
        let should_split = is_cold_dest(body, sc_dest)
            || leaves.len() >= 3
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
            if let ValueDef::Result(li, 0) = body.values[lv.index()].def
                && def_block[lv.index()] == block
                && use_count[lv.index()] == 1
                && matches!(body.insts[li.index()], InstData::Icmp { .. } | InstData::Fcmp { .. })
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
        body.blocks[block.index()]
            .insts
            .retain(|inst| *inst != term && !dead.contains(inst) && !moved_set.contains(inst));
        let (first_val, first_inv) = leaves[0];
        let first_next = body.make_block_call(new_blocks[0], &[]);
        let (t0, e0) = if is_or ^ first_inv {
            (sc_dest, first_next)
        } else {
            (first_next, sc_dest)
        };
        body.insts[term.index()] = InstData::Brif {
            cond: first_val,
            then_dest: t0,
            else_dest: e0,
        };
        body.blocks[block.index()].insts.push(term);
        for k in 1..leaves.len() {
            let nb_k = new_blocks[k - 1];
            if let Some(mi) = moved_insts[k] {
                body.blocks[nb_k.index()].insts.push(mi);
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
            && let InstData::Invoke { normal, .. } = body.insts[term.index()]
            && body.block_call(normal).block == entry_block
        {
            return false;
        }
    }
    let mut sites: Vec<Block> = Vec::new();
    for &block in &body.layout {
        let insts = &body.blocks[block.index()].insts;
        if insts.len() < 2 {
            continue;
        }
        let ret = insts[insts.len() - 1];
        let call = insts[insts.len() - 2];
        let InstData::Return { args: ret_args } = body.insts[ret.index()] else {
            continue;
        };
        let InstData::Call {
            callee: nanorust_ir::Callee::Direct(callee),
            ..
        } = body.insts[call.index()]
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
        if crate::alias::escaped_slots(body, &cfg).iter().any(|&e| e) {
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
        let _ret = body.blocks[block.index()].insts.pop().expect("return");
        let call = body.blocks[block.index()].insts.pop().expect("call");
        let InstData::Call { args, .. } = body.insts[call.index()] else {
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

fn run_with(module: Option<&nanorust_ir::Module>, body: &mut Body, _noalias: &[Option<u32>], repair: bool, allow_thread: bool) -> bool {
    let mut changed = remove_unreachable(body);
    let rounds_max = if repair { THREAD_ROUNDS_MAX } else { ROUNDS_MAX };
    for _ in 0..rounds_max {
        let mut round = false;
        if if_convert(module, body) {
            round = true;
            remove_unreachable(body);
        }
        {
            let mut demoted_round = false;
            if has_forwarders(body) && thread_mode(body, repair, allow_thread, &mut demoted_round) {
                round = true;
                remove_unreachable(body);
                if demoted_round {
                    crate::sroa::run(body);
                    crate::dce::run(body);
                }
            }
        }
        round |= merge(body);
        if !round {
            break;
        }
        changed = true;
    }
    if body
        .layout
        .iter()
        .skip(1)
        .any(|block| !body.blocks[block.index()].params.is_empty())
    {
        changed |= forward_params(body);
    }
    if fold_eq_chains_to_switch(body) {
        remove_unreachable(body);
        changed = true;
    }
    if dedup_cold_traps(body) {
        remove_unreachable(body);
        changed = true;
    }
    changed |= repair_invoke_normal_edges(body);
    changed
}

pub fn repair_invoke_normal_edges(body: &mut Body) -> bool {
    let mut has_invoke = false;
    for &block in &body.layout {
        if let Some(term) = body.terminator(block)
            && matches!(body.insts[term.index()], InstData::Invoke { .. })
        {
            has_invoke = true;
            break;
        }
    }
    if !has_invoke {
        return false;
    }
    let entry = body.entry();
    let mut edges_in = vec![0u32; body.blocks.len()];
    for &block in &body.layout {
        let Some(term) = body.terminator(block) else {
            continue;
        };
        crate::cfg::for_each_successor(body, term, |call| {
            let target = body.block_call(call).block.index();
            edges_in[target] = edges_in[target].saturating_add(1);
        });
    }
    let mut repairs: Vec<(Block, BlockCall, Block)> = Vec::new();
    for &block in &body.layout {
        let Some(term) = body.terminator(block) else {
            continue;
        };
        if let InstData::Invoke { normal, cleanup, .. } = body.insts[term.index()] {
            let nb = body.block_call(normal).block;
            let cb = body.block_call(cleanup).block;
            if edges_in[nb.index()] != 1 || nb == cb || nb == entry {
                repairs.push((block, normal, nb));
            }
        }
    }
    if repairs.is_empty() {
        return false;
    }
    let mut after: Vec<Option<Block>> = vec![None; body.blocks.len()];
    let mut param_types: Vec<Type> = Vec::new();
    let mut tramp_params: Vec<Value> = Vec::new();
    let mut orig_args: Vec<Value> = Vec::new();
    for (block, normal, nb) in repairs {
        let tramp = body.make_block();
        body.blocks[tramp.index()].cold = body.blocks[nb.index()].cold;
        param_types.clear();
        for &p in body.block_params(nb) {
            param_types.push(body.value_type(p));
        }
        tramp_params.clear();
        for &ty in &param_types {
            tramp_params.push(body.append_block_param(tramp, ty));
        }
        let fwd = body.make_block_call(nb, &tramp_params);
        body.append_inst(tramp, InstData::Jump { dest: fwd }, &[]);
        orig_args.clear();
        orig_args.extend_from_slice(body.block_call_args(normal));
        set_call(body, normal, tramp, &orig_args);
        after[block.index()] = Some(tramp);
    }
    let mut new_layout = Vec::with_capacity(body.layout.len() + after.len());
    for &block in &body.layout {
        new_layout.push(block);
        if let Some(tramp) = after.get(block.index()).copied().flatten() {
            new_layout.push(tramp);
        }
    }
    body.layout = new_layout;
    true
}

fn dedup_cold_traps(body: &mut Body) -> bool {
    if body.layout.len() < 3 {
        return false;
    }
    let mut is_cleanup = vec![false; body.blocks.len()];
    let mut is_normal = vec![false; body.blocks.len()];
    let mut is_invoke_normal = vec![false; body.blocks.len()];
    for &block in &body.layout {
        let Some(term) = body.terminator(block) else {
            continue;
        };
        match body.insts[term.index()] {
            InstData::Invoke { normal, cleanup, .. } => {
                is_invoke_normal[body.block_call(normal).block.index()] = true;
                is_cleanup[body.block_call(cleanup).block.index()] = true;
            }
            _ => {
                crate::cfg::for_each_successor(body, term, |call| {
                    is_normal[body.block_call(call).block.index()] = true;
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
    let mut remap: Vec<Option<Block>> = vec![None; body.blocks.len()];
    let mut any = false;
    let entry = body.entry();
    for &block in &body.layout {
        if block == entry || is_invoke_normal[block.index()] {
            continue;
        }
        let data = &body.blocks[block.index()];
        let insts = &data.insts;
        let params = body.block_params(block);
        if params.len() > 4 {
            continue;
        }
        let kind = if insts.len() == 1 {
            match body.insts[insts[0].index()] {
                InstData::Trap => TrapKind::Trap,
                InstData::Unreachable => TrapKind::Unreachable,
                _ => continue,
            }
        } else if insts.len() == 2 {
            let is_trap = match body.insts[insts[1].index()] {
                InstData::Trap => true,
                InstData::Unreachable => false,
                _ => continue,
            };
            let InstData::Call {
                callee: nanorust_ir::Callee::Direct(func),
                args,
            } = body.insts[insts[0].index()]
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
        let key = TrapKey {
            is_cleanup: is_cleanup[block.index()],
            is_normal: is_normal[block.index()],
            catch: data.catch,
            cold: data.cold,
            param_len: params.len() as u8,
            params: ptypes,
            kind,
        };
        if let Some(&(_, first)) = canonical.iter().find(|(k, _)| *k == key) {
            remap[block.index()] = Some(first);
            any = true;
        } else {
            canonical.push((key, block));
        }
    }
    if !any {
        return false;
    }
    for call in &mut body.block_calls {
        if let Some(target) = remap[call.block.index()] {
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

fn block_covers_load_before_barrier(body: &Body, blk: Block, base: Value, start: i64, end: i64) -> bool {
    for &inst in &body.blocks[blk.index()].insts {
        let data = body.insts[inst.index()];
        if is_spec_barrier(data) {
            return false;
        }
        if let InstData::Load { ty, flags, addr, offset } = data
            && !flags.volatile
            && let Some((b, s, e)) = load_range(body, addr, i64::from(offset), ty)
            && b == base
            && s <= start
            && end <= e
        {
            return true;
        }
    }
    false
}

fn block_covers_load_after_barrier(body: &Body, blk: Block, base: Value, start: i64, end: i64) -> (bool, bool) {
    let mut saw_barrier = false;
    for &inst in body.blocks[blk.index()].insts.iter().rev() {
        let data = body.insts[inst.index()];
        if is_spec_barrier(data) {
            saw_barrier = true;
            break;
        }
        if let InstData::Load { ty, flags, addr, offset } = data
            && !flags.volatile
            && let Some((b, s, e)) = load_range(body, addr, i64::from(offset), ty)
            && b == base
            && s <= start
            && end <= e
        {
            return (true, false);
        }
    }
    (false, saw_barrier)
}

fn block_has_spec_barrier(body: &Body, blk: Block) -> bool {
    body.blocks[blk.index()]
        .insts
        .iter()
        .any(|&inst| is_spec_barrier(body.insts[inst.index()]))
}

pub(crate) fn paths_have_spec_barrier(body: &Body, cfg: &Cfg, dom: Block, preds: impl Iterator<Item = Block>) -> bool {
    let mut visited = Vec::new();
    let mut stack: Vec<_> = preds.filter(|&b| b != dom).collect();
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
}

fn dom_covers_load(body: &Body, cfg: &Cfg, pred: Block, base: Value, start: i64, end: i64) -> bool {
    let (covered, pred_barrier) = block_covers_load_after_barrier(body, pred, base, start, end);
    if covered {
        return true;
    }
    if pred_barrier {
        return false;
    }
    let mut cur = pred;
    for _ in 0..8 {
        let Some(idom) = cfg.idom_of(cur) else { break };
        if idom == cur {
            break;
        }
        let (dom_covered, _) = block_covers_load_after_barrier(body, idom, base, start, end);
        if dom_covered {
            return !paths_have_spec_barrier(body, cfg, idom, cfg.preds(pred).iter().copied());
        }
        if block_has_spec_barrier(body, idom) {
            break;
        }
        cur = idom;
    }
    false
}

fn safe_speculate_load(
    module: Option<&nanorust_ir::Module>,
    body: &Body,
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
            start >= 0
                && start
                    .checked_add(size)
                    .is_some_and(|end| end <= i64::from(body.slots[slot.index()].size))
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
    dom_covers_load(body, cfg_ref, pred, base, total_off, end)
}

fn safe_speculate_inst(
    module: Option<&nanorust_ir::Module>,
    body: &Body,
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
            if safe_speculate_load(module, body, cfg, pred, merge, flags, addr, i64::from(offset), ty) {
                Some(true)
            } else {
                None
            }
        }
        _ => None,
    }
}

fn simple_jump_arm(
    module: Option<&nanorust_ir::Module>,
    body: &Body,
    cfg: &mut Option<crate::cfg::PooledCfg>,
    pred: Block,
    edges_in: &[usize],
    used_elsewhere: &[bool],
    block: Block,
) -> Option<(Block, Vec<Value>, usize, usize)> {
    if block == body.entry()
        || edges_in[block.index()] != 1
        || body.blocks[block.index()].cold
        || body.blocks[block.index()].catch
        || !body.blocks[block.index()].params.is_empty()
        || used_elsewhere[block.index()]
    {
        return None;
    }
    let insts = &body.blocks[block.index()].insts;
    let (term, rest) = insts.split_last()?;
    if rest.len() > 3 {
        return None;
    }
    let InstData::Jump { dest } = body.insts[term.index()] else {
        return None;
    };
    let call = body.block_call(dest);
    let target = call.block;
    let mut loads = 0usize;
    for &inst in rest {
        let is_load = safe_speculate_inst(module, body, cfg, pred, target, body.insts[inst.index()])?;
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
    match (diffs, last_pair) {
        (0, _) => true,
        (1, Some((va, vb))) => allow_any_single || is_min_max_select(body, cond, va, vb),
        (2, _) => allow_any_single && all_const,
        _ => false,
    }
}

fn hoist_arm_insts(body: &mut Body, dst: Block, arm: Block) {
    let len = body.blocks[arm.index()].insts.len();
    if len <= 1 {
        return;
    }
    let moved: Vec<_> = body.blocks[arm.index()].insts.drain(..len - 1).collect();
    body.blocks[dst.index()].insts.extend(moved);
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
    body.blocks[b.index()].cold
        || matches!(
            body.terminator(b).map(|i| body.insts[i.index()]),
            Some(InstData::Trap | InstData::Unreachable)
        )
}

fn simple_brif_arm(body: &Body, edges_in: &[usize], used_elsewhere: &[bool], block: Block) -> Option<(Value, BlockCall, BlockCall, bool)> {
    if block == body.entry()
        || edges_in[block.index()] != 1
        || body.blocks[block.index()].cold
        || body.blocks[block.index()].catch
        || !body.blocks[block.index()].params.is_empty()
        || used_elsewhere[block.index()]
    {
        return None;
    }
    let insts = &body.blocks[block.index()].insts;
    let (term, rest) = insts.split_last()?;
    if rest.len() > 2 {
        return None;
    }
    for &inst in rest {
        if !safe_short_circuit_inst(body.insts[inst.index()]) {
            return None;
        }
    }
    let InstData::Brif {
        cond,
        then_dest,
        else_dest,
    } = body.insts[term.index()]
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
    let _term = body.blocks[block.index()].insts.pop().expect("brif terminator");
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
    let _term = body.blocks[block.index()].insts.pop().expect("brif terminator");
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

fn if_convert(module: Option<&nanorust_ir::Module>, body: &mut Body) -> bool {
    if body.layout.len() <= 1 {
        return false;
    }
    let edges_in = edge_counts(body);
    let mut arm_candidates: Vec<Block> = Vec::new();
    let mut is_cand = vec![false; body.blocks.len()];
    for &block in &body.layout {
        let Some(term) = body.terminator(block) else { continue };
        if let InstData::Brif { then_dest, else_dest, .. } = body.insts[term.index()] {
            let tb = body.block_call(then_dest).block;
            let eb = body.block_call(else_dest).block;
            if tb != block && edges_in[tb.index()] == 1 && !is_cand[tb.index()] {
                is_cand[tb.index()] = true;
                arm_candidates.push(tb);
            }
            if eb != block && edges_in[eb.index()] == 1 && !is_cand[eb.index()] {
                is_cand[eb.index()] = true;
                arm_candidates.push(eb);
            }
        }
    }
    let used_elsewhere = if arm_candidates.is_empty() {
        vec![false; body.blocks.len()]
    } else {
        values_used_elsewhere(body, &arm_candidates)
    };
    let mut changed = false;
    let mut consumed = vec![false; body.blocks.len()];
    let mut cfg_cache: Option<crate::cfg::PooledCfg> = None;
    for block in body.layout.clone() {
        if consumed[block.index()] {
            continue;
        }
        let Some(term) = body.terminator(block) else { continue };
        let InstData::Brif {
            cond,
            then_dest,
            else_dest,
        } = body.insts[term.index()]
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
                cfg_cache = None;
                emit_select_jump(body, block, [None, None], cond, tb, &t_args, &e_args);
                changed = true;
            }
            continue;
        }
        if tb == block || eb == block {
            continue;
        }
        let t_arm = (!consumed[tb.index()])
            .then(|| simple_jump_arm(module, body, &mut cfg_cache, block, &edges_in, &used_elsewhere, tb))
            .flatten();
        let e_arm = (!consumed[eb.index()])
            .then(|| simple_jump_arm(module, body, &mut cfg_cache, block, &edges_in, &used_elsewhere, eb))
            .flatten();
        if let Some((t_target, t_args, t_len, t_loads)) = &t_arm
            && *t_target == eb
            && !body.blocks[eb.index()].cold
        {
            let e_args = body.list(ec.args).to_vec();
            let bool_diff = is_bool_diff(body, t_args, &e_args);
            let loads_ok = *t_loads <= 1 || bool_diff;
            let allow_any = (*t_loads == 0 && *t_len <= 1) || (*t_len > 0 && bool_diff);
            if loads_ok && selects_ok(body, cond, t_args, &e_args, allow_any) {
                cfg_cache = None;
                emit_select_jump(body, block, [Some(tb), None], cond, eb, t_args, &e_args);
                consumed[tb.index()] = true;
                remove_block(body, tb);
                changed = true;
                continue;
            }
        }
        if let Some((e_target, e_args, e_len, e_loads)) = &e_arm
            && *e_target == tb
            && !body.blocks[tb.index()].cold
        {
            let t_args = body.list(tc.args).to_vec();
            let bool_diff = is_bool_diff(body, &t_args, e_args);
            let loads_ok = *e_loads <= 1 || bool_diff;
            let allow_any = (*e_loads == 0 && *e_len <= 1) || (*e_len > 0 && bool_diff);
            if loads_ok && selects_ok(body, cond, &t_args, e_args, allow_any) {
                cfg_cache = None;
                emit_select_jump(body, block, [None, Some(eb)], cond, tb, &t_args, e_args);
                consumed[eb.index()] = true;
                remove_block(body, eb);
                changed = true;
                continue;
            }
        }
        if let (Some((t_target, t_args, t_len, t_loads)), Some((e_target, e_args, e_len, e_loads))) = (t_arm, e_arm)
            && t_target == e_target
            && t_target != block
            && !body.blocks[t_target.index()].cold
            && t_len + e_len <= 6
        {
            let const_only = |b: Block| {
                body.blocks[b.index()]
                    .insts
                    .iter()
                    .rev()
                    .skip(1)
                    .all(|&i| matches!(body.insts[i.index()], InstData::Iconst { .. } | InstData::Fconst { .. }))
            };
            let bool_diff = is_bool_diff(body, &t_args, &e_args);
            let loads_ok = (t_loads <= 1 && e_loads <= 1) || (t_loads + e_loads <= 2 && bool_diff);
            let allow_any = (t_loads == 0
                && e_loads == 0
                && ((t_len <= 1 && e_len <= 1) || (t_len <= 2 && e_len <= 2 && const_only(tb) && const_only(eb))))
                || (t_len + e_len > 0 && bool_diff);
            if loads_ok && selects_ok(body, cond, &t_args, &e_args, allow_any) {
                cfg_cache = None;
                emit_select_jump(body, block, [Some(tb), Some(eb)], cond, t_target, &t_args, &e_args);
                consumed[tb.index()] = true;
                consumed[eb.index()] = true;
                remove_block(body, tb);
                remove_block(body, eb);
                changed = true;
                continue;
            }
        }
        if !consumed[tb.index()]
            && let Some((c2, m_then, m_else, mid_empty)) = simple_brif_arm(body, &edges_in, &used_elsewhere, tb)
        {
            if same_block_call(body, m_else, else_dest) && (mid_empty || !is_cold_dest(body, m_then) || is_cold_dest(body, else_dest)) {
                cfg_cache = None;
                emit_short_circuit_brif(body, block, tb, cond, false, c2, false, false, m_then, else_dest);
                consumed[tb.index()] = true;
                remove_block(body, tb);
                changed = true;
                continue;
            }
            if same_block_call(body, m_then, else_dest) && (mid_empty || !is_cold_dest(body, m_else) || is_cold_dest(body, else_dest)) {
                cfg_cache = None;
                emit_short_circuit_brif(body, block, tb, cond, false, c2, true, false, m_else, else_dest);
                consumed[tb.index()] = true;
                remove_block(body, tb);
                changed = true;
                continue;
            }
        }
        if !consumed[eb.index()]
            && let Some((c2, m_then, m_else, mid_empty)) = simple_brif_arm(body, &edges_in, &used_elsewhere, eb)
        {
            if same_block_call(body, m_then, then_dest) && (mid_empty || !is_cold_dest(body, m_else) || is_cold_dest(body, then_dest)) {
                cfg_cache = None;
                emit_short_circuit_brif(body, block, eb, cond, false, c2, false, true, then_dest, m_else);
                consumed[eb.index()] = true;
                remove_block(body, eb);
                changed = true;
                continue;
            }
            if same_block_call(body, m_else, then_dest) && (mid_empty || !is_cold_dest(body, m_then) || is_cold_dest(body, then_dest)) {
                cfg_cache = None;
                emit_short_circuit_brif(body, block, eb, cond, true, c2, false, false, m_then, then_dest);
                consumed[eb.index()] = true;
                remove_block(body, eb);
                changed = true;
                continue;
            }
        }
    }
    changed
}

fn depends_on_param(body: &Body, block: Block, value: Value, depth: u32) -> bool {
    if depth > FACT_DEPTH_MAX {
        return false;
    }
    match body.values[value.index()].def {
        ValueDef::Param(owner, _) => owner == block,
        ValueDef::Result(inst, _) if body.blocks[block.index()].insts.contains(&inst) => match body.insts[inst.index()] {
            InstData::Icmp { args, .. } | InstData::Binary { args, .. } => {
                depends_on_param(body, block, args[0], depth + 1) || depends_on_param(body, block, args[1], depth + 1)
            }
            InstData::Select { args } => {
                depends_on_param(body, block, args[0], depth + 1)
                    || depends_on_param(body, block, args[1], depth + 1)
                    || depends_on_param(body, block, args[2], depth + 1)
            }
            InstData::Cast { arg, .. } | InstData::Unary { arg, .. } => depends_on_param(body, block, arg, depth + 1),
            _ => false,
        },
        _ => false,
    }
}

fn candidate(body: &Body, block: Block) -> bool {
    let insts = &body.blocks[block.index()].insts;
    let Some((term, rest)) = insts.split_last() else { return false };
    if rest.len() > THREAD_INSTS_MAX {
        return false;
    }
    match body.insts[term.index()] {
        InstData::Jump { .. } => rest.is_empty(),
        InstData::Brif { cond, .. } => {
            depends_on_param(body, block, cond, 0) || rest.iter().all(|inst| crate::util::is_pure(&body.insts[inst.index()]))
        }
        InstData::Switch { arg, .. } => {
            depends_on_param(body, block, arg, 0) || rest.iter().all(|inst| crate::util::is_pure(&body.insts[inst.index()]))
        }
        _ => false,
    }
}

fn has_forwarders(body: &Body) -> bool {
    body.layout.iter().skip(1).any(|block| candidate(body, *block))
}

fn edge_counts(body: &Body) -> Vec<usize> {
    let mut counts = vec![0usize; body.blocks.len()];
    for block in &body.layout {
        if let Some(term) = body.terminator(*block) {
            crate::cfg::for_each_successor(body, term, |call| counts[body.block_calls[call.index()].block.index()] += 1);
        }
    }
    counts
}

fn param_index(body: &Body, block: Block, value: Value) -> Option<usize> {
    match body.values[value.index()].def {
        ValueDef::Param(owner, index) if owner == block => Some(index as usize),
        _ => None,
    }
}

fn substitute(body: &Body, block: Block, args: &[Value], incoming: &[Value]) -> Vec<Value> {
    args.iter()
        .map(|value| match param_index(body, block, *value) {
            Some(index) => incoming[index],
            None => *value,
        })
        .collect()
}

struct UsedElsewhereScratch {
    owner: Vec<u32>,
    stamp: Vec<u32>,
    epoch: u32,
}

impl UsedElsewhereScratch {
    const fn new() -> Self {
        Self {
            owner: Vec::new(),
            stamp: Vec::new(),
            epoch: 0,
        }
    }
}

thread_local! {
    static USED_SCRATCH: std::cell::RefCell<UsedElsewhereScratch> = const { std::cell::RefCell::new(UsedElsewhereScratch::new()) };
}

fn values_used_elsewhere(body: &Body, blocks: &[Block]) -> Vec<bool> {
    let mut used = vec![false; body.blocks.len()];
    USED_SCRATCH.with(|cell| {
        let mut sc = cell.borrow_mut();
        let n = body.values.len();
        if sc.owner.len() < n {
            sc.owner.resize(n, 0);
            sc.stamp.resize(n, 0);
        }
        sc.epoch = sc.epoch.wrapping_add(1);
        if sc.epoch == 0 {
            sc.stamp.fill(0);
            sc.epoch = 1;
        }
        let epoch = sc.epoch;
        let mut has_any = false;
        for block in blocks {
            for param in &body.blocks[block.index()].params {
                sc.owner[param.index()] = block.0;
                sc.stamp[param.index()] = epoch;
                has_any = true;
            }
            for inst in &body.blocks[block.index()].insts {
                for result in body.inst_results(*inst) {
                    sc.owner[result.index()] = block.0;
                    sc.stamp[result.index()] = epoch;
                    has_any = true;
                }
            }
        }
        if !has_any {
            return;
        }
        for block in &body.layout {
            for inst in &body.blocks[block.index()].insts {
                body.for_each_arg(*inst, |value| {
                    let idx = value.index();
                    if sc.stamp[idx] == epoch {
                        let home = sc.owner[idx];
                        if home != block.0 {
                            used[home as usize] = true;
                        }
                    }
                });
            }
        }
    });
    used
}

fn local_result(body: &Body, block: Block, value: Value) -> bool {
    match body.values[value.index()].def {
        ValueDef::Result(inst, _) => body.blocks[block.index()].insts.contains(&inst),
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

fn known_nonzero(body: &Body, cfg: Option<&Cfg>, value: Value, from: Block) -> bool {
    let Some(cfg) = cfg else { return false };
    let is_ptr = body.value_type(value) == Type::Ptr;
    if matches!(
        crate::util::def_data(body, value),
        Some(InstData::StackAddr { .. } | InstData::DataAddr { .. } | InstData::FuncAddr { .. })
    ) {
        return true;
    }
    let mut block = from;
    for _ in 0..FACT_DEPTH_MAX {
        if is_ptr {
            let insts = &body.blocks[block.index()].insts;
            if insts.len() <= 128 {
                for inst in insts {
                    match body.insts[inst.index()] {
                        InstData::Load { addr, .. } if addr == value => return true,
                        InstData::Store { args, .. } if args[1] == value => return true,
                        _ => {}
                    }
                }
            }
        }
        if cfg.edges_in[block.index()] == 1
            && let Some(pred) = cfg.preds(block).first()
            && let Some(term) = body.terminator(*pred)
            && let InstData::Brif {
                cond,
                then_dest,
                else_dest,
            } = body.insts[term.index()]
            && cond == value
            && body.block_call(then_dest).block == block
            && body.block_call(else_dest).block != block
        {
            return true;
        }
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
    match body.insts[term.index()] {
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
            let jt = &body.jump_tables[table.index()];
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

fn incoming(
    body: &Body,
    cfg: Option<&Cfg>,
    block: Block,
    value: Value,
    edge_args: &[Value],
    edge: &crate::util::Edge,
    depth: u32,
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
        if body.value_type(value).is_int() && known_nonzero(body, cfg, value, edge.from) {
            return Some(Known::NonZero);
        }
        return None;
    }
    match crate::util::def_data(body, value)? {
        InstData::Icmp { cond, args } => {
            let a = incoming(body, cfg, block, args[0], edge_args, edge, depth + 1)?;
            let b = incoming(body, cfg, block, args[1], edge_args, edge, depth + 1)?;
            let ty = body.value_type(args[0]);
            match (a, b, cond) {
                (Known::Const(x), Known::Const(y), _) => Some(Known::Const(u128::from(crate::fold::eval_icmp(ty, cond, x, y)))),
                (Known::NonZero, Known::Const(0), IntCC::Eq) | (Known::Const(0), Known::NonZero, IntCC::Eq) => Some(Known::Const(0)),
                (Known::NonZero, Known::Const(0), IntCC::Ne) | (Known::Const(0), Known::NonZero, IntCC::Ne) => Some(Known::Const(1)),
                _ => None,
            }
        }
        InstData::Select { args } => match incoming(body, cfg, block, args[0], edge_args, edge, depth + 1) {
            Some(Known::Const(0)) => incoming(body, cfg, block, args[2], edge_args, edge, depth + 1),
            Some(Known::Const(_)) | Some(Known::NonZero) => incoming(body, cfg, block, args[1], edge_args, edge, depth + 1),
            None => {
                let t = incoming(body, cfg, block, args[1], edge_args, edge, depth + 1)?;
                let f = incoming(body, cfg, block, args[2], edge_args, edge, depth + 1)?;
                if t == f { Some(t) } else { None }
            }
        },
        InstData::Cast { op, to, arg } => {
            let from_ty = body.value_type(arg);
            if let Some(inner) = incoming(body, cfg, block, arg, edge_args, edge, depth + 1) {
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
            let a = incoming(body, cfg, block, args[0], edge_args, edge, depth + 1)?;
            let b = incoming(body, cfg, block, args[1], edge_args, edge, depth + 1)?;
            match (a, b) {
                (Known::Const(x), Known::Const(y)) => {
                    crate::fold::eval_binary(body.value_type(args[0]), body.value_type(args[1]), op, x, y).map(Known::Const)
                }
                (Known::NonZero, _) | (_, Known::NonZero) if op == BinaryOp::Bor => Some(Known::NonZero),
                _ => None,
            }
        }
        InstData::Unary { op, arg } => match incoming(body, cfg, block, arg, edge_args, edge, depth + 1)? {
            Known::Const(x) => crate::fold::eval_unary(body.value_type(value), op, x).map(Known::Const),
            Known::NonZero => None,
        },
        _ => None,
    }
}

struct Decision {
    block: Block,
    call: BlockCall,
    target: BlockCall,
}

fn thread_mode(body: &mut Body, repair: bool, allow_dup: bool, demoted_any: &mut bool) -> bool {
    let cfg = if repair { Some(crate::cfg::borrow_cfg(body)) } else { None };
    let incoming_edges = incoming_edges(body);
    let entry = body.entry();
    let mut decisions: Vec<Decision> = Vec::new();
    for block in body.layout.clone() {
        if block == entry || body.blocks[block.index()].catch {
            continue;
        }
        if !candidate(body, block) {
            continue;
        }
        let insts = &body.blocks[block.index()].insts;
        let Some((term, rest)) = insts.split_last() else { continue };
        let only_terminator = rest.is_empty();
        if !allow_dup && !only_terminator {
            continue;
        }
        if rest.iter().any(|inst| !crate::util::is_pure(&body.insts[inst.index()])) {
            continue;
        }
        let data = body.insts[term.index()];
        for edge in &incoming_edges[block.index()] {
            if edge.invoke || edge.from == block || decisions.len() >= THREAD_COPIES_MAX {
                continue;
            }
            let edge_args = body.block_call_args(edge.call).to_vec();
            let target = match data {
                InstData::Jump { dest } if only_terminator => Some(dest),
                InstData::Brif {
                    cond,
                    then_dest,
                    else_dest,
                } => match incoming(body, cfg.as_deref(), block, cond, &edge_args, edge, 0) {
                    Some(Known::Const(imm)) => Some(if (imm != 0) != armed(Canary::OptThread) {
                        then_dest
                    } else {
                        else_dest
                    }),
                    Some(Known::NonZero) => Some(if armed(Canary::OptThread) { else_dest } else { then_dest }),
                    None => None,
                },
                InstData::Switch { arg, table } => match incoming(body, cfg.as_deref(), block, arg, &edge_args, edge, 0) {
                    Some(Known::Const(key)) => {
                        let jt = &body.jump_tables[table.index()];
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
            decisions.push(Decision {
                block,
                call: edge.call,
                target,
            });
        }
    }
    if decisions.is_empty() {
        return false;
    }
    let mut threaded: Vec<Block> = decisions.iter().map(|decision| decision.block).collect();
    threaded.sort_unstable();
    threaded.dedup();
    let escaping = values_used_elsewhere(body, &threaded);
    decisions.retain(|decision| {
        let block = decision.block;
        let insts = &body.blocks[block.index()].insts;
        let jump_only = insts.len() == 1 && matches!(body.insts[insts[0].index()], InstData::Jump { .. });
        !escaping[block.index()] || (repair && !jump_only)
    });
    if let Some(first) = decisions
        .iter()
        .find(|decision| escaping[decision.block.index()])
        .map(|decision| decision.block)
    {
        decisions.retain(|decision| decision.block == first);
    }
    let mut mutated_calls = vec![false; body.block_calls.len()];
    let mut read_targets = vec![false; body.block_calls.len()];
    decisions.retain(|decision| {
        let call = decision.call.index();
        let target = decision.target.index();
        if call == target || mutated_calls[call] || mutated_calls[target] || read_targets[call] {
            return false;
        }
        mutated_calls[call] = true;
        read_targets[target] = true;
        true
    });
    let changed = !decisions.is_empty();
    let mut demoted: Vec<(Block, Vec<(Value, StackSlot)>)> = Vec::new();
    for decision in &decisions {
        if escaping[decision.block.index()] && !demoted.iter().any(|(block, _)| *block == decision.block) {
            let slots = demote(body, decision.block);
            demoted.push((decision.block, slots));
        }
    }
    let original: Vec<(Block, Vec<nanorust_ir::Inst>)> = decisions
        .iter()
        .map(|decision| decision.block)
        .map(|block| (block, body.blocks[block.index()].insts.clone()))
        .collect();
    for (decision, (_, insts)) in decisions.iter().zip(&original) {
        let slots = demoted
            .iter()
            .find(|(block, _)| *block == decision.block)
            .map(|(_, slots)| slots.as_slice())
            .unwrap_or(&[]);
        apply(body, decision, insts, slots);
    }
    *demoted_any |= !demoted.is_empty();
    changed
}

fn demote(body: &mut Body, block: Block) -> Vec<(Value, StackSlot)> {
    let mut is_local = vec![false; body.values.len()];
    for &p in &body.blocks[block.index()].params {
        is_local[p.index()] = true;
    }
    for inst in &body.blocks[block.index()].insts {
        for &r in body.inst_results(*inst) {
            is_local[r.index()] = true;
        }
    }
    let mut is_escaping = vec![false; body.values.len()];
    let mut escaping: Vec<Value> = Vec::new();
    for other in &body.layout {
        if *other == block {
            continue;
        }
        for inst in &body.blocks[other.index()].insts {
            body.for_each_arg(*inst, |value| {
                if is_local[value.index()] && !is_escaping[value.index()] {
                    is_escaping[value.index()] = true;
                    escaping.push(value);
                }
            });
        }
    }
    let mut slots: Vec<(Value, StackSlot)> = Vec::with_capacity(escaping.len());
    let mut slot_of_val: Vec<u32> = vec![u32::MAX; is_local.len()];
    let term = body.blocks[block.index()].insts.pop().expect("block has a terminator");
    for value in &escaping {
        let ty = body.value_type(*value);
        let slot = body.make_slot(ty.bytes(), ty.bytes());
        let addr = body.append_inst(block, InstData::StackAddr { slot, offset: 0 }, &[nanorust_ir::Type::Ptr]);
        let addr = body.inst_results(addr)[0];
        body.append_inst(
            block,
            InstData::Store {
                flags: nanorust_ir::MemFlags::aligned(ty.bytes()),
                offset: 0,
                args: [*value, addr],
            },
            &[],
        );
        slot_of_val[value.index()] = slot.0;
        slots.push((*value, slot));
    }
    body.blocks[block.index()].insts.push(term);
    for other in body.layout.clone() {
        if other == block {
            continue;
        }
        let insts = body.blocks[other.index()].insts.clone();
        let mut out: Vec<nanorust_ir::Inst> = Vec::with_capacity(insts.len());
        for inst in insts {
            let mut used: Vec<Value> = Vec::new();
            body.for_each_arg(inst, |value| {
                if value.index() < is_escaping.len() && is_escaping[value.index()] && !used.contains(&value) {
                    used.push(value);
                }
            });
            let mut map: Vec<(Value, Value)> = Vec::new();
            for value in used {
                let ty = body.value_type(value);
                let slot = StackSlot(slot_of_val[value.index()]);
                let addr = body.make_inst(
                    InstData::StackAddr {
                        slot: nanorust_ir::StackSlot(slot.0),
                        offset: 0,
                    },
                    &[nanorust_ir::Type::Ptr],
                );
                out.push(addr);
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
                out.push(load);
                map.push((value, body.inst_results(load)[0]));
            }
            if !map.is_empty() {
                let lookup = |v: Value| -> Value {
                    for &(from, to) in &map {
                        if v == from {
                            return to;
                        }
                    }
                    v
                };
                let mut data = body.insts[inst.index()];
                Body::map_direct_args(&mut data, lookup);
                body.insts[inst.index()] = data;
                let list_range = match data {
                    InstData::Call { args, .. }
                    | InstData::TailCall { args, .. }
                    | InstData::Invoke { args, .. }
                    | InstData::Return { args }
                    | InstData::Arm { args, .. }
                    | InstData::X86 { args, .. } => Some(args.range()),
                    _ => None,
                };
                if let Some(range) = list_range {
                    for slot in &mut body.pool[range] {
                        *slot = lookup(*slot);
                    }
                }
                if data.is_terminator() {
                    let mut calls: Vec<BlockCall> = Vec::new();
                    crate::cfg::for_each_successor(body, inst, |c| calls.push(c));
                    for call in calls {
                        let range = body.block_calls[call.index()].args.range();
                        for slot in &mut body.pool[range] {
                            *slot = lookup(*slot);
                        }
                    }
                }
            }
            out.push(inst);
        }
        body.blocks[other.index()].insts = out;
    }
    slots
}

fn apply(body: &mut Body, decision: &Decision, insts: &[nanorust_ir::Inst], slots: &[(Value, StackSlot)]) {
    let block = decision.block;
    let edge_args = body.block_call_args(decision.call).to_vec();
    let target = body.block_call(decision.target);
    let args = body.list(target.args).to_vec();
    let rest: Vec<nanorust_ir::Inst> = insts[..insts.len() - 1].to_vec();
    let rest = rest.as_slice();
    let needs_copy = args.iter().any(|value| local_result(body, block, *value)) || !slots.is_empty();
    if !needs_copy {
        let new_args = substitute(body, block, &args, &edge_args);
        set_call(body, decision.call, target.block, &new_args);
        return;
    }
    let copy = body.make_block();
    body.blocks[copy.index()].cold = body.blocks[block.index()].cold;
    let mut map: Vec<(Value, Value)> = Vec::new();
    for (param, arg) in body.blocks[block.index()].params.clone().iter().zip(&edge_args) {
        map.push((*param, *arg));
    }
    for inst in rest {
        let mut data = body.insts[inst.index()];
        Body::map_direct_args(&mut data, |value| {
            map.iter().find(|(from, _)| *from == value).map_or(value, |(_, to)| *to)
        });
        let types: Vec<nanorust_ir::Type> = body.inst_results(*inst).iter().map(|value| body.value_type(*value)).collect();
        let fresh = body.append_inst(copy, data, &types);
        let olds = body.inst_results(*inst).to_vec();
        let news = body.inst_results(fresh).to_vec();
        for (old, new) in olds.into_iter().zip(news) {
            map.push((old, new));
        }
    }
    let mapped: Vec<Value> = args
        .iter()
        .map(|value| map.iter().find(|(from, _)| *from == *value).map_or(*value, |(_, to)| *to))
        .collect();
    let dest = body.make_block_call(target.block, &mapped);
    body.append_inst(copy, InstData::Jump { dest }, &[]);
    set_call(body, decision.call, copy, &[]);
    let at = body
        .layout
        .iter()
        .position(|candidate| *candidate == block)
        .expect("threaded block placed");
    body.layout.insert(at, copy);
}

fn merge(body: &mut Body) -> bool {
    let entry = body.entry();
    let mut edges_in = edge_counts(body);
    let mut repl = Repl::new(body);
    let mut changed = false;
    for block in body.layout.clone() {
        if body.blocks[block.index()].insts.is_empty() {
            continue;
        }
        while let Some(term) = body.terminator(block) {
            let InstData::Jump { dest } = body.insts[term.index()] else { break };
            let call = body.block_call(dest);
            let next = call.block;
            if next == block || next == entry || edges_in[next.index()] != 1 || body.blocks[next.index()].catch {
                break;
            }
            let mut args = body.list(call.args).to_vec();
            let params = std::mem::take(&mut body.blocks[next.index()].params);
            if armed(Canary::OptCfg) && args.len() >= 2 && body.value_type(args[0]) == body.value_type(args[args.len() - 1]) {
                let last = args[args.len() - 1];
                args[0] = last;
            }
            for (param, arg) in params.iter().zip(&args) {
                repl.set(*param, *arg);
                body.values[param.index()].def = ValueDef::Unused;
            }
            let moved = std::mem::take(&mut body.blocks[next.index()].insts);
            let insts = &mut body.blocks[block.index()].insts;
            insts.pop();
            insts.extend(moved);
            edges_in[next.index()] = 0;
            remove_block(body, next);
            changed = true;
        }
    }
    repl.apply(body);
    changed
}

fn forward_params(body: &mut Body) -> bool {
    let incoming = incoming_edges(body);
    let entry = body.entry();
    let mut repl = Repl::new(body);
    let mut changed = false;
    for block in body.layout.clone() {
        let edges = &incoming[block.index()];
        if block == entry || edges.is_empty() || edges.iter().any(|edge| edge.cleanup) || body.blocks[block.index()].params.is_empty() {
            continue;
        }
        let params = body.blocks[block.index()].params.clone();
        let mut keep = vec![true; params.len()];
        for (index, param) in params.iter().enumerate() {
            let mut unique: Option<Value> = None;
            let mut single = true;
            for edge in edges {
                let arg = repl.get(body.block_call_args(edge.call)[index]);
                if arg == *param {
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
                repl.set(*param, value);
                keep[index] = false;
            }
        }
        if params.len() <= DEDUP_PARAMS_MAX {
            for later in 0..params.len() {
                if !keep[later] {
                    continue;
                }
                for earlier in 0..later {
                    if !keep[earlier] || body.value_type(params[earlier]) != body.value_type(params[later]) {
                        continue;
                    }
                    let pair = [params[earlier], params[later]];
                    let same = edges.iter().all(|edge| {
                        let args = body.block_call_args(edge.call);
                        let first = repl.get(args[earlier]);
                        let second = repl.get(args[later]);
                        first == second || (pair.contains(&first) && pair.contains(&second))
                    });
                    if same {
                        repl.set(params[later], params[earlier]);
                        keep[later] = false;
                        break;
                    }
                }
            }
        }
        if keep.iter().all(|flag| *flag) {
            continue;
        }
        changed = true;
        for edge in edges {
            let args: Vec<Value> = body
                .block_call_args(edge.call)
                .iter()
                .zip(&keep)
                .filter(|(_, keep)| **keep)
                .map(|(value, _)| *value)
                .collect();
            let list = body.make_list(&args);
            body.block_calls[edge.call.index()].args = list;
        }
        crate::util::remove_params(body, block, &keep);
    }
    repl.apply(body);
    changed
}

struct ConstSinkScratch {
    val_lca: Vec<u32>,
    in_loop: Vec<bool>,
    work: Vec<Block>,
    moves: Vec<(Block, nanorust_ir::Inst)>,
    keep: Vec<nanorust_ir::Inst>,
}

impl ConstSinkScratch {
    const fn new() -> Self {
        Self {
            val_lca: Vec::new(),
            in_loop: Vec::new(),
            work: Vec::new(),
            moves: Vec::new(),
            keep: Vec::new(),
        }
    }
}

thread_local! {
    static CONST_SINK_SCRATCH: std::cell::RefCell<ConstSinkScratch> = const { std::cell::RefCell::new(ConstSinkScratch::new()) };
}

fn dom_lca(cfg: &Cfg, mut a: Block, mut b: Block) -> Block {
    while a != b {
        if cfg.order[a.index()] > cfg.order[b.index()] {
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
    let has_entry_const = body.blocks[entry.index()]
        .insts
        .iter()
        .any(|inst| matches!(body.insts[inst.index()], InstData::Iconst { .. } | InstData::Fconst { .. }));
    if !has_entry_const {
        return false;
    }
    let cfg = crate::cfg::borrow_cfg(body);
    CONST_SINK_SCRATCH.with(|cell| {
        let mut sc = cell.borrow_mut();
        let nb = body.blocks.len();
        let nv = body.values.len();
        sc.val_lca.clear();
        sc.val_lca.resize(nv, u32::MAX);
        sc.in_loop.clear();
        sc.in_loop.resize(nb, false);
        sc.work.clear();
        for &b in &cfg.rpo {
            let bo = cfg.order[b.index()];
            if let Some(term) = body.terminator(b) {
                crate::cfg::for_each_successor(body, term, |call| {
                    let target = body.block_calls[call.index()].block;
                    let ti = target.index();
                    if cfg.reachable(target) && cfg.order[ti] <= bo {
                        sc.in_loop[ti] = true;
                        if !sc.in_loop[b.index()] {
                            sc.in_loop[b.index()] = true;
                            sc.work.push(b);
                        }
                        while let Some(cur) = sc.work.pop() {
                            if cur == target {
                                continue;
                            }
                            for &pred in cfg.preds(cur) {
                                let pi = pred.index();
                                if cfg.reachable(pred) && cfg.order[pi] >= cfg.order[ti] && !sc.in_loop[pi] {
                                    sc.in_loop[pi] = true;
                                    sc.work.push(pred);
                                }
                            }
                        }
                    }
                });
            }
        }
        for &b in &cfg.rpo {
            for &inst in &body.blocks[b.index()].insts {
                body.for_each_arg(inst, |v| {
                    let vi = v.index();
                    let cur = sc.val_lca[vi];
                    sc.val_lca[vi] = if cur == u32::MAX {
                        b.0
                    } else if cur == b.0 {
                        cur
                    } else {
                        dom_lca(&cfg, Block(cur), b).0
                    };
                });
            }
        }
        sc.moves.clear();
        sc.keep.clear();
        let entry_insts = std::mem::take(&mut body.blocks[entry.index()].insts);
        for inst in entry_insts {
            if matches!(body.insts[inst.index()], InstData::Iconst { .. } | InstData::Fconst { .. }) {
                let res = body.inst_results(inst)[0];
                let target_raw = sc.val_lca[res.index()];
                if target_raw != u32::MAX && target_raw != entry.0 {
                    let mut target = Block(target_raw);
                    while target != entry && (sc.in_loop[target.index()] || body.blocks[target.index()].catch) {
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
        body.blocks[entry.index()].insts = std::mem::take(&mut sc.keep);
        if sc.moves.is_empty() {
            return false;
        }
        let mut i = sc.moves.len();
        while i > 0 {
            i -= 1;
            let (target, inst) = sc.moves[i];
            body.blocks[target.index()].insts.insert(0, inst);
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
    } else if let Some(k) = crate::util::iconst_of(body, a) {
        Some((b, k & ty.mask()))
    } else {
        None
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
    let insts = &body.blocks[block.index()].insts;
    for &arg in args {
        let resolved = body.resolve(arg);
        if let ValueDef::Result(def_inst, _) = body.values[resolved.index()].def
            && insts.contains(&def_inst)
        {
            return true;
        }
    }
    false
}

fn pure_eq_chain_block(body: &Body, block: Block) -> bool {
    let insts = &body.blocks[block.index()].insts;
    let Some((_, rest)) = insts.split_last() else {
        return false;
    };
    if rest.len() > 24 {
        return false;
    }
    rest.iter().all(|&i| {
        matches!(
            body.insts[i.index()],
            InstData::Iconst { .. }
                | InstData::Icmp { .. }
                | InstData::Binary {
                    op: BinaryOp::Bor | BinaryOp::Band,
                    ..
                }
        )
    })
}

fn fold_eq_chains_to_switch(body: &mut Body) -> bool {
    if body.layout.len() <= 1 {
        return false;
    }
    let edges_in = edge_counts(body);
    let mut candidates = Vec::new();
    for &block in &body.layout {
        if block != body.entry()
            && edges_in[block.index()] == 1
            && body.blocks[block.index()].params.is_empty()
            && !body.blocks[block.index()].cold
            && !body.blocks[block.index()].catch
            && pure_eq_chain_block(body, block)
        {
            candidates.push(block);
        }
    }
    let used_elsewhere = if candidates.is_empty() {
        vec![false; body.blocks.len()]
    } else {
        values_used_elsewhere(body, &candidates)
    };
    let mut consumed = vec![false; body.blocks.len()];
    let mut changed = false;
    let order = body.layout.clone();
    for block in order {
        if consumed[block.index()] {
            continue;
        }
        let Some(term) = body.terminator(block) else {
            continue;
        };
        let InstData::Brif {
            cond,
            then_dest,
            else_dest,
        } = body.insts[term.index()]
        else {
            continue;
        };
        let Some((arg, first_keys, first_hit, mut cur_next)) = extract_brif_eq_set(body, cond, then_dest, else_dest) else {
            continue;
        };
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
            if nb == body.entry()
                || consumed[nb.index()]
                || !seen.insert(nb)
                || edges_in[nb.index()] != 1
                || !body.blocks[nb.index()].params.is_empty()
                || body.blocks[nb.index()].cold
                || body.blocks[nb.index()].catch
                || used_elsewhere[nb.index()]
                || !pure_eq_chain_block(body, nb)
            {
                break;
            }
            let Some(nterm) = body.terminator(nb) else {
                break;
            };
            match body.insts[nterm.index()] {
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
                    let tdata = body.jump_tables[table.index()].clone();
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
        let bitmask_ok = all_same && uspan <= 64 && i32::try_from(ulow as i64).is_ok() && ulow <= i32::MAX as u128;
        let table_ok = !absorbed.is_empty()
            && (count >= 8
                || (count >= 4 && {
                    let low = ty.sign_extend(ulow);
                    let high = ty.sign_extend(uhigh);
                    high >= low
                        && (high - low) as u128 + 1 <= u128::from(count) * 4
                        && (high - low) as u128 + 1 <= 256
                        && i32::try_from(low).is_ok()
                }));
        if !bitmask_ok && !table_ok {
            continue;
        }
        let table = body.make_jump_table(cases, default_dest);
        body.insts[term.index()] = InstData::Switch { arg, table };
        for nb in absorbed {
            consumed[nb.index()] = true;
            remove_block(body, nb);
        }
        changed = true;
    }
    changed
}

fn is_unreachable_target(body: &Body, mut call: BlockCall) -> bool {
    for _ in 0..3 {
        let block = body.block_call(call).block;
        let insts = &body.blocks[block.index()].insts;
        if insts.len() != 1 {
            return false;
        }
        match body.insts[insts[0].index()] {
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
        match body.insts[term.index()] {
            InstData::Brif { then_dest, else_dest, .. } => {
                let then_u = is_unreachable_target(body, then_dest);
                let else_u = is_unreachable_target(body, else_dest);
                if then_u && else_u {
                    body.insts[term.index()] = InstData::Unreachable;
                    changed = true;
                } else if then_u {
                    body.insts[term.index()] = InstData::Jump { dest: else_dest };
                    changed = true;
                } else if else_u {
                    body.insts[term.index()] = InstData::Jump { dest: then_dest };
                    changed = true;
                }
            }
            InstData::Switch { arg, table } => {
                let default = body.jump_tables[table.index()].default;
                let cases = body.jump_tables[table.index()].cases.clone();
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
                        body.jump_tables[table.index()].cases = live;
                        changed = true;
                    }
                    continue;
                }
                match live.len() {
                    0 => {
                        body.insts[term.index()] = InstData::Unreachable;
                        changed = true;
                    }
                    1 => {
                        body.insts[term.index()] = InstData::Jump { dest: live[0].1 };
                        changed = true;
                    }
                    2 => {
                        let (v0, t0) = live[0];
                        let (v1, t1) = live[1];
                        if v0 == 0 {
                            body.insts[term.index()] = InstData::Brif {
                                cond: arg,
                                then_dest: t1,
                                else_dest: t0,
                            };
                        } else if v1 == 0 {
                            body.insts[term.index()] = InstData::Brif {
                                cond: arg,
                                then_dest: t0,
                                else_dest: t1,
                            };
                        } else {
                            let ty = body.value_type(arg);
                            let saved_term = body.blocks[block.index()].insts.pop().expect("terminator");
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
                            body.blocks[block.index()].insts.push(saved_term);
                            body.insts[term.index()] = InstData::Brif {
                                cond: c_val,
                                then_dest: t0,
                                else_dest: t1,
                            };
                        }
                        changed = true;
                    }
                    _ => {
                        let (_, new_def) = live.pop().expect("live cases non-empty");
                        body.jump_tables[table.index()].cases = live;
                        body.jump_tables[table.index()].default = new_def;
                        changed = true;
                    }
                }
            }
            _ => {}
        }
    }
    changed
}
