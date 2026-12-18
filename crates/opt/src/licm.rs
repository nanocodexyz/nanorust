use crate::alias::{Loc, LoopMemoryBase, Memory, Root, call_may_unwind, escapes_with_owners_nc_into, root_of};
use crate::cfg::Cfg;
use crate::cfgopt::{is_spec_barrier, paths_have_spec_barrier};
use crate::util::{can_trap, iconst_of, incoming_edges, is_pure, remove_unreachable, set_call};
use nanorust_ir::{Block, Body, DataInit, Inst, InstData, MemFlags, Module, Type, Value};
use nanorust_sim_core::{Canary, armed};

pub const LOOP_BLOCKS_MAX: usize = 4096;
pub const ROUNDS_MAX: u32 = 16;

struct Loop {
    header: Block,
    blocks: Vec<Block>,
}

fn find_loops_into(body: &Body, cfg: &Cfg, loops: &mut Vec<Loop>, loop_count: &mut usize, in_loop: &mut Vec<bool>, work: &mut Vec<Block>) {
    *loop_count = 0;
    in_loop.clear();
    in_loop.resize(body.blocks.len(), false);
    for &header in &cfg.rpo {
        work.clear();
        for &pred in cfg.preds(header) {
            if cfg.dominates(header, pred) {
                work.push(pred);
            }
        }
        if work.is_empty() {
            continue;
        }
        if *loop_count == loops.len() {
            loops.push(Loop {
                header,
                blocks: Vec::new(),
            });
        }
        let lp = &mut loops[*loop_count];
        lp.header = header;
        lp.blocks.clear();
        in_loop[header.index()] = true;
        lp.blocks.push(header);
        while let Some(block) = work.pop() {
            if in_loop[block.index()] {
                continue;
            }
            in_loop[block.index()] = true;
            lp.blocks.push(block);
            for &pred in cfg.preds(block) {
                if !in_loop[pred.index()] {
                    work.push(pred);
                }
            }
        }
        for &b in &lp.blocks {
            in_loop[b.index()] = false;
        }
        if lp.blocks.len() <= LOOP_BLOCKS_MAX {
            *loop_count += 1;
        }
    }
    loops[..*loop_count].sort_by_key(|lp| lp.blocks.len());
}

fn find_loops(body: &Body, cfg: &Cfg) -> Vec<Loop> {
    let mut loops = Vec::new();
    let mut count = 0usize;
    let mut in_loop = Vec::new();
    let mut work = Vec::new();
    find_loops_into(body, cfg, &mut loops, &mut count, &mut in_loop, &mut work);
    loops.truncate(count);
    loops
}

fn existing_preheader(body: &Body, cfg: &Cfg, lp: &Loop, in_loop: &[bool]) -> Option<Block> {
    if cfg.edges_in[lp.header.index()] as usize != cfg.preds(lp.header).len() {
        return None;
    }
    let mut found: Option<Block> = None;
    for &pred in cfg.preds(lp.header) {
        if !in_loop[pred.index()] {
            if found.is_some() {
                return None;
            }
            found = Some(pred);
        }
    }
    let pred = found?;
    let term = body.terminator(pred)?;
    if matches!(body.insts[term.index()], InstData::Jump { .. }) {
        return Some(pred);
    }
    None
}

fn make_preheader(body: &mut Body, lp: &Loop, in_loop: &[bool]) -> bool {
    if body.blocks[lp.header.index()].catch {
        return false;
    }
    let incoming = incoming_edges(body);
    let outside_edges: Vec<_> = incoming[lp.header.index()]
        .iter()
        .filter(|edge| !in_loop[edge.from.index()])
        .collect();
    if outside_edges.is_empty() || outside_edges.iter().any(|edge| edge.invoke) {
        return false;
    }
    let header = lp.header;
    let fresh = body.make_block();
    let types: Vec<_> = body.block_params(header).iter().map(|param| body.value_type(*param)).collect();
    let params: Vec<Value> = types.iter().map(|ty| body.append_block_param(fresh, *ty)).collect();
    for edge in outside_edges {
        let args = body.block_call_args(edge.call).to_vec();
        set_call(body, edge.call, fresh, &args);
    }
    let dest = body.make_block_call(header, &params);
    let jump = body.make_inst(InstData::Jump { dest }, &[]);
    body.blocks[fresh.index()].insts.push(jump);
    let at = body.layout.iter().position(|block| *block == header).expect("header placed");
    body.layout.insert(at, fresh);
    true
}

pub const INT_LIVE_BUDGET_CALL: usize = 10;
pub const FLOAT_LIVE_BUDGET_CALL: usize = 0;
pub const INT_LIVE_BUDGET_NOCALL: usize = 14;
pub const FLOAT_LIVE_BUDGET_NOCALL: usize = 12;
pub const CALL_CHEAP_HOIST_CAP: usize = 6;

fn is_trivial_materializable(data: &InstData) -> bool {
    match data {
        InstData::Iconst { ty, imm } => *ty != Type::V128 || *imm == 0 || *imm == u128::MAX,
        InstData::Fconst { .. } | InstData::StackAddr { .. } | InstData::FuncAddr { .. } | InstData::DataAddr { .. } => true,
        _ => false,
    }
}

fn is_cheap_alu(data: &InstData) -> bool {
    matches!(
        data,
        InstData::Binary {
            op: nanorust_ir::BinaryOp::Iadd
                | nanorust_ir::BinaryOp::Isub
                | nanorust_ir::BinaryOp::Band
                | nanorust_ir::BinaryOp::Bor
                | nanorust_ir::BinaryOp::Bxor
                | nanorust_ir::BinaryOp::Ishl
                | nanorust_ir::BinaryOp::Ushr
                | nanorust_ir::BinaryOp::Sshr,
            ..
        } | InstData::Cast { .. }
            | InstData::Icmp { .. }
    )
}

fn hoist_rank(data: &InstData) -> u8 {
    match data {
        InstData::Load { .. } => 0,
        InstData::Binary {
            op:
                nanorust_ir::BinaryOp::Sdiv
                | nanorust_ir::BinaryOp::Udiv
                | nanorust_ir::BinaryOp::Srem
                | nanorust_ir::BinaryOp::Urem
                | nanorust_ir::BinaryOp::Fdiv
                | nanorust_ir::BinaryOp::Imul
                | nanorust_ir::BinaryOp::Fmul
                | nanorust_ir::BinaryOp::Fadd
                | nanorust_ir::BinaryOp::Fsub,
            ..
        } => 1,
        other if is_cheap_alu(other) => 3,
        _ => 2,
    }
}

fn value_is_float_class(ty: Type) -> bool {
    ty.is_float() || ty == Type::V128
}

struct SelectScratch {
    epoch: u32,
    cand_of_val_gen: Vec<u32>,
    cand_of_val: Vec<u32>,
    is_cand_gen: Vec<u32>,
    is_root: Vec<bool>,
    outside_uses_gen: Vec<u32>,
    outside_uses: Vec<u32>,
    live_in_gen: Vec<u32>,
    roots: Vec<(u8, usize)>,
    kept: Vec<bool>,
    dep_stack: Vec<usize>,
    cand_arg_uses_gen: Vec<u32>,
    cand_arg_uses: Vec<u32>,
    cand_arg_seen_gen: Vec<u32>,
    cand_arg_seen: Vec<u32>,
    cone: Vec<usize>,
    in_cone: Vec<bool>,
    cone_arg_uses: Vec<(Value, u32)>,
}

impl SelectScratch {
    const fn new() -> Self {
        Self {
            epoch: 0,
            cand_of_val_gen: Vec::new(),
            cand_of_val: Vec::new(),
            is_cand_gen: Vec::new(),
            is_root: Vec::new(),
            outside_uses_gen: Vec::new(),
            outside_uses: Vec::new(),
            live_in_gen: Vec::new(),
            roots: Vec::new(),
            kept: Vec::new(),
            dep_stack: Vec::new(),
            cand_arg_uses_gen: Vec::new(),
            cand_arg_uses: Vec::new(),
            cand_arg_seen_gen: Vec::new(),
            cand_arg_seen: Vec::new(),
            cone: Vec::new(),
            in_cone: Vec::new(),
            cone_arg_uses: Vec::new(),
        }
    }

    fn bump(&mut self, nvals: usize, ninsts: usize, count: usize) -> u32 {
        self.epoch = self.epoch.wrapping_add(1);
        if self.epoch == 0 {
            self.cand_of_val_gen.fill(0);
            self.is_cand_gen.fill(0);
            self.outside_uses_gen.fill(0);
            self.live_in_gen.fill(0);
            self.cand_arg_uses_gen.fill(0);
            self.cand_arg_seen_gen.fill(0);
            self.epoch = 1;
        }
        if self.cand_of_val_gen.len() < nvals {
            self.cand_of_val_gen.resize(nvals, 0);
            self.cand_of_val.resize(nvals, u32::MAX);
            self.outside_uses_gen.resize(nvals, 0);
            self.outside_uses.resize(nvals, 0);
            self.live_in_gen.resize(nvals, 0);
            self.cand_arg_uses_gen.resize(nvals, 0);
            self.cand_arg_uses.resize(nvals, 0);
            self.cand_arg_seen_gen.resize(nvals, 0);
            self.cand_arg_seen.resize(nvals, u32::MAX);
        }
        if self.is_cand_gen.len() < ninsts {
            self.is_cand_gen.resize(ninsts, 0);
        }
        self.is_root.clear();
        self.is_root.resize(count, false);
        self.roots.clear();
        self.kept.clear();
        self.kept.resize(count, false);
        self.dep_stack.clear();
        self.cone.clear();
        self.in_cone.clear();
        self.in_cone.resize(count, false);
        self.cone_arg_uses.clear();
        self.epoch
    }
}

#[allow(clippy::too_many_arguments)]
fn select_candidates_into(
    body: &Body,
    lp: &Loop,
    in_loop: &[bool],
    defined_in: &[u32],
    has_calls: bool,
    candidates: &[(Block, Inst)],
    trap_deps: &[Option<usize>],
    ss: &mut SelectScratch,
    out: &mut Vec<(Block, Inst)>,
) {
    out.clear();
    if candidates.is_empty() {
        return;
    }
    if armed(Canary::OptLicm) {
        out.extend_from_slice(candidates);
        return;
    }
    let count = candidates.len();
    let ep = ss.bump(body.values.len(), body.insts.len(), count);
    for (idx, (_, inst)) in candidates.iter().enumerate() {
        for result in body.inst_results(*inst) {
            let vi = result.index();
            ss.cand_of_val_gen[vi] = ep;
            ss.cand_of_val[vi] = idx as u32;
        }
        ss.is_cand_gen[inst.index()] = ep;
    }
    let mut live_int = 0usize;
    let mut live_float = 0usize;
    for &param in body.block_params(lp.header) {
        if value_is_float_class(body.value_type(param)) {
            live_float += 1;
        } else {
            live_int += 1;
        }
    }
    for block in &lp.blocks {
        let cold = body.blocks[block.index()].cold;
        for inst in &body.blocks[block.index()].insts {
            let non_cand = ss.is_cand_gen[inst.index()] != ep;
            body.for_each_arg(*inst, |value| {
                let vi = value.index();
                if non_cand && ss.cand_of_val_gen[vi] == ep {
                    ss.is_root[ss.cand_of_val[vi] as usize] = true;
                }
                let def_blk = defined_in.get(vi).copied().unwrap_or(u32::MAX);
                let outside = def_blk == u32::MAX || !in_loop[def_blk as usize];
                if outside {
                    if non_cand && !cold {
                        if ss.outside_uses_gen[vi] != ep {
                            ss.outside_uses_gen[vi] = ep;
                            ss.outside_uses[vi] = 1;
                        } else {
                            ss.outside_uses[vi] = ss.outside_uses[vi].saturating_add(1);
                        }
                    }
                    if !cold && ss.live_in_gen[vi] != ep {
                        ss.live_in_gen[vi] = ep;
                        let trivial = crate::util::def_data(body, value).is_some_and(|d| is_trivial_materializable(&d));
                        if !trivial {
                            if value_is_float_class(body.value_type(value)) {
                                live_float += 1;
                            } else {
                                live_int += 1;
                            }
                        }
                    }
                }
            });
        }
    }
    let (int_budget, float_budget) = if has_calls {
        (INT_LIVE_BUDGET_CALL, FLOAT_LIVE_BUDGET_CALL)
    } else {
        (INT_LIVE_BUDGET_NOCALL, FLOAT_LIVE_BUDGET_NOCALL)
    };
    for idx in 0..count {
        if ss.is_root[idx] {
            ss.roots.push((hoist_rank(&body.insts[candidates[idx].1.index()]), idx));
        }
    }
    ss.roots.sort_unstable();
    for (idx, (_, inst)) in candidates.iter().enumerate() {
        let mark = idx as u32;
        body.for_each_arg(*inst, |arg| {
            let vi = arg.index();
            if ss.cand_arg_seen_gen[vi] != ep || ss.cand_arg_seen[vi] != mark {
                ss.cand_arg_seen_gen[vi] = ep;
                ss.cand_arg_seen[vi] = mark;
                if ss.cand_arg_uses_gen[vi] != ep {
                    ss.cand_arg_uses_gen[vi] = ep;
                    ss.cand_arg_uses[vi] = 1;
                } else {
                    ss.cand_arg_uses[vi] = ss.cand_arg_uses[vi].saturating_add(1);
                }
            }
        });
    }
    for ri in 0..ss.roots.len() {
        let root_idx = ss.roots[ri].1;
        if ss.kept[root_idx] {
            continue;
        }
        let root_data = body.insts[candidates[root_idx].1.index()];
        if is_trivial_materializable(&root_data) {
            continue;
        }
        ss.cone.clear();
        ss.dep_stack.clear();
        ss.dep_stack.push(root_idx);
        ss.in_cone[root_idx] = true;
        while let Some(cur) = ss.dep_stack.pop() {
            ss.cone.push(cur);
            if let Some(dep) = trap_deps[cur]
                && !ss.kept[dep]
                && !ss.in_cone[dep]
            {
                ss.in_cone[dep] = true;
                ss.dep_stack.push(dep);
            }
            body.for_each_arg(candidates[cur].1, |arg| {
                let vi = arg.index();
                if ss.cand_of_val_gen[vi] == ep {
                    let dep = ss.cand_of_val[vi] as usize;
                    if !ss.kept[dep] && !ss.in_cone[dep] {
                        ss.in_cone[dep] = true;
                        ss.dep_stack.push(dep);
                    }
                }
            });
        }
        let mut add_int = 0usize;
        let mut add_float = 0usize;
        for &c in &ss.cone {
            if ss.is_root[c] {
                for result in body.inst_results(candidates[c].1) {
                    if value_is_float_class(body.value_type(*result)) {
                        add_float += 1;
                    } else {
                        add_int += 1;
                    }
                }
            }
        }
        let mut freed_int = 0usize;
        let mut freed_float = 0usize;
        ss.cone_arg_uses.clear();
        for &c in &ss.cone {
            let mark = (c as u32) | 0x8000_0000;
            body.for_each_arg(candidates[c].1, |arg| {
                let vi = arg.index();
                if ss.cand_arg_seen_gen[vi] == ep && ss.cand_arg_seen[vi] == mark {
                    return;
                }
                ss.cand_arg_seen_gen[vi] = ep;
                ss.cand_arg_seen[vi] = mark;
                let def_blk = defined_in.get(vi).copied().unwrap_or(u32::MAX);
                let outside = def_blk == u32::MAX || !in_loop[def_blk as usize];
                let out_uses = if ss.outside_uses_gen[vi] == ep { ss.outside_uses[vi] } else { 0 };
                if outside && out_uses == 0 {
                    if let Some(entry) = ss.cone_arg_uses.iter_mut().find(|(v, _)| *v == arg) {
                        entry.1 += 1;
                    } else {
                        ss.cone_arg_uses.push((arg, 1));
                    }
                }
            });
        }
        for &(arg, used_here) in &ss.cone_arg_uses {
            let vi = arg.index();
            let cur_uses = if ss.cand_arg_uses_gen[vi] == ep { ss.cand_arg_uses[vi] } else { 0 };
            if cur_uses == used_here {
                let trivial = crate::util::def_data(body, arg).is_some_and(|d| is_trivial_materializable(&d));
                if !trivial {
                    if value_is_float_class(body.value_type(arg)) {
                        freed_float += 1;
                    } else {
                        freed_int += 1;
                    }
                }
            }
        }
        let net_int = add_int as isize - freed_int as isize;
        let net_float = add_float as isize - freed_float as isize;
        let next_int = (live_int as isize + net_int).max(0) as usize;
        let next_float = (live_float as isize + net_float).max(0) as usize;
        let cheap_blocked = has_calls && is_cheap_alu(&root_data) && net_int > 0 && live_int >= CALL_CHEAP_HOIST_CAP;
        let allow = !cheap_blocked && ((net_int <= 0 && net_float <= 0) || (next_int <= int_budget && next_float <= float_budget));
        if allow {
            for &c in &ss.cone {
                ss.kept[c] = true;
            }
            for &(arg, used_here) in &ss.cone_arg_uses {
                let vi = arg.index();
                if ss.cand_arg_uses_gen[vi] == ep {
                    ss.cand_arg_uses[vi] = ss.cand_arg_uses[vi].saturating_sub(used_here);
                }
            }
            for &c in &ss.cone {
                let mark = (c as u32) | 0x4000_0000;
                body.for_each_arg(candidates[c].1, |arg| {
                    let vi = arg.index();
                    if ss.cand_arg_seen_gen[vi] != ep || ss.cand_arg_seen[vi] != mark {
                        ss.cand_arg_seen_gen[vi] = ep;
                        ss.cand_arg_seen[vi] = mark;
                        if ss.outside_uses_gen[vi] == ep && ss.outside_uses[vi] > 0 && ss.cand_arg_uses_gen[vi] == ep {
                            ss.cand_arg_uses[vi] = ss.cand_arg_uses[vi].saturating_sub(1);
                        }
                    }
                });
            }
            live_int = next_int;
            live_float = next_float;
        }
        for &c in &ss.cone {
            ss.in_cone[c] = false;
        }
    }
    for (idx, entry) in candidates.iter().enumerate() {
        if ss.kept[idx] {
            out.push(*entry);
        }
    }
}

fn hoistable(body: &Body, data: &InstData) -> bool {
    if armed(Canary::OptLicm) && matches!(data, InstData::Load { .. }) {
        return true;
    }
    !can_trap(body, data) && !is_trivial_materializable(data)
}

pub fn run(module: &Module, body: &mut Body, noalias: &[Option<u32>]) -> bool {
    run_with_readonly(module, body, noalias, &[])
}

pub fn run_with_readonly(module: &Module, body: &mut Body, noalias: &[Option<u32>], readonly: &[bool]) -> bool {
    run_with_facts(module, body, noalias, &[], readonly, &[])
}

fn is_rotatable_inst(data: &InstData) -> bool {
    matches!(
        data,
        InstData::Iconst { .. }
            | InstData::Fconst { .. }
            | InstData::Unary { .. }
            | InstData::Binary { .. }
            | InstData::Overflow { .. }
            | InstData::Cast { .. }
            | InstData::Icmp { .. }
            | InstData::Fcmp { .. }
            | InstData::Select { .. }
            | InstData::Splat { .. }
            | InstData::ExtractLane { .. }
            | InstData::InsertLane { .. }
            | InstData::Movemask { .. }
            | InstData::Shuffle { .. }
            | InstData::Vector { .. }
            | InstData::VectorShift { .. }
    ) || matches!(data, InstData::Load { flags, .. } if !flags.volatile)
}

fn is_cold_exit(body: &Body, block: Block) -> bool {
    body.blocks[block.index()].cold
        || matches!(
            body.terminator(block).map(|i| body.insts[i.index()]),
            Some(InstData::Trap | InstData::Unreachable)
        )
}

fn rotate_one_loop(body: &mut Body) -> bool {
    if body.blocks.len() > 1024 {
        return false;
    }
    let cfg = crate::cfg::borrow_cfg(body);
    let loops = find_loops(body, &cfg);
    if loops.is_empty() {
        return false;
    }
    let incoming = incoming_edges(body);
    for lp in &loops {
        let header = lp.header;
        if header == body.entry() || body.blocks[header.index()].catch {
            continue;
        }
        let h_insts = &body.blocks[header.index()].insts;
        if h_insts.is_empty() || h_insts.len() > 6 {
            continue;
        }
        let Some((&term, prefix)) = h_insts.split_last() else {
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
        if !prefix.iter().all(|&inst| is_rotatable_inst(&body.insts[inst.index()])) {
            continue;
        }
        let mut in_loop = vec![false; body.blocks.len()];
        for &b in &lp.blocks {
            in_loop[b.index()] = true;
        }
        let tb = body.block_call(then_dest).block;
        let eb = body.block_call(else_dest).block;
        if in_loop[tb.index()] == in_loop[eb.index()] {
            continue;
        }
        let (body_is_then, body_call, body_block, exit_call, exit_block) = if in_loop[tb.index()] {
            (true, then_dest, tb, else_dest, eb)
        } else {
            (false, else_dest, eb, then_dest, tb)
        };
        if body_block == header
            || body_block == exit_block
            || body.blocks[body_block.index()].catch
            || !body.blocks[body_block.index()].params.is_empty()
            || cfg.edges_in[body_block.index()] != 1
            || is_cold_exit(body, exit_block)
        {
            continue;
        }
        let edges = &incoming[header.index()];
        let mut outside_count = 0usize;
        let mut latch_edges = Vec::new();
        let mut bad_edge = false;
        for edge in edges {
            if edge.invoke {
                bad_edge = true;
                break;
            }
            if in_loop[edge.from.index()] {
                if latch_edges
                    .iter()
                    .any(|&(from, _): &(Block, nanorust_ir::BlockCall)| from == edge.from)
                {
                    bad_edge = true;
                    break;
                }
                let Some(lterm) = body.terminator(edge.from) else {
                    bad_edge = true;
                    break;
                };
                match body.insts[lterm.index()] {
                    InstData::Jump { .. } => {}
                    InstData::Brif {
                        then_dest: lt,
                        else_dest: le,
                        ..
                    } => {
                        let ltb = body.block_call(lt).block;
                        let leb = body.block_call(le).block;
                        if !in_loop[ltb.index()] || !in_loop[leb.index()] {
                            bad_edge = true;
                            break;
                        }
                    }
                    _ => {
                        bad_edge = true;
                        break;
                    }
                }
                latch_edges.push((edge.from, edge.call));
            } else {
                outside_count += 1;
            }
        }
        if bad_edge || outside_count == 0 || latch_edges.is_empty() || latch_edges.len() > 4 {
            continue;
        }
        let header_params: Vec<Value> = body.blocks[header.index()].params.clone();
        let prefix_insts: Vec<Inst> = prefix.to_vec();
        let mut header_defs: Vec<Value> = Vec::with_capacity(header_params.len() + prefix_insts.len());
        header_defs.extend_from_slice(&header_params);
        for &inst in &prefix_insts {
            header_defs.extend_from_slice(body.inst_results(inst));
        }
        let mut def_idx: Vec<u32> = vec![u32::MAX; body.values.len()];
        for (i, &v) in header_defs.iter().enumerate() {
            def_idx[v.index()] = i as u32;
        }
        let mut used_in_body = vec![false; header_defs.len()];
        let mut used_in_exit = vec![false; header_defs.len()];
        let mut bad_use = false;
        for &b in &body.layout {
            if b == header {
                continue;
            }
            let dom_body = cfg.dominates(body_block, b);
            let dom_exit = cfg.dominates(exit_block, b);
            for &inst in &body.blocks[b.index()].insts {
                body.for_each_arg(inst, |v| {
                    let di = def_idx[v.index()];
                    if di != u32::MAX {
                        if dom_body {
                            used_in_body[di as usize] = true;
                        } else if dom_exit {
                            used_in_exit[di as usize] = true;
                        } else {
                            bad_use = true;
                        }
                    }
                });
                if bad_use {
                    break;
                }
            }
            if bad_use {
                break;
            }
        }
        if bad_use {
            continue;
        }
        let exit_used_count = used_in_exit.iter().filter(|&&u| u).count();
        let body_used_count = used_in_body.iter().filter(|&&u| u).count();
        if exit_used_count > 0 && (cfg.edges_in[exit_block.index()] != 1 || body.blocks[exit_block.index()].catch) {
            continue;
        }
        let body_scalar_used = header_defs
            .iter()
            .enumerate()
            .filter(|&(i, v)| used_in_body[i] && body.value_type(*v) != Type::V128)
            .count();
        let exit_scalar_used = header_defs
            .iter()
            .enumerate()
            .filter(|&(i, v)| used_in_exit[i] && body.value_type(*v) != Type::V128)
            .count();
        let exit_total = body.blocks[exit_block.index()].params.len() + exit_used_count;
        if body_used_count > 28 || body_scalar_used > 16 || exit_total > 28 || exit_scalar_used > 16 {
            continue;
        }
        let mut body_dom_blocks: Vec<Block> = Vec::new();
        let mut exit_dom_blocks: Vec<Block> = Vec::new();
        for &b in &body.layout {
            if b == header {
                continue;
            }
            if cfg.dominates(body_block, b) {
                body_dom_blocks.push(b);
            } else if exit_used_count > 0 && cfg.dominates(exit_block, b) {
                exit_dom_blocks.push(b);
            }
        }
        drop(cfg);
        let orig_exit_args: Vec<Value> = body.block_call_args(exit_call).to_vec();
        let mut body_pairs: Vec<(Value, Value)> = Vec::with_capacity(body_used_count);
        let mut exit_pairs: Vec<(Value, Value)> = Vec::with_capacity(exit_used_count);
        let mut guard_body_args: Vec<Value> = Vec::with_capacity(body_used_count);
        let mut guard_exit_args: Vec<Value> = orig_exit_args.clone();
        for (di, &v) in header_defs.iter().enumerate() {
            if used_in_body[di] {
                let ty = body.value_type(v);
                let np = body.append_block_param(body_block, ty);
                body_pairs.push((v, np));
                guard_body_args.push(v);
            }
            if used_in_exit[di] {
                let ty = body.value_type(v);
                let np = body.append_block_param(exit_block, ty);
                exit_pairs.push((v, np));
                guard_exit_args.push(v);
            }
        }
        let mut body_repl = crate::util::borrow_repl(body);
        for (v, np) in body_pairs {
            body_repl.set(v, np);
        }
        let mut exit_repl = crate::util::borrow_repl(body);
        for (v, np) in exit_pairs {
            exit_repl.set(v, np);
        }
        for &b in &body_dom_blocks {
            let n = body.blocks[b.index()].insts.len();
            for i in 0..n {
                let inst = body.blocks[b.index()].insts[i];
                body_repl.rewrite_inst(body, inst);
            }
        }
        if exit_used_count > 0 {
            for &b in &exit_dom_blocks {
                let n = body.blocks[b.index()].insts.len();
                for i in 0..n {
                    let inst = body.blocks[b.index()].insts[i];
                    exit_repl.rewrite_inst(body, inst);
                }
            }
        }
        let preheader = body.make_block();
        let pre_call = body.make_block_call(body_block, &guard_body_args);
        body.append_inst(preheader, InstData::Jump { dest: pre_call }, &[]);
        let pos = body.layout.iter().position(|&b| b == body_block).expect("body_block placed");
        body.layout.insert(pos, preheader);
        set_call(body, body_call, preheader, &[]);
        set_call(body, exit_call, exit_block, &guard_exit_args);
        for (from, call) in latch_edges {
            let back_args: Vec<Value> = body.block_call_args(call).to_vec();
            let lterm = body.terminator(from).expect("latch terminator");
            let dst = if matches!(body.insts[lterm.index()], InstData::Jump { .. }) {
                body.blocks[from.index()].insts.pop();
                from
            } else {
                let tramp = body.make_block();
                let at = body.layout.iter().position(|&b| b == from).expect("latch placed");
                body.layout.insert(at + 1, tramp);
                set_call(body, call, tramp, &[]);
                tramp
            };
            let mut vmap: Vec<Value> = (0..body.values.len()).map(|i| Value(i as u32)).collect();
            for (i, &hp) in header_params.iter().enumerate() {
                vmap[hp.index()] = back_args[i];
            }
            for &inst in &prefix_insts {
                let mut data = body.insts[inst.index()];
                Body::map_direct_args(&mut data, |v| vmap[v.index()]);
                let rtypes: Vec<Type> = body.inst_results(inst).iter().map(|v| body.value_type(*v)).collect();
                let old_res: Vec<Value> = body.inst_results(inst).to_vec();
                let cloned = body.append_inst(dst, data, &rtypes);
                let new_res: Vec<Value> = body.inst_results(cloned).to_vec();
                while vmap.len() < body.values.len() {
                    let idx = vmap.len() as u32;
                    vmap.push(Value(idx));
                }
                for (o, n) in old_res.into_iter().zip(new_res) {
                    vmap[o.index()] = n;
                }
            }
            let c_cond = vmap[cond.index()];
            let mut c_body_args: Vec<Value> = Vec::with_capacity(body_used_count);
            let mut c_exit_args: Vec<Value> = orig_exit_args.iter().map(|v| vmap[v.index()]).collect();
            for (di, &v) in header_defs.iter().enumerate() {
                if used_in_body[di] {
                    c_body_args.push(vmap[v.index()]);
                }
                if used_in_exit[di] {
                    c_exit_args.push(vmap[v.index()]);
                }
            }
            let c_body_call = body.make_block_call(body_block, &c_body_args);
            let c_exit_call = body.make_block_call(exit_block, &c_exit_args);
            let (nt, ne) = if body_is_then {
                (c_body_call, c_exit_call)
            } else {
                (c_exit_call, c_body_call)
            };
            body.append_inst(
                dst,
                InstData::Brif {
                    cond: c_cond,
                    then_dest: nt,
                    else_dest: ne,
                },
                &[],
            );
        }
        return true;
    }
    false
}

pub fn run_with_facts(
    module: &Module,
    body: &mut Body,
    noalias: &[Option<u32>],
    nounwind: &[bool],
    readonly: &[bool],
    nocapture: &[u64],
) -> bool {
    run_with_facts_outcome(module, body, noalias, nounwind, readonly, nocapture).0
}

pub(crate) fn run_with_facts_outcome(
    module: &Module,
    body: &mut Body,
    noalias: &[Option<u32>],
    nounwind: &[bool],
    readonly: &[bool],
    nocapture: &[u64],
) -> (bool, bool) {
    remove_unreachable(body);
    let mut changed = false;
    let mut followup = false;
    for _ in 0..8 {
        if !rotate_one_loop(body) {
            break;
        }
        changed = true;
        followup = true;
    }
    let max_rounds = if body.blocks.len() > 256 { 4 } else { ROUNDS_MAX };
    for _ in 0..max_rounds {
        let (r_changed, r_restart, r_non_const) = round(module, body, noalias, nounwind, readonly, nocapture);
        changed |= r_changed;
        followup |= r_non_const;
        if !r_restart {
            break;
        }
    }
    (changed, followup)
}

struct Writes {
    slot_head: Vec<u32>,
    slot_next: Vec<u32>,
    slot_locs: Vec<Loc>,
    escaped_slot_locs: Vec<Loc>,
    data_locs: Vec<Loc>,
    value_locs: Vec<Loc>,
    calls: bool,
    hot_calls: bool,
    unknown: bool,
}

impl Writes {
    const fn empty() -> Self {
        Self {
            slot_head: Vec::new(),
            slot_next: Vec::new(),
            slot_locs: Vec::new(),
            escaped_slot_locs: Vec::new(),
            data_locs: Vec::new(),
            value_locs: Vec::new(),
            calls: false,
            hot_calls: false,
            unknown: false,
        }
    }

    fn reset(&mut self, slots: usize) {
        self.slot_head.clear();
        self.slot_head.resize(slots, u32::MAX);
        self.slot_next.clear();
        self.slot_locs.clear();
        self.escaped_slot_locs.clear();
        self.data_locs.clear();
        self.value_locs.clear();
        self.calls = false;
        self.hot_calls = false;
        self.unknown = false;
    }

    fn push(&mut self, memory: &Memory, loc: Loc) {
        match loc.root {
            Root::Slot(s) => {
                let si = s as usize;
                let idx = self.slot_locs.len() as u32;
                self.slot_locs.push(loc);
                self.slot_next.push(self.slot_head[si]);
                self.slot_head[si] = idx;
                if memory.escaped.get(si).copied().unwrap_or(false) {
                    self.escaped_slot_locs.push(loc);
                }
            }
            Root::Data(_) => self.data_locs.push(loc),
            Root::Value(_) => self.value_locs.push(loc),
        }
    }

    fn may_alias(&self, memory: &Memory, loc: Loc) -> bool {
        match loc.root {
            Root::Slot(s) => {
                let mut cur = self.slot_head.get(s as usize).copied().unwrap_or(u32::MAX);
                while cur != u32::MAX {
                    if memory.may_alias(self.slot_locs[cur as usize], loc) {
                        return true;
                    }
                    cur = self.slot_next[cur as usize];
                }
                self.value_locs.iter().any(|w| memory.may_alias(*w, loc))
            }
            Root::Data(_) => {
                self.data_locs.iter().any(|w| memory.may_alias(*w, loc)) || self.value_locs.iter().any(|w| memory.may_alias(*w, loc))
            }
            Root::Value(v) => {
                let s = memory.slot_of_value(v);
                if s != crate::alias::NO_OWNER {
                    let mut cur = self.slot_head.get(s as usize).copied().unwrap_or(u32::MAX);
                    while cur != u32::MAX {
                        if memory.may_alias(self.slot_locs[cur as usize], loc) {
                            return true;
                        }
                        cur = self.slot_next[cur as usize];
                    }
                    self.value_locs.iter().any(|w| memory.may_alias(*w, loc))
                } else {
                    self.value_locs.iter().any(|w| memory.may_alias(*w, loc))
                        || self.data_locs.iter().any(|w| memory.may_alias(*w, loc))
                        || self.escaped_slot_locs.iter().any(|w| memory.may_alias(*w, loc))
                }
            }
        }
    }
}

fn mem_span(body: &Body, pointer: Value, len: Value) -> Loc {
    let (root, offset) = root_of(body, pointer, 0);
    let size = iconst_of(body, len).and_then(|len| u32::try_from(len).ok()).unwrap_or(u32::MAX);
    Loc { root, offset, size }
}

fn is_readonly_call(module: &Module, readonly: &[bool], data: InstData) -> bool {
    crate::alias::is_readonly_call(module, readonly, data)
}

fn collect_dom_nonnull(body: &Body, cfg: &Cfg, lp: &Loop, noalias: &[Option<u32>], nonnull: &mut Vec<bool>) {
    nonnull.clear();
    nonnull.resize(body.values.len(), false);
    if !body.blocks.is_empty() {
        for (idx, &param) in body.blocks[body.entry().index()].params.iter().enumerate() {
            if noalias.get(idx).copied().flatten().is_some_and(|b| b > 0) {
                nonnull[param.index()] = true;
            }
        }
    }
    let mut cur = lp.header;
    for _ in 0..64 {
        let Some(parent) = cfg.idom_of(cur) else {
            break;
        };
        if parent == cur {
            break;
        }
        if let Some(term) = body.terminator(parent)
            && let InstData::Brif {
                cond,
                then_dest,
                else_dest,
            } = body.insts[term.index()]
        {
            let tb = body.block_call(then_dest).block;
            let eb = body.block_call(else_dest).block;
            if tb != eb && cfg.preds(cur).len() == 1 {
                if cur == tb {
                    if body.value_type(cond) == Type::Ptr {
                        nonnull[cond.index()] = true;
                    } else if let Some(InstData::Icmp {
                        cond: nanorust_ir::IntCC::Ne,
                        args: [a, b],
                    }) = crate::util::def_data(body, cond)
                    {
                        if crate::util::iconst_of(body, b) == Some(0) {
                            nonnull[a.index()] = true;
                        } else if crate::util::iconst_of(body, a) == Some(0) {
                            nonnull[b.index()] = true;
                        }
                    }
                } else if cur == eb
                    && let Some(InstData::Icmp {
                        cond: nanorust_ir::IntCC::Eq,
                        args: [a, b],
                    }) = crate::util::def_data(body, cond)
                {
                    if crate::util::iconst_of(body, b) == Some(0) {
                        nonnull[a.index()] = true;
                    } else if crate::util::iconst_of(body, a) == Some(0) {
                        nonnull[b.index()] = true;
                    }
                }
            }
        }
        for &inst in &body.blocks[parent.index()].insts {
            match body.insts[inst.index()] {
                InstData::StackAddr { .. } | InstData::DataAddr { .. } | InstData::FuncAddr { .. } => {
                    for &r in body.inst_results(inst) {
                        nonnull[r.index()] = true;
                    }
                }
                InstData::Load { flags, offset, addr, .. } if !flags.volatile => {
                    let (root, base) = root_of(body, addr, i64::from(offset));
                    if let Root::Value(v) = root
                        && (0..4096).contains(&base)
                    {
                        nonnull[v.index()] = true;
                    }
                }
                InstData::Store { flags, offset, args } if !flags.volatile => {
                    let (root, base) = root_of(body, args[1], i64::from(offset));
                    if let Root::Value(v) = root
                        && (0..4096).contains(&base)
                    {
                        nonnull[v.index()] = true;
                    }
                }
                _ => {}
            }
        }
        cur = parent;
    }
}

fn collect_dom_derefs(
    body: &Body,
    cfg: &Cfg,
    lp: &Loop,
    in_loop: &[bool],
    memory: &Memory,
    noalias: &[Option<u32>],
    derefs: &mut Vec<(Loc, u32)>,
) {
    derefs.clear();
    let mut cur = lp.header;
    let mut saw_barrier = false;
    for _ in 0..32 {
        let Some(parent) = cfg.idom_of(cur) else {
            break;
        };
        if parent == cur || in_loop[parent.index()] {
            break;
        }
        if !saw_barrier {
            let preds = cfg.preds(cur).iter().copied().filter(|b| cur != lp.header || !in_loop[b.index()]);
            saw_barrier = paths_have_spec_barrier(body, cfg, parent, preds);
        }
        for &inst in body.blocks[parent.index()].insts.iter().rev() {
            match body.insts[inst.index()] {
                data if is_spec_barrier(data) => saw_barrier = true,
                InstData::Load { ty, flags, offset, addr } if !flags.volatile => {
                    let (root, base) = root_of(body, addr, i64::from(offset));
                    let stable =
                        matches!(root, Root::Slot(_)) || matches!(root, Root::Value(v) if memory.noalias_param_bytes(v, noalias).is_some());
                    if !saw_barrier || stable {
                        derefs.push((
                            Loc {
                                root,
                                offset: base,
                                size: ty.bytes(),
                            },
                            flags.align(),
                        ));
                    }
                }
                InstData::Store { flags, offset, args } if !flags.volatile => {
                    let (root, base) = root_of(body, args[1], i64::from(offset));
                    let stable =
                        matches!(root, Root::Slot(_)) || matches!(root, Root::Value(v) if memory.noalias_param_bytes(v, noalias).is_some());
                    if !saw_barrier || stable {
                        derefs.push((
                            Loc {
                                root,
                                offset: base,
                                size: body.value_type(args[0]).bytes(),
                            },
                            flags.align(),
                        ));
                    }
                }
                _ => {}
            }
            if derefs.len() >= 64 {
                return;
            }
        }
        cur = parent;
    }
}

fn loop_writes_into(module: &Module, body: &Body, lp: &Loop, memory: &Memory, readonly: &[bool], writes: &mut Writes) {
    writes.reset(body.slots.len());
    for block in &lp.blocks {
        let cold = body.blocks[block.index()].cold;
        for inst in &body.blocks[block.index()].insts {
            let data = body.insts[inst.index()];
            match data {
                InstData::Store { flags, offset, args } if !flags.volatile => {
                    let (root, base) = root_of(body, args[1], i64::from(offset));
                    writes.push(
                        memory,
                        Loc {
                            root,
                            offset: base,
                            size: body.value_type(args[0]).bytes(),
                        },
                    );
                }
                InstData::Memcpy { args } | InstData::Memmove { args } | InstData::Memset { args } => {
                    writes.push(memory, mem_span(body, args[0], args[2]));
                }
                InstData::Call { .. } | InstData::TailCall { .. } | InstData::Invoke { .. } => {
                    if !is_readonly_call(module, readonly, data) {
                        writes.calls = true;
                    }
                    if !cold {
                        writes.hot_calls = true;
                    }
                }
                InstData::Load { flags, .. } if !flags.volatile => {}
                InstData::Jump { .. } | InstData::Brif { .. } | InstData::Switch { .. } | InstData::Return { .. } => {}
                InstData::Trap | InstData::Unreachable | InstData::X86 { .. } | InstData::Arm { .. } => {}
                other if is_pure(&other) => {}
                _ => writes.unknown = true,
            }
        }
    }
}

struct Hoist<'a> {
    module: &'a Module,
    memory: &'a Memory,
    noalias: &'a [Option<u32>],
    writes: &'a Writes,
    dom_derefs: &'a [(Loc, u32)],
    dom_nonnull: &'a [bool],
}

impl Hoist<'_> {
    fn load(&self, body: &Body, header: Block, block: Block, header_prefix_ok: bool, data: InstData) -> (bool, bool) {
        let InstData::Load { ty, flags, offset, addr } = data else {
            return (false, false);
        };
        if flags.volatile || self.writes.unknown {
            return (false, false);
        }
        let (root, base) = root_of(body, addr, i64::from(offset));
        let loc = Loc {
            root,
            offset: base,
            size: ty.bytes(),
        };
        let readonly_data = self.memory.is_readonly_data(loc);
        if !readonly_data {
            if self.writes.calls && self.memory.call_clobbers(loc) {
                return (false, false);
            }
            if self.writes.may_alias(self.memory, loc) {
                return (false, false);
            }
        }
        let mut dereferenceable = match root {
            Root::Slot(slot) => base >= 0 && base + i64::from(ty.bytes()) <= i64::from(body.slots[slot as usize].size),
            Root::Data(data) if readonly_data => {
                let resolved = self.module.resolve_data_alias(nanorust_ir::DataId(data));
                let data_len = match &self.module.datas[resolved.index()].init {
                    Some(DataInit::Zeros(n)) => *n,
                    Some(DataInit::Bytes { bytes, .. }) => bytes.len() as u64,
                    Some(DataInit::Alias(_)) | None => 0,
                };
                base >= 0 && (base as u64).checked_add(u64::from(ty.bytes())).is_some_and(|end| end <= data_len)
            }
            Root::Value(v) => {
                self.dom_nonnull.get(v.index()).copied().unwrap_or(false)
                    && self.memory.noalias_param_bytes(v, self.noalias).is_some_and(|bytes| {
                        base >= 0
                            && (base as u64)
                                .checked_add(u64::from(ty.bytes()))
                                .is_some_and(|end| end <= u64::from(bytes))
                    })
            }
            _ => false,
        };
        if !dereferenceable {
            let mut min_off = i64::MAX;
            let mut max_end = i64::MIN;
            let mut min_align = 0u32;
            let mut exact = false;
            for &(d, align) in self.dom_derefs {
                if d.root != loc.root {
                    continue;
                }
                let d_end = d.offset.saturating_add(i64::from(d.size));
                if d.offset <= loc.offset && loc.offset + i64::from(loc.size) <= d_end && align >= flags.align() {
                    exact = true;
                    break;
                }
                if d.offset < min_off {
                    min_off = d.offset;
                    min_align = align;
                } else if d.offset == min_off {
                    min_align = min_align.max(align);
                }
                if d_end > max_end {
                    max_end = d_end;
                }
            }
            if exact
                || (min_off <= loc.offset
                    && loc.offset + i64::from(loc.size) <= max_end
                    && max_end - min_off <= 256
                    && min_align >= flags.align()
                    && ((loc.offset - min_off) as u64).is_multiple_of(u64::from(flags.align().max(1))))
            {
                dereferenceable = true;
            }
        }
        if dereferenceable {
            (true, false)
        } else if block == header && header_prefix_ok {
            (true, true)
        } else {
            (false, false)
        }
    }
}

struct LicmScratch {
    loops: Vec<Loop>,
    find_work: Vec<Block>,
    slot_owner: Vec<u32>,
    escaped_all: Vec<bool>,
    escape_blocks: Vec<Vec<Block>>,
    call_arg_blocks: Vec<Vec<Block>>,
    mem_base: LoopMemoryBase,
    loop_mem: Memory,
    reaches: Vec<bool>,
    reach_work: Vec<Block>,
    early_slots: Vec<bool>,
    defined_in: Vec<u32>,
    in_loop: Vec<bool>,
    hoisted: Vec<bool>,
    ordered_blocks: Vec<Block>,
    dom_nonnull: Vec<bool>,
    dom_derefs: Vec<(Loc, u32)>,
    candidates: Vec<(Block, Inst)>,
    trap_deps: Vec<Option<usize>>,
    selected: Vec<(Block, Inst)>,
    writes: Writes,
    select: SelectScratch,
    moved: Vec<Inst>,
    moved_flag: Vec<bool>,
    touched: Vec<Block>,
}

impl LicmScratch {
    const fn new() -> Self {
        Self {
            loops: Vec::new(),
            find_work: Vec::new(),
            slot_owner: Vec::new(),
            escaped_all: Vec::new(),
            escape_blocks: Vec::new(),
            call_arg_blocks: Vec::new(),
            mem_base: LoopMemoryBase::empty(),
            loop_mem: Memory::empty(),
            reaches: Vec::new(),
            reach_work: Vec::new(),
            early_slots: Vec::new(),
            defined_in: Vec::new(),
            in_loop: Vec::new(),
            hoisted: Vec::new(),
            ordered_blocks: Vec::new(),
            dom_nonnull: Vec::new(),
            dom_derefs: Vec::new(),
            candidates: Vec::new(),
            trap_deps: Vec::new(),
            selected: Vec::new(),
            writes: Writes::empty(),
            select: SelectScratch::new(),
            moved: Vec::new(),
            moved_flag: Vec::new(),
            touched: Vec::new(),
        }
    }
}

thread_local! {
    static LICM_SCRATCH: std::cell::RefCell<LicmScratch> = const { std::cell::RefCell::new(LicmScratch::new()) };
}

fn round(
    module: &Module,
    body: &mut Body,
    noalias: &[Option<u32>],
    nounwind: &[bool],
    readonly: &[bool],
    nocapture: &[u64],
) -> (bool, bool, bool) {
    let cfg = crate::cfg::borrow_cfg(body);
    LICM_SCRATCH.with(|cell| {
        let mut sc = cell.borrow_mut();
        let LicmScratch {
            loops,
            find_work,
            slot_owner,
            escaped_all,
            escape_blocks,
            call_arg_blocks,
            mem_base,
            loop_mem,
            reaches,
            reach_work,
            early_slots,
            defined_in,
            in_loop,
            hoisted,
            ordered_blocks,
            dom_nonnull,
            dom_derefs,
            candidates,
            trap_deps,
            selected,
            writes,
            select,
            moved,
            moved_flag,
            touched,
        } = &mut *sc;
        let mut loop_count = 0usize;
        find_loops_into(body, &cfg, loops, &mut loop_count, in_loop, find_work);
        if loop_count == 0 {
            return (false, false, false);
        }
        let nslots = body.slots.len();
        if escape_blocks.len() < nslots {
            escape_blocks.resize_with(nslots, Vec::new);
            call_arg_blocks.resize_with(nslots, Vec::new);
        }
        for i in 0..nslots {
            escape_blocks[i].clear();
            call_arg_blocks[i].clear();
        }
        escapes_with_owners_nc_into(
            body,
            &cfg,
            nocapture,
            &mut |slot, block| {
                let list = &mut escape_blocks[slot as usize];
                if list.last().copied() != Some(block) {
                    list.push(block);
                }
            },
            &mut |slot, block| {
                let list = &mut call_arg_blocks[slot as usize];
                if list.last().copied() != Some(block) {
                    list.push(block);
                }
            },
            slot_owner,
            escaped_all,
        );
        let has_any_escape = escaped_all.iter().any(|&e| e) || call_arg_blocks[..nslots].iter().any(|v| !v.is_empty());
        mem_base.rebuild(module, body, &cfg, noalias, nocapture, slot_owner, has_any_escape);
        defined_in.clear();
        defined_in.resize(body.values.len(), u32::MAX);
        for block in &body.layout {
            for param in &body.blocks[block.index()].params {
                defined_in[param.index()] = block.0;
            }
            for inst in &body.blocks[block.index()].insts {
                for result in body.inst_results(*inst) {
                    defined_in[result.index()] = block.0;
                }
            }
        }
        in_loop.clear();
        in_loop.resize(body.blocks.len(), false);
        hoisted.clear();
        hoisted.resize(body.values.len(), false);
        ordered_blocks.clear();
        let mut changed = false;
        let mut non_const = false;
        for lp in &loops[..loop_count] {
            for block in &lp.blocks {
                in_loop[block.index()] = true;
            }
            blocks_reaching_loop_into(body, &cfg, lp, reaches, reach_work);
            early_slots.clear();
            for i in 0..nslots {
                let esc = escape_blocks[i].iter().any(|block| reaches[block.index()])
                    || call_arg_blocks[i].iter().any(|block| in_loop[block.index()]);
                early_slots.push(esc);
            }
            mem_base.for_loop_into(early_slots, reaches, in_loop, body, &cfg, noalias, nocapture, loop_mem);
            let memory = &*loop_mem;
            ordered_blocks.clear();
            ordered_blocks.extend_from_slice(&lp.blocks);
            ordered_blocks.sort_unstable_by_key(|b| cfg.order[b.index()]);
            candidates.clear();
            trap_deps.clear();
            collect_dom_nonnull(body, &cfg, lp, noalias, dom_nonnull);
            collect_dom_derefs(body, &cfg, lp, in_loop, memory, noalias, dom_derefs);
            loop_writes_into(module, body, lp, memory, readonly, writes);
            let hoist = Hoist {
                module,
                memory,
                noalias,
                writes,
                dom_derefs,
                dom_nonnull,
            };
            let mut header_prefix_ok = true;
            let mut last_header_trap: Option<usize> = None;
            for block in ordered_blocks.iter() {
                for inst in &body.blocks[block.index()].insts {
                    let data = body.insts[inst.index()];
                    let pure_ok = hoistable(body, &data);
                    let (load_ok, needs_header_order) = if pure_ok {
                        (false, false)
                    } else {
                        hoist.load(body, lp.header, *block, header_prefix_ok, data)
                    };
                    if !pure_ok && !load_ok {
                        if *block == lp.header && can_trap(body, &data) {
                            header_prefix_ok = false;
                        }
                        continue;
                    }
                    let mut invariant = true;
                    body.for_each_arg(*inst, |value| {
                        let block_of = defined_in.get(value.index()).copied().unwrap_or(u32::MAX);
                        let inside = block_of != u32::MAX && in_loop[block_of as usize];
                        if inside && !hoisted.get(value.index()).copied().unwrap_or(false) {
                            invariant = false;
                        }
                    });
                    if !invariant {
                        if *block == lp.header && can_trap(body, &data) {
                            header_prefix_ok = false;
                        }
                        continue;
                    }
                    let cand_idx = candidates.len();
                    if *block == lp.header && can_trap(body, &data) {
                        trap_deps.push(if needs_header_order { last_header_trap } else { None });
                        last_header_trap = Some(cand_idx);
                    } else {
                        trap_deps.push(None);
                    }
                    for result in body.inst_results(*inst) {
                        hoisted[result.index()] = true;
                    }
                    candidates.push((*block, *inst));
                }
            }
            for &(_, inst) in candidates.iter() {
                for &result in body.inst_results(inst) {
                    hoisted[result.index()] = false;
                }
            }
            select_candidates_into(
                body,
                lp,
                in_loop,
                defined_in,
                hoist.writes.hot_calls,
                candidates,
                trap_deps,
                select,
                selected,
            );
            if selected.is_empty() {
                if let Some(pre) = existing_preheader(body, &cfg, lp, in_loop)
                    && (promote(
                        body,
                        &cfg,
                        memory,
                        lp,
                        in_loop,
                        Some(pre),
                        defined_in,
                        noalias,
                        nounwind,
                        hoist.dom_nonnull,
                        hoist.dom_derefs,
                    ) || forward_loop_loads(
                        module,
                        body,
                        &cfg,
                        memory,
                        lp,
                        in_loop,
                        pre,
                        defined_in,
                        readonly,
                        noalias,
                        hoist.dom_nonnull,
                        hoist.dom_derefs,
                    ) || countdown_iv(body, &cfg, lp, in_loop, pre)
                        || strength_reduce_ivs(body, &cfg, lp, in_loop, pre))
                {
                    for block in &lp.blocks {
                        in_loop[block.index()] = false;
                    }
                    return (true, true, true);
                }
                if existing_preheader(body, &cfg, lp, in_loop).is_none()
                    && promote(
                        body,
                        &cfg,
                        memory,
                        lp,
                        in_loop,
                        None,
                        defined_in,
                        noalias,
                        nounwind,
                        hoist.dom_nonnull,
                        hoist.dom_derefs,
                    )
                    && make_preheader(body, lp, in_loop)
                {
                    for block in &lp.blocks {
                        in_loop[block.index()] = false;
                    }
                    return (true, true, true);
                }
                for block in &lp.blocks {
                    in_loop[block.index()] = false;
                }
                continue;
            }
            let Some(pre) = existing_preheader(body, &cfg, lp, in_loop) else {
                if make_preheader(body, lp, in_loop) {
                    let any_non_const = selected
                        .iter()
                        .any(|&(_, inst)| !matches!(body.insts[inst.index()], InstData::Iconst { .. }));
                    for block in &lp.blocks {
                        in_loop[block.index()] = false;
                    }
                    return (true, true, any_non_const);
                }
                for block in &lp.blocks {
                    in_loop[block.index()] = false;
                }
                continue;
            };
            moved.clear();
            moved.extend(selected.iter().map(|(_, inst)| *inst));
            if moved_flag.len() < body.insts.len() {
                moved_flag.resize(body.insts.len(), false);
            }
            touched.clear();
            for (block, inst) in selected.iter() {
                if !moved_flag[inst.index()] {
                    moved_flag[inst.index()] = true;
                    if !touched.contains(block) {
                        touched.push(*block);
                    }
                }
                for &result in body.inst_results(*inst) {
                    defined_in[result.index()] = pre.0;
                }
            }
            for &block in touched.iter() {
                body.blocks[block.index()].insts.retain(|candidate| !moved_flag[candidate.index()]);
            }
            for &(_, inst) in selected.iter() {
                moved_flag[inst.index()] = false;
            }
            if moved
                .iter()
                .any(|&inst| !matches!(body.insts[inst.index()], InstData::Iconst { .. }))
            {
                non_const = true;
            }
            let insts = &mut body.blocks[pre.index()].insts;
            let term = insts.pop().expect("preheader has a terminator");
            insts.extend(moved.iter().copied());
            insts.push(term);
            changed = true;
            for block in &lp.blocks {
                in_loop[block.index()] = false;
            }
        }
        (changed, non_const, non_const)
    })
}

#[derive(Clone, Copy)]
struct Access {
    block: Block,
    inst: Inst,
    addr: Value,
    offset: i32,
    ty: Type,
    flags: MemFlags,
    store: bool,
    loc: Loc,
}

fn blocks_reaching_loop_into(body: &Body, cfg: &Cfg, lp: &Loop, reaches: &mut Vec<bool>, work: &mut Vec<Block>) {
    reaches.clear();
    reaches.resize(body.blocks.len(), false);
    work.clear();
    work.extend_from_slice(&lp.blocks);
    while let Some(block) = work.pop() {
        if reaches[block.index()] {
            continue;
        }
        reaches[block.index()] = true;
        for &pred in cfg.preds(block) {
            if !reaches[pred.index()] {
                work.push(pred);
            }
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn promote(
    body: &mut Body,
    cfg: &Cfg,
    memory: &Memory,
    lp: &Loop,
    in_loop: &[bool],
    pre: Option<Block>,
    defined_in: &[u32],
    noalias: &[Option<u32>],
    nounwind: &[bool],
    dom_nonnull: &[bool],
    dom_derefs: &[(Loc, u32)],
) -> bool {
    let mut accesses: Vec<Access> = Vec::new();
    let mut memops: Vec<(Loc, Option<Loc>)> = Vec::new();
    let mut has_calls = false;
    let mut may_unwind = false;
    for block in &lp.blocks {
        for inst in &body.blocks[block.index()].insts {
            let (addr, offset, ty, flags, store) = match body.insts[inst.index()] {
                InstData::Load { ty, flags, offset, addr } => (addr, offset, ty, flags, false),
                InstData::Store { flags, offset, args } => (args[1], offset, body.value_type(args[0]), flags, true),
                InstData::Memcpy { args } | InstData::Memmove { args } => {
                    memops.push((mem_span(body, args[0], args[2]), Some(mem_span(body, args[1], args[2]))));
                    continue;
                }
                InstData::Memset { args } => {
                    memops.push((mem_span(body, args[0], args[2]), None));
                    continue;
                }
                InstData::Call { callee, .. } | InstData::TailCall { callee, .. } => {
                    has_calls = true;
                    may_unwind |= call_may_unwind(callee, nounwind);
                    continue;
                }
                InstData::Invoke { .. }
                | InstData::AtomicLoad { .. }
                | InstData::AtomicStore { .. }
                | InstData::AtomicRmw { .. }
                | InstData::AtomicCas { .. }
                | InstData::Fence { .. } => return false,
                _ => continue,
            };
            if flags.volatile {
                return false;
            }
            let (root, base) = root_of(body, addr, i64::from(offset));
            let loc = Loc {
                root,
                offset: base,
                size: ty.bytes(),
            };
            accesses.push(Access {
                block: *block,
                inst: *inst,
                addr,
                offset,
                ty,
                flags,
                store,
                loc,
            });
        }
    }

    let mut slot_head: Vec<u32> = vec![u32::MAX; body.slots.len()];
    let mut slot_next: Vec<u32> = vec![u32::MAX; accesses.len()];
    let mut escaped_slot_accesses: Vec<usize> = Vec::new();
    let mut other_accesses: Vec<usize> = Vec::new();
    for (idx, access) in accesses.iter().enumerate() {
        match access.loc.root {
            Root::Slot(s) => {
                let si = s as usize;
                slot_next[idx] = slot_head[si];
                slot_head[si] = idx as u32;
                if memory.escaped.get(si).copied().unwrap_or(false) {
                    escaped_slot_accesses.push(idx);
                }
            }
            _ => other_accesses.push(idx),
        }
    }
    let invariant = |value: Value| -> bool {
        let block_of = defined_in.get(value.index()).copied().unwrap_or(u32::MAX);
        block_of == u32::MAX || !in_loop[block_of as usize]
    };
    const PROMOTE_BATCH_MAX: usize = 64;
    struct PromoteItem {
        addr: Value,
        offset: i32,
        ty: Type,
        outer: MemFlags,
        needs_dirty: bool,
        group: Vec<Access>,
    }
    let is_deref_non_trapping = |data: &InstData| -> bool {
        if !can_trap(body, data) {
            return true;
        }
        let (addr, offset, ty, flags) = match *data {
            InstData::Load { ty, flags, offset, addr } if !flags.volatile => (addr, offset, ty, flags),
            InstData::Store { flags, offset, args } if !flags.volatile => (args[1], offset, body.value_type(args[0]), flags),
            _ => return false,
        };
        let (root, base) = root_of(body, addr, i64::from(offset));
        match root {
            Root::Slot(s) => base >= 0 && base + i64::from(ty.bytes()) <= i64::from(body.slots[s as usize].size),
            Root::Value(v) => {
                (dom_nonnull.get(v.index()).copied().unwrap_or(false)
                    && memory.noalias_param_bytes(v, noalias).is_some_and(|bytes| {
                        base >= 0
                            && (base as u64)
                                .checked_add(u64::from(ty.bytes()))
                                .is_some_and(|end| end <= u64::from(bytes))
                    }))
                    || dom_derefs.iter().any(|&(dloc, dalign)| {
                        dloc.root == root
                            && dloc.offset <= base
                            && base + i64::from(ty.bytes()) <= dloc.offset + i64::from(dloc.size)
                            && dalign >= flags.align()
                            && ((base - dloc.offset) as u64).is_multiple_of(u64::from(flags.align().max(1)))
                    })
            }
            _ => false,
        }
    };
    let mut tested: Vec<bool> = vec![false; accesses.len()];
    let mut items: Vec<PromoteItem> = Vec::new();
    for (cand_idx, candidate) in accesses.iter().enumerate() {
        if items.len() >= PROMOTE_BATCH_MAX {
            break;
        }
        if tested[cand_idx] || !invariant(candidate.addr) {
            continue;
        }
        if has_calls && memory.call_observes(candidate.loc, may_unwind) {
            continue;
        }
        let same = |other: &Access| other.loc == candidate.loc && other.ty == candidate.ty;
        let mut group: Vec<Access> = Vec::new();
        let mut has_store = false;
        let mut aliased = false;
        match candidate.loc.root {
            Root::Slot(slot) => {
                let size = i64::from(body.slots[slot as usize].size);
                if candidate.loc.offset < 0 || candidate.loc.offset + i64::from(candidate.ty.bytes()) > size {
                    continue;
                }
                if !memory.escaped[slot as usize] && candidate.loc.offset == 0 && size == i64::from(candidate.ty.bytes()) {
                    continue;
                }
                let mut cur = slot_head[slot as usize];
                while cur != u32::MAX {
                    let i = cur as usize;
                    let other = accesses[i];
                    if same(&other) {
                        tested[i] = true;
                        has_store |= other.store;
                        group.push(other);
                    } else if memory.may_alias(other.loc, candidate.loc) {
                        aliased = true;
                    }
                    cur = slot_next[i];
                }
                if !has_store || aliased {
                    continue;
                }
                if other_accesses.iter().any(|&i| memory.may_alias(accesses[i].loc, candidate.loc)) {
                    continue;
                }
            }
            Root::Value(v) => {
                for &i in &other_accesses {
                    let other = accesses[i];
                    if same(&other) {
                        tested[i] = true;
                        has_store |= other.store;
                        group.push(other);
                    } else if !other.store && memory.is_readonly_data(other.loc) {
                    } else if memory.may_alias(other.loc, candidate.loc) {
                        aliased = true;
                    }
                }
                if !has_store || aliased {
                    continue;
                }
                let s = memory.slot_of_value(v);
                if s != crate::alias::NO_OWNER {
                    let mut cur = slot_head[s as usize];
                    while cur != u32::MAX {
                        if memory.may_alias(accesses[cur as usize].loc, candidate.loc) {
                            aliased = true;
                            break;
                        }
                        cur = slot_next[cur as usize];
                    }
                } else if escaped_slot_accesses
                    .iter()
                    .any(|&i| memory.may_alias(accesses[i].loc, candidate.loc))
                {
                    aliased = true;
                }
                if aliased {
                    continue;
                }
            }
            _ => continue,
        }
        let mut needs_dirty = false;
        if let Root::Value(v) = candidate.loc.root {
            let deref_before = (dom_nonnull.get(v.index()).copied().unwrap_or(false)
                && memory.noalias_param_bytes(v, noalias).is_some_and(|bytes| {
                    candidate.loc.offset >= 0
                        && (candidate.loc.offset as u64)
                            .checked_add(u64::from(candidate.ty.bytes()))
                            .is_some_and(|end| end <= u64::from(bytes))
                }))
                || dom_derefs.iter().any(|&(dloc, dalign)| {
                    dloc.root == candidate.loc.root
                        && dloc.offset <= candidate.loc.offset
                        && candidate.loc.offset + i64::from(candidate.loc.size) <= dloc.offset + i64::from(dloc.size)
                        && dalign >= candidate.flags.align()
                        && ((candidate.loc.offset - dloc.offset) as u64).is_multiple_of(u64::from(candidate.flags.align().max(1)))
                });
            let header_deref = deref_before
                || body.blocks[lp.header.index()]
                    .insts
                    .iter()
                    .take_while(|&&inst| is_deref_non_trapping(&body.insts[inst.index()]) || group.iter().any(|a| a.inst == inst))
                    .any(|&inst| group.iter().any(|a| a.inst == inst));
            if !header_deref {
                continue;
            }
            needs_dirty = true;
        }
        if memops
            .iter()
            .any(|&(dst, src)| memory.may_alias(dst, candidate.loc) || src.is_some_and(|s| memory.may_alias(s, candidate.loc)))
        {
            continue;
        }
        if needs_dirty {
            let mut uncond_header_store = false;
            for &inst in &body.blocks[lp.header.index()].insts {
                if group.iter().any(|a| a.store && a.inst == inst) {
                    uncond_header_store = true;
                    break;
                }
                if !is_deref_non_trapping(&body.insts[inst.index()]) {
                    break;
                }
            }
            if uncond_header_store {
                needs_dirty = false;
            } else if !group.iter().any(|a| !a.store) {
                let mut dominates_all_latches = false;
                for a in &group {
                    if a.store
                        && cfg
                            .preds(lp.header)
                            .iter()
                            .copied()
                            .filter(|p| in_loop[p.index()])
                            .all(|latch| cfg.dominates(a.block, latch))
                    {
                        dominates_all_latches = true;
                        break;
                    }
                }
                if !dominates_all_latches {
                    continue;
                }
            }
        }
        if pre.is_none() {
            return true;
        }
        let align_log2 = group.iter().map(|access| access.flags.align_log2).min().expect("non-empty group");
        let outer = MemFlags {
            align_log2,
            volatile: false,
        };
        items.push(PromoteItem {
            addr: candidate.addr,
            offset: candidate.offset,
            ty: candidate.ty,
            outer,
            needs_dirty,
            group,
        });
    }
    if items.is_empty() {
        return false;
    }
    let pre = pre.expect("preheader checked above");
    struct PromotedSlot {
        addr: Value,
        offset: i32,
        ty: Type,
        outer: MemFlags,
        inner: MemFlags,
        shadow_addr: Value,
        first: Value,
        dirty_addr: Option<Value>,
    }
    let mut slots_out: Vec<PromotedSlot> = Vec::with_capacity(items.len());
    let term = body.blocks[pre.index()].insts.pop().expect("preheader terminator");
    for item in &items {
        let ty = item.ty;
        let inner = MemFlags::aligned(ty.bytes());
        let shadow = body.make_slot(ty.bytes(), ty.bytes());
        let dirty_slot = item.needs_dirty.then(|| body.make_slot(1, 1));
        let shadow_addr = body.append_inst(pre, InstData::StackAddr { slot: shadow, offset: 0 }, &[Type::Ptr]);
        let shadow_addr = body.inst_results(shadow_addr)[0];
        let first = body.append_inst(
            pre,
            InstData::Load {
                ty,
                flags: item.outer,
                offset: item.offset,
                addr: item.addr,
            },
            &[ty],
        );
        let first = body.inst_results(first)[0];
        body.append_inst(
            pre,
            InstData::Store {
                flags: inner,
                offset: 0,
                args: [first, shadow_addr],
            },
            &[],
        );
        let dirty_addr = dirty_slot.map(|slot| {
            let addr = body.append_inst(pre, InstData::StackAddr { slot, offset: 0 }, &[Type::Ptr]);
            let addr = body.inst_results(addr)[0];
            let zero = body.append_inst(pre, InstData::Iconst { ty: Type::I8, imm: 0 }, &[Type::I8]);
            let zero = body.inst_results(zero)[0];
            body.append_inst(
                pre,
                InstData::Store {
                    flags: MemFlags::aligned(1),
                    offset: 0,
                    args: [zero, addr],
                },
                &[],
            );
            addr
        });
        slots_out.push(PromotedSlot {
            addr: item.addr,
            offset: item.offset,
            ty,
            outer: item.outer,
            inner,
            shadow_addr,
            first,
            dirty_addr,
        });
    }
    body.blocks[pre.index()].insts.push(term);
    let mut dirty_store_marks: Vec<(Inst, Value)> = Vec::new();
    for (item, pslot) in items.iter().zip(slots_out.iter()) {
        for access in &item.group {
            body.insts[access.inst.index()] = match body.insts[access.inst.index()] {
                InstData::Load { ty, .. } => InstData::Load {
                    ty,
                    flags: pslot.inner,
                    offset: 0,
                    addr: pslot.shadow_addr,
                },
                InstData::Store { args, .. } => InstData::Store {
                    flags: pslot.inner,
                    offset: 0,
                    args: [args[0], pslot.shadow_addr],
                },
                other => other,
            };
            if access.store
                && let Some(d_addr) = pslot.dirty_addr
            {
                dirty_store_marks.push((access.inst, d_addr));
            }
        }
    }
    if !dirty_store_marks.is_empty() {
        let one_flags = MemFlags::aligned(1);
        for &block in &lp.blocks {
            if !body.blocks[block.index()]
                .insts
                .iter()
                .any(|i| dirty_store_marks.iter().any(|&(si, _)| si == *i))
            {
                continue;
            }
            let old = std::mem::take(&mut body.blocks[block.index()].insts);
            let mut next = Vec::with_capacity(old.len() + 8);
            for inst in old {
                next.push(inst);
                for &(si, d_addr) in &dirty_store_marks {
                    if si == inst {
                        let one_inst = body.make_inst(InstData::Iconst { ty: Type::I8, imm: 1 }, &[Type::I8]);
                        let one_val = body.inst_results(one_inst)[0];
                        let st = body.make_inst(
                            InstData::Store {
                                flags: one_flags,
                                offset: 0,
                                args: [one_val, d_addr],
                            },
                            &[],
                        );
                        next.push(one_inst);
                        next.push(st);
                    }
                }
            }
            body.blocks[block.index()].insts = next;
        }
    }
    let mut exits: Vec<nanorust_ir::BlockCall> = Vec::new();
    for block in &lp.blocks {
        let Some(term) = body.terminator(*block) else { continue };
        crate::cfg::for_each_successor(body, term, |call| {
            if !in_loop[body.block_calls[call.index()].block.index()] {
                exits.push(call);
            }
        });
    }
    let dirty_indices: Vec<usize> = slots_out
        .iter()
        .enumerate()
        .filter_map(|(idx, s)| s.dirty_addr.map(|_| idx))
        .collect();
    for call in exits {
        let data = body.block_call(call);
        let target = data.block;
        let args = body.list(data.args).to_vec();
        let exit = body.make_block();
        body.blocks[exit.index()].cold = body.blocks[target.index()].cold;
        let types: Vec<Type> = body.block_params(target).iter().map(|param| body.value_type(*param)).collect();
        let params: Vec<Value> = types.iter().map(|ty| body.append_block_param(exit, *ty)).collect();
        for pslot in &slots_out {
            if pslot.dirty_addr.is_some() {
                continue;
            }
            let value = body.append_inst(
                exit,
                InstData::Load {
                    ty: pslot.ty,
                    flags: pslot.inner,
                    offset: 0,
                    addr: pslot.shadow_addr,
                },
                &[pslot.ty],
            );
            let value = body.inst_results(value)[0];
            let stored = if armed(Canary::OptLicm) { pslot.first } else { value };
            body.append_inst(
                exit,
                InstData::Store {
                    flags: pslot.outer,
                    offset: pslot.offset,
                    args: [stored, pslot.addr],
                },
                &[],
            );
        }
        set_call(body, call, exit, &args);
        body.layout.push(exit);
        if dirty_indices.is_empty() {
            let dest = body.make_block_call(target, &params);
            body.append_inst(exit, InstData::Jump { dest }, &[]);
        } else {
            let mut cur = exit;
            for (pos, &sidx) in dirty_indices.iter().enumerate() {
                let pslot = &slots_out[sidx];
                let d_addr = pslot.dirty_addr.expect("dirty index has dirty addr");
                let wb = body.make_block();
                body.blocks[wb.index()].cold = body.blocks[target.index()].cold;
                let is_last = pos + 1 == dirty_indices.len();
                let cont = if is_last {
                    None
                } else {
                    let b = body.make_block();
                    body.blocks[b.index()].cold = body.blocks[target.index()].cold;
                    Some(b)
                };
                let flag = body.append_inst(
                    cur,
                    InstData::Load {
                        ty: Type::I8,
                        flags: MemFlags::aligned(1),
                        offset: 0,
                        addr: d_addr,
                    },
                    &[Type::I8],
                );
                let flag = body.inst_results(flag)[0];
                let then_dest = body.make_block_call(wb, &[]);
                let else_dest = match cont {
                    Some(c) => body.make_block_call(c, &[]),
                    None => body.make_block_call(target, &params),
                };
                body.append_inst(
                    cur,
                    InstData::Brif {
                        cond: flag,
                        then_dest,
                        else_dest,
                    },
                    &[],
                );
                let value = body.append_inst(
                    wb,
                    InstData::Load {
                        ty: pslot.ty,
                        flags: pslot.inner,
                        offset: 0,
                        addr: pslot.shadow_addr,
                    },
                    &[pslot.ty],
                );
                let value = body.inst_results(value)[0];
                let stored = if armed(Canary::OptLicm) { pslot.first } else { value };
                body.append_inst(
                    wb,
                    InstData::Store {
                        flags: pslot.outer,
                        offset: pslot.offset,
                        args: [stored, pslot.addr],
                    },
                    &[],
                );
                let wb_dest = match cont {
                    Some(c) => body.make_block_call(c, &[]),
                    None => body.make_block_call(target, &params),
                };
                body.append_inst(wb, InstData::Jump { dest: wb_dest }, &[]);
                body.layout.push(wb);
                if let Some(c) = cont {
                    body.layout.push(c);
                    cur = c;
                }
            }
        }
    }
    true
}

#[allow(clippy::too_many_arguments)]
fn forward_loop_loads(
    module: &Module,
    body: &mut Body,
    cfg: &Cfg,
    memory: &Memory,
    lp: &Loop,
    in_loop: &[bool],
    pre: Block,
    defined_in: &[u32],
    readonly: &[bool],
    noalias: &[Option<u32>],
    dom_nonnull: &[bool],
    dom_derefs: &[(Loc, u32)],
) -> bool {
    if body.blocks[lp.header.index()].catch || cfg.edges_in[lp.header.index()] != 2 {
        return false;
    }
    let preds = cfg.preds(lp.header);
    if preds.len() != 2 {
        return false;
    }
    let latch = if preds[0] == pre {
        preds[1]
    } else if preds[1] == pre {
        preds[0]
    } else {
        return false;
    };
    if !in_loop[latch.index()] {
        return false;
    }
    let pre_term = match body.terminator(pre) {
        Some(t) if matches!(body.insts[t.index()], InstData::Jump { .. }) => t,
        _ => return false,
    };
    let Some(latch_term) = body.terminator(latch) else {
        return false;
    };
    if matches!(body.insts[latch_term.index()], InstData::Invoke { .. }) {
        return false;
    }
    let mut pre_call = None;
    crate::cfg::for_each_successor(body, pre_term, |call| {
        if body.block_calls[call.index()].block == lp.header {
            pre_call = Some(call);
        }
    });
    let mut latch_call = None;
    let mut latch_count = 0;
    crate::cfg::for_each_successor(body, latch_term, |call| {
        if body.block_calls[call.index()].block == lp.header {
            latch_call = Some(call);
            latch_count += 1;
        }
    });
    let (Some(pre_call), Some(latch_call)) = (pre_call, latch_call) else {
        return false;
    };
    if latch_count != 1 {
        return false;
    }
    let mut stores: Vec<(Block, Inst, Loc, Type, Value)> = Vec::new();
    let mut volatile_locs: Vec<Loc> = Vec::new();
    let mut has_calls = false;
    for &block in &lp.blocks {
        for &inst in &body.blocks[block.index()].insts {
            match body.insts[inst.index()] {
                InstData::Store { flags, offset, args } => {
                    let ty = body.value_type(args[0]);
                    let (root, base) = root_of(body, args[1], i64::from(offset));
                    let loc = Loc {
                        root,
                        offset: base,
                        size: ty.bytes(),
                    };
                    if flags.volatile {
                        volatile_locs.push(loc);
                        continue;
                    }
                    stores.push((block, inst, loc, ty, args[0]));
                }
                InstData::Load { ty, flags, offset, addr } if flags.volatile => {
                    let (root, base) = root_of(body, addr, i64::from(offset));
                    volatile_locs.push(Loc {
                        root,
                        offset: base,
                        size: ty.bytes(),
                    });
                }
                InstData::Call { .. } | InstData::TailCall { .. } | InstData::Invoke { .. } => {
                    if !is_readonly_call(module, readonly, body.insts[inst.index()]) {
                        has_calls = true;
                    }
                }
                InstData::Memcpy { .. }
                | InstData::Memmove { .. }
                | InstData::Memset { .. }
                | InstData::AtomicLoad { .. }
                | InstData::AtomicStore { .. }
                | InstData::AtomicRmw { .. }
                | InstData::AtomicCas { .. }
                | InstData::Fence { .. } => return false,
                _ => {}
            }
        }
    }
    if stores.is_empty() {
        return false;
    }
    let invariant = |value: Value| -> bool {
        let block_of = defined_in.get(value.index()).copied().unwrap_or(u32::MAX);
        block_of == u32::MAX || !in_loop[block_of as usize]
    };
    let header_insts = body.blocks[lp.header.index()].insts.clone();
    let header_has_mem_write = header_insts.iter().any(|i| {
        matches!(
            body.insts[i.index()],
            InstData::Store { .. } | InstData::Call { .. } | InstData::TailCall { .. } | InstData::Invoke { .. }
        )
    });
    let mut scan_blocks: Vec<Block> = Vec::with_capacity(2);
    scan_blocks.push(lp.header);
    if !header_has_mem_write {
        for &b in &lp.blocks {
            if b != lp.header && !body.blocks[b.index()].cold && cfg.edges_in[b.index()] == 1 && cfg.preds(b)[0] == lp.header {
                scan_blocks.push(b);
            }
        }
    }
    let mut removed: Vec<(Block, Inst)> = Vec::new();
    let mut pairs: Vec<(Value, Value)> = Vec::new();
    let mut promoted: Vec<(Loc, Type, Value)> = Vec::new();
    for &scan_block in &scan_blocks {
        let block_insts = if scan_block == lp.header {
            header_insts.clone()
        } else {
            body.blocks[scan_block.index()].insts.clone()
        };
        let mut saw_trap = scan_block != lp.header;
        for (load_pos, &inst) in block_insts.iter().enumerate() {
            let data = body.insts[inst.index()];
            if let InstData::Load { ty, flags, offset, addr } = data
                && !flags.volatile
                && invariant(addr)
            {
                let (root, base) = root_of(body, addr, i64::from(offset));
                let mut dereferenceable = match root {
                    Root::Slot(slot) => base >= 0 && base + i64::from(ty.bytes()) <= i64::from(body.slots[slot as usize].size),
                    Root::Value(v) => {
                        dom_nonnull.get(v.index()).copied().unwrap_or(false)
                            && memory.noalias_param_bytes(v, noalias).is_some_and(|bytes| {
                                base >= 0
                                    && (base as u64)
                                        .checked_add(u64::from(ty.bytes()))
                                        .is_some_and(|end| end <= u64::from(bytes))
                            })
                    }
                    _ => false,
                };
                if !dereferenceable {
                    dereferenceable = dom_derefs.iter().any(|&(d, align)| {
                        d.root == root
                            && d.offset <= base
                            && base + i64::from(ty.bytes()) <= d.offset + i64::from(d.size)
                            && align >= flags.align()
                    });
                }
                if saw_trap && !dereferenceable {
                    continue;
                }
                let loc = Loc {
                    root,
                    offset: base,
                    size: ty.bytes(),
                };
                if let Some(&(_, _, existing_phi)) = promoted
                    .iter()
                    .find(|&&(ploc, pty, _)| ploc.root == loc.root && ploc.offset == loc.offset && pty == ty)
                {
                    let old_val = body.inst_results(inst)[0];
                    removed.push((scan_block, inst));
                    pairs.push((old_val, existing_phi));
                    continue;
                }
                if has_calls && memory.call_clobbers(loc) {
                    continue;
                }
                if volatile_locs.iter().any(|&vl| memory.may_alias(loc, vl)) {
                    continue;
                }
                let mut matched_store: Option<(Block, Inst, Value)> = None;
                let mut ok = true;
                for &(sblock, sinst, sloc, sty, sval) in &stores {
                    if !memory.may_alias(loc, sloc) {
                        continue;
                    }
                    if sloc.root == loc.root && sloc.offset == loc.offset && sty == ty && matched_store.is_none() {
                        matched_store = Some((sblock, sinst, sval));
                    } else {
                        ok = false;
                        break;
                    }
                }
                if !ok {
                    continue;
                }
                let Some((sblock, sinst, sval)) = matched_store else {
                    continue;
                };
                if !cfg.dominates(sblock, latch) {
                    continue;
                }
                if sblock == scan_block {
                    let store_pos = block_insts.iter().position(|&i| i == sinst).unwrap_or(usize::MAX);
                    if store_pos < load_pos {
                        continue;
                    }
                } else if scan_block != lp.header && sblock == lp.header {
                    continue;
                }
                let term = body.blocks[pre.index()].insts.pop().expect("preheader terminator");
                let init = body.append_inst(pre, InstData::Load { ty, flags, offset, addr }, &[ty]);
                let init_val = body.inst_results(init)[0];
                body.blocks[pre.index()].insts.push(term);
                let phi = body.append_block_param(lp.header, ty);
                let mut pre_args = body.block_call_args(pre_call).to_vec();
                pre_args.push(init_val);
                set_call(body, pre_call, lp.header, &pre_args);
                let mut latch_args = body.block_call_args(latch_call).to_vec();
                latch_args.push(sval);
                set_call(body, latch_call, lp.header, &latch_args);
                let old_val = body.inst_results(inst)[0];
                removed.push((scan_block, inst));
                pairs.push((old_val, phi));
                promoted.push((loc, ty, phi));
            }
            if matches!(
                data,
                InstData::Store { .. } | InstData::Call { .. } | InstData::TailCall { .. } | InstData::Invoke { .. }
            ) {
                break;
            }
            if can_trap(body, &data) {
                saw_trap = true;
            }
        }
    }
    if pairs.is_empty() {
        return false;
    }
    for &scan_block in &scan_blocks {
        body.blocks[scan_block.index()]
            .insts
            .retain(|i| !removed.iter().any(|&(b, ri)| b == scan_block && ri == *i));
    }
    let mut repl = crate::util::borrow_repl(body);
    for (old_val, phi) in pairs {
        repl.set(old_val, phi);
    }
    repl.apply(body);
    true
}

fn countdown_iv(body: &mut Body, cfg: &Cfg, lp: &Loop, in_loop: &[bool], pre: Block) -> bool {
    if body.blocks[lp.header.index()].catch || cfg.edges_in[lp.header.index()] != 2 {
        return false;
    }
    let preds = cfg.preds(lp.header);
    if preds.len() != 2 {
        return false;
    }
    let latch = if preds[0] == pre {
        preds[1]
    } else if preds[1] == pre {
        preds[0]
    } else {
        return false;
    };
    if !in_loop[latch.index()] {
        return false;
    }
    let Some(pre_term) = body.terminator(pre) else {
        return false;
    };
    if !matches!(body.insts[pre_term.index()], InstData::Jump { .. }) {
        return false;
    }
    let Some(latch_term) = body.terminator(latch) else {
        return false;
    };
    let InstData::Brif {
        cond,
        then_dest,
        else_dest,
    } = body.insts[latch_term.index()]
    else {
        return false;
    };
    let then_blk = body.block_calls[then_dest.index()].block;
    let else_blk = body.block_calls[else_dest.index()].block;
    let (continue_on_true, latch_call) = if then_blk == lp.header && !in_loop[else_blk.index()] {
        (true, then_dest)
    } else if else_blk == lp.header && !in_loop[then_blk.index()] {
        (false, else_dest)
    } else {
        return false;
    };
    let mut pre_call = None;
    crate::cfg::for_each_successor(body, pre_term, |call| {
        if body.block_calls[call.index()].block == lp.header {
            pre_call = Some(call);
        }
    });
    let Some(pre_call) = pre_call else {
        return false;
    };
    let nanorust_ir::ValueDef::Result(cmp_inst, 0) = body.values[cond.index()].def else {
        return false;
    };
    let InstData::Icmp {
        cond: raw_cc,
        args: cmp_args,
    } = body.insts[cmp_inst.index()]
    else {
        return false;
    };
    let header_params = body.blocks[lp.header.index()].params.clone();
    let mut pre_args = body.block_call_args(pre_call).to_vec();
    let latch_args = body.block_call_args(latch_call).to_vec();
    if header_params.len() != pre_args.len() || header_params.len() != latch_args.len() {
        return false;
    }
    let mut matched = None;
    for (pi, &iv) in header_params.iter().enumerate() {
        let ty = body.value_type(iv);
        if !matches!(ty, Type::I32 | Type::I64) {
            continue;
        }
        let Some(c0_raw) = iconst_of(body, pre_args[pi]) else {
            continue;
        };
        let mask = ty.mask();
        let c0 = c0_raw & mask;
        let next = latch_args[pi];
        let nanorust_ir::ValueDef::Result(next_inst, 0) = body.values[next.index()].def else {
            continue;
        };
        let InstData::Binary {
            op: nanorust_ir::BinaryOp::Iadd,
            args: add_args,
        } = body.insts[next_inst.index()]
        else {
            continue;
        };
        let one_val = if add_args[0] == iv && iconst_of(body, add_args[1]).is_some_and(|k| (k & mask) == 1) {
            add_args[1]
        } else if add_args[1] == iv && iconst_of(body, add_args[0]).is_some_and(|k| (k & mask) == 1) {
            add_args[0]
        } else {
            continue;
        };
        let (cc, limit_val) = if cmp_args[0] == next {
            (raw_cc, cmp_args[1])
        } else if cmp_args[1] == next {
            let swapped = match raw_cc {
                nanorust_ir::IntCC::Eq => nanorust_ir::IntCC::Eq,
                nanorust_ir::IntCC::Ne => nanorust_ir::IntCC::Ne,
                nanorust_ir::IntCC::Ult => nanorust_ir::IntCC::Ugt,
                nanorust_ir::IntCC::Ule => nanorust_ir::IntCC::Uge,
                nanorust_ir::IntCC::Ugt => nanorust_ir::IntCC::Ult,
                nanorust_ir::IntCC::Uge => nanorust_ir::IntCC::Ule,
                nanorust_ir::IntCC::Slt => nanorust_ir::IntCC::Sgt,
                nanorust_ir::IntCC::Sle => nanorust_ir::IntCC::Sge,
                nanorust_ir::IntCC::Sgt => nanorust_ir::IntCC::Slt,
                nanorust_ir::IntCC::Sge => nanorust_ir::IntCC::Sle,
            };
            (swapped, cmp_args[0])
        } else {
            continue;
        };
        let Some(limit_raw) = iconst_of(body, limit_val) else {
            continue;
        };
        let limit = limit_raw & mask;
        if c0 >= limit {
            continue;
        }
        let trips = limit - c0;
        let cond_ok = if continue_on_true {
            matches!(cc, nanorust_ir::IntCC::Ult | nanorust_ir::IntCC::Ne)
                || (cc == nanorust_ir::IntCC::Slt && limit < (1u128 << (ty.bits() - 1)))
        } else {
            matches!(cc, nanorust_ir::IntCC::Uge | nanorust_ir::IntCC::Eq)
                || (cc == nanorust_ir::IntCC::Sge && limit < (1u128 << (ty.bits() - 1)))
        };
        if !cond_ok || trips == 0 {
            continue;
        }
        matched = Some((pi, iv, ty, next, next_inst, one_val, trips));
        break;
    }
    let Some((pi, iv, ty, next, next_inst, one_val, trips)) = matched else {
        return false;
    };
    let mut iv_uses = 0u32;
    let mut next_uses = 0u32;
    let mut cond_uses = 0u32;
    for &b in &body.layout {
        for &inst in &body.blocks[b.index()].insts {
            body.for_each_arg(inst, |v| {
                if v == iv {
                    iv_uses += 1;
                }
                if v == next {
                    next_uses += 1;
                }
                if v == cond {
                    cond_uses += 1;
                }
            });
        }
    }
    if iv_uses != 1 || next_uses != 2 || cond_uses != 1 {
        return false;
    }
    let term = body.blocks[pre.index()].insts.pop().expect("preheader terminator");
    let init_inst = body.append_inst(pre, InstData::Iconst { ty, imm: trips }, &[ty]);
    let new_init = body.inst_results(init_inst)[0];
    let zero_inst = body.append_inst(pre, InstData::Iconst { ty, imm: 0 }, &[ty]);
    let zero_val = body.inst_results(zero_inst)[0];
    body.blocks[pre.index()].insts.push(term);
    pre_args[pi] = new_init;
    set_call(body, pre_call, lp.header, &pre_args);
    body.insts[next_inst.index()] = InstData::Binary {
        op: nanorust_ir::BinaryOp::Isub,
        args: [iv, one_val],
    };
    body.insts[cmp_inst.index()] = InstData::Icmp {
        cond: if continue_on_true {
            nanorust_ir::IntCC::Ne
        } else {
            nanorust_ir::IntCC::Eq
        },
        args: [next, zero_val],
    };
    if let Some(cmp_pos) = body.blocks[latch.index()].insts.iter().position(|&i| i == cmp_inst)
        && let Some(next_pos) = body.blocks[latch.index()].insts.iter().position(|&i| i == next_inst)
        && next_pos + 1 < cmp_pos
    {
        body.blocks[latch.index()].insts.remove(next_pos);
        body.blocks[latch.index()].insts.insert(cmp_pos - 1, next_inst);
    }
    true
}

fn strength_reduce_ivs(body: &mut Body, cfg: &Cfg, lp: &Loop, in_loop: &[bool], pre: Block) -> bool {
    if body.blocks[lp.header.index()].catch || cfg.edges_in[lp.header.index()] != 2 || body.blocks[lp.header.index()].params.len() >= 12 {
        return false;
    }
    let preds = cfg.preds(lp.header);
    if preds.len() != 2 {
        return false;
    }
    let latch = if preds[0] == pre {
        preds[1]
    } else if preds[1] == pre {
        preds[0]
    } else {
        return false;
    };
    if !in_loop[latch.index()] {
        return false;
    }
    let Some(pre_term) = body.terminator(pre) else {
        return false;
    };
    if !matches!(body.insts[pre_term.index()], InstData::Jump { .. }) {
        return false;
    }
    let Some(latch_term) = body.terminator(latch) else {
        return false;
    };
    if matches!(body.insts[latch_term.index()], InstData::Invoke { .. }) {
        return false;
    }
    let mut pre_call = None;
    crate::cfg::for_each_successor(body, pre_term, |call| {
        if body.block_calls[call.index()].block == lp.header {
            pre_call = Some(call);
        }
    });
    let mut latch_call = None;
    let mut latch_count = 0u32;
    crate::cfg::for_each_successor(body, latch_term, |call| {
        if body.block_calls[call.index()].block == lp.header {
            latch_call = Some(call);
            latch_count += 1;
        }
    });
    let (Some(pre_call), Some(latch_call)) = (pre_call, latch_call) else {
        return false;
    };
    if latch_count != 1 {
        return false;
    }
    let header_params = body.blocks[lp.header.index()].params.clone();
    let mut pre_args = body.block_call_args(pre_call).to_vec();
    let mut latch_args = body.block_call_args(latch_call).to_vec();
    if header_params.len() != pre_args.len() || header_params.len() != latch_args.len() {
        return false;
    }
    struct BasicIv {
        iv: Value,
        ty: Type,
        init: Value,
        step: u128,
    }
    let mut ivs: Vec<BasicIv> = Vec::new();
    for (pi, &iv) in header_params.iter().enumerate() {
        let ty = body.value_type(iv);
        if !matches!(ty, Type::I32 | Type::I64) {
            continue;
        }
        let next = latch_args[pi];
        let step = match crate::util::def_data(body, next) {
            Some(InstData::Binary {
                op: nanorust_ir::BinaryOp::Iadd,
                args,
            }) => {
                if args[0] == iv {
                    iconst_of(body, args[1])
                } else if args[1] == iv {
                    iconst_of(body, args[0])
                } else {
                    None
                }
            }
            Some(InstData::Binary {
                op: nanorust_ir::BinaryOp::Isub,
                args,
            }) if args[0] == iv => iconst_of(body, args[1]).map(|c| 0u128.wrapping_sub(c) & ty.mask()),
            _ => None,
        };
        if let Some(step) = step
            && (step & ty.mask()) != 0
        {
            ivs.push(BasicIv {
                iv,
                ty,
                init: pre_args[pi],
                step: step & ty.mask(),
            });
        }
    }
    if ivs.is_empty() {
        return false;
    }
    let mut targets: Vec<(usize, u128)> = Vec::new();
    let mut matched_insts: Vec<(Block, Inst, usize)> = Vec::new();
    for &block in &lp.blocks {
        if body.blocks[block.index()].cold {
            continue;
        }
        for &inst in &body.blocks[block.index()].insts {
            let InstData::Binary {
                op: nanorust_ir::BinaryOp::Imul,
                args,
            } = body.insts[inst.index()]
            else {
                continue;
            };
            let res = body.inst_results(inst)[0];
            let rty = body.value_type(res);
            for (iv_idx, biv) in ivs.iter().enumerate() {
                if biv.ty != rty {
                    continue;
                }
                let stride = if args[0] == biv.iv {
                    iconst_of(body, args[1])
                } else if args[1] == biv.iv {
                    iconst_of(body, args[0])
                } else {
                    None
                };
                let Some(stride) = stride else {
                    continue;
                };
                let s = stride & rty.mask();
                if matches!(s, 0 | 1 | 2 | 4 | 8) {
                    continue;
                }
                let tid = if let Some(pos) = targets.iter().position(|&(i, k)| i == iv_idx && k == s) {
                    pos
                } else if targets.len() < 4 && header_params.len() + targets.len() < 14 {
                    let pos = targets.len();
                    targets.push((iv_idx, s));
                    pos
                } else {
                    continue;
                };
                matched_insts.push((block, inst, tid));
                break;
            }
        }
    }
    if targets.is_empty() {
        return false;
    }
    let mut new_phis: Vec<Value> = Vec::with_capacity(targets.len());
    for &(iv_idx, stride) in &targets {
        let biv = &ivs[iv_idx];
        let ty = biv.ty;
        let mask = ty.mask();
        let pre_t = body.blocks[pre.index()].insts.pop().expect("preheader terminator");
        let sr_init = if let Some(c) = iconst_of(body, biv.init) {
            let ic = body.append_inst(
                pre,
                InstData::Iconst {
                    ty,
                    imm: c.wrapping_mul(stride) & mask,
                },
                &[ty],
            );
            body.inst_results(ic)[0]
        } else {
            let sc = body.append_inst(pre, InstData::Iconst { ty, imm: stride }, &[ty]);
            let sval = body.inst_results(sc)[0];
            let mul = body.append_inst(
                pre,
                InstData::Binary {
                    op: nanorust_ir::BinaryOp::Imul,
                    args: [biv.init, sval],
                },
                &[ty],
            );
            body.inst_results(mul)[0]
        };
        body.blocks[pre.index()].insts.push(pre_t);
        let sr = body.append_block_param(lp.header, ty);
        let delta = biv.step.wrapping_mul(stride) & mask;
        let sr_next = if delta == 0 {
            sr
        } else {
            let latch_t = body.blocks[latch.index()].insts.pop().expect("latch terminator");
            let dc = body.append_inst(latch, InstData::Iconst { ty, imm: delta }, &[ty]);
            let dval = body.inst_results(dc)[0];
            let add = body.append_inst(
                latch,
                InstData::Binary {
                    op: nanorust_ir::BinaryOp::Iadd,
                    args: [sr, dval],
                },
                &[ty],
            );
            body.blocks[latch.index()].insts.push(latch_t);
            body.inst_results(add)[0]
        };
        pre_args.push(sr_init);
        latch_args.push(sr_next);
        new_phis.push(sr);
    }
    set_call(body, pre_call, lp.header, &pre_args);
    set_call(body, latch_call, lp.header, &latch_args);
    let mut repl = crate::util::borrow_repl(body);
    let mut removed: Vec<Inst> = Vec::with_capacity(matched_insts.len());
    for &(block, inst, tid) in &matched_insts {
        let old = body.inst_results(inst)[0];
        repl.set(old, new_phis[tid]);
        removed.push(inst);
        let _ = block;
    }
    for &block in &lp.blocks {
        body.blocks[block.index()].insts.retain(|i| !removed.contains(i));
    }
    repl.apply(body);
    true
}
