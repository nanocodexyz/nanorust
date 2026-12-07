use crate::cfg::Cfg;
use crate::util::{Repl, iconst_of, incoming_edges, remove_block, remove_unreachable, set_call};
use nanorust_ir::{BinaryOp, Block, BlockCall, Body, CastOp, InstData, IntCC, StackSlot, Type, Value, ValueDef};
use nanorust_sim_core::{Canary, armed};

pub const ROUNDS_MAX: u32 = 8;
pub const THREAD_INSTS_MAX: usize = 12;
pub const THREAD_COPIES_MAX: usize = 128;
pub const FACT_DEPTH_MAX: u32 = 8;

pub fn run(body: &mut Body) -> bool {
    run_with(body, false)
}

pub fn thread_pass(body: &mut Body) -> bool {
    run_with(body, true)
}

fn run_with(body: &mut Body, repair: bool) -> bool {
    let mut changed = remove_unreachable(body);
    for _ in 0..ROUNDS_MAX {
        let mut round = false;
        if if_convert(body) {
            round = true;
            remove_unreachable(body);
        }
        let mut demoted_round = false;
        if has_forwarders(body) && thread(body, repair, &mut demoted_round) {
            round = true;
            remove_unreachable(body);
            if demoted_round {
                crate::sroa::run(body);
                crate::dce::run(body);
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
    changed
}

fn select_supported(ty: Type) -> bool {
    matches!(ty, Type::I8 | Type::I16 | Type::I32 | Type::I64 | Type::Ptr | Type::F32 | Type::F64)
}

fn simple_jump_arm(body: &Body, edges_in: &[usize], used_elsewhere: &[bool], block: Block) -> Option<(Block, Vec<Value>)> {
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
    if !rest.is_empty() {
        return None;
    }
    let InstData::Jump { dest } = body.insts[term.index()] else {
        return None;
    };
    let call = body.block_call(dest);
    Some((call.block, body.list(call.args).to_vec()))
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
    let mut pair: Option<(Value, Value)> = None;
    for (&va, &vb) in a.iter().zip(b) {
        if va != vb {
            let ty = body.value_type(va);
            if ty != body.value_type(vb) || !select_supported(ty) {
                return false;
            }
            diffs += 1;
            if diffs > 1 {
                return false;
            }
            pair = Some((va, vb));
        }
    }
    match pair {
        None => true,
        Some((va, vb)) => allow_any_single || is_min_max_select(body, cond, va, vb),
    }
}

fn emit_select_jump(body: &mut Body, block: Block, cond: Value, target: Block, then_args: &[Value], else_args: &[Value]) {
    let _term = body.blocks[block.index()].insts.pop().expect("brif terminator");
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

fn if_convert(body: &mut Body) -> bool {
    if body.layout.len() <= 1 {
        return false;
    }
    let edges_in = edge_counts(body);
    let mut arm_candidates: Vec<Block> = Vec::new();
    for &block in &body.layout {
        let Some(term) = body.terminator(block) else { continue };
        if let InstData::Brif { then_dest, else_dest, .. } = body.insts[term.index()] {
            let tb = body.block_call(then_dest).block;
            let eb = body.block_call(else_dest).block;
            if tb != block && edges_in[tb.index()] == 1 && !arm_candidates.contains(&tb) {
                arm_candidates.push(tb);
            }
            if eb != block && edges_in[eb.index()] == 1 && !arm_candidates.contains(&eb) {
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
                emit_select_jump(body, block, cond, tb, &t_args, &e_args);
                changed = true;
            }
            continue;
        }
        if tb == block || eb == block {
            continue;
        }
        let t_arm = (!consumed[tb.index()])
            .then(|| simple_jump_arm(body, &edges_in, &used_elsewhere, tb))
            .flatten();
        let e_arm = (!consumed[eb.index()])
            .then(|| simple_jump_arm(body, &edges_in, &used_elsewhere, eb))
            .flatten();
        if let Some((t_target, t_args)) = &t_arm
            && *t_target == eb
            && !body.blocks[eb.index()].cold
        {
            let e_args = body.list(ec.args).to_vec();
            if selects_ok(body, cond, t_args, &e_args, false) {
                emit_select_jump(body, block, cond, eb, t_args, &e_args);
                consumed[tb.index()] = true;
                remove_block(body, tb);
                changed = true;
                continue;
            }
        }
        if let Some((e_target, e_args)) = &e_arm
            && *e_target == tb
            && !body.blocks[tb.index()].cold
        {
            let t_args = body.list(tc.args).to_vec();
            if selects_ok(body, cond, &t_args, e_args, false) {
                emit_select_jump(body, block, cond, tb, &t_args, e_args);
                consumed[eb.index()] = true;
                remove_block(body, eb);
                changed = true;
                continue;
            }
        }
        if let (Some((t_target, t_args)), Some((e_target, e_args))) = (t_arm, e_arm)
            && t_target == e_target
            && t_target != block
            && !body.blocks[t_target.index()].cold
            && selects_ok(body, cond, &t_args, &e_args, false)
        {
            emit_select_jump(body, block, cond, t_target, &t_args, &e_args);
            consumed[tb.index()] = true;
            consumed[eb.index()] = true;
            remove_block(body, tb);
            remove_block(body, eb);
            changed = true;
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
        InstData::Brif { cond, .. } => depends_on_param(body, block, cond, 0),
        InstData::Switch { arg, .. } => depends_on_param(body, block, arg, 0),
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

fn values_used_elsewhere(body: &Body, blocks: &[Block]) -> Vec<bool> {
    let mut home: Vec<(u32, u32)> = Vec::new();
    for block in blocks {
        for param in &body.blocks[block.index()].params {
            home.push((param.0, block.0));
        }
        for inst in &body.blocks[block.index()].insts {
            for result in body.inst_results(*inst) {
                home.push((result.0, block.0));
            }
        }
    }
    home.sort_unstable();
    home.dedup();
    let mut used = vec![false; body.blocks.len()];
    let (Some(low), Some(high)) = (home.first().map(|entry| entry.0), home.last().map(|entry| entry.0)) else {
        return used;
    };
    for block in &body.layout {
        for inst in &body.blocks[block.index()].insts {
            body.for_each_arg(*inst, |value| {
                if value.0 < low || value.0 > high {
                    return;
                }
                if let Ok(index) = home.binary_search_by_key(&value.0, |entry| entry.0) {
                    let owner = home[index].1;
                    if owner != block.0 {
                        used[owner as usize] = true;
                    }
                }
            });
        }
    }
    used
}

fn local_result(body: &Body, block: Block, value: Value) -> bool {
    match body.values[value.index()].def {
        ValueDef::Result(inst, _) => body.blocks[block.index()].insts.contains(&inst),
        _ => false,
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Known {
    Const(u128),
    NonZero,
}

fn known_nonzero(body: &Body, cfg: Option<&Cfg>, value: Value, from: Block) -> bool {
    let Some(cfg) = cfg else { return false };
    if matches!(
        crate::util::def_data(body, value),
        Some(InstData::StackAddr { .. } | InstData::DataAddr { .. } | InstData::FuncAddr { .. })
    ) {
        return true;
    }
    let mut block = from;
    for _ in 0..FACT_DEPTH_MAX {
        for inst in &body.blocks[block.index()].insts {
            match body.insts[inst.index()] {
                InstData::Load { addr, .. } if addr == value => return true,
                InstData::Store { args, .. } if args[1] == value => return true,
                _ => {}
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

fn incoming(body: &Body, cfg: Option<&Cfg>, block: Block, value: Value, edge_args: &[Value], from: Block, depth: u32) -> Option<Known> {
    if depth > FACT_DEPTH_MAX {
        return None;
    }
    let value = match param_index(body, block, value) {
        Some(index) => edge_args[index],
        None => value,
    };
    if !local_result(body, block, value) {
        if let Some(imm) = iconst_of(body, value) {
            return Some(Known::Const(imm));
        }
        if body.value_type(value).is_int() && known_nonzero(body, cfg, value, from) {
            return Some(Known::NonZero);
        }
        return None;
    }
    match crate::util::def_data(body, value)? {
        InstData::Icmp { cond, args } => {
            let a = incoming(body, cfg, block, args[0], edge_args, from, depth + 1)?;
            let b = incoming(body, cfg, block, args[1], edge_args, from, depth + 1)?;
            let ty = body.value_type(args[0]);
            match (a, b, cond) {
                (Known::Const(x), Known::Const(y), _) => Some(Known::Const(u128::from(crate::fold::eval_icmp(ty, cond, x, y)))),
                (Known::NonZero, Known::Const(0), IntCC::Eq) | (Known::Const(0), Known::NonZero, IntCC::Eq) => Some(Known::Const(0)),
                (Known::NonZero, Known::Const(0), IntCC::Ne) | (Known::Const(0), Known::NonZero, IntCC::Ne) => Some(Known::Const(1)),
                _ => None,
            }
        }
        InstData::Select { args } => {
            let c = incoming(body, cfg, block, args[0], edge_args, from, depth + 1)?;
            match c {
                Known::Const(k) => incoming(body, cfg, block, if k != 0 { args[1] } else { args[2] }, edge_args, from, depth + 1),
                Known::NonZero => incoming(body, cfg, block, args[1], edge_args, from, depth + 1),
            }
        }
        InstData::Cast { op, to, arg } => {
            let from_ty = body.value_type(arg);
            let inner = incoming(body, cfg, block, arg, edge_args, from, depth + 1)?;
            match (op, inner) {
                (CastOp::Zext, Known::Const(v)) => Some(Known::Const(v & to.mask())),
                (CastOp::Sext, Known::Const(v)) => Some(Known::Const(from_ty.sign_extend(v) as u128 & to.mask())),
                (CastOp::Trunc, Known::Const(v)) => Some(Known::Const(v & to.mask())),
                (CastOp::Bitcast, Known::Const(v)) if from_ty.is_int() && to.is_int() => Some(Known::Const(v & to.mask())),
                (CastOp::Zext | CastOp::Sext, Known::NonZero) => Some(Known::NonZero),
                _ => None,
            }
        }
        InstData::Binary { op, args } => {
            let a = incoming(body, cfg, block, args[0], edge_args, from, depth + 1)?;
            let b = incoming(body, cfg, block, args[1], edge_args, from, depth + 1)?;
            match (a, b) {
                (Known::Const(x), Known::Const(y)) => {
                    crate::fold::eval_binary(body.value_type(args[0]), body.value_type(args[1]), op, x, y).map(Known::Const)
                }
                (Known::NonZero, _) | (_, Known::NonZero) if op == BinaryOp::Bor => Some(Known::NonZero),
                _ => None,
            }
        }
        InstData::Unary { op, arg } => match incoming(body, cfg, block, arg, edge_args, from, depth + 1)? {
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

fn thread(body: &mut Body, repair: bool, demoted_any: &mut bool) -> bool {
    let cfg = if repair { Some(Cfg::new(body)) } else { None };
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
        if rest.iter().any(|inst| !crate::util::is_pure(&body.insts[inst.index()])) {
            continue;
        }
        let only_terminator = rest.is_empty();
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
                } => match incoming(body, cfg.as_ref(), block, cond, &edge_args, edge.from, 0) {
                    Some(Known::Const(imm)) => Some(if (imm != 0) != armed(Canary::OptThread) {
                        then_dest
                    } else {
                        else_dest
                    }),
                    Some(Known::NonZero) => Some(if armed(Canary::OptThread) { else_dest } else { then_dest }),
                    None => None,
                },
                InstData::Switch { arg, table } => match incoming(body, cfg.as_ref(), block, arg, &edge_args, edge.from, 0) {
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
    let mut locals: Vec<Value> = body.blocks[block.index()].params.clone();
    for inst in &body.blocks[block.index()].insts {
        locals.extend_from_slice(body.inst_results(*inst));
    }
    let mut escaping: Vec<Value> = Vec::new();
    for other in &body.layout {
        if *other == block {
            continue;
        }
        for inst in &body.blocks[other.index()].insts {
            body.for_each_arg(*inst, |value| {
                if locals.contains(&value) && !escaping.contains(&value) {
                    escaping.push(value);
                }
            });
        }
    }
    let mut slots: Vec<(Value, StackSlot)> = Vec::new();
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
                if escaping.contains(&value) && !used.contains(&value) {
                    used.push(value);
                }
            });
            let mut map: Vec<(Value, Value)> = Vec::new();
            for value in used {
                let ty = body.value_type(value);
                let slot = slots.iter().find(|(from, _)| *from == value).expect("demoted").1;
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
                let mut repl = Repl::new(body);
                for (from, to) in &map {
                    repl.set(*from, *to);
                }
                repl.rewrite_inst(body, inst);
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
