use crate::util::{Repl, iconst_of, incoming_edges, remove_block, remove_unreachable, set_call};
use nanorust_ir::{Block, Body, InstData, Value, ValueDef};
use nanorust_sim_core::{Canary, armed};

pub const ROUNDS_MAX: u32 = 8;

pub fn run(body: &mut Body) -> bool {
    let mut changed = remove_unreachable(body);
    for _ in 0..ROUNDS_MAX {
        let mut round = false;
        if has_forwarders(body) && thread(body) {
            round = true;
            remove_unreachable(body);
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

fn has_forwarders(body: &Body) -> bool {
    body.layout.iter().skip(1).any(|block| {
        let insts = &body.blocks[block.index()].insts;
        insts.len() == 1 && matches!(body.insts[insts[0].index()], InstData::Jump { .. } | InstData::Brif { .. })
    })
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

fn params_used_elsewhere(body: &Body) -> Vec<bool> {
    let mut used = vec![false; body.blocks.len()];
    for block in &body.layout {
        for inst in &body.blocks[block.index()].insts {
            body.for_each_arg(*inst, |value| {
                if let ValueDef::Param(owner, _) = body.values[value.index()].def
                    && owner != *block
                {
                    used[owner.index()] = true;
                }
            });
        }
    }
    used
}

fn thread(body: &mut Body) -> bool {
    let incoming = incoming_edges(body);
    let entry = body.entry();
    let escaping = params_used_elsewhere(body);
    let mut changed = false;
    for block in body.layout.clone() {
        if block == entry || body.blocks[block.index()].catch || escaping[block.index()] {
            continue;
        }
        let insts = &body.blocks[block.index()].insts;
        if insts.len() != 1 {
            continue;
        }
        let term = insts[0];
        let data = body.insts[term.index()];
        for edge in &incoming[block.index()] {
            if edge.invoke || edge.from == block {
                continue;
            }
            let edge_args = body.block_call_args(edge.call).to_vec();
            let target = match data {
                InstData::Jump { dest } => Some(dest),
                InstData::Brif {
                    cond,
                    then_dest,
                    else_dest,
                } => {
                    let incoming_cond = match param_index(body, block, cond) {
                        Some(index) => edge_args[index],
                        None => cond,
                    };
                    iconst_of(body, incoming_cond).map(|imm| if imm != 0 { then_dest } else { else_dest })
                }
                _ => None,
            };
            let Some(target) = target else { continue };
            let target_data = body.block_call(target);
            if target_data.block == block {
                continue;
            }
            let args = body.list(target_data.args).to_vec();
            let new_args = substitute(body, block, &args, &edge_args);
            set_call(body, edge.call, target_data.block, &new_args);
            changed = true;
        }
    }
    changed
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
