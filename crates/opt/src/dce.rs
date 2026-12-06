use crate::util::{Edge, incoming_edges, remove_params};
use nanorust_ir::{BinaryOp, Body, InstData, OverflowOp, Value, ValueDef, ValueList};
use nanorust_sim_core::{Canary, armed};

pub fn run(body: &mut Body) -> bool {
    let incoming = incoming_edges(body);
    let mut live_inst = vec![false; body.insts.len()];
    let mut live_value = vec![false; body.values.len()];
    let mut work: Vec<Value> = Vec::new();
    let mark = |value: Value, live_value: &mut Vec<bool>, work: &mut Vec<Value>| {
        if !live_value[value.index()] {
            live_value[value.index()] = true;
            work.push(value);
        }
    };
    for block in &body.layout {
        for inst in &body.blocks[block.index()].insts {
            let data = body.insts[inst.index()];
            if !data.has_side_effects() {
                continue;
            }
            live_inst[inst.index()] = true;
            match data {
                InstData::Jump { .. } | InstData::Unreachable | InstData::Trap => {}
                InstData::Brif { cond, .. } => mark(cond, &mut live_value, &mut work),
                InstData::Switch { arg, .. } => mark(arg, &mut live_value, &mut work),
                InstData::Return { args } => {
                    for value in body.list(args) {
                        mark(*value, &mut live_value, &mut work);
                    }
                }
                InstData::Invoke { args, .. } => {
                    for value in body.list(args) {
                        mark(*value, &mut live_value, &mut work);
                    }
                }
                _ => body.for_each_arg(*inst, |value| mark(value, &mut live_value, &mut work)),
            }
        }
    }
    for block in &body.layout {
        if incoming[block.index()].iter().any(|edge| edge.cleanup)
            && let Some(&param) = body.blocks[block.index()].params.first()
        {
            mark(param, &mut live_value, &mut work);
        }
    }
    while let Some(value) = work.pop() {
        match body.values[value.index()].def {
            ValueDef::Result(inst, _) => {
                if live_inst[inst.index()] {
                    continue;
                }
                live_inst[inst.index()] = true;
                body.for_each_arg(inst, |arg| mark(arg, &mut live_value, &mut work));
            }
            ValueDef::Param(block, index) => {
                for edge in &incoming[block.index()] {
                    if let Some(arg) = edge_arg(body, edge, index as usize) {
                        mark(arg, &mut live_value, &mut work);
                    }
                }
            }
            ValueDef::Alias(_) | ValueDef::Unused => {}
        }
    }
    let mut changed = false;
    let layout = body.layout.clone();
    for block in &layout {
        for index in 0..body.blocks[block.index()].insts.len() {
            let inst = body.blocks[block.index()].insts[index];
            let InstData::Overflow { op, args } = body.insts[inst.index()] else {
                continue;
            };
            let results = body.results[inst.index()];
            if !live_inst[inst.index()] || results.len() != 2 || live_value[body.pool[results.range()][1].index()] {
                continue;
            }
            let op = match op {
                OverflowOp::Uadd | OverflowOp::Sadd => BinaryOp::Iadd,
                OverflowOp::Usub | OverflowOp::Ssub => BinaryOp::Isub,
                OverflowOp::Umul | OverflowOp::Smul => BinaryOp::Imul,
            };
            let flag = body.pool[results.range()][1];
            body.values[flag.index()].def = ValueDef::Unused;
            body.results[inst.index()] = ValueList {
                start: results.start,
                len: 1,
            };
            body.insts[inst.index()] = InstData::Binary { op, args };
            changed = true;
        }
        let before = body.blocks[block.index()].insts.len();
        body.blocks[block.index()].insts.retain(|inst| live_inst[inst.index()]);
        changed |= body.blocks[block.index()].insts.len() != before;
    }
    let entry = body.entry();
    for block in &layout {
        if *block == entry {
            continue;
        }
        let params = body.blocks[block.index()].params.clone();
        if params.is_empty() {
            continue;
        }
        let is_cleanup = incoming[block.index()].iter().any(|edge| edge.cleanup);
        let mut keep: Vec<bool> = params.iter().map(|param| live_value[param.index()]).collect();
        if is_cleanup {
            keep[0] = true;
        }
        if armed(Canary::OptDce) && keep.len() > 1 && keep.iter().all(|flag| *flag) && !is_cleanup {
            let last = keep.len() - 1;
            keep[last] = false;
        }
        if keep.iter().all(|flag| *flag) {
            continue;
        }
        changed = true;
        for edge in &incoming[block.index()] {
            let args = body.block_call_args(edge.call).to_vec();
            let skip = usize::from(edge.cleanup);
            let kept: Vec<Value> = args
                .iter()
                .enumerate()
                .filter(|(index, _)| keep[index + skip])
                .map(|(_, value)| *value)
                .collect();
            let list = body.make_list(&kept);
            body.block_calls[edge.call.index()].args = list;
        }
        remove_params(body, *block, &keep);
    }
    changed
}

fn edge_arg(body: &Body, edge: &Edge, param: usize) -> Option<Value> {
    let skip = usize::from(edge.cleanup);
    if param < skip {
        return None;
    }
    Some(body.block_call_args(edge.call)[param - skip])
}
