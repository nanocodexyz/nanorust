use crate::cfg::Cfg;
use crate::util::{can_trap, incoming_edges, remove_unreachable, set_call};
use nanorust_ir::{Block, Body, Inst, InstData, Value};
use nanorust_sim_core::{Canary, armed};

pub const LOOP_BLOCKS_MAX: usize = 4096;
pub const ROUNDS_MAX: u32 = 8;

struct Loop {
    header: Block,
    blocks: Vec<Block>,
}

fn find_loops(body: &Body, cfg: &Cfg) -> Vec<Loop> {
    let mut loops: Vec<Loop> = Vec::new();
    for header in &cfg.rpo {
        let latches: Vec<Block> = cfg.preds[header.index()]
            .iter()
            .copied()
            .filter(|pred| cfg.dominates(*header, *pred))
            .collect();
        if latches.is_empty() {
            continue;
        }
        let mut in_loop = vec![false; body.blocks.len()];
        in_loop[header.index()] = true;
        let mut blocks = vec![*header];
        let mut work = latches.clone();
        while let Some(block) = work.pop() {
            if in_loop[block.index()] {
                continue;
            }
            in_loop[block.index()] = true;
            blocks.push(block);
            for pred in &cfg.preds[block.index()] {
                if !in_loop[pred.index()] {
                    work.push(*pred);
                }
            }
        }
        if blocks.len() <= LOOP_BLOCKS_MAX {
            loops.push(Loop { header: *header, blocks });
        }
    }
    loops.sort_by_key(|lp| lp.blocks.len());
    loops
}

fn existing_preheader(body: &Body, cfg: &Cfg, lp: &Loop, in_loop: &[bool]) -> Option<Block> {
    let outside: Vec<Block> = cfg.preds[lp.header.index()]
        .iter()
        .copied()
        .filter(|pred| !in_loop[pred.index()])
        .collect();
    if outside.len() != 1 || cfg.edges_in[lp.header.index()] as usize != cfg.preds[lp.header.index()].len() {
        return None;
    }
    let pred = outside[0];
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

fn hoistable(body: &Body, data: &InstData) -> bool {
    if armed(Canary::OptLicm) && matches!(data, InstData::Load { .. }) {
        return true;
    }
    !can_trap(body, data)
        && !matches!(
            data,
            InstData::Iconst { .. }
                | InstData::Fconst { .. }
                | InstData::StackAddr { .. }
                | InstData::FuncAddr { .. }
                | InstData::DataAddr { .. }
        )
}

pub fn run(body: &mut Body) -> bool {
    remove_unreachable(body);
    let mut changed = false;
    for _ in 0..ROUNDS_MAX {
        let (round, restart) = round(body);
        changed |= round;
        if !restart {
            break;
        }
    }
    changed
}

fn round(body: &mut Body) -> (bool, bool) {
    let mut changed = false;
    let cfg = Cfg::new(body);
    let loops = find_loops(body, &cfg);
    let mut defined_in: Vec<u32> = vec![u32::MAX; body.values.len()];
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
    for lp in &loops {
        let mut in_loop = vec![false; body.blocks.len()];
        for block in &lp.blocks {
            in_loop[block.index()] = true;
        }
        let mut candidates: Vec<(Block, Inst)> = Vec::new();
        let mut hoisted = vec![false; body.values.len()];
        for block in cfg.rpo.iter().filter(|block| in_loop[block.index()]) {
            for inst in &body.blocks[block.index()].insts {
                let data = body.insts[inst.index()];
                if !hoistable(body, &data) {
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
                    continue;
                }
                for result in body.inst_results(*inst) {
                    hoisted[result.index()] = true;
                }
                candidates.push((*block, *inst));
            }
        }
        if candidates.is_empty() {
            continue;
        }
        let Some(pre) = existing_preheader(body, &cfg, lp, &in_loop) else {
            if make_preheader(body, lp, &in_loop) {
                return (true, true);
            }
            continue;
        };
        let moved: Vec<Inst> = candidates.iter().map(|(_, inst)| *inst).collect();
        for (block, inst) in &candidates {
            body.blocks[block.index()].insts.retain(|candidate| candidate != inst);
            for result in body.inst_results(*inst).to_vec() {
                defined_in[result.index()] = pre.0;
            }
        }
        let insts = &mut body.blocks[pre.index()].insts;
        let term = insts.pop().expect("preheader has a terminator");
        insts.extend(moved);
        insts.push(term);
        changed = true;
    }
    (changed, false)
}
