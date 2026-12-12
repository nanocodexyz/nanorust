use crate::util::remove_params;
use nanorust_ir::{BinaryOp, Block, BlockCall, Body, InstData, OverflowOp, Value, ValueDef, ValueList};
use nanorust_sim_core::{Canary, armed};
use std::cell::RefCell;

#[derive(Clone, Copy)]
struct DceEdge {
    call: BlockCall,
    cleanup: bool,
}

struct DceScratch {
    in_counts: Vec<u32>,
    in_start: Vec<u32>,
    in_fill: Vec<u32>,
    in_edges: Vec<DceEdge>,
    live_inst: Vec<u32>,
    live_value: Vec<u32>,
    stamp: u32,
    work: Vec<Value>,
    keep: Vec<bool>,
    kept: Vec<Value>,
    layout: Vec<Block>,
}

impl DceScratch {
    fn new() -> Self {
        Self {
            in_counts: Vec::new(),
            in_start: Vec::new(),
            in_fill: Vec::new(),
            in_edges: Vec::new(),
            live_inst: Vec::new(),
            live_value: Vec::new(),
            stamp: 0,
            work: Vec::new(),
            keep: Vec::new(),
            kept: Vec::new(),
            layout: Vec::new(),
        }
    }

    fn build_incoming(&mut self, body: &Body) {
        let count = body.blocks.len();
        self.in_counts.clear();
        self.in_counts.resize(count + 1, 0);
        for &block in &body.layout {
            let Some(term) = body.terminator(block) else {
                continue;
            };
            crate::cfg::for_each_successor(body, term, |call| {
                let dst = body.block_call(call).block.index();
                self.in_counts[dst] += 1;
            });
        }
        self.in_start.clear();
        self.in_start.resize(count + 1, 0);
        for b in 0..count {
            self.in_start[b + 1] = self.in_start[b] + self.in_counts[b];
        }
        self.in_fill.clear();
        self.in_fill.extend_from_slice(&self.in_start);
        let total = self.in_start[count] as usize;
        self.in_edges.clear();
        self.in_edges.resize(
            total,
            DceEdge {
                call: BlockCall(0),
                cleanup: false,
            },
        );
        for &block in &body.layout {
            let Some(term) = body.terminator(block) else {
                continue;
            };
            let cleanup_call = match body.insts[term.index()] {
                InstData::Invoke { cleanup, .. } => Some(cleanup),
                _ => None,
            };
            crate::cfg::for_each_successor(body, term, |call| {
                let dst = body.block_call(call).block.index();
                let pos = self.in_fill[dst] as usize;
                self.in_edges[pos] = DceEdge {
                    call,
                    cleanup: cleanup_call == Some(call),
                };
                self.in_fill[dst] += 1;
            });
        }
    }
}

thread_local! {
    static DCE_SCRATCH: RefCell<DceScratch> = RefCell::new(DceScratch::new());
}

pub fn run(body: &mut Body) -> bool {
    DCE_SCRATCH.with(|cell| {
        let mut sc = cell.borrow_mut();
        sc.build_incoming(body);
        if sc.live_inst.len() < body.insts.len() {
            sc.live_inst.resize(body.insts.len(), 0);
        }
        if sc.live_value.len() < body.values.len() {
            sc.live_value.resize(body.values.len(), 0);
        }
        sc.stamp = sc.stamp.wrapping_add(1);
        if sc.stamp == 0 {
            sc.live_inst.fill(0);
            sc.live_value.fill(0);
            sc.stamp = 1;
        }
        let stamp = sc.stamp;
        sc.work.clear();
        let sc = &mut *sc;
        let mark = |value: Value, live_value: &mut [u32], work: &mut Vec<Value>| {
            if live_value[value.index()] != stamp {
                live_value[value.index()] = stamp;
                work.push(value);
            }
        };
        for &block in &body.layout {
            for &inst in &body.blocks[block.index()].insts {
                let data = body.insts[inst.index()];
                if !data.has_side_effects() {
                    continue;
                }
                sc.live_inst[inst.index()] = stamp;
                match data {
                    InstData::Jump { .. } | InstData::Unreachable | InstData::Trap => {}
                    InstData::Brif { cond, .. } => mark(cond, &mut sc.live_value, &mut sc.work),
                    InstData::Switch { arg, .. } => mark(arg, &mut sc.live_value, &mut sc.work),
                    InstData::Return { args } | InstData::TailCall { args, .. } => {
                        for &value in body.list(args) {
                            mark(value, &mut sc.live_value, &mut sc.work);
                        }
                    }
                    InstData::Invoke { args, .. } => {
                        for &value in body.list(args) {
                            mark(value, &mut sc.live_value, &mut sc.work);
                        }
                    }
                    _ => body.for_each_arg(inst, |value| mark(value, &mut sc.live_value, &mut sc.work)),
                }
            }
        }
        for &block in &body.layout {
            let s = sc.in_start[block.index()] as usize;
            let e = sc.in_start[block.index() + 1] as usize;
            if sc.in_edges[s..e].iter().any(|edge| edge.cleanup)
                && let Some(&param) = body.blocks[block.index()].params.first()
            {
                mark(param, &mut sc.live_value, &mut sc.work);
            }
        }
        while let Some(value) = sc.work.pop() {
            match body.values[value.index()].def {
                ValueDef::Result(inst, _) => {
                    if sc.live_inst[inst.index()] == stamp {
                        continue;
                    }
                    sc.live_inst[inst.index()] = stamp;
                    body.for_each_arg(inst, |arg| mark(arg, &mut sc.live_value, &mut sc.work));
                }
                ValueDef::Param(block, index) => {
                    let s = sc.in_start[block.index()] as usize;
                    let e = sc.in_start[block.index() + 1] as usize;
                    for edge in &sc.in_edges[s..e] {
                        if let Some(arg) = edge_arg(body, edge, index as usize) {
                            mark(arg, &mut sc.live_value, &mut sc.work);
                        }
                    }
                }
                ValueDef::Alias(_) | ValueDef::Unused => {}
            }
        }
        let mut changed = false;
        sc.layout.clear();
        sc.layout.extend_from_slice(&body.layout);
        for i in 0..sc.layout.len() {
            let block = sc.layout[i];
            let inst_len = body.blocks[block.index()].insts.len();
            for index in 0..inst_len {
                let inst = body.blocks[block.index()].insts[index];
                let InstData::Overflow { op, args } = body.insts[inst.index()] else {
                    continue;
                };
                let results = body.results[inst.index()];
                if sc.live_inst[inst.index()] != stamp
                    || results.len() != 2
                    || sc.live_value[body.pool[results.range()][1].index()] == stamp
                {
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
            body.blocks[block.index()].insts.retain(|inst| sc.live_inst[inst.index()] == stamp);
            changed |= body.blocks[block.index()].insts.len() != before;
        }
        let entry = body.entry();
        for i in 0..sc.layout.len() {
            let block = sc.layout[i];
            if block == entry || body.blocks[block.index()].params.is_empty() {
                continue;
            }
            let s = sc.in_start[block.index()] as usize;
            let e = sc.in_start[block.index() + 1] as usize;
            let is_cleanup = sc.in_edges[s..e].iter().any(|edge| edge.cleanup);
            sc.keep.clear();
            for &param in &body.blocks[block.index()].params {
                sc.keep.push(sc.live_value[param.index()] == stamp);
            }
            if is_cleanup {
                sc.keep[0] = true;
            }
            if armed(Canary::OptDce) && sc.keep.len() > 1 && sc.keep.iter().all(|flag| *flag) && !is_cleanup {
                let last = sc.keep.len() - 1;
                sc.keep[last] = false;
            }
            if sc.keep.iter().all(|flag| *flag) {
                continue;
            }
            changed = true;
            for edge_idx in s..e {
                let edge = sc.in_edges[edge_idx];
                if sc.in_edges[s..edge_idx].iter().any(|prev| prev.call == edge.call) {
                    continue;
                }
                let skip = usize::from(edge.cleanup);
                sc.kept.clear();
                for (index, &value) in body.block_call_args(edge.call).iter().enumerate() {
                    if sc.keep[index + skip] {
                        sc.kept.push(value);
                    }
                }
                let list = body.make_list(&sc.kept);
                body.block_calls[edge.call.index()].args = list;
            }
            remove_params(body, block, &sc.keep);
        }
        changed
    })
}

fn edge_arg(body: &Body, edge: &DceEdge, param: usize) -> Option<Value> {
    let skip = usize::from(edge.cleanup);
    if param < skip {
        return None;
    }
    Some(body.block_call_args(edge.call)[param - skip])
}
