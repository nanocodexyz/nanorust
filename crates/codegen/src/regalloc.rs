use crate::function::{MachFunction, MachInst, Operand, OperandKind};
use crate::moves::{Location, Move, resolve_parallel};
use crate::reg::{PREG_COUNT, PReg, PRegSet, REG_CLASSES, Reg, RegClass};
use std::cmp::Reverse;
use std::collections::BinaryHeap;

pub const POSITION_NONE: u32 = u32::MAX;
pub const VREG_NONE: u32 = u32::MAX;
pub const LOOP_DEPTH_WEIGHTED_MAX: u32 = 6;
pub const LOOP_USE_WEIGHT: u64 = 8;
pub const SPILL_WEIGHT_SCALE: u64 = 1 << 16;

#[derive(Clone, Debug)]
pub struct MachineEnv {
    pub order: [Vec<PReg>; 2],
    pub scratch: [PReg; 2],
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct Edit {
    pub inst: u32,
    pub after: bool,
    pub stage: u8,
    pub class: RegClass,
    pub from: Location,
    pub to: Location,
}

pub const EDIT_STAGE_EDGE: u8 = 0;
pub const EDIT_STAGE_OPERAND: u8 = 1;

#[derive(Clone, Debug, Default)]
pub struct Allocation {
    pub operand_starts: Vec<u32>,
    pub operand_pregs: Vec<PReg>,
    pub edits: Vec<Edit>,
    pub spill_slots: u32,
    pub used: PRegSet,
}

impl Allocation {
    pub fn inst_pregs(&self, inst: u32) -> &[PReg] {
        let start = self.operand_starts[inst as usize] as usize;
        let end = self.operand_starts[inst as usize + 1] as usize;
        &self.operand_pregs[start..end]
    }

    pub fn inst_edits(&self, inst: u32) -> &[Edit] {
        let first = self.edits.partition_point(|edit| edit.inst < inst);
        let last = self.edits.partition_point(|edit| edit.inst <= inst);
        &self.edits[first..last]
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Home {
    Unassigned,
    Reg(PReg),
    Spilled { slot: u32 },
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Owner {
    Vreg(u32),
    Tiny,
}

#[derive(Clone, Copy, Debug)]
struct Active {
    end: u32,
    preg: PReg,
    owner: Owner,
}

const PREG_NONE: u8 = u8::MAX;

#[derive(Default)]
pub struct Allocator {
    operands: Vec<Operand>,
    operand_inst: Vec<u32>,
    operand_starts: Vec<u32>,
    operand_pregs: Vec<u8>,
    inst_block: Vec<u32>,
    block_entry: Vec<u32>,
    block_end: Vec<u32>,
    preds_start: Vec<u32>,
    preds: Vec<u32>,
    start: Vec<u32>,
    end: Vec<u32>,
    defined_stamp: Vec<u32>,
    exposed_stamp: Vec<u32>,
    exposed: Vec<(u32, u32)>,
    def_blocks: Vec<(u32, u32)>,
    group_start: Vec<u32>,
    group: Vec<u32>,
    def_group_start: Vec<u32>,
    def_group: Vec<u32>,
    block_mark: Vec<u32>,
    block_def_mark: Vec<u32>,
    worklist: Vec<u32>,
    refs_start: Vec<u32>,
    refs: Vec<u32>,
    fixed: Vec<Vec<(u32, u32)>>,
    fixed_open: Vec<(u32, u32)>,
    fixed_cursor: Vec<usize>,
    hint_preg: Vec<u8>,
    hint_vreg: Vec<u32>,
    homes: Vec<Home>,
    regular: Vec<(u32, u32)>,
    tiny: BinaryHeap<Reverse<(u32, u32, u32)>>,
    active: Vec<Active>,
    slot_ends: Vec<(RegClass, u32)>,
    edge_pending: Vec<Move>,
    loop_depth: Vec<u32>,
    weight: Vec<u64>,
    edge_out: Vec<Move>,
}

fn use_position(inst: u32, block: u32) -> u32 {
    2 * (inst + block + 1)
}

fn reset<T: Clone>(vector: &mut Vec<T>, len: usize, value: T) {
    vector.clear();
    vector.resize(len, value);
}

fn group_by_first(pairs: &[(u32, u32)], keys: usize, starts: &mut Vec<u32>, values: &mut Vec<u32>) {
    reset(starts, keys + 1, 0);
    for &(key, _) in pairs {
        starts[key as usize + 1] += 1;
    }
    for index in 0..keys {
        starts[index + 1] += starts[index];
    }
    reset(values, pairs.len(), 0);
    let mut cursor: Vec<u32> = starts[..keys].to_vec();
    for &(key, value) in pairs {
        let at = &mut cursor[key as usize];
        values[*at as usize] = value;
        *at += 1;
    }
}

impl Allocator {
    pub fn new() -> Allocator {
        Allocator::default()
    }

    pub fn interval(&self, vreg: crate::reg::VReg) -> (u32, u32) {
        (self.start[vreg.index()], self.end[vreg.index()])
    }

    pub fn allocate<I: MachInst>(&mut self, func: &MachFunction<I>, env: &MachineEnv, out: &mut Allocation) {
        func.verify_edges();
        for class in REG_CLASSES {
            assert!(!env.order[class.index()].contains(&env.scratch[class.index()]));
            for preg in &env.order[class.index()] {
                assert!(preg.class() == class);
            }
        }
        out.edits.clear();
        out.spill_slots = 0;
        out.used = PRegSet::EMPTY;
        self.collect(func);
        self.local_liveness(func);
        self.build_preds(func);
        self.global_liveness(func);
        self.build_refs(func);
        self.build_fixed(func, out);
        self.build_hints(func);
        self.build_weights(func);
        self.scan(func, env, out);
        self.finish_operands(func, out);
        self.edge_moves(func, env, out);
        out.edits.sort_by_key(|edit| (edit.inst, edit.after, edit.stage));
        for edit in &out.edits {
            for location in [edit.from, edit.to] {
                if let Location::Reg(preg) = location {
                    out.used.insert(preg);
                }
            }
        }
    }

    fn collect<I: MachInst>(&mut self, func: &MachFunction<I>) {
        self.operands.clear();
        self.operand_inst.clear();
        self.operand_starts.clear();
        self.inst_block.clear();
        self.block_entry.clear();
        self.block_end.clear();
        for (block_index, block) in func.blocks.iter().enumerate() {
            let block_index = block_index as u32;
            self.block_entry.push(2 * (block.insts_start + block_index));
            self.block_end.push(use_position(block.insts_end - 1, block_index) + 1);
            for inst in block.insts_start..block.insts_end {
                assert!(self.inst_block.len() == inst as usize, "blocks cover instructions in order");
                self.inst_block.push(block_index);
                self.operand_starts.push(self.operands.len() as u32);
                let before = self.operands.len();
                func.insts[inst as usize].collect_operands(&mut self.operands);
                for operand in &self.operands[before..] {
                    if let Reg::Virtual(vreg) = operand.reg {
                        assert!(vreg.index() < func.vreg_classes.len(), "operand names a missing vreg");
                    }
                    self.operand_inst.push(inst);
                }
            }
        }
        assert!(self.inst_block.len() == func.insts.len());
        self.operand_starts.push(self.operands.len() as u32);
        reset(&mut self.operand_pregs, self.operands.len(), PREG_NONE);
    }

    fn operand_positions(&self, operand: usize) -> (u32, u32) {
        let inst = self.operand_inst[operand];
        let use_at = use_position(inst, self.inst_block[inst as usize]);
        match self.operands[operand].kind {
            OperandKind::Use => (use_at, use_at),
            OperandKind::Def => (use_at + 1, use_at + 1),
            OperandKind::Mod => (use_at, use_at + 1),
        }
    }

    fn local_liveness<I: MachInst>(&mut self, func: &MachFunction<I>) {
        let vreg_count = func.vreg_classes.len();
        reset(&mut self.start, vreg_count, POSITION_NONE);
        reset(&mut self.end, vreg_count, 0);
        reset(&mut self.defined_stamp, vreg_count, 0);
        reset(&mut self.exposed_stamp, vreg_count, 0);
        self.exposed.clear();
        self.def_blocks.clear();
        for (block_index, block) in func.blocks.iter().enumerate() {
            let block_index = block_index as u32;
            let entry_def = self.block_entry[block_index as usize] + 1;
            for param in func.block_params(block_index) {
                self.note_def(param.0, block_index, entry_def);
            }
            let first = self.operand_starts[block.insts_start as usize] as usize;
            let last = self.operand_starts[block.insts_end as usize] as usize;
            for index in first..last {
                let operand = self.operands[index];
                let Reg::Virtual(vreg) = operand.reg else {
                    continue;
                };
                let (use_at, def_at) = self.operand_positions(index);
                if operand.kind != OperandKind::Def {
                    self.note_use(vreg.0, block_index, use_at);
                }
                if operand.kind != OperandKind::Use {
                    self.note_def(vreg.0, block_index, def_at);
                }
            }
            let terminator_use = use_position(block.insts_end - 1, block_index);
            for edge in func.block_edges(block_index) {
                for arg in func.edge_args_of(edge) {
                    self.note_use(arg.0, block_index, terminator_use);
                }
            }
        }
    }

    fn note_use(&mut self, vreg: u32, block: u32, at: u32) {
        let index = vreg as usize;
        self.start[index] = self.start[index].min(at);
        self.end[index] = self.end[index].max(at);
        if self.defined_stamp[index] != block + 1 && self.exposed_stamp[index] != block + 1 {
            self.exposed_stamp[index] = block + 1;
            self.exposed.push((vreg, block));
        }
    }

    fn note_def(&mut self, vreg: u32, block: u32, at: u32) {
        let index = vreg as usize;
        self.start[index] = self.start[index].min(at);
        self.end[index] = self.end[index].max(at);
        if self.defined_stamp[index] != block + 1 {
            self.defined_stamp[index] = block + 1;
            self.def_blocks.push((vreg, block));
        }
    }

    fn build_preds<I: MachInst>(&mut self, func: &MachFunction<I>) {
        let mut pairs: Vec<(u32, u32)> = Vec::with_capacity(func.edges.len());
        for block in 0..func.blocks.len() as u32 {
            for edge in func.block_edges(block) {
                pairs.push((edge.block, block));
            }
        }
        group_by_first(&pairs, func.blocks.len(), &mut self.preds_start, &mut self.preds);
    }

    fn global_liveness<I: MachInst>(&mut self, func: &MachFunction<I>) {
        let vreg_count = func.vreg_classes.len();
        let block_count = func.blocks.len();
        let exposed = std::mem::take(&mut self.exposed);
        let def_blocks = std::mem::take(&mut self.def_blocks);
        group_by_first(&exposed, vreg_count, &mut self.group_start, &mut self.group);
        group_by_first(&def_blocks, vreg_count, &mut self.def_group_start, &mut self.def_group);
        self.exposed = exposed;
        self.def_blocks = def_blocks;
        reset(&mut self.block_mark, block_count, 0);
        reset(&mut self.block_def_mark, block_count, 0);
        for vreg in 0..vreg_count {
            let first = self.group_start[vreg] as usize;
            let last = self.group_start[vreg + 1] as usize;
            if first == last {
                continue;
            }
            let stamp = vreg as u32 + 1;
            let def_first = self.def_group_start[vreg] as usize;
            let def_last = self.def_group_start[vreg + 1] as usize;
            for index in def_first..def_last {
                self.block_def_mark[self.def_group[index] as usize] = stamp;
            }
            self.worklist.clear();
            for index in first..last {
                let block = self.group[index];
                self.block_mark[block as usize] = stamp;
                self.worklist.push(block);
            }
            while let Some(block) = self.worklist.pop() {
                assert!(block != 0, "vreg v{vreg} is used without a definition on some path");
                let entry = self.block_entry[block as usize];
                self.start[vreg] = self.start[vreg].min(entry);
                let preds_first = self.preds_start[block as usize] as usize;
                let preds_last = self.preds_start[block as usize + 1] as usize;
                for index in preds_first..preds_last {
                    let pred = self.preds[index];
                    let pred_end = self.block_end[pred as usize];
                    let back_edge = pred >= block;
                    if !(back_edge && nanorust_sim_core::armed(nanorust_sim_core::Canary::AllocatorBackEdgeLiveness)) {
                        self.end[vreg] = self.end[vreg].max(pred_end);
                    }
                    if self.block_def_mark[pred as usize] != stamp && self.block_mark[pred as usize] != stamp {
                        self.block_mark[pred as usize] = stamp;
                        self.worklist.push(pred);
                    }
                }
            }
        }
    }

    fn build_refs<I: MachInst>(&mut self, func: &MachFunction<I>) {
        let vreg_count = func.vreg_classes.len();
        reset(&mut self.refs_start, vreg_count + 1, 0);
        for operand in &self.operands {
            if let Reg::Virtual(vreg) = operand.reg {
                self.refs_start[vreg.index() + 1] += 1;
            }
        }
        for index in 0..vreg_count {
            self.refs_start[index + 1] += self.refs_start[index];
        }
        reset(&mut self.refs, self.refs_start[vreg_count] as usize, 0);
        let mut cursor: Vec<u32> = self.refs_start[..vreg_count].to_vec();
        for (index, operand) in self.operands.iter().enumerate() {
            if let Reg::Virtual(vreg) = operand.reg {
                let at = &mut cursor[vreg.index()];
                self.refs[*at as usize] = index as u32;
                *at += 1;
            }
        }
    }

    fn build_fixed<I: MachInst>(&mut self, func: &MachFunction<I>, out: &mut Allocation) {
        if self.fixed.len() != PREG_COUNT {
            self.fixed = vec![Vec::new(); PREG_COUNT];
        }
        for ranges in &mut self.fixed {
            ranges.clear();
        }
        reset(&mut self.fixed_open, PREG_COUNT, (POSITION_NONE, 0));
        for (block_index, block) in func.blocks.iter().enumerate() {
            let entry = self.block_entry[block_index];
            for inst in block.insts_start..block.insts_end {
                let first = self.operand_starts[inst as usize] as usize;
                let last = self.operand_starts[inst as usize + 1] as usize;
                for index in first..last {
                    let operand = self.operands[index];
                    let Reg::Physical(preg) = operand.reg else {
                        continue;
                    };
                    out.used.insert(preg);
                    let (use_at, def_at) = self.operand_positions(index);
                    let slot = preg.index();
                    if operand.kind != OperandKind::Def {
                        if self.fixed_open[slot].0 == POSITION_NONE {
                            self.fixed_open[slot] = (entry, use_at);
                        }
                        self.fixed_open[slot].1 = self.fixed_open[slot].1.max(use_at);
                    }
                    if operand.kind != OperandKind::Use {
                        if operand.kind == OperandKind::Def && self.fixed_open[slot].0 != POSITION_NONE {
                            self.fixed[slot].push(self.fixed_open[slot]);
                        }
                        if operand.kind == OperandKind::Def || self.fixed_open[slot].0 == POSITION_NONE {
                            self.fixed_open[slot] = (def_at, def_at);
                        }
                        self.fixed_open[slot].1 = self.fixed_open[slot].1.max(def_at);
                    }
                }
                let clobbers = if nanorust_sim_core::armed(nanorust_sim_core::Canary::AllocatorIgnoresClobbers) {
                    PRegSet::EMPTY
                } else {
                    func.insts[inst as usize].clobbers()
                };
                if !clobbers.is_empty() {
                    let def_at = use_position(inst, block_index as u32) + 1;
                    for preg in clobbers.iter() {
                        self.fixed[preg.index()].push((def_at, def_at));
                        out.used.insert(preg);
                    }
                }
            }
            for slot in 0..PREG_COUNT {
                if self.fixed_open[slot].0 != POSITION_NONE {
                    self.fixed[slot].push(self.fixed_open[slot]);
                    self.fixed_open[slot] = (POSITION_NONE, 0);
                }
            }
        }
        for ranges in &mut self.fixed {
            ranges.sort_unstable();
            let mut merged = 0usize;
            for index in 0..ranges.len() {
                let range = ranges[index];
                if merged > 0 && range.0 <= ranges[merged - 1].1 {
                    ranges[merged - 1].1 = ranges[merged - 1].1.max(range.1);
                } else {
                    ranges[merged] = range;
                    merged += 1;
                }
            }
            ranges.truncate(merged);
        }
        reset(&mut self.fixed_cursor, PREG_COUNT, 0);
    }

    fn build_weights<I: MachInst>(&mut self, func: &MachFunction<I>) {
        let block_count = func.blocks.len();
        reset(&mut self.loop_depth, block_count + 1, 0);
        let mut delta: Vec<i64> = vec![0; block_count + 1];
        for block in 0..block_count as u32 {
            for edge in func.block_edges(block) {
                if edge.block <= block {
                    delta[edge.block as usize] += 1;
                    delta[block as usize + 1] -= 1;
                }
            }
        }
        let mut depth = 0i64;
        for block in 0..block_count {
            depth += delta[block];
            self.loop_depth[block] = depth.clamp(0, i64::from(LOOP_DEPTH_WEIGHTED_MAX)) as u32;
        }
        let vreg_count = func.vreg_classes.len();
        reset(&mut self.weight, vreg_count, 0);
        for vreg in 0..vreg_count {
            if self.start[vreg] == POSITION_NONE {
                continue;
            }
            let first = self.refs_start[vreg] as usize;
            let last = self.refs_start[vreg + 1] as usize;
            let mut uses = 0u64;
            for index in first..last {
                let inst = self.operand_inst[self.refs[index] as usize];
                let depth = self.loop_depth[self.inst_block[inst as usize] as usize];
                uses += LOOP_USE_WEIGHT.pow(depth);
            }
            let length = u64::from(self.end[vreg] - self.start[vreg]) + 1;
            self.weight[vreg] = uses.saturating_mul(SPILL_WEIGHT_SCALE) / length;
        }
    }

    fn build_hints<I: MachInst>(&mut self, func: &MachFunction<I>) {
        let vreg_count = func.vreg_classes.len();
        reset(&mut self.hint_preg, vreg_count, PREG_NONE);
        reset(&mut self.hint_vreg, vreg_count, VREG_NONE);
        for inst in &func.insts {
            let Some((dst, src)) = inst.copy_regs() else {
                continue;
            };
            match (dst, src) {
                (Reg::Virtual(dst), Reg::Physical(src)) => self.hint_preg[dst.index()] = src.index() as u8,
                (Reg::Physical(dst), Reg::Virtual(src)) => self.hint_preg[src.index()] = dst.index() as u8,
                (Reg::Virtual(dst), Reg::Virtual(src)) => {
                    if self.hint_vreg[dst.index()] == VREG_NONE {
                        self.hint_vreg[dst.index()] = src.0;
                    }
                }
                (Reg::Physical(_), Reg::Physical(_)) => {}
            }
        }
        for block in 0..func.blocks.len() as u32 {
            for edge in func.block_edges(block) {
                let params = func.block_params(edge.block);
                for (param, arg) in params.iter().zip(func.edge_args_of(edge)) {
                    if self.hint_vreg[param.index()] == VREG_NONE {
                        self.hint_vreg[param.index()] = arg.0;
                    }
                }
            }
        }
    }

    fn fixed_conflict(&mut self, preg: PReg, from: u32, to: u32) -> bool {
        let slot = preg.index();
        let ranges = &self.fixed[slot];
        let mut cursor = self.fixed_cursor[slot];
        while cursor < ranges.len() && ranges[cursor].1 < from {
            cursor += 1;
        }
        self.fixed_cursor[slot] = cursor;
        cursor < ranges.len() && ranges[cursor].0 <= to
    }

    fn busy(&self, preg: PReg) -> bool {
        self.active.iter().any(|entry| entry.preg == preg)
    }

    fn free_for(&mut self, preg: PReg, from: u32, to: u32) -> bool {
        !self.busy(preg) && !self.fixed_conflict(preg, from, to)
    }

    fn scan<I: MachInst>(&mut self, func: &MachFunction<I>, env: &MachineEnv, out: &mut Allocation) {
        let vreg_count = func.vreg_classes.len();
        reset(&mut self.homes, vreg_count, Home::Unassigned);
        self.regular.clear();
        for vreg in 0..vreg_count {
            if self.start[vreg] != POSITION_NONE {
                self.regular.push((self.start[vreg], vreg as u32));
            }
        }
        self.regular.sort_unstable();
        self.tiny.clear();
        self.active.clear();
        self.slot_ends.clear();
        let mut next_regular = 0usize;
        loop {
            let regular_head = self.regular.get(next_regular).copied();
            let tiny_head = self.tiny.peek().map(|Reverse(item)| *item);
            let take_tiny = match (tiny_head, regular_head) {
                (None, None) => break,
                (Some(_), None) => true,
                (None, Some(_)) => false,
                (Some(tiny), Some(regular)) => tiny.0 <= regular.0,
            };
            if take_tiny {
                let Reverse((from, to, operand)) = self.tiny.pop().expect("tiny head");
                self.expire(from);
                self.allocate_tiny(func, env, out, operand, from, to);
            } else {
                next_regular += 1;
                let (from, vreg) = regular_head.expect("regular head");
                self.expire(from);
                self.allocate_regular(func, env, out, vreg, from);
            }
        }
    }

    fn expire(&mut self, now: u32) {
        self.active.retain(|entry| entry.end >= now);
    }

    fn hinted(&self, vreg: u32, class: RegClass) -> [Option<PReg>; 2] {
        let mut out = [None, None];
        let hint = self.hint_preg[vreg as usize];
        if hint != PREG_NONE {
            let preg = PReg::from_index(hint as usize);
            if preg.class() == class {
                out[0] = Some(preg);
            }
        }
        let other = self.hint_vreg[vreg as usize];
        if other != VREG_NONE
            && let Home::Reg(preg) = self.homes[other as usize]
            && preg.class() == class
        {
            out[1] = Some(preg);
        }
        out
    }

    fn allocate_regular<I: MachInst>(&mut self, func: &MachFunction<I>, env: &MachineEnv, out: &mut Allocation, vreg: u32, from: u32) {
        let to = self.end[vreg as usize];
        let class = func.vreg_classes[vreg as usize];
        let order = &env.order[class.index()];
        for preg in self.hinted(vreg, class).into_iter().flatten() {
            if order.contains(&preg) && self.free_for(preg, from, to) {
                self.assign(vreg, preg, to);
                return;
            }
        }
        for &preg in order {
            if self.free_for(preg, from, to) {
                self.assign(vreg, preg, to);
                return;
            }
        }
        let mut victim: Option<(u64, usize)> = None;
        for index in 0..self.active.len() {
            let entry = self.active[index];
            let Owner::Vreg(owner) = entry.owner else {
                continue;
            };
            if entry.preg.class() != class || self.straddles(owner, from) {
                continue;
            }
            if self.fixed_conflict(entry.preg, from, to) {
                continue;
            }
            let weight = self.weight[owner as usize];
            if victim.is_none_or(|(best, _)| weight < best) {
                victim = Some((weight, index));
            }
        }
        let own_weight = self.weight[vreg as usize];
        match victim {
            Some((weight, index)) if weight < own_weight => {
                let entry = self.active[index];
                let Owner::Vreg(owner) = entry.owner else {
                    unreachable!("victims are whole vregs");
                };
                self.spill(func, out, owner, from);
                self.assign(vreg, entry.preg, to);
            }
            _ => self.spill(func, out, vreg, from),
        }
    }

    fn assign(&mut self, vreg: u32, preg: PReg, to: u32) {
        assert!(self.homes[vreg as usize] == Home::Unassigned);
        self.homes[vreg as usize] = Home::Reg(preg);
        self.active.push(Active {
            end: to,
            preg,
            owner: Owner::Vreg(vreg),
        });
    }

    fn straddles(&self, vreg: u32, now: u32) -> bool {
        let first = self.refs_start[vreg as usize] as usize;
        let last = self.refs_start[vreg as usize + 1] as usize;
        for index in first..last {
            let (from, to) = self.operand_positions(self.refs[index] as usize);
            if from < now && to >= now {
                return true;
            }
        }
        false
    }

    fn spill_slot(&mut self, class: RegClass, from: u32, to: u32, out: &mut Allocation) -> u32 {
        for (index, entry) in self.slot_ends.iter_mut().enumerate() {
            if entry.0 == class && entry.1 < from {
                entry.1 = to;
                return index as u32;
            }
        }
        self.slot_ends.push((class, to));
        out.spill_slots = self.slot_ends.len() as u32;
        self.slot_ends.len() as u32 - 1
    }

    fn spill<I: MachInst>(&mut self, func: &MachFunction<I>, out: &mut Allocation, vreg: u32, now: u32) {
        let class = func.vreg_classes[vreg as usize];
        let held = match self.homes[vreg as usize] {
            Home::Reg(preg) => Some(preg),
            Home::Unassigned => None,
            Home::Spilled { .. } => unreachable!("a vreg is spilled once"),
        };
        if held.is_some() {
            self.active.retain(|entry| entry.owner != Owner::Vreg(vreg));
        }
        let slot = self.spill_slot(class, self.start[vreg as usize], self.end[vreg as usize], out);
        self.homes[vreg as usize] = Home::Spilled { slot };
        let first = self.refs_start[vreg as usize] as usize;
        let last = self.refs_start[vreg as usize + 1] as usize;
        for index in first..last {
            let operand = self.refs[index];
            let (from, to) = self.operand_positions(operand as usize);
            if from < now {
                assert!(to < now, "victims never straddle the split position");
                let preg = held.expect("an operand before the split had the held register");
                self.place_tiny(out, operand, preg, slot, class);
            } else {
                self.tiny.push(Reverse((from, to, operand)));
            }
        }
    }

    fn place_tiny(&mut self, out: &mut Allocation, operand: u32, preg: PReg, slot: u32, class: RegClass) {
        self.operand_pregs[operand as usize] = preg.index() as u8;
        let inst = self.operand_inst[operand as usize];
        let kind = self.operands[operand as usize].kind;
        if kind != OperandKind::Def {
            out.edits.push(Edit {
                inst,
                after: false,
                stage: EDIT_STAGE_OPERAND,
                class,
                from: Location::Slot(slot),
                to: Location::Reg(preg),
            });
        }
        if kind != OperandKind::Use {
            out.edits.push(Edit {
                inst,
                after: true,
                stage: EDIT_STAGE_OPERAND,
                class,
                from: Location::Reg(preg),
                to: Location::Slot(slot),
            });
        }
    }

    fn allocate_tiny<I: MachInst>(
        &mut self,
        func: &MachFunction<I>,
        env: &MachineEnv,
        out: &mut Allocation,
        operand: u32,
        from: u32,
        to: u32,
    ) {
        let Reg::Virtual(vreg) = self.operands[operand as usize].reg else {
            unreachable!("tiny intervals belong to vregs");
        };
        let class = func.vreg_classes[vreg.index()];
        let Home::Spilled { slot } = self.homes[vreg.index()] else {
            unreachable!("tiny intervals belong to spilled vregs");
        };
        let order = &env.order[class.index()];
        let mut chosen: Option<PReg> = None;
        for &preg in order {
            if self.free_for(preg, from, to) {
                chosen = Some(preg);
                break;
            }
        }
        if chosen.is_none() {
            let mut victim: Option<(u64, usize)> = None;
            for index in 0..self.active.len() {
                let entry = self.active[index];
                let Owner::Vreg(owner) = entry.owner else {
                    continue;
                };
                if entry.preg.class() != class || self.straddles(owner, from) {
                    continue;
                }
                if self.fixed_conflict(entry.preg, from, to) {
                    continue;
                }
                let weight = self.weight[owner as usize];
                if victim.is_none_or(|(best, _)| weight < best) {
                    victim = Some((weight, index));
                }
            }
            let (_, index) = victim.expect("an instruction needs more registers of one class than exist");
            let entry = self.active[index];
            let Owner::Vreg(owner) = entry.owner else {
                unreachable!("victims are whole vregs");
            };
            self.spill(func, out, owner, from);
            chosen = Some(entry.preg);
        }
        let preg = chosen.expect("chosen");
        self.active.push(Active {
            end: to,
            preg,
            owner: Owner::Tiny,
        });
        self.place_tiny(out, operand, preg, slot, class);
    }

    fn finish_operands<I: MachInst>(&mut self, func: &MachFunction<I>, out: &mut Allocation) {
        let _ = func;
        out.operand_starts.clear();
        out.operand_starts.extend_from_slice(&self.operand_starts);
        out.operand_pregs.clear();
        out.operand_pregs.reserve(self.operands.len());
        for (index, operand) in self.operands.iter().enumerate() {
            let preg = match operand.reg {
                Reg::Physical(preg) => preg,
                Reg::Virtual(vreg) => match self.homes[vreg.index()] {
                    Home::Reg(preg) => {
                        assert!(self.operand_pregs[index] == PREG_NONE);
                        preg
                    }
                    Home::Spilled { .. } => {
                        let placed = self.operand_pregs[index];
                        assert!(placed != PREG_NONE, "every spilled operand got a register");
                        PReg::from_index(placed as usize)
                    }
                    Home::Unassigned => unreachable!("every referenced vreg is allocated"),
                },
            };
            out.used.insert(preg);
            out.operand_pregs.push(preg);
        }
    }

    fn location(&self, vreg: u32) -> Location {
        match self.homes[vreg as usize] {
            Home::Reg(preg) => Location::Reg(preg),
            Home::Spilled { slot } => Location::Slot(slot),
            Home::Unassigned => unreachable!("edge values are allocated"),
        }
    }

    fn edge_moves<I: MachInst>(&mut self, func: &MachFunction<I>, env: &MachineEnv, out: &mut Allocation) {
        for (block_index, block) in func.blocks.iter().enumerate() {
            let edges = func.block_edges(block_index as u32);
            if edges.len() != 1 {
                continue;
            }
            let edge = edges[0];
            let params = func.block_params(edge.block);
            if params.is_empty() {
                continue;
            }
            let terminator = block.insts_end - 1;
            for class in REG_CLASSES {
                self.edge_pending.clear();
                self.edge_out.clear();
                for (param, arg) in params.iter().zip(func.edge_args_of(&edge)) {
                    if func.vreg_classes[param.index()] != class {
                        continue;
                    }
                    assert!(func.vreg_classes[arg.index()] == class, "edge argument class matches its parameter");
                    if self.homes[param.index()] == Home::Unassigned {
                        continue;
                    }
                    self.edge_pending.push(Move {
                        from: self.location(arg.0),
                        to: self.location(param.0),
                    });
                }
                resolve_parallel(&mut self.edge_pending, env.scratch[class.index()], &mut self.edge_out);
                for item in &self.edge_out {
                    out.edits.push(Edit {
                        inst: terminator,
                        after: false,
                        stage: EDIT_STAGE_EDGE,
                        class,
                        from: item.from,
                        to: item.to,
                    });
                }
            }
        }
    }
}
