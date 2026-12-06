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
pub const EDIT_STAGE_CALL_SAVE: u8 = 2;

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
    cursor: u32,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Phase {
    Ended,
    Covering,
    Hole,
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
    clobber_points: Vec<Vec<(u32, u32)>>,
    call_saves: Vec<(u32, u32)>,
    use_weight: Vec<u64>,
    fixed_open: Vec<(u32, u32)>,
    hint_preg: Vec<u8>,
    hint_vreg: Vec<u32>,
    hint_param: Vec<u32>,
    homes: Vec<Home>,
    regular: Vec<(u32, u32)>,
    tiny: BinaryHeap<Reverse<(u32, u32, u32)>>,
    active: Vec<Active>,
    inactive: Vec<Active>,
    occurrences: Vec<(u32, u32, u32)>,
    occurrence_start: Vec<u32>,
    occurrence_list: Vec<(u32, u32)>,
    live_in: Vec<(u32, u32)>,
    live_in_stamp: Vec<u32>,
    range_blocks: Vec<u32>,
    ranges: Vec<(u32, u32)>,
    ranges_start: Vec<u32>,
    current: Vec<(u32, u32)>,
    cursor: Vec<u32>,
    delta: Vec<i64>,
    pairs: Vec<(u32, u32)>,
    verify_targets: Vec<u32>,
    verify_successors: Vec<u32>,
    targets: Vec<u32>,
    live_in_starts: Vec<u32>,
    live_in_blocks: Vec<u32>,
    blocked: PRegSet,
    next_expiry: u32,
    expired: Vec<Active>,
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

fn group_by_first(pairs: &[(u32, u32)], keys: usize, starts: &mut Vec<u32>, values: &mut Vec<u32>, cursor: &mut Vec<u32>) {
    reset(starts, keys + 1, 0);
    for &(key, _) in pairs {
        starts[key as usize + 1] += 1;
    }
    for index in 0..keys {
        starts[index + 1] += starts[index];
    }
    reset(values, pairs.len(), 0);
    cursor.clear();
    cursor.extend_from_slice(&starts[..keys]);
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
        func.verify_edges_with(&mut self.verify_targets, &mut self.verify_successors);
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
        self.build_ranges(func);
        self.build_refs(func);
        self.build_fixed(func, out);
        self.build_hints(func);
        self.build_weights(func);
        self.scan(func, env, out);
        self.finish_operands(func, out);
        self.save_around_clobbers(func, out);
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
        self.occurrences.clear();
        for (block_index, block) in func.blocks.iter().enumerate() {
            let block_index = block_index as u32;
            let entry_def = self.block_entry[block_index as usize] + 1;
            for param in func.block_params(block_index) {
                self.note_def(param.0, block_index, entry_def);
                self.occurrences.push((param.0, block_index, entry_def));
            }
            let first = self.operand_starts[block.insts_start as usize] as usize;
            let last = self.operand_starts[block.insts_end as usize] as usize;
            for index in first..last {
                let operand = self.operands[index];
                let Reg::Virtual(vreg) = operand.reg else {
                    continue;
                };
                let (use_at, def_at) = self.operand_positions(index);
                self.occurrences.push((vreg.0, block_index, use_at.min(def_at)));
                self.occurrences.push((vreg.0, block_index, def_at));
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
                    self.occurrences.push((arg.0, block_index, terminator_use));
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
        let mut pairs = std::mem::take(&mut self.pairs);
        pairs.clear();
        for block in 0..func.blocks.len() as u32 {
            for edge in func.block_edges(block) {
                pairs.push((edge.block, block));
            }
        }
        group_by_first(&pairs, func.blocks.len(), &mut self.preds_start, &mut self.preds, &mut self.cursor);
        self.pairs = pairs;
    }

    fn global_liveness<I: MachInst>(&mut self, func: &MachFunction<I>) {
        let vreg_count = func.vreg_classes.len();
        let block_count = func.blocks.len();
        let exposed = std::mem::take(&mut self.exposed);
        let def_blocks = std::mem::take(&mut self.def_blocks);
        group_by_first(&exposed, vreg_count, &mut self.group_start, &mut self.group, &mut self.cursor);
        group_by_first(
            &def_blocks,
            vreg_count,
            &mut self.def_group_start,
            &mut self.def_group,
            &mut self.cursor,
        );
        self.exposed = exposed;
        self.def_blocks = def_blocks;
        reset(&mut self.block_mark, block_count, 0);
        reset(&mut self.block_def_mark, block_count, 0);
        self.live_in.clear();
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
                self.live_in.push((vreg as u32, block));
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

    fn build_ranges<I: MachInst>(&mut self, func: &MachFunction<I>) {
        let vreg_count = func.vreg_classes.len();
        let block_count = func.blocks.len();
        let occurrences = std::mem::take(&mut self.occurrences);
        reset(&mut self.occurrence_start, vreg_count + 1, 0);
        for &(vreg, _, _) in &occurrences {
            self.occurrence_start[vreg as usize + 1] += 1;
        }
        for index in 0..vreg_count {
            self.occurrence_start[index + 1] += self.occurrence_start[index];
        }
        reset(&mut self.occurrence_list, occurrences.len(), (0, 0));
        let mut cursor = std::mem::take(&mut self.cursor);
        cursor.clear();
        cursor.extend_from_slice(&self.occurrence_start[..vreg_count]);
        for &(vreg, block, at) in &occurrences {
            let slot = &mut cursor[vreg as usize];
            self.occurrence_list[*slot as usize] = (block, at);
            *slot += 1;
        }
        self.cursor = cursor;
        self.occurrences = occurrences;
        let live_in = std::mem::take(&mut self.live_in);
        let mut live_in_starts = std::mem::take(&mut self.live_in_starts);
        let mut live_in_blocks = std::mem::take(&mut self.live_in_blocks);
        group_by_first(&live_in, vreg_count, &mut live_in_starts, &mut live_in_blocks, &mut self.cursor);
        self.live_in = live_in;
        reset(&mut self.live_in_stamp, block_count, 0);
        self.ranges.clear();
        reset(&mut self.ranges_start, vreg_count + 1, 0);
        let back_edges_dropped = nanorust_sim_core::armed(nanorust_sim_core::Canary::AllocatorBackEdgeLiveness);
        for vreg in 0..vreg_count {
            self.ranges_start[vreg] = self.ranges.len() as u32;
            if self.start[vreg] == POSITION_NONE {
                continue;
            }
            let occurrence_first = self.occurrence_start[vreg] as usize;
            let occurrence_last = self.occurrence_start[vreg + 1] as usize;
            let local = live_in_starts[vreg] == live_in_starts[vreg + 1]
                && occurrence_last > occurrence_first
                && self.occurrence_list[occurrence_first].0 == self.occurrence_list[occurrence_last - 1].0;
            if local {
                self.ranges.push((self.start[vreg], self.end[vreg]));
                continue;
            }
            let stamp = vreg as u32 + 1;
            self.range_blocks.clear();
            for &block in &live_in_blocks[live_in_starts[vreg] as usize..live_in_starts[vreg + 1] as usize] {
                self.live_in_stamp[block as usize] = stamp;
                self.range_blocks.push(block);
                let preds_first = self.preds_start[block as usize] as usize;
                let preds_last = self.preds_start[block as usize + 1] as usize;
                for pred_index in preds_first..preds_last {
                    let pred = self.preds[pred_index];
                    if !(back_edges_dropped && pred >= block) {
                        self.range_blocks.push(pred);
                    }
                }
            }
            for index in occurrence_first..occurrence_last {
                self.range_blocks.push(self.occurrence_list[index].0);
            }
            self.range_blocks.sort_unstable();
            self.range_blocks.dedup();
            let mut occurrence = occurrence_first;
            for position in 0..self.range_blocks.len() {
                let block = self.range_blocks[position];
                let mut first = POSITION_NONE;
                let mut last = 0u32;
                while occurrence < occurrence_last && self.occurrence_list[occurrence].0 < block {
                    occurrence += 1;
                }
                while occurrence < occurrence_last && self.occurrence_list[occurrence].0 == block {
                    let at = self.occurrence_list[occurrence].1;
                    first = first.min(at);
                    last = last.max(at);
                    occurrence += 1;
                }
                let live_out = func
                    .block_edges(block)
                    .iter()
                    .any(|edge| self.live_in_stamp[edge.block as usize] == stamp && !(back_edges_dropped && edge.block <= block));
                let from = if self.live_in_stamp[block as usize] == stamp {
                    self.block_entry[block as usize]
                } else {
                    first
                };
                let to = if live_out { self.block_end[block as usize] } else { last };
                assert!(from != POSITION_NONE && from <= to, "a live range has a start");
                let has_previous = self.ranges.len() as u32 > self.ranges_start[vreg];
                match self.ranges.last_mut() {
                    Some(previous) if has_previous && previous.1 + 1 >= from => previous.1 = previous.1.max(to),
                    _ => self.ranges.push((from, to)),
                }
            }
            let first_range = self.ranges[self.ranges_start[vreg] as usize];
            let last_range = self.ranges[self.ranges.len() - 1];
            assert!(first_range.0 == self.start[vreg], "ranges start where the interval does");
            assert!(last_range.1 == self.end[vreg], "ranges end where the interval does");
        }
        self.ranges_start[vreg_count] = self.ranges.len() as u32;
        self.live_in_starts = live_in_starts;
        self.live_in_blocks = live_in_blocks;
    }

    fn vreg_ranges(&self, vreg: u32) -> std::ops::Range<usize> {
        self.ranges_start[vreg as usize] as usize..self.ranges_start[vreg as usize + 1] as usize
    }

    fn phase(&self, entry: &mut Active, now: u32) -> Phase {
        match entry.owner {
            Owner::Tiny => {
                if entry.end < now {
                    Phase::Ended
                } else {
                    Phase::Covering
                }
            }
            Owner::Vreg(vreg) => {
                let last = self.ranges_start[vreg as usize + 1];
                while entry.cursor < last && self.ranges[entry.cursor as usize].1 < now {
                    entry.cursor += 1;
                }
                if entry.cursor == last {
                    Phase::Ended
                } else if self.ranges[entry.cursor as usize].0 <= now {
                    Phase::Covering
                } else {
                    Phase::Hole
                }
            }
        }
    }

    fn intersects_current(&self, entry: &Active) -> bool {
        let Owner::Vreg(vreg) = entry.owner else {
            return true;
        };
        let theirs = &self.ranges[entry.cursor as usize..self.ranges_start[vreg as usize + 1] as usize];
        let mut left = 0usize;
        let mut right = 0usize;
        while left < theirs.len() && right < self.current.len() {
            let (a, b) = theirs[left];
            let (c, d) = self.current[right];
            if a <= d && c <= b {
                return true;
            }
            if b < d {
                left += 1;
            } else {
                right += 1;
            }
        }
        false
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
        let mut cursor = std::mem::take(&mut self.cursor);
        cursor.clear();
        cursor.extend_from_slice(&self.refs_start[..vreg_count]);
        for (index, operand) in self.operands.iter().enumerate() {
            if let Reg::Virtual(vreg) = operand.reg {
                let at = &mut cursor[vreg.index()];
                self.refs[*at as usize] = index as u32;
                *at += 1;
            }
        }
        self.cursor = cursor;
    }

    fn build_fixed<I: MachInst>(&mut self, func: &MachFunction<I>, out: &mut Allocation) {
        if self.fixed.len() != PREG_COUNT {
            self.fixed = vec![Vec::new(); PREG_COUNT];
        }
        for ranges in &mut self.fixed {
            ranges.clear();
        }
        if self.clobber_points.len() != PREG_COUNT {
            self.clobber_points = vec![Vec::new(); PREG_COUNT];
        }
        for points in &mut self.clobber_points {
            points.clear();
        }
        let mut targets = std::mem::take(&mut self.targets);
        reset(&mut self.fixed_open, PREG_COUNT, (POSITION_NONE, 0));
        let mut open = PRegSet::EMPTY;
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
                    open.insert(preg);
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
                    targets.clear();
                    func.insts[inst as usize].branch_targets(&mut targets);
                    for preg in clobbers.iter() {
                        if targets.is_empty() {
                            self.clobber_points[preg.index()].push((def_at, inst));
                        } else {
                            self.fixed[preg.index()].push((def_at, def_at));
                        }
                        out.used.insert(preg);
                    }
                }
            }
            for preg in open.iter() {
                let slot = preg.index();
                if self.fixed_open[slot].0 != POSITION_NONE {
                    self.fixed[slot].push(self.fixed_open[slot]);
                    self.fixed_open[slot] = (POSITION_NONE, 0);
                }
            }
            open = PRegSet::EMPTY;
        }
        self.targets = targets;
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
    }

    fn build_weights<I: MachInst>(&mut self, func: &MachFunction<I>) {
        let block_count = func.blocks.len();
        reset(&mut self.loop_depth, block_count + 1, 0);
        let mut delta = std::mem::take(&mut self.delta);
        reset(&mut delta, block_count + 1, 0);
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
        self.delta = delta;
        let vreg_count = func.vreg_classes.len();
        reset(&mut self.weight, vreg_count, 0);
        reset(&mut self.use_weight, vreg_count, 0);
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
            let length: u64 = self.ranges[self.vreg_ranges(vreg as u32)]
                .iter()
                .map(|(from, to)| u64::from(to - from) + 1)
                .sum();
            self.weight[vreg] = uses.saturating_mul(SPILL_WEIGHT_SCALE) / length;
            self.use_weight[vreg] = uses;
        }
    }

    fn build_hints<I: MachInst>(&mut self, func: &MachFunction<I>) {
        let vreg_count = func.vreg_classes.len();
        reset(&mut self.hint_preg, vreg_count, PREG_NONE);
        reset(&mut self.hint_vreg, vreg_count, VREG_NONE);
        reset(&mut self.hint_param, vreg_count, VREG_NONE);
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
                    if self.hint_param[arg.index()] == VREG_NONE {
                        self.hint_param[arg.index()] = param.0;
                    }
                }
            }
        }
    }

    fn fixed_conflict(&self, preg: PReg) -> bool {
        let fixed = &self.fixed[preg.index()];
        self.current.iter().any(|&(from, to)| {
            let at = fixed.partition_point(|range| range.1 < from);
            at < fixed.len() && fixed[at].0 <= to
        })
    }

    fn clobber_conflict(&self, preg: PReg) -> bool {
        let points = &self.clobber_points[preg.index()];
        self.current.iter().any(|&(from, to)| {
            let at = points.partition_point(|point| point.0 < from);
            at < points.len() && points[at].0 <= to
        })
    }

    fn free_for(&self, preg: PReg) -> bool {
        !self.blocked.contains(preg) && !self.fixed_conflict(preg) && !self.clobber_conflict(preg)
    }

    fn save_cost(&self, preg: PReg) -> Option<u64> {
        let points = &self.clobber_points[preg.index()];
        let mut cost = 0u64;
        for &(from, to) in &self.current {
            let mut at = points.partition_point(|point| point.0 < from);
            while at < points.len() && points[at].0 <= to {
                let (position, inst) = points[at];
                if position == from || position == to {
                    return None;
                }
                let depth = self.loop_depth[self.inst_block[inst as usize] as usize];
                cost = cost.saturating_add(2 * LOOP_USE_WEIGHT.pow(depth));
                at += 1;
            }
        }
        Some(cost)
    }

    fn record_saves(&mut self, vreg: u32, preg: PReg) {
        let points = &self.clobber_points[preg.index()];
        for &(from, to) in &self.current {
            let mut at = points.partition_point(|point| point.0 < from);
            while at < points.len() && points[at].0 <= to {
                self.call_saves.push((vreg, points[at].1));
                at += 1;
            }
        }
    }

    fn cheapest_eviction(&self, class: RegClass, order: &[PReg], now: u32) -> Option<(u64, PReg)> {
        let mut best: Option<(u64, PReg)> = None;
        for &preg in order {
            if preg.class() != class || self.fixed_conflict(preg) || self.clobber_conflict(preg) {
                continue;
            }
            let mut cost = 0u64;
            let mut evictable = true;
            let blockers = self.active.iter().filter(|entry| entry.preg == preg).chain(
                self.inactive
                    .iter()
                    .filter(|entry| entry.preg == preg && self.intersects_current(entry)),
            );
            for entry in blockers {
                match entry.owner {
                    Owner::Tiny => evictable = false,
                    Owner::Vreg(owner) => {
                        if self.straddles(owner, now) {
                            evictable = false;
                        }
                        cost = cost.saturating_add(self.weight[owner as usize]);
                    }
                }
            }
            if evictable && best.is_none_or(|(lowest, _)| cost < lowest) {
                best = Some((cost, preg));
            }
        }
        best
    }

    fn evict<I: MachInst>(&mut self, func: &MachFunction<I>, out: &mut Allocation, preg: PReg, now: u32) {
        let mut victims: Vec<u32> = Vec::new();
        for entry in &self.active {
            if entry.preg == preg
                && let Owner::Vreg(owner) = entry.owner
            {
                victims.push(owner);
            }
        }
        for entry in &self.inactive {
            if entry.preg == preg
                && self.intersects_current(entry)
                && let Owner::Vreg(owner) = entry.owner
            {
                victims.push(owner);
            }
        }
        for owner in victims {
            self.spill(func, out, owner, now);
        }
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
        self.inactive.clear();
        self.next_expiry = 0;
        self.call_saves.clear();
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
        if now < self.next_expiry {
            return;
        }
        let mut moved = std::mem::take(&mut self.expired);
        moved.clear();
        let mut index = 0usize;
        while index < self.active.len() {
            let mut entry = self.active[index];
            match self.phase(&mut entry, now) {
                Phase::Covering => {
                    self.active[index] = entry;
                    index += 1;
                }
                Phase::Ended => {
                    self.active.swap_remove(index);
                }
                Phase::Hole => {
                    self.active.swap_remove(index);
                    moved.push(entry);
                }
            }
        }
        index = 0;
        while index < self.inactive.len() {
            let mut entry = self.inactive[index];
            match self.phase(&mut entry, now) {
                Phase::Hole => {
                    self.inactive[index] = entry;
                    index += 1;
                }
                Phase::Ended => {
                    self.inactive.swap_remove(index);
                }
                Phase::Covering => {
                    self.inactive.swap_remove(index);
                    self.active.push(entry);
                }
            }
        }
        self.inactive.append(&mut moved);
        self.expired = moved;
        let mut next = POSITION_NONE;
        for entry in &self.active {
            next = next.min(self.leaves_at(entry));
        }
        for entry in &self.inactive {
            next = next.min(self.ranges[entry.cursor as usize].0);
        }
        self.next_expiry = next;
    }

    fn leaves_at(&self, entry: &Active) -> u32 {
        match entry.owner {
            Owner::Tiny => entry.end + 1,
            Owner::Vreg(_) => self.ranges[entry.cursor as usize].1 + 1,
        }
    }

    fn push_active(&mut self, entry: Active) {
        self.next_expiry = self.next_expiry.min(self.leaves_at(&entry));
        self.active.push(entry);
    }

    fn compute_blocked(&mut self) {
        let mut blocked = PRegSet::EMPTY;
        for entry in &self.active {
            blocked.insert(entry.preg);
        }
        let skip_inactive = nanorust_sim_core::armed(nanorust_sim_core::Canary::AllocatorIgnoresInactive);
        for entry in &self.inactive {
            if !skip_inactive && !blocked.contains(entry.preg) && self.intersects_current(entry) {
                blocked.insert(entry.preg);
            }
        }
        self.blocked = blocked;
    }

    fn hinted(&self, vreg: u32, class: RegClass) -> [Option<PReg>; 3] {
        let mut out = [None, None, None];
        let hint = self.hint_preg[vreg as usize];
        if hint != PREG_NONE {
            let preg = PReg::from_index(hint as usize);
            if preg.class() == class {
                out[0] = Some(preg);
            }
        }
        for (slot, other) in [(1, self.hint_param[vreg as usize]), (2, self.hint_vreg[vreg as usize])] {
            if other != VREG_NONE
                && let Home::Reg(preg) = self.homes[other as usize]
                && preg.class() == class
            {
                out[slot] = Some(preg);
            }
        }
        out
    }

    fn allocate_regular<I: MachInst>(&mut self, func: &MachFunction<I>, env: &MachineEnv, out: &mut Allocation, vreg: u32, from: u32) {
        let to = self.end[vreg as usize];
        let class = func.vreg_classes[vreg as usize];
        let order = &env.order[class.index()];
        self.current.clear();
        let range = self.vreg_ranges(vreg);
        self.current.extend_from_slice(&self.ranges[range]);
        self.compute_blocked();
        for preg in self.hinted(vreg, class).into_iter().flatten() {
            if order.contains(&preg) && self.free_for(preg) {
                self.assign(vreg, preg, to);
                return;
            }
        }
        for &preg in order {
            if self.free_for(preg) {
                self.assign(vreg, preg, to);
                return;
            }
        }
        let mut saved: Option<(u64, PReg)> = None;
        for &preg in order {
            if self.blocked.contains(preg) || self.fixed_conflict(preg) {
                continue;
            }
            if let Some(cost) = self.save_cost(preg)
                && saved.is_none_or(|(lowest, _)| cost < lowest)
            {
                saved = Some((cost, preg));
            }
        }
        if let Some((cost, preg)) = saved
            && cost < self.use_weight[vreg as usize]
        {
            self.record_saves(vreg, preg);
            self.assign(vreg, preg, to);
            return;
        }
        let own_weight = self.weight[vreg as usize];
        match self.cheapest_eviction(class, order, from) {
            Some((cost, preg)) if cost < own_weight => {
                self.evict(func, out, preg, from);
                self.assign(vreg, preg, to);
            }
            _ => self.spill(func, out, vreg, from),
        }
    }

    fn assign(&mut self, vreg: u32, preg: PReg, to: u32) {
        assert!(self.homes[vreg as usize] == Home::Unassigned);
        self.homes[vreg as usize] = Home::Reg(preg);
        self.push_active(Active {
            end: to,
            preg,
            owner: Owner::Vreg(vreg),
            cursor: self.ranges_start[vreg as usize],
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
            self.inactive.retain(|entry| entry.owner != Owner::Vreg(vreg));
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
        self.current.clear();
        self.current.push((from, to));
        self.compute_blocked();
        let mut chosen: Option<PReg> = order.iter().copied().find(|preg| self.free_for(*preg));
        if chosen.is_none() {
            let (_, preg) = self
                .cheapest_eviction(class, order, from)
                .expect("an instruction needs more registers of one class than exist");
            self.evict(func, out, preg, from);
            chosen = Some(preg);
        }
        let preg = chosen.expect("chosen");
        self.push_active(Active {
            end: to,
            preg,
            owner: Owner::Tiny,
            cursor: 0,
        });
        self.place_tiny(out, operand, preg, slot, class);
    }

    fn save_around_clobbers<I: MachInst>(&mut self, func: &MachFunction<I>, out: &mut Allocation) {
        let mut slots: Vec<(u32, u32)> = Vec::new();
        for index in 0..self.call_saves.len() {
            let (vreg, inst) = self.call_saves[index];
            let Home::Reg(preg) = self.homes[vreg as usize] else {
                continue;
            };
            let slot = match slots.iter().find(|(owner, _)| *owner == vreg) {
                Some(&(_, slot)) => slot,
                None => {
                    let slot = out.spill_slots;
                    out.spill_slots += 1;
                    self.slot_ends.push((func.vreg_classes[vreg as usize], POSITION_NONE));
                    slots.push((vreg, slot));
                    slot
                }
            };
            let class = func.vreg_classes[vreg as usize];
            out.edits.push(Edit {
                inst,
                after: false,
                stage: EDIT_STAGE_CALL_SAVE,
                class,
                from: Location::Reg(preg),
                to: Location::Slot(slot),
            });
            if !nanorust_sim_core::armed(nanorust_sim_core::Canary::AllocatorSkipsClobberRestore) {
                out.edits.push(Edit {
                    inst,
                    after: true,
                    stage: EDIT_STAGE_CALL_SAVE,
                    class,
                    from: Location::Slot(slot),
                    to: Location::Reg(preg),
                });
            }
        }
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
