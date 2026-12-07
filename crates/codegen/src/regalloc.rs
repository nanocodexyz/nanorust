use crate::function::{MachFunction, MachInst, Operand, OperandKind};
use crate::moves::{Location, Move, resolve_parallel};
use crate::reg::{PREG_COUNT, PReg, PRegSet, REG_CLASSES, Reg, RegClass};
use std::cmp::Reverse;
use std::collections::BinaryHeap;

pub const POSITION_NONE: u32 = u32::MAX;
pub const VREG_NONE: u32 = u32::MAX;
pub const HOT_BASE_WEIGHT: u64 = 16;
pub const LOOP_DEPTH_WEIGHTED_MAX: u32 = 4;
pub const LOOP_USE_WEIGHT: u64 = 16;
pub const SPILL_WEIGHT_SCALE: u64 = 1 << 16;
pub const SPILL_SPAN_BIAS: u64 = 16;
pub const SPILL_SPAN_CAP: u64 = 128;
pub const COLD_PROPAGATE_PASSES_MAX: usize = 8;
pub const HINT_PROPAGATE_PASSES: usize = 3;

#[derive(Clone, Debug)]
pub struct MachineEnv {
    pub order: [Vec<PReg>; 2],
    pub scratch: [Option<PReg>; 2],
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
        if self.edits.is_empty() {
            return &[];
        }
        let first = self.edits.partition_point(|edit| edit.inst < inst);
        let mut last = first;
        while last < self.edits.len() && self.edits[last].inst == inst {
            last += 1;
        }
        &self.edits[first..last]
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Home {
    Unassigned,
    Reg(PReg),
    Spilled { slot: u32 },
}

const OWNER_TINY: u32 = u32::MAX;

const PREG_NONE: u8 = u8::MAX;
const DEF_BLOCK_NONE: u32 = u32::MAX;
const DEF_BLOCK_MULTI: u32 = u32::MAX - 1;

#[derive(Clone, Copy)]
struct VRegTrack {
    home_block: u32,
    last_occur_block: u32,
    last_occur_idx: u32,
    defined_stamp: u32,
    exposed_stamp: u32,
    def_block: u32,
}

impl VRegTrack {
    const EMPTY: VRegTrack = VRegTrack {
        home_block: u32::MAX,
        last_occur_block: u32::MAX,
        last_occur_idx: 0,
        defined_stamp: 0,
        exposed_stamp: 0,
        def_block: DEF_BLOCK_NONE,
    };
}

#[derive(Clone, Copy)]
struct VRegHint {
    vreg: u32,
    vreg_weight: u32,
    param: u32,
    param_weight: u32,
    entry: u32,
    entry_weight: u32,
    preg_weight: u32,
    preg: u8,
}

impl VRegHint {
    const EMPTY: VRegHint = VRegHint {
        vreg: VREG_NONE,
        vreg_weight: 0,
        param: VREG_NONE,
        param_weight: 0,
        entry: VREG_NONE,
        entry_weight: 0,
        preg_weight: 0,
        preg: PREG_NONE,
    };
}

pub struct Allocator {
    operands: Vec<Operand>,
    operand_inst: Vec<u32>,
    operand_starts: Vec<u32>,
    operand_pregs: Vec<u8>,
    physical: Vec<u32>,
    clobber_insts: Vec<u32>,
    copy_insts: Vec<u32>,
    spread: Vec<bool>,
    inst_block: Vec<u32>,
    block_entry: Vec<u32>,
    block_end: Vec<u32>,
    preds_start: Vec<u32>,
    preds: Vec<u32>,
    has_backward_edge: bool,
    start: Vec<u32>,
    end: Vec<u32>,
    track: Vec<VRegTrack>,
    exposed: Vec<(u32, u32)>,
    any_multi_def: bool,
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
    refs_built: bool,
    fixed: Vec<Vec<(u32, u32)>>,
    clobber_points: Vec<Vec<(u32, u32)>>,
    call_clobber_set: PRegSet,
    call_clobbers: Vec<(u32, u32)>,
    call_clobber_cursor: usize,
    current_crosses_call: bool,
    vreg_hot_call: Vec<u8>,
    any_cold_block: bool,
    use_weight_built: bool,
    last_tiny_preg: Vec<u8>,
    check_future: bool,
    order_sets: [PRegSet; REG_CLASSES.len()],
    call_saves: Vec<(u32, u32)>,
    use_weight: Vec<u64>,
    fixed_open: [(u32, u32); PREG_COUNT],
    hints: Vec<VRegHint>,
    copy_edges: Vec<(u32, u32, u32)>,
    block_cold: Vec<bool>,
    dfs_state: Vec<u8>,
    dfs_stack: Vec<(u32, usize)>,
    back_edges: Vec<(u32, u32)>,
    loop_depth: Vec<u32>,
    loop_seen: Vec<u32>,
    loop_queue: Vec<u32>,
    homes: Vec<Home>,
    regular: Vec<(u32, u32)>,
    tiny: BinaryHeap<Reverse<(u32, u32, u32)>>,
    union: Vec<Vec<(u32, u32, u32)>>,
    union_touched: PRegSet,
    union_end: [u32; PREG_COUNT],
    fixed_end: [u32; PREG_COUNT],
    clobber_end: [u32; PREG_COUNT],
    union_cursor: [usize; PREG_COUNT],
    fixed_cursor: [usize; PREG_COUNT],
    clobber_cursor: [usize; PREG_COUNT],
    fixed_touched: PRegSet,
    clobber_touched: PRegSet,
    now: u32,
    victims: Vec<u32>,
    occurrences: Vec<(u32, u32, u32, u32)>,
    occurrence_start: Vec<u32>,
    occurrence_list: Vec<(u32, u32, u32)>,
    live_in_stamp: Vec<u32>,
    ranges: Vec<(u32, u32)>,
    ranges_start: Vec<u32>,
    cur_start: usize,
    cur_end: usize,
    cur_tiny: [(u32, u32); 1],
    cur_is_tiny: bool,
    cursor: Vec<u32>,
    pairs: Vec<(u32, u32)>,
    #[cfg(debug_assertions)]
    verify_targets: Vec<u32>,
    #[cfg(debug_assertions)]
    verify_successors: Vec<u32>,
    targets: Vec<u32>,
    live_in_starts: Vec<u32>,
    live_in_blocks: Vec<u32>,
    slot_ends: Vec<(RegClass, u32)>,
    save_slots: Vec<(u32, u32)>,
    save_active: Vec<(u32, u32, u32)>,
    save_slot_ends: Vec<(RegClass, u32, u32)>,
    edge_pending: Vec<Move>,
    loop_weight: Vec<u64>,
    weight: Vec<u64>,
    edge_out: Vec<Move>,
}

impl Default for Allocator {
    fn default() -> Allocator {
        Allocator {
            operands: Vec::new(),
            operand_inst: Vec::new(),
            operand_starts: Vec::new(),
            operand_pregs: Vec::new(),
            physical: Vec::new(),
            clobber_insts: Vec::new(),
            copy_insts: Vec::new(),
            spread: Vec::new(),
            inst_block: Vec::new(),
            block_entry: Vec::new(),
            block_end: Vec::new(),
            preds_start: Vec::new(),
            preds: Vec::new(),
            has_backward_edge: false,
            start: Vec::new(),
            end: Vec::new(),
            track: Vec::new(),
            exposed: Vec::new(),
            any_multi_def: false,
            def_blocks: Vec::new(),
            group_start: Vec::new(),
            group: Vec::new(),
            def_group_start: Vec::new(),
            def_group: Vec::new(),
            block_mark: Vec::new(),
            block_def_mark: Vec::new(),
            worklist: Vec::new(),
            refs_start: Vec::new(),
            refs: Vec::new(),
            refs_built: false,
            fixed: Vec::new(),
            clobber_points: Vec::new(),
            call_clobber_set: PRegSet::EMPTY,
            call_clobbers: Vec::new(),
            call_clobber_cursor: 0,
            current_crosses_call: false,
            vreg_hot_call: Vec::new(),
            any_cold_block: false,
            use_weight_built: false,
            last_tiny_preg: Vec::new(),
            check_future: false,
            order_sets: [PRegSet::EMPTY; REG_CLASSES.len()],
            call_saves: Vec::new(),
            use_weight: Vec::new(),
            fixed_open: [(POSITION_NONE, 0); PREG_COUNT],
            hints: Vec::new(),
            copy_edges: Vec::new(),
            block_cold: Vec::new(),
            dfs_state: Vec::new(),
            dfs_stack: Vec::new(),
            back_edges: Vec::new(),
            loop_depth: Vec::new(),
            loop_seen: Vec::new(),
            loop_queue: Vec::new(),
            homes: Vec::new(),
            regular: Vec::new(),
            tiny: BinaryHeap::new(),
            union: Vec::new(),
            union_touched: PRegSet::EMPTY,
            union_end: [0; PREG_COUNT],
            fixed_end: [0; PREG_COUNT],
            clobber_end: [0; PREG_COUNT],
            union_cursor: [0; PREG_COUNT],
            fixed_cursor: [0; PREG_COUNT],
            clobber_cursor: [0; PREG_COUNT],
            fixed_touched: PRegSet::EMPTY,
            clobber_touched: PRegSet::EMPTY,
            now: 0,
            victims: Vec::new(),
            occurrences: Vec::new(),
            occurrence_start: Vec::new(),
            occurrence_list: Vec::new(),
            live_in_stamp: Vec::new(),
            ranges: Vec::new(),
            ranges_start: Vec::new(),
            cur_start: 0,
            cur_end: 0,
            cur_tiny: [(0, 0)],
            cur_is_tiny: false,
            cursor: Vec::new(),
            pairs: Vec::new(),
            #[cfg(debug_assertions)]
            verify_targets: Vec::new(),
            #[cfg(debug_assertions)]
            verify_successors: Vec::new(),
            targets: Vec::new(),
            live_in_starts: Vec::new(),
            live_in_blocks: Vec::new(),
            slot_ends: Vec::new(),
            save_slots: Vec::new(),
            save_active: Vec::new(),
            save_slot_ends: Vec::new(),
            edge_pending: Vec::new(),
            loop_weight: Vec::new(),
            weight: Vec::new(),
            edge_out: Vec::new(),
        }
    }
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

    #[inline(always)]
    fn current_slice(&self) -> &[(u32, u32)] {
        if self.cur_is_tiny {
            &self.cur_tiny
        } else {
            &self.ranges[self.cur_start..self.cur_end]
        }
    }

    pub fn interval(&self, vreg: crate::reg::VReg) -> (u32, u32) {
        (self.start[vreg.index()], self.end[vreg.index()])
    }

    pub fn allocate<I: MachInst>(&mut self, func: &MachFunction<I>, env: &MachineEnv, out: &mut Allocation) {
        #[cfg(debug_assertions)]
        func.verify_edges_with(&mut self.verify_targets, &mut self.verify_successors);
        for class in REG_CLASSES {
            if let Some(scratch) = env.scratch[class.index()] {
                assert!(!env.order[class.index()].contains(&scratch));
            }
            for preg in &env.order[class.index()] {
                assert!(preg.class() == class);
            }
        }
        out.edits.clear();
        out.spill_slots = 0;
        out.used = PRegSet::EMPTY;
        self.refs_built = false;
        self.use_weight_built = false;
        self.collect(func);
        if func.blocks.len() > 1 {
            self.build_preds(func);
            self.global_liveness(func);
        } else {
            self.live_in_blocks.clear();
            reset(&mut self.live_in_starts, func.vreg_classes.len() + 1, 0);
        }
        self.build_ranges(func);
        self.build_fixed(func, out);
        self.build_weights(func);
        self.build_hints(func);
        self.scan(func, env, out);
        self.finish_operands(func, out);
        if !self.call_saves.is_empty() {
            self.save_around_clobbers(func, out);
        }
        if func.blocks.len() > 1 {
            self.edge_moves(func, env, out);
        }
        if out.edits.len() > 1 && !out.edits.is_sorted_by_key(|edit| (edit.inst, edit.after, edit.stage)) {
            out.edits.sort_by_key(|edit| (edit.inst, edit.after, edit.stage));
        }
        for edit in &out.edits {
            for location in [edit.from, edit.to] {
                if let Location::Reg(preg) = location {
                    out.used.insert(preg);
                }
            }
        }
    }

    fn collect<I: MachInst>(&mut self, func: &MachFunction<I>) {
        let vreg_count = func.vreg_classes.len();
        self.operands.clear();
        self.operand_inst.clear();
        self.operand_starts.clear();
        self.physical.clear();
        self.clobber_insts.clear();
        self.copy_insts.clear();
        self.inst_block.clear();
        self.block_entry.clear();
        self.block_end.clear();
        reset(&mut self.start, vreg_count, POSITION_NONE);
        reset(&mut self.end, vreg_count, 0);
        let multi_block = func.blocks.len() > 1;
        if multi_block {
            reset(&mut self.track, vreg_count, VRegTrack::EMPTY);
            reset(&mut self.spread, vreg_count, false);
            self.any_multi_def = false;
            self.exposed.clear();
            self.def_blocks.clear();
            self.occurrences.clear();
        }
        let ignore_clobbers = nanorust_sim_core::armed(nanorust_sim_core::Canary::AllocatorIgnoresClobbers);
        for (block_index, block) in func.blocks.iter().enumerate() {
            let block_index = block_index as u32;
            let entry = 2 * (block.insts_start + block_index);
            self.block_entry.push(entry);
            self.block_end.push(use_position(block.insts_end - 1, block_index) + 1);
            for param in func.block_params(block_index) {
                if multi_block {
                    self.note_def(param.0, block_index, entry + 1);
                    self.occur(param.0, block_index, entry + 1);
                } else {
                    let idx = param.index();
                    self.start[idx] = self.start[idx].min(entry + 1);
                    self.end[idx] = self.end[idx].max(entry + 1);
                }
            }
            for inst in block.insts_start..block.insts_end {
                assert!(self.inst_block.len() == inst as usize, "blocks cover instructions in order");
                self.inst_block.push(block_index);
                self.operand_starts.push(self.operands.len() as u32);
                let before = self.operands.len();
                let machine = &func.insts[inst as usize];
                machine.collect_operands(&mut self.operands);
                if !ignore_clobbers && !machine.clobbers().is_empty() {
                    self.clobber_insts.push(inst);
                }
                if machine.copy_regs().is_some() {
                    self.copy_insts.push(inst);
                }
                let use_at = use_position(inst, block_index);
                for index in before..self.operands.len() {
                    let operand = self.operands[index];
                    self.operand_inst.push(inst);
                    let (from, to) = match operand.kind {
                        OperandKind::Use => (use_at, use_at),
                        OperandKind::Def => (use_at + 1, use_at + 1),
                        OperandKind::Mod => (use_at, use_at + 1),
                    };
                    let vreg = match operand.reg {
                        Reg::Virtual(vreg) => vreg,
                        Reg::Physical(_) => {
                            self.physical.push(index as u32);
                            continue;
                        }
                    };
                    assert!(vreg.index() < vreg_count, "operand names a missing vreg");
                    if multi_block {
                        self.occur_span(vreg.0, block_index, from, to);
                        if operand.kind != OperandKind::Def {
                            self.note_use(vreg.0, block_index, from);
                        }
                        if operand.kind != OperandKind::Use {
                            self.note_def(vreg.0, block_index, to);
                        }
                    } else {
                        let idx = vreg.index();
                        self.start[idx] = self.start[idx].min(from);
                        self.end[idx] = self.end[idx].max(to);
                    }
                }
            }
            if multi_block {
                let terminator_use = use_position(block.insts_end - 1, block_index);
                for edge in func.block_edges(block_index) {
                    for arg in func.edge_args_of(edge) {
                        self.note_use(arg.0, block_index, terminator_use);
                        self.occur(arg.0, block_index, terminator_use);
                    }
                }
            }
        }
        assert!(self.inst_block.len() == func.insts.len());
        self.operand_starts.push(self.operands.len() as u32);
    }

    fn occur(&mut self, vreg: u32, block: u32, at: u32) {
        self.occur_span(vreg, block, at, at);
    }

    fn occur_span(&mut self, vreg: u32, block: u32, from: u32, to: u32) {
        let idx = vreg as usize;
        let tr = &mut self.track[idx];
        if tr.home_block == u32::MAX {
            tr.home_block = block;
        } else if tr.home_block != block {
            self.spread[idx] = true;
        }
        if tr.last_occur_block == block {
            let slot = tr.last_occur_idx as usize;
            let entry = &mut self.occurrences[slot];
            entry.2 = entry.2.min(from);
            entry.3 = entry.3.max(to);
        } else {
            tr.last_occur_block = block;
            tr.last_occur_idx = self.occurrences.len() as u32;
            self.occurrences.push((vreg, block, from, to));
        }
    }

    fn operand_positions(&self, operand: usize) -> (u32, u32) {
        let inst = self.operand_inst[operand];
        let block = self.inst_block[inst as usize];
        let use_at = use_position(inst, block);
        match self.operands[operand].kind {
            OperandKind::Use => (use_at, use_at),
            OperandKind::Def => (use_at + 1, use_at + 1),
            OperandKind::Mod => (use_at, use_at + 1),
        }
    }

    fn note_use(&mut self, vreg: u32, block: u32, at: u32) {
        let index = vreg as usize;
        self.start[index] = self.start[index].min(at);
        self.end[index] = self.end[index].max(at);
        let tr = &mut self.track[index];
        if tr.defined_stamp != block + 1 && tr.exposed_stamp != block + 1 {
            tr.exposed_stamp = block + 1;
            self.exposed.push((vreg, block));
        }
    }

    fn note_def(&mut self, vreg: u32, block: u32, at: u32) {
        let index = vreg as usize;
        self.start[index] = self.start[index].min(at);
        self.end[index] = self.end[index].max(at);
        let tr = &mut self.track[index];
        if tr.defined_stamp != block + 1 {
            tr.defined_stamp = block + 1;
            let prev = tr.def_block;
            if prev == DEF_BLOCK_NONE {
                tr.def_block = block;
            } else if prev != DEF_BLOCK_MULTI {
                self.any_multi_def = true;
                tr.def_block = DEF_BLOCK_MULTI;
                self.def_blocks.push((vreg, prev));
                self.def_blocks.push((vreg, block));
            } else {
                self.def_blocks.push((vreg, block));
            }
        }
    }

    fn build_preds<I: MachInst>(&mut self, func: &MachFunction<I>) {
        let mut pairs = std::mem::take(&mut self.pairs);
        pairs.clear();
        let mut has_backward = false;
        for block in 0..func.blocks.len() as u32 {
            for edge in func.block_edges(block) {
                if edge.block <= block {
                    has_backward = true;
                }
                pairs.push((edge.block, block));
            }
        }
        self.has_backward_edge = has_backward;
        group_by_first(&pairs, func.blocks.len(), &mut self.preds_start, &mut self.preds, &mut self.cursor);
        self.pairs = pairs;
    }

    fn global_liveness<I: MachInst>(&mut self, func: &MachFunction<I>) {
        let vreg_count = func.vreg_classes.len();
        let block_count = func.blocks.len();
        let exposed = std::mem::take(&mut self.exposed);
        group_by_first(&exposed, vreg_count, &mut self.group_start, &mut self.group, &mut self.cursor);
        self.exposed = exposed;
        let any_multi = self.any_multi_def;
        if any_multi {
            let def_blocks = std::mem::take(&mut self.def_blocks);
            group_by_first(
                &def_blocks,
                vreg_count,
                &mut self.def_group_start,
                &mut self.def_group,
                &mut self.cursor,
            );
            self.def_blocks = def_blocks;
            reset(&mut self.block_def_mark, block_count, 0);
        }
        reset(&mut self.block_mark, block_count, 0);
        self.live_in_blocks.clear();
        reset(&mut self.live_in_starts, vreg_count + 1, 0);
        let back_edges_dropped = nanorust_sim_core::armed(nanorust_sim_core::Canary::AllocatorBackEdgeLiveness);
        for vreg in 0..vreg_count {
            self.live_in_starts[vreg] = self.live_in_blocks.len() as u32;
            let first = self.group_start[vreg] as usize;
            let last = self.group_start[vreg + 1] as usize;
            if first == last {
                continue;
            }
            let stamp = vreg as u32 + 1;
            let single_def = self.track[vreg].def_block;
            let multi_def = any_multi && single_def == DEF_BLOCK_MULTI;
            if multi_def {
                let def_first = self.def_group_start[vreg] as usize;
                let def_last = self.def_group_start[vreg + 1] as usize;
                for index in def_first..def_last {
                    self.block_def_mark[self.def_group[index] as usize] = stamp;
                }
            }
            self.worklist.clear();
            for index in first..last {
                let block = self.group[index];
                self.block_mark[block as usize] = stamp;
                self.worklist.push(block);
            }
            while let Some(block) = self.worklist.pop() {
                assert!(block != 0, "vreg v{vreg} is used without a definition on some path");
                self.live_in_blocks.push(block);
                let entry = self.block_entry[block as usize];
                self.start[vreg] = self.start[vreg].min(entry);
                let preds_first = self.preds_start[block as usize] as usize;
                let preds_last = self.preds_start[block as usize + 1] as usize;
                for index in preds_first..preds_last {
                    let pred = self.preds[index];
                    let pred_end = self.block_end[pred as usize];
                    if !(back_edges_dropped && pred >= block) {
                        self.end[vreg] = self.end[vreg].max(pred_end);
                    }
                    let defined_here = if multi_def {
                        self.block_def_mark[pred as usize] == stamp
                    } else {
                        pred == single_def
                    };
                    if !defined_here && self.block_mark[pred as usize] != stamp {
                        self.block_mark[pred as usize] = stamp;
                        self.worklist.push(pred);
                    }
                }
            }
            let lb_start = self.live_in_starts[vreg] as usize;
            let lb_end = self.live_in_blocks.len();
            if lb_end > lb_start {
                self.spread[vreg] = true;
                let len = lb_end - lb_start;
                if len == 2 {
                    if self.live_in_blocks[lb_start] > self.live_in_blocks[lb_start + 1] {
                        self.live_in_blocks.swap(lb_start, lb_start + 1);
                    }
                } else if len > 2 {
                    let slice = &mut self.live_in_blocks[lb_start..lb_end];
                    if !slice.is_sorted() {
                        slice.sort_unstable();
                    }
                }
            }
        }
        self.live_in_starts[vreg_count] = self.live_in_blocks.len() as u32;
    }

    fn build_ranges<I: MachInst>(&mut self, func: &MachFunction<I>) {
        let vreg_count = func.vreg_classes.len();
        let block_count = func.blocks.len();
        self.ranges.clear();
        reset(&mut self.ranges_start, vreg_count + 1, 0);
        if self.live_in_blocks.is_empty() {
            for vreg in 0..vreg_count {
                self.ranges_start[vreg] = self.ranges.len() as u32;
                if self.start[vreg] != POSITION_NONE {
                    self.ranges.push((self.start[vreg], self.end[vreg]));
                }
            }
            self.ranges_start[vreg_count] = self.ranges.len() as u32;
            return;
        }
        let occurrences = std::mem::take(&mut self.occurrences);
        reset(&mut self.occurrence_start, vreg_count + 1, 0);
        for &(vreg, _, _, _) in &occurrences {
            if self.spread[vreg as usize] {
                self.occurrence_start[vreg as usize + 1] += 1;
            }
        }
        for index in 0..vreg_count {
            self.occurrence_start[index + 1] += self.occurrence_start[index];
        }
        reset(&mut self.occurrence_list, self.occurrence_start[vreg_count] as usize, (0, 0, 0));
        let mut cursor = std::mem::take(&mut self.cursor);
        cursor.clear();
        cursor.extend_from_slice(&self.occurrence_start[..vreg_count]);
        for &(vreg, block, from, to) in &occurrences {
            if !self.spread[vreg as usize] {
                continue;
            }
            let slot = &mut cursor[vreg as usize];
            self.occurrence_list[*slot as usize] = (block, from, to);
            *slot += 1;
        }
        self.cursor = cursor;
        self.occurrences = occurrences;
        let live_in_starts = std::mem::take(&mut self.live_in_starts);
        let live_in_blocks = std::mem::take(&mut self.live_in_blocks);
        reset(&mut self.live_in_stamp, block_count, 0);
        let back_edges_dropped = nanorust_sim_core::armed(nanorust_sim_core::Canary::AllocatorBackEdgeLiveness);
        for vreg in 0..vreg_count {
            self.ranges_start[vreg] = self.ranges.len() as u32;
            if self.start[vreg] == POSITION_NONE {
                continue;
            }
            if !self.spread[vreg] {
                self.ranges.push((self.start[vreg], self.end[vreg]));
                continue;
            }
            let occurrence_first = self.occurrence_start[vreg] as usize;
            let occurrence_last = self.occurrence_start[vreg + 1] as usize;
            let stamp = vreg as u32 + 1;
            let live = &live_in_blocks[live_in_starts[vreg] as usize..live_in_starts[vreg + 1] as usize];
            for &block in live {
                self.live_in_stamp[block as usize] = stamp;
            }
            let occ = &self.occurrence_list[occurrence_first..occurrence_last];
            let mut live_at = 0usize;
            let mut occ_at = 0usize;
            let mut cur_from = POSITION_NONE;
            let mut cur_to = 0u32;
            while live_at < live.len() || occ_at < occ.len() {
                let live_b = if live_at < live.len() { live[live_at] } else { u32::MAX };
                let occ_b = if occ_at < occ.len() { occ[occ_at].0 } else { u32::MAX };
                let block = live_b.min(occ_b);
                let is_live_in = live_b == block;
                if is_live_in {
                    live_at += 1;
                }
                let mut first = POSITION_NONE;
                let mut last = 0u32;
                if occ_b == block {
                    first = occ[occ_at].1;
                    last = occ[occ_at].2;
                    occ_at += 1;
                }
                let edges = func.block_edges(block);
                let live_out = if !back_edges_dropped {
                    match edges {
                        [] => false,
                        [e] => self.live_in_stamp[e.block as usize] == stamp,
                        [e0, e1] => self.live_in_stamp[e0.block as usize] == stamp || self.live_in_stamp[e1.block as usize] == stamp,
                        _ => edges.iter().any(|edge| self.live_in_stamp[edge.block as usize] == stamp),
                    }
                } else {
                    edges
                        .iter()
                        .any(|edge| self.live_in_stamp[edge.block as usize] == stamp && edge.block > block)
                };
                let from = if is_live_in { self.block_entry[block as usize] } else { first };
                let to = if live_out { self.block_end[block as usize] } else { last };
                assert!(from != POSITION_NONE && from <= to, "a live range has a start");
                if cur_from == POSITION_NONE {
                    cur_from = from;
                    cur_to = to;
                } else if cur_to + 1 >= from {
                    cur_to = cur_to.max(to);
                } else {
                    self.ranges.push((cur_from, cur_to));
                    cur_from = from;
                    cur_to = to;
                }
            }
            if cur_from != POSITION_NONE {
                self.ranges.push((cur_from, cur_to));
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

    fn ensure_refs<I: MachInst>(&mut self, func: &MachFunction<I>) {
        if !self.refs_built {
            self.build_refs(func);
            reset(&mut self.operand_pregs, self.operands.len(), PREG_NONE);
            reset(&mut self.last_tiny_preg, func.vreg_classes.len(), PREG_NONE);
            self.ensure_use_weight(func);
            let vreg_count = func.vreg_classes.len();
            if self.weight.len() != vreg_count {
                self.weight.resize(vreg_count, 0);
            }
            for vreg in 0..vreg_count {
                if self.start[vreg] == POSITION_NONE {
                    self.weight[vreg] = 0;
                    continue;
                }
                let uses = self.use_weight[vreg];
                let length: u64 = self.ranges[self.vreg_ranges(vreg as u32)]
                    .iter()
                    .map(|(from, to)| u64::from(to - from) + 1)
                    .sum();
                let denom = length.saturating_add(SPILL_SPAN_BIAS).min(SPILL_SPAN_CAP);
                self.weight[vreg] = uses.saturating_mul(SPILL_WEIGHT_SCALE) / denom;
            }
            self.refs_built = true;
        }
    }

    fn ensure_use_weight<I: MachInst>(&mut self, func: &MachFunction<I>) {
        if self.use_weight_built {
            return;
        }
        self.use_weight_built = true;
        let block_count = func.blocks.len();
        let vreg_count = func.vreg_classes.len();
        reset(&mut self.use_weight, vreg_count, 0);
        for (block_index, block) in func.blocks.iter().enumerate() {
            let bw = self.loop_weight[block_index];
            let op_start = self.operand_starts[block.insts_start as usize] as usize;
            let op_end = self.operand_starts[block.insts_end as usize] as usize;
            for operand in &self.operands[op_start..op_end] {
                if let Reg::Virtual(vreg) = operand.reg {
                    let slot = &mut self.use_weight[vreg.index()];
                    *slot = slot.saturating_add(bw);
                }
            }
            if block_count > 1 {
                for param in func.block_params(block_index as u32) {
                    let slot = &mut self.use_weight[param.index()];
                    *slot = slot.saturating_add(bw);
                }
                for edge in func.block_edges(block_index as u32) {
                    let ew = if edge.block <= block_index as u32 {
                        bw
                    } else {
                        bw.min(self.loop_weight[edge.block as usize])
                    };
                    for arg in func.edge_args_of(edge) {
                        let slot = &mut self.use_weight[arg.index()];
                        *slot = slot.saturating_add(ew);
                    }
                }
            }
        }
    }

    fn build_fixed<I: MachInst>(&mut self, func: &MachFunction<I>, out: &mut Allocation) {
        if self.fixed.len() != PREG_COUNT {
            self.fixed = vec![Vec::new(); PREG_COUNT];
        }
        for preg in self.fixed_touched.iter() {
            self.fixed[preg.index()].clear();
            self.fixed_end[preg.index()] = 0;
        }
        if self.clobber_points.len() != PREG_COUNT {
            self.clobber_points = vec![Vec::new(); PREG_COUNT];
        }
        for preg in self.clobber_touched.iter() {
            self.clobber_points[preg.index()].clear();
            self.clobber_end[preg.index()] = 0;
        }
        self.fixed_touched = PRegSet::EMPTY;
        self.clobber_touched = PRegSet::EMPTY;
        self.call_clobber_set = PRegSet::EMPTY;
        self.call_clobbers.clear();
        let mut targets = std::mem::take(&mut self.targets);
        self.fixed_open = [(POSITION_NONE, 0); PREG_COUNT];
        let mut open = PRegSet::EMPTY;
        let mut open_block = u32::MAX;
        for position in 0..self.physical.len() {
            let index = self.physical[position] as usize;
            let operand = self.operands[index];
            let Reg::Physical(preg) = operand.reg else {
                unreachable!("the physical list holds physical operands");
            };
            let block = self.inst_block[self.operand_inst[index] as usize];
            if block != open_block {
                self.close_fixed(open);
                open = PRegSet::EMPTY;
                open_block = block;
            }
            let entry = self.block_entry[block as usize];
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
                    self.fixed_touched.insert(preg);
                }
                if operand.kind == OperandKind::Def || self.fixed_open[slot].0 == POSITION_NONE {
                    self.fixed_open[slot] = (def_at, def_at);
                }
                self.fixed_open[slot].1 = self.fixed_open[slot].1.max(def_at);
            }
        }
        self.close_fixed(open);
        for position in 0..self.clobber_insts.len() {
            let inst = self.clobber_insts[position];
            let clobbers = func.insts[inst as usize].clobbers();
            let def_at = use_position(inst, self.inst_block[inst as usize]) + 1;
            targets.clear();
            func.insts[inst as usize].branch_targets(&mut targets);
            if targets.is_empty() && clobbers.0.count_ones() >= 4 {
                if self.call_clobber_set.is_empty() {
                    self.call_clobber_set = clobbers;
                    out.used.0 |= clobbers.0;
                }
                if clobbers == self.call_clobber_set {
                    self.call_clobbers.push((def_at, inst));
                    continue;
                }
            }
            for preg in clobbers.iter() {
                if targets.is_empty() {
                    self.clobber_points[preg.index()].push((def_at, inst));
                    self.clobber_touched.insert(preg);
                } else {
                    self.fixed[preg.index()].push((def_at, def_at));
                    self.fixed_touched.insert(preg);
                }
                out.used.insert(preg);
            }
        }
        self.targets = targets;
        for preg in self.fixed_touched.iter() {
            let ranges = &mut self.fixed[preg.index()];
            if !ranges.is_sorted() {
                ranges.sort_unstable();
            }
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
            self.fixed_end[preg.index()] = ranges.last().map_or(0, |r| r.1);
        }
        for preg in self.clobber_touched.iter() {
            if let Some(last) = self.clobber_points[preg.index()].last() {
                self.clobber_end[preg.index()] = last.0;
            }
        }
    }

    fn close_fixed(&mut self, open: PRegSet) {
        for preg in open.iter() {
            let slot = preg.index();
            if self.fixed_open[slot].0 != POSITION_NONE {
                self.fixed[slot].push(self.fixed_open[slot]);
                self.fixed_touched.insert(preg);
                self.fixed_open[slot] = (POSITION_NONE, 0);
            }
        }
    }

    fn build_weights<I: MachInst>(&mut self, func: &MachFunction<I>) {
        let block_count = func.blocks.len();
        reset(&mut self.loop_weight, block_count + 1, 1);
        reset(&mut self.block_cold, block_count, false);
        self.any_cold_block = false;
        if block_count > 1 {
            let mut any_cold = false;
            for (slot, &cold) in self.block_cold.iter_mut().zip(func.cold.iter()) {
                *slot = cold;
                any_cold |= cold;
            }
            self.block_cold[0] = false;
            if any_cold {
                self.any_cold_block = true;
                for _ in 0..COLD_PROPAGATE_PASSES_MAX {
                    let mut changed = false;
                    for block in (1..block_count).rev() {
                        if self.block_cold[block] {
                            continue;
                        }
                        let edges = func.block_edges(block as u32);
                        if !edges.is_empty() && edges.iter().all(|edge| self.block_cold[edge.block as usize]) {
                            self.block_cold[block] = true;
                            changed = true;
                        }
                    }
                    if !changed {
                        break;
                    }
                }
            }
            if self.has_backward_edge {
                reset(&mut self.loop_depth, block_count, 0);
                reset(&mut self.dfs_state, block_count, 0);
                self.dfs_stack.clear();
                self.back_edges.clear();
                self.dfs_state[0] = 1;
                self.dfs_stack.push((0, 0));
                while let Some((block, edge_idx)) = self.dfs_stack.last_mut() {
                    let b = *block;
                    let edges = func.block_edges(b);
                    if *edge_idx < edges.len() {
                        let target = edges[*edge_idx].block;
                        *edge_idx += 1;
                        match self.dfs_state[target as usize] {
                            0 => {
                                self.dfs_state[target as usize] = 1;
                                self.dfs_stack.push((target, 0));
                            }
                            1 => self.back_edges.push((b, target)),
                            _ => {}
                        }
                    } else {
                        self.dfs_state[b as usize] = 2;
                        self.dfs_stack.pop();
                    }
                }
                if !self.back_edges.is_empty() {
                    reset(&mut self.loop_seen, block_count, 0);
                    let mut stamp = 0u32;
                    for index in 0..self.back_edges.len() {
                        let (latch, header) = self.back_edges[index];
                        if self.block_cold[header as usize] || self.block_cold[latch as usize] {
                            continue;
                        }
                        stamp += 1;
                        self.loop_queue.clear();
                        self.loop_seen[header as usize] = stamp;
                        self.loop_depth[header as usize] = self.loop_depth[header as usize].saturating_add(1);
                        if latch != header {
                            self.loop_seen[latch as usize] = stamp;
                            self.loop_depth[latch as usize] = self.loop_depth[latch as usize].saturating_add(1);
                            self.loop_queue.push(latch);
                        }
                        let mut cursor = 0usize;
                        while cursor < self.loop_queue.len() {
                            let cur = self.loop_queue[cursor] as usize;
                            cursor += 1;
                            let start = self.preds_start[cur] as usize;
                            let end = self.preds_start[cur + 1] as usize;
                            for pred_idx in start..end {
                                let pred = self.preds[pred_idx];
                                let pi = pred as usize;
                                if self.dfs_state[pi] == 2 && !self.block_cold[pi] && self.loop_seen[pi] != stamp {
                                    self.loop_seen[pi] = stamp;
                                    self.loop_depth[pi] = self.loop_depth[pi].saturating_add(1);
                                    self.loop_queue.push(pred);
                                }
                            }
                        }
                    }
                }
                for block in 0..block_count {
                    if self.block_cold[block] {
                        self.loop_weight[block] = 1;
                    } else {
                        let depth = self.loop_depth[block].min(LOOP_DEPTH_WEIGHTED_MAX);
                        self.loop_weight[block] = HOT_BASE_WEIGHT.saturating_mul(LOOP_USE_WEIGHT.pow(depth));
                    }
                }
            } else {
                for block in 0..block_count {
                    self.loop_weight[block] = if self.block_cold[block] { 1 } else { HOT_BASE_WEIGHT };
                }
            }
        } else if block_count == 1 {
            self.loop_weight[0] = HOT_BASE_WEIGHT;
        }
        reset(&mut self.vreg_hot_call, func.vreg_classes.len(), 0);
    }

    fn build_hints<I: MachInst>(&mut self, func: &MachFunction<I>) {
        let vreg_count = func.vreg_classes.len();
        let multi_block = func.blocks.len() > 1;
        reset(&mut self.hints, vreg_count, VRegHint::EMPTY);
        self.copy_edges.clear();
        let mut any_hint_preg = false;
        for &inst_u32 in &self.copy_insts {
            let inst_index = inst_u32 as usize;
            let Some((dst, src)) = func.insts[inst_index].copy_regs() else {
                continue;
            };
            let w = self.loop_weight[self.inst_block[inst_index] as usize].min(u32::MAX as u64) as u32;
            match (dst, src) {
                (Reg::Virtual(dst), Reg::Physical(src)) => {
                    let h = &mut self.hints[dst.index()];
                    if w > h.preg_weight {
                        h.preg = src.index() as u8;
                        h.preg_weight = w;
                        any_hint_preg = true;
                    }
                }
                (Reg::Physical(dst), Reg::Virtual(src)) => {
                    let h = &mut self.hints[src.index()];
                    if w > h.preg_weight {
                        h.preg = dst.index() as u8;
                        h.preg_weight = w;
                        any_hint_preg = true;
                    }
                }
                (Reg::Virtual(dst), Reg::Virtual(src)) => {
                    if dst != src {
                        self.copy_edges.push((dst.0, src.0, w));
                    }
                    let hd = &mut self.hints[dst.index()];
                    if w > hd.vreg_weight {
                        hd.vreg = src.0;
                        hd.vreg_weight = w;
                    }
                    let hs = &mut self.hints[src.index()];
                    if w > hs.param_weight {
                        hs.param = dst.0;
                        hs.param_weight = w;
                    }
                }
                (Reg::Physical(_), Reg::Physical(_)) => {}
            }
        }
        if multi_block {
            for block in 0..func.blocks.len() as u32 {
                let base = self.loop_weight[block as usize].min(u32::MAX as u64) as u32;
                for edge in func.block_edges(block) {
                    let w = if edge.block <= block { base.saturating_mul(4) } else { base };
                    let params = func.block_params(edge.block);
                    for (param, arg) in params.iter().zip(func.edge_args_of(edge)) {
                        if param != arg {
                            self.copy_edges.push((param.0, arg.0, w));
                        }
                        let hp = &mut self.hints[param.index()];
                        if w > hp.vreg_weight {
                            hp.vreg = arg.0;
                            hp.vreg_weight = w;
                        }
                        if edge.block > block && base > hp.entry_weight {
                            hp.entry = arg.0;
                            hp.entry_weight = base;
                        }
                        let ha = &mut self.hints[arg.index()];
                        if w > ha.param_weight {
                            ha.param = param.0;
                            ha.param_weight = w;
                        }
                    }
                }
            }
        }
        if any_hint_preg && !self.copy_edges.is_empty() {
            for _ in 0..HINT_PROPAGATE_PASSES {
                let mut changed = false;
                for index in 0..self.copy_edges.len() {
                    let (a, b, w) = self.copy_edges[index];
                    let pa = self.hints[a as usize].preg;
                    if pa != PREG_NONE {
                        let pw = self.hints[a as usize].preg_weight.min(w);
                        if pw > self.hints[b as usize].preg_weight
                            && self.start[b as usize] != POSITION_NONE
                            && self.vreg_accepts_preg_cached(b, PReg::from_index(pa as usize))
                        {
                            let hb = &mut self.hints[b as usize];
                            hb.preg = pa;
                            hb.preg_weight = pw;
                            changed = true;
                        }
                    }
                    let pb = self.hints[b as usize].preg;
                    if pb != PREG_NONE {
                        let pw = self.hints[b as usize].preg_weight.min(w);
                        if pw > self.hints[a as usize].preg_weight
                            && self.start[a as usize] != POSITION_NONE
                            && self.vreg_accepts_preg_cached(a, PReg::from_index(pb as usize))
                        {
                            let ha = &mut self.hints[a as usize];
                            ha.preg = pb;
                            ha.preg_weight = pw;
                            changed = true;
                        }
                    }
                }
                if !changed {
                    break;
                }
            }
        }
    }

    fn vreg_accepts_preg_no_calls(&self, vreg: u32, preg: PReg) -> bool {
        let ranges = &self.ranges[self.vreg_ranges(vreg)];
        if ranges.is_empty() {
            return false;
        }
        let p_idx = preg.index();
        if self.fixed_end[p_idx] >= ranges[0].0 {
            let fixed = &self.fixed[p_idx];
            for &(from, to) in ranges {
                let at = fixed.partition_point(|entry| entry.1 < from);
                if at < fixed.len() && fixed[at].0 <= to {
                    return false;
                }
            }
        }
        if self.clobber_end[p_idx] >= ranges[0].0 {
            let clobbers = &self.clobber_points[p_idx];
            for &(from, to) in ranges {
                let mut at = clobbers.partition_point(|&(pos, _)| pos < from);
                while at < clobbers.len() && clobbers[at].0 <= to {
                    let (pos, inst) = clobbers[at];
                    if pos == from || pos == to || !self.block_cold[self.inst_block[inst as usize] as usize] {
                        return false;
                    }
                    at += 1;
                }
            }
        }
        true
    }

    fn vreg_accepts_preg_cached(&mut self, vreg: u32, preg: PReg) -> bool {
        if self.call_clobber_set.contains(preg) && self.vreg_crosses_hot_call_cached(vreg) {
            return false;
        }
        self.vreg_accepts_preg_no_calls(vreg, preg)
    }

    fn vreg_call_state(&mut self, vreg: u32) -> u8 {
        let cached = self.vreg_hot_call[vreg as usize];
        if cached != 0 {
            return cached;
        }
        let ranges = &self.ranges[self.vreg_ranges(vreg)];
        if ranges.is_empty() || self.call_clobbers.last().is_none_or(|last| last.0 < ranges[0].0) {
            self.vreg_hot_call[vreg as usize] = 1;
            return 1;
        }
        let points = self.call_clobbers.as_slice();
        let mut c = self.call_clobber_cursor.min(points.len());
        if c > 0 && points[c - 1].0 >= ranges[0].0 {
            c = 0;
        }
        let tail = &points[c..];
        let last_call = tail[tail.len() - 1].0;
        let mut at = 0usize;
        let mut any_cold = false;
        for &(from, to) in ranges {
            if from > last_call {
                break;
            }
            if at < tail.len() && tail[at].0 < from {
                at += 1;
                if at < tail.len() && tail[at].0 < from {
                    let mut step = 2usize;
                    while at + step < tail.len() && tail[at + step].0 < from {
                        at += step;
                        step <<= 1;
                    }
                    let hi = (at + step).min(tail.len());
                    at += tail[at..hi].partition_point(|&(pos, _)| pos < from);
                }
            }
            while at < tail.len() && tail[at].0 <= to {
                let (pos, inst) = tail[at];
                if pos == from || pos == to || !self.block_cold[self.inst_block[inst as usize] as usize] {
                    self.vreg_hot_call[vreg as usize] = 2;
                    return 2;
                }
                any_cold = true;
                at += 1;
            }
        }
        let state = if any_cold { 3 } else { 1 };
        self.vreg_hot_call[vreg as usize] = state;
        state
    }

    fn vreg_crosses_hot_call_cached(&mut self, vreg: u32) -> bool {
        self.vreg_call_state(vreg) == 2
    }

    fn vreg_crosses_any_call_cached(&mut self, vreg: u32) -> bool {
        self.vreg_call_state(vreg) >= 2
    }

    fn vreg_union_conflict(&self, vreg: u32, preg: PReg) -> bool {
        let ranges = &self.ranges[self.vreg_ranges(vreg)];
        let idx = preg.index();
        let union_end = self.union_end[idx];
        if ranges.is_empty() || union_end < ranges[0].0 {
            return false;
        }
        let list = &self.union[idx];
        let mut c = self.union_cursor[idx].min(list.len());
        if c > 0 && list[c - 1].1 >= ranges[0].0 {
            c = 0;
        }
        let tail = &list[c..];
        let mut at = 0usize;
        for &(from, to) in ranges {
            if from > union_end {
                break;
            }
            if at < tail.len() && tail[at].1 < from {
                at += 1;
                if at < tail.len() && tail[at].1 < from {
                    let mut step = 2usize;
                    while at + step < tail.len() && tail[at + step].1 < from {
                        at += step;
                        step <<= 1;
                    }
                    let hi = (at + step).min(tail.len());
                    at += tail[at..hi].partition_point(|entry| entry.1 < from);
                }
            }
            if at < tail.len() && tail[at].0 <= to {
                return true;
            }
        }
        false
    }

    fn fixed_conflict(&self, preg: PReg) -> bool {
        let idx = preg.index();
        let cur = self.current_slice();
        if self.fixed_end[idx] < cur[0].0 {
            return false;
        }
        let fixed = &self.fixed[idx];
        cur.iter().any(|&(from, to)| {
            let at = fixed.partition_point(|range| range.1 < from);
            at < fixed.len() && fixed[at].0 <= to
        })
    }

    fn clobber_conflict(&self, preg: PReg) -> bool {
        if self.current_crosses_call && self.call_clobber_set.contains(preg) {
            return true;
        }
        let idx = preg.index();
        let cur = self.current_slice();
        if self.clobber_end[idx] < cur[0].0 {
            return false;
        }
        let points = &self.clobber_points[idx];
        cur.iter().any(|&(from, to)| {
            let at = points.partition_point(|point| point.0 < from);
            at < points.len() && points[at].0 <= to
        })
    }

    fn union_conflict(&self, preg: PReg) -> bool {
        let idx = preg.index();
        let cur = self.current_slice();
        if self.union_end[idx] < cur[0].0 {
            return false;
        }
        let list = &self.union[idx];
        let future = self.check_future;
        cur.iter().any(|&(from, to)| {
            let at = list.partition_point(|entry| entry.1 < from);
            at < list.len() && list[at].0 <= to && (future || list[at].0 <= self.now)
        })
    }

    fn union_insert(&mut self, preg: PReg, owner: u32, ranges: std::ops::Range<usize>) {
        self.union_touched.insert(preg);
        let p_idx = preg.index();
        let list = &mut self.union[p_idx];
        for index in ranges {
            let (from, to) = if owner == OWNER_TINY {
                self.cur_tiny[0]
            } else {
                self.ranges[index]
            };
            let end = &mut self.union_end[p_idx];
            *end = (*end).max(to);
            if list.last().is_none_or(|last| last.0 < from) {
                list.push((from, to, owner));
            } else {
                let len = list.len();
                let mut at = len;
                let scan_floor = len.saturating_sub(8);
                while at > scan_floor && list[at - 1].0 >= from {
                    at -= 1;
                }
                let at = if at > scan_floor || at == 0 {
                    at
                } else {
                    let start = self.union_cursor[p_idx].min(at);
                    if start > 0 && list[start - 1].0 >= from {
                        list[..start].partition_point(|entry| entry.0 < from)
                    } else {
                        start + list[start..at].partition_point(|entry| entry.0 < from)
                    }
                };
                list.insert(at, (from, to, owner));
                if at < self.union_cursor[p_idx] {
                    self.union_cursor[p_idx] = at;
                }
            }
        }
    }

    fn blockers(&mut self, preg: PReg) {
        self.victims.clear();
        let list = &self.union[preg.index()];
        let cur = if self.cur_is_tiny {
            &self.cur_tiny[..]
        } else {
            &self.ranges[self.cur_start..self.cur_end]
        };
        for &(from, to) in cur {
            let mut at = list.partition_point(|entry| entry.1 < from);
            while at < list.len() && list[at].0 <= to {
                let owner = list[at].2;
                if !self.victims.contains(&owner) {
                    self.victims.push(owner);
                }
                at += 1;
            }
        }
    }

    #[inline]
    fn free_for(&mut self, preg: PReg) -> bool {
        if self.current_crosses_call && self.call_clobber_set.contains(preg) {
            return false;
        }
        let idx = preg.index();
        let cur = if self.cur_is_tiny {
            &self.cur_tiny[..]
        } else {
            &self.ranges[self.cur_start..self.cur_end]
        };
        let (first_from, first_to) = cur[0];
        if self.clobber_end[idx] >= first_from {
            let points = self.clobber_points[idx].as_slice();
            let mut c = self.clobber_cursor[idx];
            if c < points.len() && points[c].0 < first_from {
                c += 1;
                if c < points.len() && points[c].0 < first_from {
                    let mut step = 2usize;
                    while c + step < points.len() && points[c + step].0 < first_from {
                        c += step;
                        step <<= 1;
                    }
                    let hi = (c + step).min(points.len());
                    c += points[c..hi].partition_point(|p| p.0 < first_from);
                }
            }
            self.clobber_cursor[idx] = c;
            if c < points.len() && points[c].0 <= first_to {
                return false;
            }
            if cur.len() > 1 {
                let clobber_end = self.clobber_end[idx];
                let mut scan = c;
                for &(from, to) in &cur[1..] {
                    if from > clobber_end {
                        break;
                    }
                    if scan < points.len() && points[scan].0 < from {
                        scan += 1;
                        if scan < points.len() && points[scan].0 < from {
                            let mut step = 2usize;
                            while scan + step < points.len() && points[scan + step].0 < from {
                                scan += step;
                                step <<= 1;
                            }
                            let hi = (scan + step).min(points.len());
                            scan += points[scan..hi].partition_point(|p| p.0 < from);
                        }
                    }
                    if scan < points.len() && points[scan].0 <= to {
                        return false;
                    }
                }
            }
        }
        if self.union_end[idx] >= first_from {
            let list = self.union[idx].as_slice();
            let future = self.check_future;
            let mut c = self.union_cursor[idx];
            if c < list.len() && list[c].1 < first_from {
                c += 1;
                if c < list.len() && list[c].1 < first_from {
                    let mut step = 2usize;
                    while c + step < list.len() && list[c + step].1 < first_from {
                        c += step;
                        step <<= 1;
                    }
                    let hi = (c + step).min(list.len());
                    c += list[c..hi].partition_point(|e| e.1 < first_from);
                }
            }
            self.union_cursor[idx] = c;
            if c < list.len() && list[c].0 <= first_to && (future || list[c].0 <= self.now) {
                return false;
            }
            if cur.len() > 1 {
                let union_end = self.union_end[idx];
                let mut scan = c;
                for &(from, to) in &cur[1..] {
                    if from > union_end {
                        break;
                    }
                    if scan < list.len() && list[scan].1 < from {
                        scan += 1;
                        if scan < list.len() && list[scan].1 < from {
                            let mut step = 2usize;
                            while scan + step < list.len() && list[scan + step].1 < from {
                                scan += step;
                                step <<= 1;
                            }
                            let hi = (scan + step).min(list.len());
                            scan += list[scan..hi].partition_point(|e| e.1 < from);
                        }
                    }
                    if scan < list.len() && list[scan].0 <= to && (future || list[scan].0 <= self.now) {
                        return false;
                    }
                }
            }
        }
        if self.fixed_end[idx] >= first_from {
            let fixed = self.fixed[idx].as_slice();
            let mut c = self.fixed_cursor[idx];
            if c < fixed.len() && fixed[c].1 < first_from {
                c += 1;
                if c < fixed.len() && fixed[c].1 < first_from {
                    let mut step = 2usize;
                    while c + step < fixed.len() && fixed[c + step].1 < first_from {
                        c += step;
                        step <<= 1;
                    }
                    let hi = (c + step).min(fixed.len());
                    c += fixed[c..hi].partition_point(|e| e.1 < first_from);
                }
            }
            self.fixed_cursor[idx] = c;
            if c < fixed.len() && fixed[c].0 <= first_to {
                return false;
            }
            if cur.len() > 1 {
                let fixed_end = self.fixed_end[idx];
                let mut scan = c;
                for &(from, to) in &cur[1..] {
                    if from > fixed_end {
                        break;
                    }
                    if scan < fixed.len() && fixed[scan].1 < from {
                        scan += 1;
                        if scan < fixed.len() && fixed[scan].1 < from {
                            let mut step = 2usize;
                            while scan + step < fixed.len() && fixed[scan + step].1 < from {
                                scan += step;
                                step <<= 1;
                            }
                            let hi = (scan + step).min(fixed.len());
                            scan += fixed[scan..hi].partition_point(|e| e.1 < from);
                        }
                    }
                    if scan < fixed.len() && fixed[scan].0 <= to {
                        return false;
                    }
                }
            }
        }
        true
    }

    fn save_cost(&self, preg: PReg) -> Option<u64> {
        let mut cost = 0u64;
        let cur = self.current_slice();
        let lists: [&[(u32, u32)]; 2] = [
            self.clobber_points[preg.index()].as_slice(),
            if self.call_clobber_set.contains(preg) {
                self.call_clobbers.as_slice()
            } else {
                &[]
            },
        ];
        for points in lists {
            if points.last().is_none_or(|last| last.0 < cur[0].0) {
                continue;
            }
            for &(from, to) in cur {
                let mut at = points.partition_point(|point| point.0 < from);
                while at < points.len() && points[at].0 <= to {
                    let (position, inst) = points[at];
                    if position == from || position == to {
                        return None;
                    }
                    cost = cost.saturating_add(2 * self.loop_weight[self.inst_block[inst as usize] as usize]);
                    at += 1;
                }
            }
        }
        Some(cost)
    }

    fn cold_only_clobbers(&self, preg: PReg) -> bool {
        let mut found = false;
        let cur = self.current_slice();
        let lists: [&[(u32, u32)]; 2] = [
            self.clobber_points[preg.index()].as_slice(),
            if self.call_clobber_set.contains(preg) {
                self.call_clobbers.as_slice()
            } else {
                &[]
            },
        ];
        for points in lists {
            if points.last().is_none_or(|last| last.0 < cur[0].0) {
                continue;
            }
            for &(from, to) in cur {
                let mut at = points.partition_point(|point| point.0 < from);
                while at < points.len() && points[at].0 <= to {
                    let (position, inst) = points[at];
                    if position == from || position == to || !self.block_cold[self.inst_block[inst as usize] as usize] {
                        return false;
                    }
                    found = true;
                    at += 1;
                }
            }
        }
        found
    }

    fn record_saves(&mut self, vreg: u32, preg: PReg) {
        let len = if self.cur_is_tiny { 1 } else { self.cur_end - self.cur_start };
        let p_idx = preg.index();
        let is_call_clobbered = self.call_clobber_set.contains(preg);
        for offset in 0..len {
            let (from, to) = if self.cur_is_tiny {
                self.cur_tiny[0]
            } else {
                self.ranges[self.cur_start + offset]
            };
            if self.clobber_end[p_idx] >= from {
                let points = &self.clobber_points[p_idx];
                let mut at = points.partition_point(|point| point.0 < from);
                while at < points.len() && points[at].0 <= to {
                    self.call_saves.push((vreg, points[at].1));
                    at += 1;
                }
            }
            if is_call_clobbered {
                let mut at = self.call_clobbers.partition_point(|point| point.0 < from);
                while at < self.call_clobbers.len() && self.call_clobbers[at].0 <= to {
                    self.call_saves.push((vreg, self.call_clobbers[at].1));
                    at += 1;
                }
            }
        }
    }

    fn cheapest_eviction_with_saves(&mut self, class: RegClass, order: &[PReg], now: u32, own_uses: u64) -> Option<(u64, PReg, bool)> {
        let mut best: Option<(u64, PReg, bool)> = None;
        for &preg in order {
            if preg.class() != class || self.fixed_conflict(preg) {
                continue;
            }
            let clobbered = self.clobber_conflict(preg);
            let save_penalty = if clobbered {
                let Some(sc) = self.save_cost(preg) else {
                    continue;
                };
                if sc >= own_uses {
                    continue;
                }
                sc.saturating_mul(SPILL_WEIGHT_SCALE) / SPILL_SPAN_CAP
            } else {
                0
            };
            self.blockers(preg);
            let mut cost = save_penalty;
            let mut evictable = true;
            for &owner in &self.victims {
                if owner == OWNER_TINY || self.straddles(owner, now) {
                    evictable = false;
                    break;
                }
                cost = cost.saturating_add(self.weight[owner as usize]);
            }
            if evictable && best.is_none_or(|(lowest, _, _)| cost < lowest) {
                best = Some((cost, preg, clobbered));
            }
        }
        best
    }

    fn cheapest_eviction(&mut self, class: RegClass, order: &[PReg], now: u32) -> Option<(u64, PReg)> {
        let mut best: Option<(u64, PReg)> = None;
        for &preg in order {
            if preg.class() != class || self.fixed_conflict(preg) || self.clobber_conflict(preg) {
                continue;
            }
            self.blockers(preg);
            let mut cost = 0u64;
            let mut evictable = true;
            for &owner in &self.victims {
                if owner == OWNER_TINY || self.straddles(owner, now) {
                    evictable = false;
                    break;
                }
                cost = cost.saturating_add(self.weight[owner as usize]);
            }
            if evictable && best.is_none_or(|(lowest, _)| cost < lowest) {
                best = Some((cost, preg));
            }
        }
        best
    }

    fn evict<I: MachInst>(&mut self, func: &MachFunction<I>, out: &mut Allocation, preg: PReg, now: u32) {
        self.blockers(preg);
        let victims = std::mem::take(&mut self.victims);
        for &owner in &victims {
            assert!(owner != OWNER_TINY, "tiny intervals are never evicted");
            self.spill(func, out, owner, now);
        }
        self.victims = victims;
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
        if !self.regular.is_sorted() {
            self.regular.sort_unstable();
        }
        self.tiny.clear();
        if self.union.len() != PREG_COUNT {
            self.union = vec![Vec::new(); PREG_COUNT];
        }
        for preg in self.union_touched.iter() {
            self.union[preg.index()].clear();
        }
        self.union_end = [0; PREG_COUNT];
        self.union_cursor = [0; PREG_COUNT];
        self.fixed_cursor = [0; PREG_COUNT];
        self.clobber_cursor = [0; PREG_COUNT];
        self.call_clobber_cursor = 0;
        self.current_crosses_call = false;
        self.check_future = !nanorust_sim_core::armed(nanorust_sim_core::Canary::AllocatorIgnoresInactive);
        for class in REG_CLASSES {
            let mut set = PRegSet::EMPTY;
            for &preg in &env.order[class.index()] {
                set.insert(preg);
            }
            self.order_sets[class.index()] = set;
        }
        self.union_touched = PRegSet::EMPTY;
        self.now = 0;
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
                assert!(from >= self.now, "intervals are taken in start order");
                self.now = from;
                self.allocate_tiny(func, env, out, operand, from, to);
            } else {
                next_regular += 1;
                let (from, vreg) = regular_head.expect("regular head");
                assert!(from >= self.now, "intervals are taken in start order");
                self.now = from;
                self.allocate_regular(func, env, out, vreg, from);
            }
        }
    }

    fn hinted(&self, vreg: u32, class: RegClass, multi_block: bool) -> [Option<PReg>; 4] {
        let mut out = [None, None, None, None];
        let h = self.hints[vreg as usize];
        if h.preg != PREG_NONE {
            let preg = PReg::from_index(h.preg as usize);
            if preg.class() == class {
                out[0] = Some(preg);
            }
        }
        let entry_other = if multi_block { h.entry } else { VREG_NONE };
        for (slot, other) in [(1, h.param), (2, h.vreg), (3, entry_other)] {
            if other != VREG_NONE
                && let Home::Reg(preg) = self.homes[other as usize]
                && preg.class() == class
            {
                out[slot] = Some(preg);
            }
        }
        out
    }

    fn update_current_crosses_call(&mut self) {
        let cur = if self.cur_is_tiny {
            &self.cur_tiny[..]
        } else {
            &self.ranges[self.cur_start..self.cur_end]
        };
        let (first_from, first_to) = cur[0];
        let points = self.call_clobbers.as_slice();
        if points.last().is_none_or(|last| last.0 < first_from) {
            self.current_crosses_call = false;
            return;
        }
        let mut c = self.call_clobber_cursor;
        while c < points.len() && points[c].0 < first_from {
            c += 1;
        }
        self.call_clobber_cursor = c;
        if c < points.len() && points[c].0 <= first_to {
            self.current_crosses_call = true;
            return;
        }
        if cur.len() > 1 {
            let last_call = points[points.len() - 1].0;
            let mut scan = c;
            for &(from, to) in &cur[1..] {
                if from > last_call {
                    break;
                }
                if scan < points.len() && points[scan].0 < from {
                    scan += 1;
                    if scan < points.len() && points[scan].0 < from {
                        let mut step = 2usize;
                        while scan + step < points.len() && points[scan + step].0 < from {
                            scan += step;
                            step <<= 1;
                        }
                        let hi = (scan + step).min(points.len());
                        scan += points[scan..hi].partition_point(|p| p.0 < from);
                    }
                }
                if scan < points.len() && points[scan].0 <= to {
                    self.current_crosses_call = true;
                    return;
                }
            }
        }
        self.current_crosses_call = false;
    }

    fn allocate_regular<I: MachInst>(&mut self, func: &MachFunction<I>, env: &MachineEnv, out: &mut Allocation, vreg: u32, from: u32) {
        let to = self.end[vreg as usize];
        let class = func.vreg_classes[vreg as usize];
        let order = &env.order[class.index()];
        let order_set = self.order_sets[class.index()];
        let range = self.vreg_ranges(vreg);
        self.cur_start = range.start;
        self.cur_end = range.end;
        self.cur_is_tiny = false;
        self.update_current_crosses_call();
        let hints = self.hinted(vreg, class, func.blocks.len() > 1);
        for preg in hints.into_iter().flatten() {
            if order_set.contains(preg) && self.free_for(preg) {
                self.assign(vreg, preg, to);
                return;
            }
        }
        if self.any_cold_block && hints.iter().any(Option::is_some) {
            self.ensure_use_weight(func);
            let own_uses = self.use_weight[vreg as usize];
            if own_uses >= HOT_BASE_WEIGHT * 2 {
                for preg in hints.into_iter().flatten() {
                    if order_set.contains(preg)
                        && !self.union_conflict(preg)
                        && !self.fixed_conflict(preg)
                        && self.cold_only_clobbers(preg)
                        && let Some(cost) = self.save_cost(preg)
                        && cost < own_uses
                    {
                        self.record_saves(vreg, preg);
                        self.assign(vreg, preg, to);
                        return;
                    }
                }
            }
        }
        let partner = {
            let h = self.hints[vreg as usize];
            let p = h.param;
            let v = h.vreg;
            let pw = if p != VREG_NONE && self.homes[p as usize] == Home::Unassigned && self.start[p as usize] != POSITION_NONE {
                h.param_weight
            } else {
                0
            };
            let vw = if v != VREG_NONE && self.homes[v as usize] == Home::Unassigned && self.start[v as usize] != POSITION_NONE {
                h.vreg_weight
            } else {
                0
            };
            if pw >= vw && pw > 0 {
                Some(p)
            } else if vw > 0 {
                Some(v)
            } else {
                None
            }
        };
        let skip_clobbered = self.current_crosses_call;
        if let Some(partner) = partner {
            let partner_hot_call = self.vreg_crosses_any_call_cached(partner);
            let mut first_free: Option<PReg> = None;
            for &preg in order {
                if skip_clobbered && self.call_clobber_set.contains(preg) {
                    continue;
                }
                let partner_clobbered = partner_hot_call && self.call_clobber_set.contains(preg);
                if partner_clobbered && first_free.is_some() {
                    continue;
                }
                if self.free_for(preg) {
                    if first_free.is_none() {
                        first_free = Some(preg);
                    }
                    if !partner_clobbered && !self.vreg_union_conflict(partner, preg) && self.vreg_accepts_preg_no_calls(partner, preg) {
                        self.assign(vreg, preg, to);
                        return;
                    }
                }
            }
            if let Some(preg) = first_free {
                self.assign(vreg, preg, to);
                return;
            }
        } else {
            for &preg in order {
                if skip_clobbered && self.call_clobber_set.contains(preg) {
                    continue;
                }
                if self.free_for(preg) {
                    self.assign(vreg, preg, to);
                    return;
                }
            }
        }
        self.ensure_refs(func);
        let own_uses = self.use_weight[vreg as usize];
        let mut saved: Option<(u64, bool, PReg)> = None;
        for &preg in order {
            if self.union_conflict(preg) || self.fixed_conflict(preg) {
                continue;
            }
            if let Some(cost) = self.save_cost(preg) {
                let hinted = hints.contains(&Some(preg));
                if saved.is_none_or(|(lowest, was_hinted, _)| cost < lowest || (cost == lowest && hinted && !was_hinted)) {
                    saved = Some((cost, hinted, preg));
                }
            }
        }
        let own_weight = self.weight[vreg as usize];
        let saved_candidate = saved
            .filter(|&(cost, _, _)| cost < own_uses)
            .map(|(cost, _, preg)| (cost.saturating_mul(SPILL_WEIGHT_SCALE) / SPILL_SPAN_CAP, preg));
        let evict_candidate = self
            .cheapest_eviction_with_saves(class, order, from, own_uses)
            .filter(|&(cost, _, _)| cost < own_weight);
        match (saved_candidate, evict_candidate) {
            (Some((save_penalty, save_preg)), Some((evict_cost, _, _))) if save_penalty <= evict_cost => {
                self.record_saves(vreg, save_preg);
                self.assign(vreg, save_preg, to);
            }
            (Some((_, save_preg)), None) => {
                self.record_saves(vreg, save_preg);
                self.assign(vreg, save_preg, to);
            }
            (_, Some((_, preg, needs_save))) => {
                self.evict(func, out, preg, from);
                if needs_save {
                    self.record_saves(vreg, preg);
                }
                self.assign(vreg, preg, to);
            }
            (None, None) => self.spill(func, out, vreg, from),
        }
    }

    fn assign(&mut self, vreg: u32, preg: PReg, to: u32) {
        assert!(self.homes[vreg as usize] == Home::Unassigned);
        let _ = to;
        self.homes[vreg as usize] = Home::Reg(preg);
        let ranges = self.vreg_ranges(vreg);
        self.union_insert(preg, vreg, ranges);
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
        if let Some(preg) = held {
            self.last_tiny_preg[vreg as usize] = preg.index() as u8;
            let p_idx = preg.index();
            let list = &mut self.union[p_idx];
            let first_at = list.partition_point(|entry| entry.0 < self.start[vreg as usize]);
            let mut write = first_at;
            for read in first_at..list.len() {
                if list[read].2 != vreg {
                    list[write] = list[read];
                    write += 1;
                }
            }
            list.truncate(write);
            self.union_end[p_idx] = list.last().map_or(0, |entry| entry.1);
            if first_at < self.union_cursor[p_idx] {
                self.union_cursor[p_idx] = first_at;
            }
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
            let duplicate_use = kind == OperandKind::Use
                && out.edits.last().is_some_and(|prev| {
                    prev.inst == inst
                        && !prev.after
                        && prev.stage == EDIT_STAGE_OPERAND
                        && prev.from == Location::Slot(slot)
                        && prev.to == Location::Reg(preg)
                });
            if !duplicate_use {
                out.edits.push(Edit {
                    inst,
                    after: false,
                    stage: EDIT_STAGE_OPERAND,
                    class,
                    from: Location::Slot(slot),
                    to: Location::Reg(preg),
                });
            }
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
        let order_set = self.order_sets[class.index()];
        self.cur_tiny[0] = (from, to);
        self.cur_is_tiny = true;
        self.update_current_crosses_call();
        let inst = self.operand_inst[operand as usize];
        let kind = self.operands[operand as usize].kind;
        if kind == OperandKind::Use {
            let op_start = self.operand_starts[inst as usize] as usize;
            let op_end = self.operand_starts[inst as usize + 1] as usize;
            for op_idx in op_start..op_end {
                if op_idx == operand as usize {
                    continue;
                }
                let other = self.operands[op_idx];
                if other.reg == Reg::Virtual(vreg) && other.kind != OperandKind::Def {
                    let placed = self.operand_pregs[op_idx];
                    if placed != PREG_NONE {
                        self.operand_pregs[operand as usize] = placed;
                        return;
                    }
                }
            }
        }
        let mut chosen: Option<PReg> = None;
        if let Some((dst, src)) = func.insts[inst as usize].copy_regs() {
            let other = if dst == Reg::Virtual(vreg) {
                Some(src)
            } else if src == Reg::Virtual(vreg) {
                Some(dst)
            } else {
                None
            };
            let other_preg = match other {
                Some(Reg::Physical(p)) => Some(p),
                Some(Reg::Virtual(u)) => match self.homes[u.index()] {
                    Home::Reg(p) => Some(p),
                    Home::Spilled { .. } => {
                        let s = self.operand_starts[inst as usize] as usize;
                        let e = self.operand_starts[inst as usize + 1] as usize;
                        (s..e)
                            .find(|&i| {
                                i != operand as usize && self.operands[i].reg == Reg::Virtual(u) && self.operand_pregs[i] != PREG_NONE
                            })
                            .map(|i| PReg::from_index(self.operand_pregs[i] as usize))
                    }
                    Home::Unassigned => None,
                },
                None => None,
            };
            if let Some(preg) = other_preg
                && preg.class() == class
                && order_set.contains(preg)
                && self.free_for(preg)
            {
                chosen = Some(preg);
            }
        }
        let mut def_mask = PRegSet::EMPTY;
        if kind == OperandKind::Use {
            let op_start = self.operand_starts[inst as usize] as usize;
            let op_end = self.operand_starts[inst as usize + 1] as usize;
            for op_idx in op_start..op_end {
                let op = self.operands[op_idx];
                if op.kind == OperandKind::Use {
                    continue;
                }
                match op.reg {
                    Reg::Physical(p) => def_mask.insert(p),
                    Reg::Virtual(u) => match self.homes[u.index()] {
                        Home::Reg(p) => def_mask.insert(p),
                        Home::Spilled { .. } => {
                            let placed = self.operand_pregs[op_idx];
                            if placed != PREG_NONE {
                                def_mask.insert(PReg::from_index(placed as usize));
                            }
                        }
                        Home::Unassigned => {}
                    },
                }
            }
        }
        if chosen.is_none() && kind == OperandKind::Use {
            let last_p = self.last_tiny_preg[vreg.index()];
            if last_p != PREG_NONE {
                let preg = PReg::from_index(last_p as usize);
                if preg.class() == class && order_set.contains(preg) && self.free_for(preg) {
                    chosen = Some(preg);
                }
            }
        }
        if chosen.is_none() {
            let hint = self.hints[vreg.index()].preg;
            if hint != PREG_NONE {
                let preg = PReg::from_index(hint as usize);
                if preg.class() == class
                    && order_set.contains(preg)
                    && (kind != OperandKind::Use || !def_mask.contains(preg))
                    && self.free_for(preg)
                {
                    chosen = Some(preg);
                }
            }
        }
        if chosen.is_none() {
            let mut fallback: Option<PReg> = None;
            for &preg in order.iter().rev() {
                if !self.call_clobber_set.contains(preg) {
                    continue;
                }
                if self.free_for(preg) {
                    if kind != OperandKind::Use || !def_mask.contains(preg) {
                        chosen = Some(preg);
                        break;
                    }
                    if fallback.is_none() {
                        fallback = Some(preg);
                    }
                }
            }
            if chosen.is_none() {
                for &preg in order {
                    if self.call_clobber_set.contains(preg) {
                        continue;
                    }
                    if self.free_for(preg) {
                        if kind != OperandKind::Use || !def_mask.contains(preg) {
                            chosen = Some(preg);
                            break;
                        }
                        if fallback.is_none() {
                            fallback = Some(preg);
                        }
                    }
                }
            }
            if chosen.is_none() {
                chosen = fallback;
            }
        }
        if chosen.is_none() {
            let (_, preg) = self
                .cheapest_eviction(class, order, from)
                .expect("an instruction needs more registers of one class than exist");
            self.evict(func, out, preg, from);
            chosen = Some(preg);
        }
        let preg = chosen.expect("chosen");
        self.last_tiny_preg[vreg.index()] = if kind == OperandKind::Use && def_mask.contains(preg) {
            PREG_NONE
        } else {
            preg.index() as u8
        };
        self.union_insert(preg, OWNER_TINY, 0..1);
        self.place_tiny(out, operand, preg, slot, class);
    }

    fn save_around_clobbers<I: MachInst>(&mut self, func: &MachFunction<I>, out: &mut Allocation) {
        let mut slots = std::mem::take(&mut self.save_slots);
        let mut active = std::mem::take(&mut self.save_active);
        let mut call_slot_ends = std::mem::take(&mut self.save_slot_ends);
        slots.clear();
        active.clear();
        call_slot_ends.clear();
        for index in 0..self.call_saves.len() {
            let (vreg, _) = self.call_saves[index];
            if !matches!(self.homes[vreg as usize], Home::Reg(_)) {
                continue;
            }
            if !active.iter().any(|&(_, _, owner)| owner == vreg) {
                active.push((self.start[vreg as usize], self.end[vreg as usize], vreg));
            }
        }
        active.sort_unstable();
        for &(from, to, vreg) in &active {
            let class = func.vreg_classes[vreg as usize];
            let slot = if let Some(entry) = call_slot_ends.iter_mut().find(|entry| entry.0 == class && entry.1 < from) {
                entry.1 = to;
                entry.2
            } else if let Some((index, entry)) = self
                .slot_ends
                .iter_mut()
                .enumerate()
                .find(|(_, entry)| entry.0 == class && entry.1 < from)
            {
                entry.1 = POSITION_NONE;
                call_slot_ends.push((class, to, index as u32));
                index as u32
            } else {
                let slot = out.spill_slots;
                out.spill_slots += 1;
                self.slot_ends.push((class, POSITION_NONE));
                call_slot_ends.push((class, to, slot));
                slot
            };
            slots.push((vreg, slot));
        }
        for index in 0..self.call_saves.len() {
            let (vreg, inst) = self.call_saves[index];
            let Home::Reg(preg) = self.homes[vreg as usize] else {
                continue;
            };
            let slot = slots
                .iter()
                .find(|(owner, _)| *owner == vreg)
                .expect("call-saved vreg has a slot")
                .1;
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
        self.save_slots = slots;
        self.save_active = active;
        self.save_slot_ends = call_slot_ends;
    }

    fn finish_operands<I: MachInst>(&mut self, func: &MachFunction<I>, out: &mut Allocation) {
        let _ = func;
        out.operand_starts.clear();
        out.operand_starts.extend_from_slice(&self.operand_starts);
        out.operand_pregs.clear();
        out.operand_pregs.reserve(self.operands.len());
        let mut used_mask = out.used.0;
        for (index, operand) in self.operands.iter().enumerate() {
            let preg = match operand.reg {
                Reg::Physical(preg) => preg,
                Reg::Virtual(vreg) => match self.homes[vreg.index()] {
                    Home::Reg(preg) => {
                        assert!(!self.refs_built || self.operand_pregs[index] == PREG_NONE);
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
            used_mask |= 1u64 << preg.index();
            out.operand_pregs.push(preg);
        }
        out.used.0 = used_mask;
    }

    fn location(&self, vreg: u32) -> Location {
        match self.homes[vreg as usize] {
            Home::Reg(preg) => Location::Reg(preg),
            Home::Spilled { slot } => Location::Slot(slot),
            Home::Unassigned => unreachable!("edge values are allocated"),
        }
    }

    fn preg_free_at(&self, preg: PReg, from: u32, to: u32, target_entry: u32) -> bool {
        let fixed = &self.fixed[preg.index()];
        let at = fixed.partition_point(|range| range.1 < from);
        if at < fixed.len() && fixed[at].0 <= to {
            return false;
        }
        let target_at = fixed.partition_point(|range| range.1 < target_entry);
        if target_at < fixed.len() && fixed[target_at].0 <= target_entry {
            return false;
        }
        let list = &self.union[preg.index()];
        let uat = list.partition_point(|entry| entry.1 < from);
        !(uat < list.len() && list[uat].0 <= to)
    }

    fn free_edge_scratch(
        &self,
        class: RegClass,
        env: &MachineEnv,
        out: &Allocation,
        block: u32,
        target: u32,
        terminator: u32,
    ) -> Option<PReg> {
        let from = use_position(terminator, block);
        let to = self.block_end[block as usize];
        let target_entry = self.block_entry[target as usize];
        let term_pregs = out.inst_pregs(terminator);
        let usable = |preg: PReg| -> bool {
            !term_pregs.contains(&preg)
                && !self
                    .edge_pending
                    .iter()
                    .any(|item| item.from == Location::Reg(preg) || item.to == Location::Reg(preg))
                && self.preg_free_at(preg, from, to, target_entry)
        };
        let order = &env.order[class.index()];
        if let Some(&preg) = order.iter().find(|&&preg| out.used.contains(preg) && usable(preg)) {
            return Some(preg);
        }
        order.iter().copied().find(|&preg| usable(preg))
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
                let scratch = match env.scratch[class.index()] {
                    Some(preg) => Location::Reg(preg),
                    None => self
                        .free_edge_scratch(class, env, out, block_index as u32, edge.block, terminator)
                        .map_or(Location::Slot(out.spill_slots), Location::Reg),
                };
                resolve_parallel(&mut self.edge_pending, scratch, &mut self.edge_out);
                if let Location::Reg(preg) = scratch
                    && self.edge_out.iter().any(|item| item.from == scratch || item.to == scratch)
                {
                    out.used.insert(preg);
                } else if scratch == Location::Slot(out.spill_slots) && self.edge_out.iter().any(|item| item.to == scratch) {
                    out.spill_slots += 1;
                }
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
