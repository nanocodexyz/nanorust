use crate::function::{MachFunction, MachInst, Operand, OperandKind};
use crate::moves::{Location, Move, resolve_parallel_lazy};
use crate::reg::{PREG_COUNT, PReg, PRegSet, REG_CLASSES, Reg, RegClass, VReg};
use std::cell::RefCell;
use std::cmp::Reverse;
use std::collections::BinaryHeap;

pub const POSITION_NONE: u32 = u32::MAX;
const SLOT_HELD_NONE: u32 = u32::MAX;
pub const VREG_NONE: u32 = u32::MAX;
pub const REMAT_SLOT_BASE: u32 = 0x8000_0000;
const INST_NONE: u32 = u32::MAX;
pub const HOT_BASE_WEIGHT: u64 = 16;
pub const LOOP_DEPTH_WEIGHTED_MAX: u32 = 5;
pub const LOOP_USE_WEIGHT: u64 = 16;
pub const SPILL_WEIGHT_SCALE: u64 = 1 << 16;
const LOOP_SPAN_DENOM_CAP: u64 = 256;
const DYN_HINT_MAX_HOPS: u8 = 3;
const DYN_HINT_QUEUE_CAP: usize = 32;
const SCRATCH_POOL_MAX_BYTES: usize = 2 * 1024 * 1024;

#[inline(always)]
pub fn is_remat_slot(slot: u32) -> Option<u32> {
    if slot >= REMAT_SLOT_BASE {
        Some(slot & !REMAT_SLOT_BASE)
    } else {
        None
    }
}

#[inline(always)]
fn spill_span_denom(length: u64) -> u64 {
    length.saturating_add(SPILL_SPAN_BIAS).min(SPILL_SPAN_CAP)
}

#[inline(always)]
fn resize_dirty<T: Copy>(vec: &mut Vec<T>, len: usize, fill: T) {
    if vec.len() < len {
        vec.resize(len, fill);
    } else {
        vec.truncate(len);
    }
}

#[inline(always)]
fn advance_range_ge(slice: &[(u32, u32)], mut scan: usize, from: u32) -> usize {
    let len = slice.len();
    if scan < len && slice[scan].1 < from {
        scan += 1;
        if scan < len && slice[scan].1 < from {
            let mut step = 2usize;
            while scan + step < len && slice[scan + step].1 < from {
                scan += step;
                step <<= 1;
            }
            let hi = (scan + step).min(len);
            scan += slice[scan..hi].partition_point(|r| r.1 < from);
        }
    }
    scan
}

#[inline(always)]
fn advance_union_ge(slice: &[(u32, u32, u32)], mut scan: usize, from: u32) -> usize {
    let len = slice.len();
    if scan < len && slice[scan].1 < from {
        scan += 1;
        if scan < len && slice[scan].1 < from {
            let mut step = 2usize;
            while scan + step < len && slice[scan + step].1 < from {
                scan += step;
                step <<= 1;
            }
            let hi = (scan + step).min(len);
            scan += slice[scan..hi].partition_point(|r| r.1 < from);
        }
    }
    scan
}

#[inline(always)]
fn advance_point_ge(slice: &[(u32, u32)], mut scan: usize, from: u32) -> usize {
    let len = slice.len();
    if scan < len && slice[scan].0 < from {
        scan += 1;
        if scan < len && slice[scan].0 < from {
            let mut step = 2usize;
            while scan + step < len && slice[scan + step].0 < from {
                scan += step;
                step <<= 1;
            }
            let hi = (scan + step).min(len);
            scan += slice[scan..hi].partition_point(|p| p.0 < from);
        }
    }
    scan
}
pub const SPILL_SPAN_BIAS: u64 = 10;
pub const SPILL_SPAN_CAP: u64 = 65536;

pub const COLD_PROPAGATE_PASSES_MAX: usize = 8;
pub const HINT_PROPAGATE_PASSES: usize = 4;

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
    pub remat_defs: Vec<u32>,
    pub spill_slots: u32,
    pub used: PRegSet,
}

impl Allocation {
    #[inline]
    pub fn is_remat_dead(&self, inst: u32) -> bool {
        !self.remat_defs.is_empty() && self.remat_defs.binary_search(&inst).is_ok()
    }

    #[inline(always)]
    pub fn inst_pregs(&self, inst: u32) -> &[PReg] {
        let start = self.operand_starts[inst as usize] as usize;
        let end = self.operand_starts[inst as usize + 1] as usize;
        &self.operand_pregs[start..end]
    }

    #[inline]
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

const OWNER_TINY: u32 = u32::MAX - 1;
const PREG_NONE: u8 = u8::MAX;
const DEF_BLOCK_NONE: u32 = u32::MAX;
const DEF_BLOCK_MULTI: u32 = u32::MAX - 1;

#[derive(Clone, Copy)]
struct VRegTrack {
    home_block: u32,
    last_occur_idx: u32,
    defined_stamp: u32,
    exposed_stamp: u32,
    def_block: u32,
    multi_idx: u32,
}

impl VRegTrack {
    const EMPTY: VRegTrack = VRegTrack {
        home_block: u32::MAX,
        last_occur_idx: u32::MAX,
        defined_stamp: 0,
        exposed_stamp: 0,
        def_block: DEF_BLOCK_NONE,
        multi_idx: u32::MAX,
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

    #[inline(always)]
    fn is_empty(&self) -> bool {
        self.preg == PREG_NONE && self.vreg == VREG_NONE && self.param == VREG_NONE && self.entry == VREG_NONE
    }
}

#[derive(Clone, Copy)]
struct BlockInfo {
    loop_weight: u64,
    save_weight: u64,
    dfs_stamp: u32,
    loop_depth: u16,
    cold: bool,
    pad_safe: u8,
}

impl BlockInfo {
    const EMPTY: BlockInfo = BlockInfo {
        loop_weight: HOT_BASE_WEIGHT,
        save_weight: HOT_BASE_WEIGHT,
        dfs_stamp: 0,
        loop_depth: 0,
        cold: false,
        pad_safe: 0,
    };
}

const UNION_INLINE_CAP: usize = 8;
const SCRATCH_POOL_CAP_MAX: usize = 2;

struct UnionBuf {
    inline: [(u32, u32, u32); UNION_INLINE_CAP],
    len: u32,
    on_heap: bool,
    heap: Vec<(u32, u32, u32)>,
}

impl UnionBuf {
    const fn new() -> UnionBuf {
        UnionBuf {
            inline: [(0, 0, 0); UNION_INLINE_CAP],
            len: 0,
            on_heap: false,
            heap: Vec::new(),
        }
    }

    #[inline(always)]
    fn as_slice(&self) -> &[(u32, u32, u32)] {
        if self.on_heap {
            self.heap.as_slice()
        } else {
            &self.inline[..self.len as usize]
        }
    }

    #[inline(always)]
    fn clear(&mut self) {
        self.len = 0;
        self.on_heap = false;
        self.heap.clear();
    }

    #[inline(always)]
    fn spill_to_heap(&mut self, extra: usize) {
        if !self.on_heap {
            let cur = self.len as usize;
            self.heap.clear();
            let target = (cur + extra).max(UNION_INLINE_CAP * 2);
            if self.heap.capacity() < target {
                self.heap.reserve(target);
            }
            self.heap.extend_from_slice(&self.inline[..cur]);
            self.on_heap = true;
        }
    }

    #[inline(always)]
    fn reserve(&mut self, extra: usize) {
        if self.on_heap {
            self.heap.reserve(extra);
        } else if (self.len as usize) + extra > UNION_INLINE_CAP {
            self.spill_to_heap(extra);
        }
    }

    #[inline(always)]
    fn push(&mut self, item: (u32, u32, u32)) {
        if !self.on_heap && (self.len as usize) < UNION_INLINE_CAP {
            self.inline[self.len as usize] = item;
            self.len += 1;
        } else {
            self.spill_to_heap(1);
            self.heap.push(item);
        }
    }

    #[inline(always)]
    fn insert(&mut self, at: usize, item: (u32, u32, u32)) {
        if !self.on_heap && (self.len as usize) < UNION_INLINE_CAP {
            let cur = self.len as usize;
            self.inline.copy_within(at..cur, at + 1);
            self.inline[at] = item;
            self.len += 1;
        } else {
            self.spill_to_heap(1);
            self.heap.insert(at, item);
        }
    }

    #[inline(always)]
    fn drain_prefix(&mut self, n: usize) {
        if self.on_heap {
            self.heap.drain(..n);
        } else {
            let cur = self.len as usize;
            self.inline.copy_within(n..cur, 0);
            self.len = (cur - n) as u32;
        }
    }

    #[inline(always)]
    fn resize_zero(&mut self, new_len: usize) {
        if !self.on_heap && new_len <= UNION_INLINE_CAP {
            let cur = self.len as usize;
            if new_len > cur {
                self.inline[cur..new_len].fill((0, 0, 0));
            }
            self.len = new_len as u32;
        } else {
            let cur = if self.on_heap { self.heap.len() } else { self.len as usize };
            self.spill_to_heap(new_len.saturating_sub(cur));
            self.heap.resize(new_len, (0, 0, 0));
        }
    }

    #[inline(always)]
    fn truncate(&mut self, new_len: usize) {
        if self.on_heap {
            self.heap.truncate(new_len);
        } else if new_len < self.len as usize {
            self.len = new_len as u32;
        }
    }
}

impl std::ops::Deref for UnionBuf {
    type Target = [(u32, u32, u32)];

    #[inline(always)]
    fn deref(&self) -> &[(u32, u32, u32)] {
        self.as_slice()
    }
}

impl std::ops::DerefMut for UnionBuf {
    #[inline(always)]
    fn deref_mut(&mut self) -> &mut [(u32, u32, u32)] {
        if self.on_heap {
            self.heap.as_mut_slice()
        } else {
            &mut self.inline[..self.len as usize]
        }
    }
}

#[inline(always)]
fn ensure_cap<T>(v: &mut Vec<T>, need: usize, floor: usize) {
    if v.capacity() < need {
        let target = need.max(floor);
        v.reserve(target - v.len());
    }
}

pub struct RegallocScratch {
    operands: Vec<Operand>,
    operand_inst: Vec<u32>,
    operand_starts: Vec<u32>,
    operand_pregs: Vec<u8>,
    physical: Vec<(u32, u32)>,
    clobber_insts: Vec<(u32, PRegSet)>,
    copy_insts: Vec<(Reg, Reg, u32)>,
    multi_vregs: Vec<u32>,
    multi_range_vregs: Vec<u32>,
    hint_dirty: Vec<u32>,
    primed: bool,
    multi_block: bool,
    preds_built: bool,
    all_single_range: bool,
    has_hints: bool,
    has_any_remat: bool,
    has_loop_depths: bool,
    inst_block: Vec<u32>,
    block_pos: Vec<(u32, u32)>,
    block_marks: Vec<[u32; 4]>,
    block_info: Vec<BlockInfo>,
    preds_start: Vec<u32>,
    preds: Vec<u32>,
    has_backward_edge: bool,
    span: Vec<(u32, u32)>,
    track: Vec<VRegTrack>,
    exposed: Vec<(u32, u32)>,
    any_multi_def: bool,
    def_blocks: Vec<(u32, u32)>,
    group_start: Vec<u32>,
    group: Vec<u32>,
    def_group_start: Vec<u32>,
    def_group: Vec<u32>,
    liveness_stamp: u32,
    vreg_live_in: Vec<u32>,
    worklist: Vec<u32>,
    bit_slab: Vec<u64>,
    chunk_closed: Vec<(u8, u32, u32)>,
    chunk_midx: Vec<u32>,
    save_runs: Vec<(u32, u32, u32, u32, u32)>,
    save_sub_runs: Vec<u32>,
    refs_start: Vec<u32>,
    refs: Vec<u32>,
    vreg_has_mod: Vec<u8>,
    refs_built: bool,
    weights_built: bool,
    hint_gen: Vec<u32>,
    hint_epoch: u32,
    preg_vregs_built: bool,
    preg_vregs_start: [u32; PREG_COUNT + 1],
    preg_vregs: Vec<(u32, u32, u32)>,
    fixed_raw: Vec<(u8, u32, u32, u32, u32)>,
    fixed_data: Vec<(u32, u32)>,
    fixed_meta: Vec<(u32, u32)>,
    fixed_span: [(u32, u32); PREG_COUNT],
    clobber_raw: Vec<(u8, u32, u32)>,
    clobber_data: Vec<(u32, u32)>,
    clobber_span: [(u32, u32); PREG_COUNT],
    call_clobber_set: PRegSet,
    call_clobbers: Vec<(u32, u32)>,
    invoke_pads: Vec<(u32, u32, u32)>,
    pad_safe_built: bool,
    non_uniform_pad: bool,
    vreg_reload_pads: Vec<u32>,
    vreg_dedicated_slots: Vec<(u32, u32)>,
    edit_sort_keys: Vec<(u64, u32)>,
    edit_sort_buf: Vec<Edit>,
    call_clobber_end: u32,
    call_clobber_cursor: usize,
    next_call_pos: u32,
    current_crosses_call: bool,
    vreg_hot_call: Vec<u8>,
    vreg_hot_call_dirty: Vec<u32>,
    any_cold_block: bool,
    uniform_weights: bool,
    use_weight_built: bool,
    last_tiny_preg: Vec<u8>,
    check_future: bool,
    order_sets: [PRegSet; REG_CLASSES.len()],
    allocatable_mask: u64,
    cached_order: [[PReg; PREG_COUNT]; REG_CLASSES.len()],
    cached_order_len: [usize; REG_CLASSES.len()],
    saved_order: [[PReg; PREG_COUNT]; REG_CLASSES.len()],
    saved_order_len: [usize; REG_CLASSES.len()],
    saved_order_clobbers: PRegSet,
    saved_order_sets: [PRegSet; REG_CLASSES.len()],
    call_saves: Vec<(u32, u32, u32)>,
    use_weight: Vec<u64>,
    fixed_open: [(u32, u32); PREG_COUNT],
    fixed_open_inst: [(u32, u32); PREG_COUNT],
    hints: Vec<VRegHint>,
    avoid_vreg: Vec<u32>,
    avoid_dirty: Vec<u32>,
    has_avoid_hints: bool,
    dyn_hint: Vec<(u8, u32)>,
    dyn_hint_dirty: Vec<u32>,
    hint_reserve_vreg: [u32; PREG_COUNT],
    hint_reserve_from: [u32; PREG_COUNT],
    hint_reserve_to: [u32; PREG_COUNT],
    hint_reserve_mask: u64,
    copy_edges: Vec<(u32, u32, u32)>,
    copy_adj_start: Vec<u32>,
    copy_adj: Vec<(u32, u32)>,
    has_copy_adj: bool,
    dfs_epoch: u32,
    dfs_stack: Vec<(u32, usize)>,
    back_edges: Vec<(u32, u32)>,
    loop_stamp: u32,
    loop_queue: Vec<u32>,
    homes: Vec<Home>,
    regular: Vec<(u32, u32)>,
    tiny: BinaryHeap<Reverse<(u32, u32, u32)>>,
    union: [UnionBuf; PREG_COUNT],
    union_touched: PRegSet,
    active_end: [u32; PREG_COUNT],
    active_owner: [u32; PREG_COUNT],
    next_busy_from: [u32; PREG_COUNT],
    union_end: [u32; PREG_COUNT],
    fixed_end: [u32; PREG_COUNT],
    clobber_end: [u32; PREG_COUNT],
    union_cursor: [u32; PREG_COUNT],
    fixed_cursor: [u32; PREG_COUNT],
    clobber_cursor: [u32; PREG_COUNT],
    fixed_touched: PRegSet,
    clobber_touched: PRegSet,
    now: u32,
    victims: Vec<u32>,
    best_victims: Vec<u32>,
    occurrences: Vec<(u32, u32, u32, u32)>,
    occurrence_start: Vec<u32>,
    occurrence_list: Vec<(u32, u32, u32)>,
    ranges: Vec<(u32, u32)>,
    range_span: Vec<(u32, u32)>,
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
    slot_ends: Vec<(RegClass, u32)>,
    slot_extra_ivs: Vec<(u32, u32, u32)>,
    remat_def: Vec<u32>,
    remat_dirty: Vec<u32>,
    vreg_max_depth: Vec<u8>,
    edge_pending: Vec<Move>,
    edge_remat_stamp: Vec<u32>,
    edge_remat_epoch: u32,
    weight: Vec<u64>,
    edge_out: Vec<Move>,
    compact_used: Vec<u8>,
    compact_raw: Vec<(u32, u32, u32)>,
    compact_slot_ivs: Vec<(u32, u32)>,
    compact_slot_span: Vec<(u32, u32)>,
    compact_order: Vec<(u32, u32, u32)>,
    compact_remap: Vec<u32>,
    compact_color_class: Vec<RegClass>,
    compact_color_ivs: Vec<(u32, u32)>,
    compact_color_span: Vec<(u32, u32)>,
    compact_merge_buf: Vec<(u32, u32)>,
}

impl Default for RegallocScratch {
    fn default() -> RegallocScratch {
        RegallocScratch {
            operands: Vec::new(),
            operand_inst: Vec::new(),
            operand_starts: Vec::new(),
            operand_pregs: Vec::new(),
            physical: Vec::new(),
            clobber_insts: Vec::new(),
            copy_insts: Vec::new(),
            multi_vregs: Vec::new(),
            multi_range_vregs: Vec::new(),
            hint_dirty: Vec::new(),
            primed: false,
            multi_block: false,
            preds_built: false,
            all_single_range: true,
            has_hints: false,
            has_any_remat: false,
            has_loop_depths: false,
            inst_block: Vec::new(),
            block_pos: Vec::new(),
            block_marks: Vec::new(),
            block_info: Vec::new(),
            preds_start: Vec::new(),
            preds: Vec::new(),
            has_backward_edge: false,
            span: Vec::new(),
            track: Vec::new(),
            exposed: Vec::new(),
            any_multi_def: false,
            def_blocks: Vec::new(),
            group_start: Vec::new(),
            group: Vec::new(),
            def_group_start: Vec::new(),
            def_group: Vec::new(),
            liveness_stamp: 0,
            vreg_live_in: Vec::new(),
            worklist: Vec::new(),
            bit_slab: Vec::new(),
            chunk_closed: Vec::new(),
            chunk_midx: Vec::new(),
            save_runs: Vec::new(),
            save_sub_runs: Vec::new(),
            refs_start: Vec::new(),
            refs: Vec::new(),
            vreg_has_mod: Vec::new(),
            refs_built: false,
            weights_built: false,
            hint_gen: Vec::new(),
            hint_epoch: 0,
            preg_vregs_built: false,
            preg_vregs_start: [0; PREG_COUNT + 1],
            preg_vregs: Vec::new(),
            fixed_raw: Vec::new(),
            fixed_data: Vec::new(),
            fixed_meta: Vec::new(),
            fixed_span: [(0, 0); PREG_COUNT],
            clobber_raw: Vec::new(),
            clobber_data: Vec::new(),
            clobber_span: [(0, 0); PREG_COUNT],
            call_clobber_set: PRegSet::EMPTY,
            call_clobbers: Vec::new(),
            invoke_pads: Vec::new(),
            pad_safe_built: false,
            non_uniform_pad: false,
            vreg_reload_pads: Vec::new(),
            vreg_dedicated_slots: Vec::new(),
            edit_sort_keys: Vec::new(),
            edit_sort_buf: Vec::new(),
            call_clobber_end: 0,
            call_clobber_cursor: 0,
            next_call_pos: u32::MAX,
            current_crosses_call: false,
            vreg_hot_call: Vec::new(),
            vreg_hot_call_dirty: Vec::new(),
            any_cold_block: false,
            uniform_weights: true,
            use_weight_built: false,
            last_tiny_preg: Vec::new(),
            check_future: true,
            order_sets: [PRegSet::EMPTY; REG_CLASSES.len()],
            allocatable_mask: 0,
            cached_order: [[PReg::from_index(0); PREG_COUNT]; REG_CLASSES.len()],
            cached_order_len: [0; REG_CLASSES.len()],
            saved_order: [[PReg::from_index(0); PREG_COUNT]; REG_CLASSES.len()],
            saved_order_len: [0; REG_CLASSES.len()],
            saved_order_clobbers: PRegSet::EMPTY,
            saved_order_sets: [PRegSet::EMPTY; REG_CLASSES.len()],
            call_saves: Vec::new(),
            use_weight: Vec::new(),
            fixed_open: [(POSITION_NONE, 0); PREG_COUNT],
            fixed_open_inst: [(INST_NONE, INST_NONE); PREG_COUNT],
            hints: Vec::new(),
            avoid_vreg: Vec::new(),
            avoid_dirty: Vec::new(),
            has_avoid_hints: false,
            dyn_hint: Vec::new(),
            dyn_hint_dirty: Vec::new(),
            hint_reserve_vreg: [VREG_NONE; PREG_COUNT],
            hint_reserve_from: [POSITION_NONE; PREG_COUNT],
            hint_reserve_to: [0; PREG_COUNT],
            hint_reserve_mask: 0,
            copy_edges: Vec::new(),
            copy_adj_start: Vec::new(),
            copy_adj: Vec::new(),
            has_copy_adj: false,

            dfs_epoch: 0,
            dfs_stack: Vec::new(),
            back_edges: Vec::new(),
            loop_stamp: 0,
            loop_queue: Vec::new(),
            homes: Vec::new(),
            regular: Vec::new(),
            tiny: BinaryHeap::new(),
            union: [const { UnionBuf::new() }; PREG_COUNT],
            union_touched: PRegSet::EMPTY,
            active_end: [0; PREG_COUNT],
            active_owner: [VREG_NONE; PREG_COUNT],
            next_busy_from: [u32::MAX; PREG_COUNT],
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
            best_victims: Vec::new(),
            occurrences: Vec::new(),
            occurrence_start: Vec::new(),
            occurrence_list: Vec::new(),
            ranges: Vec::new(),
            range_span: Vec::new(),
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
            slot_ends: Vec::new(),
            slot_extra_ivs: Vec::new(),
            remat_def: Vec::new(),
            remat_dirty: Vec::new(),
            vreg_max_depth: Vec::new(),
            edge_pending: Vec::new(),
            edge_remat_stamp: Vec::new(),
            edge_remat_epoch: 0,
            weight: Vec::new(),
            edge_out: Vec::new(),
            compact_used: Vec::new(),
            compact_raw: Vec::new(),
            compact_slot_ivs: Vec::new(),
            compact_slot_span: Vec::new(),
            compact_order: Vec::new(),
            compact_remap: Vec::new(),
            compact_color_class: Vec::new(),
            compact_color_ivs: Vec::new(),
            compact_color_span: Vec::new(),
            compact_merge_buf: Vec::new(),
        }
    }
}

impl RegallocScratch {
    pub fn new() -> RegallocScratch {
        RegallocScratch::default()
    }

    fn approx_bytes(&self) -> usize {
        self.operands.capacity() * std::mem::size_of::<Operand>()
            + self.span.capacity() * std::mem::size_of::<(u32, u32)>()
            + self.homes.capacity() * std::mem::size_of::<Home>()
            + self.track.capacity() * std::mem::size_of::<VRegTrack>()
            + self.hints.capacity() * std::mem::size_of::<VRegHint>()
            + self.block_info.capacity() * std::mem::size_of::<BlockInfo>()
            + self.bit_slab.capacity() * std::mem::size_of::<u64>()
            + self.ranges.capacity() * std::mem::size_of::<(u32, u32)>()
            + self.fixed_data.capacity() * std::mem::size_of::<(u32, u32)>()
            + self.clobber_data.capacity() * std::mem::size_of::<(u32, u32)>()
    }
}

thread_local! {
    #[allow(clippy::vec_box)]
    static REGALLOC_SCRATCH_POOL: RefCell<Vec<Box<RegallocScratch>>> = const { RefCell::new(Vec::new()) };
}

pub struct Allocator {
    scratch: Option<Box<RegallocScratch>>,
}

impl Default for Allocator {
    fn default() -> Allocator {
        Allocator::new()
    }
}

impl Drop for Allocator {
    fn drop(&mut self) {
        if let Some(scratch) = self.scratch.take()
            && scratch.approx_bytes() <= SCRATCH_POOL_MAX_BYTES
        {
            let _ = REGALLOC_SCRATCH_POOL.try_with(|cell| {
                if let Ok(mut pool) = cell.try_borrow_mut() {
                    if pool.len() < SCRATCH_POOL_CAP_MAX {
                        pool.push(scratch);
                    } else if let Some(min_pos) = pool
                        .iter()
                        .enumerate()
                        .min_by_key(|(_, item)| item.approx_bytes())
                        .map(|(idx, _)| idx)
                        && scratch.approx_bytes() > pool[min_pos].approx_bytes()
                    {
                        pool[min_pos] = scratch;
                    }
                }
            });
        }
    }
}

impl Allocator {
    pub fn new() -> Allocator {
        let scratch = REGALLOC_SCRATCH_POOL
            .try_with(|cell| cell.try_borrow_mut().ok().and_then(|mut pool| pool.pop()))
            .ok()
            .flatten()
            .unwrap_or_else(|| Box::new(RegallocScratch::new()));
        Allocator { scratch: Some(scratch) }
    }

    pub fn interval(&self, vreg: crate::reg::VReg) -> (u32, u32) {
        self.scratch.as_ref().expect("regalloc scratch present").interval(vreg)
    }

    pub fn allocate<I: MachInst>(&mut self, func: &MachFunction<I>, env: &MachineEnv, out: &mut Allocation) {
        self.scratch.as_mut().expect("regalloc scratch present").allocate(func, env, out);
    }

    pub fn allocate_with_scratch<I: MachInst>(
        func: &MachFunction<I>,
        env: &MachineEnv,
        out: &mut Allocation,
        scratch: &mut RegallocScratch,
    ) {
        scratch.allocate(func, env, out);
    }
}

#[inline(always)]
fn use_position(inst: u32, block: u32) -> u32 {
    2 * (inst + block + 1)
}

#[inline(always)]
fn reset<T: Clone>(vector: &mut Vec<T>, len: usize, value: T) {
    vector.clear();
    vector.resize(len, value);
}

fn group_by_first(pairs: &[(u32, u32)], key_count: usize, starts: &mut Vec<u32>, values: &mut Vec<u32>, cursor: &mut Vec<u32>) {
    reset(starts, key_count + 1, 0);
    for &(key, _) in pairs {
        starts[key as usize + 1] += 1;
    }
    for index in 0..key_count {
        starts[index + 1] += starts[index];
    }
    resize_dirty(values, starts[key_count] as usize, 0);
    cursor.clear();
    cursor.extend_from_slice(&starts[..key_count]);
    for &(key, value) in pairs {
        let at = &mut cursor[key as usize];
        values[*at as usize] = value;
        *at += 1;
    }
}

impl RegallocScratch {
    #[inline(always)]
    fn inst_block_of(&self, inst: u32) -> u32 {
        if self.multi_block { self.inst_block[inst as usize] } else { 0 }
    }

    #[inline(always)]
    fn block_weight(&self, block: usize) -> u64 {
        if self.uniform_weights {
            HOT_BASE_WEIGHT
        } else {
            self.block_info[block].loop_weight
        }
    }

    #[inline(always)]
    fn block_save_weight(&self, block: usize) -> u64 {
        if self.uniform_weights {
            HOT_BASE_WEIGHT
        } else {
            self.block_info[block].save_weight
        }
    }

    #[inline(always)]
    fn is_inst_cold(&self, inst: u32) -> bool {
        self.any_cold_block && self.block_info[self.inst_block_of(inst) as usize].cold
    }

    #[inline(always)]
    fn fixed_slice(&self, idx: usize) -> &[(u32, u32)] {
        let (s, e) = self.fixed_span[idx];
        &self.fixed_data[s as usize..e as usize]
    }

    #[inline(always)]
    fn clobber_slice(&self, idx: usize) -> &[(u32, u32)] {
        let (s, e) = self.clobber_span[idx];
        &self.clobber_data[s as usize..e as usize]
    }

    #[inline(always)]
    fn current_slice(&self) -> &[(u32, u32)] {
        if self.cur_is_tiny || self.all_single_range {
            &self.cur_tiny
        } else {
            &self.ranges[self.cur_start..self.cur_end]
        }
    }

    pub fn interval(&self, vreg: crate::reg::VReg) -> (u32, u32) {
        self.span[vreg.index()]
    }

    #[cold]
    #[inline(never)]
    fn prime(&mut self) {
        self.primed = true;
        ensure_cap(&mut self.operands, 256, 256);
        ensure_cap(&mut self.operand_starts, 128, 128);
        ensure_cap(&mut self.physical, 32, 32);
        ensure_cap(&mut self.clobber_insts, 16, 16);
        ensure_cap(&mut self.copy_insts, 64, 64);
        ensure_cap(&mut self.multi_vregs, 64, 64);
        ensure_cap(&mut self.multi_range_vregs, 32, 32);
        ensure_cap(&mut self.hint_dirty, 64, 64);
        ensure_cap(&mut self.inst_block, 128, 128);
        ensure_cap(&mut self.block_pos, 32, 32);
        ensure_cap(&mut self.block_marks, 32, 32);
        ensure_cap(&mut self.block_info, 32, 32);
        ensure_cap(&mut self.preds_start, 32, 32);
        ensure_cap(&mut self.preds, 64, 64);
        ensure_cap(&mut self.span, 128, 128);
        ensure_cap(&mut self.track, 128, 128);
        ensure_cap(&mut self.exposed, 64, 64);
        ensure_cap(&mut self.group_start, 64, 64);
        ensure_cap(&mut self.group, 64, 64);
        ensure_cap(&mut self.vreg_live_in, 32, 32);
        ensure_cap(&mut self.worklist, 32, 32);
        ensure_cap(&mut self.bit_slab, 256, 256);
        ensure_cap(&mut self.chunk_closed, 64, 64);
        ensure_cap(&mut self.chunk_midx, 64, 64);
        ensure_cap(&mut self.hint_gen, 128, 128);
        ensure_cap(&mut self.fixed_raw, 32, 32);
        ensure_cap(&mut self.fixed_data, 32, 32);
        ensure_cap(&mut self.call_clobbers, 16, 16);
        ensure_cap(&mut self.hints, 128, 128);
        ensure_cap(&mut self.dyn_hint, 128, 128);
        ensure_cap(&mut self.dyn_hint_dirty, 64, 64);
        ensure_cap(&mut self.copy_edges, 64, 64);
        ensure_cap(&mut self.dfs_stack, 32, 32);
        ensure_cap(&mut self.back_edges, 16, 16);
        ensure_cap(&mut self.loop_queue, 32, 32);
        ensure_cap(&mut self.homes, 128, 128);
        ensure_cap(&mut self.regular, 128, 128);
        ensure_cap(&mut self.occurrences, 64, 64);
        ensure_cap(&mut self.occurrence_start, 64, 64);
        ensure_cap(&mut self.occurrence_list, 64, 64);
        ensure_cap(&mut self.ranges, 64, 64);
        ensure_cap(&mut self.range_span, 128, 128);
        ensure_cap(&mut self.cursor, 64, 64);
        ensure_cap(&mut self.pairs, 64, 64);
        ensure_cap(&mut self.remat_def, 128, 128);
        ensure_cap(&mut self.remat_dirty, 32, 32);
        ensure_cap(&mut self.edge_pending, 16, 16);
        ensure_cap(&mut self.edge_out, 16, 16);
    }

    pub fn allocate<I: MachInst>(&mut self, func: &MachFunction<I>, env: &MachineEnv, out: &mut Allocation) {
        if !self.primed {
            self.prime();
        }
        assert!(func.vreg_classes.len() < OWNER_TINY as usize);
        #[cfg(debug_assertions)]
        func.verify_edges_with(&mut self.verify_targets, &mut self.verify_successors);
        for class in REG_CLASSES {
            let ci = class.index();
            let order: &[PReg] = &env.order[ci];
            let len = order.len();
            if self.cached_order_len[ci] != len || &self.cached_order[ci][..len] != order {
                let mut set = PRegSet::EMPTY;
                for (i, &preg) in order.iter().enumerate() {
                    assert!(preg.class() == class);
                    set.insert(preg);
                    self.cached_order[ci][i] = preg;
                }
                self.cached_order_len[ci] = len;
                self.order_sets[ci] = set;
            }
            if let Some(scratch) = env.scratch[ci] {
                assert!(!self.order_sets[ci].contains(scratch));
            }
        }
        self.allocatable_mask = self.order_sets[0].0 | self.order_sets[1].0;
        out.edits.clear();
        out.remat_defs.clear();
        out.spill_slots = 0;
        out.used = PRegSet::EMPTY;
        self.slot_extra_ivs.clear();
        self.refs_built = false;
        self.weights_built = false;
        self.use_weight_built = false;
        self.preds_built = false;
        self.preg_vregs_built = false;
        self.multi_block = func.blocks.len() > 1;
        if !self.multi_block && func.vreg_classes.is_empty() {
            self.allocate_no_vregs(func, out);
            return;
        }
        self.collect(func, out);
        if self.multi_block {
            self.liveness_and_ranges(func);
        } else {
            self.all_single_range = true;
        }
        self.build_fixed(func, out);
        if (!self.multi_block || (self.all_single_range && !self.has_backward_edge)) && self.try_allocate_single_block(func, env, out) {
            return;
        }
        if self.multi_block {
            self.build_weights(func);
        } else {
            self.uniform_weights = true;
            self.any_cold_block = false;
            self.use_weight_built = false;
            if self.block_info.is_empty() {
                self.block_info.push(BlockInfo::EMPTY);
            }
            self.block_info[0].loop_weight = HOT_BASE_WEIGHT;
            self.block_info[0].cold = false;
            self.has_loop_depths = false;
            if !self.call_clobbers.is_empty() {
                let vreg_count = func.vreg_classes.len();
                if self.vreg_hot_call.len() < vreg_count {
                    self.vreg_hot_call.resize(vreg_count, 0);
                }
                for &v in &self.vreg_hot_call_dirty {
                    self.vreg_hot_call[v as usize] = 0;
                }
                self.vreg_hot_call_dirty.clear();
            }
        }
        self.build_hints(func);
        self.scan(func, env, out);
        self.finish_operands(func, out);
        if !self.call_saves.is_empty() {
            self.save_around_clobbers(func, out);
        }
        std::mem::swap(&mut out.operand_starts, &mut self.operand_starts);
        if self.multi_block && !func.edge_args.is_empty() {
            if out.spill_slots > 1 {
                self.coalesce_edge_spill_slots(func, out);
            }
            self.edge_moves(func, env, out);
        }
        if !out.remat_defs.is_empty() {
            out.remat_defs.sort_unstable();
            out.remat_defs.dedup();
        }
        if out.spill_slots > 1 {
            self.compact_spill_slots(func, out);
        }
        if out.edits.len() > 1 && !out.edits.is_sorted_by_key(|edit| (edit.inst, edit.after, edit.stage)) {
            self.sort_edits(&mut out.edits);
        }
        if out.spill_slots != 0 {
            self.elide_redundant_reloads(func, out);
        }

        if !out.edits.is_empty() {
            let mut used_mask = out.used.0;
            for edit in &out.edits {
                if let Location::Reg(preg) = edit.from {
                    used_mask |= 1u64 << preg.index();
                }
                if let Location::Reg(preg) = edit.to {
                    used_mask |= 1u64 << preg.index();
                }
            }
            out.used.0 = used_mask;
        }
    }

    fn allocate_no_vregs<I: MachInst>(&mut self, func: &MachFunction<I>, out: &mut Allocation) {
        let inst_count = func.insts.len();
        self.operands.clear();
        out.operand_pregs.clear();
        out.operand_starts.clear();
        out.operand_starts.reserve(inst_count + 1);
        let mut used_mask = 0u64;
        if let Some(block) = func.blocks.first() {
            let start_inst = block.insts_start as usize;
            let end_inst = block.insts_end as usize;
            for machine in &func.insts[start_inst..end_inst] {
                let before = self.operands.len();
                out.operand_starts.push(out.operand_pregs.len() as u32);
                machine.collect_operands(&mut self.operands);
                used_mask |= machine.clobbers().0;
                for &operand in &self.operands[before..] {
                    match operand.reg {
                        Reg::Physical(preg) => {
                            used_mask |= 1u64 << preg.index();
                            out.operand_pregs.push(preg);
                        }
                        Reg::Virtual(_) => panic!("operand names a missing vreg"),
                    }
                }
            }
        }
        out.operand_starts.push(out.operand_pregs.len() as u32);
        out.used.0 = used_mask;
    }

    fn clear_dyn_hints(&mut self) {
        for &dirty in &self.dyn_hint_dirty {
            self.dyn_hint[dirty as usize] = (PREG_NONE, 0);
        }
        self.dyn_hint_dirty.clear();
    }

    fn try_allocate_single_block<I: MachInst>(&mut self, func: &MachFunction<I>, env: &MachineEnv, out: &mut Allocation) -> bool {
        if !self.clobber_touched.is_empty()
            || nanorust_sim_core::armed(nanorust_sim_core::Canary::AllocatorIgnoresClobbers)
            || nanorust_sim_core::armed(nanorust_sim_core::Canary::AllocatorBackEdgeLiveness)
            || nanorust_sim_core::armed(nanorust_sim_core::Canary::AllocatorIgnoresInactive)
            || nanorust_sim_core::armed(nanorust_sim_core::Canary::AllocatorSkipsClobberRestore)
        {
            return false;
        }
        let vreg_count = func.vreg_classes.len();
        ensure_cap(&mut self.homes, vreg_count, 128);
        reset(&mut self.homes, vreg_count, Home::Unassigned);
        let has_edge_args = self.multi_block && !func.edge_args.is_empty();
        let has_cold = self.multi_block && !func.cold.is_empty();
        let has_copies = !self.copy_insts.is_empty() || has_edge_args;
        if has_copies {
            if self.dyn_hint.len() < vreg_count {
                self.dyn_hint.resize(vreg_count, (PREG_NONE, 0));
            }
            self.clear_dyn_hints();
            if self.hints.len() < vreg_count {
                self.hints.resize(vreg_count, VRegHint::EMPTY);
            }
            for &v in &self.hint_dirty {
                self.hints[v as usize] = VRegHint::EMPTY;
            }
            self.hint_dirty.clear();
            let allocatable = self.allocatable_mask;
            let mut any_preg = false;
            let mut any_vv = false;
            for &(dst, src, _) in &self.copy_insts {
                match (dst, src) {
                    (Reg::Virtual(dst), Reg::Physical(src)) => {
                        if (allocatable & (1u64 << src.index())) == 0 {
                            continue;
                        }
                        let d = dst.index();
                        let h = &mut self.hints[d];
                        let was_empty = h.is_empty();
                        if h.preg == PREG_NONE {
                            h.preg = src.index() as u8;
                            h.preg_weight = HOT_BASE_WEIGHT as u32;
                            any_preg = true;
                            if was_empty {
                                self.hint_dirty.push(dst.0);
                            }
                        } else if self.dyn_hint[d].0 == PREG_NONE && h.preg != src.index() as u8 {
                            self.dyn_hint[d].0 = src.index() as u8;
                            self.dyn_hint_dirty.push(dst.0);
                        }
                    }
                    (Reg::Physical(dst), Reg::Virtual(src)) => {
                        if (allocatable & (1u64 << dst.index())) == 0 {
                            continue;
                        }
                        let s = src.index();
                        let h = &mut self.hints[s];
                        let was_empty = h.is_empty();
                        if h.preg == PREG_NONE {
                            h.preg = dst.index() as u8;
                            h.preg_weight = HOT_BASE_WEIGHT as u32;
                            any_preg = true;
                            if was_empty {
                                self.hint_dirty.push(src.0);
                            }
                        } else if self.dyn_hint[s].0 == PREG_NONE && h.preg != dst.index() as u8 {
                            self.dyn_hint[s].0 = dst.index() as u8;
                            self.dyn_hint_dirty.push(src.0);
                        }
                    }
                    (Reg::Virtual(dst), Reg::Virtual(src)) => {
                        if dst == src {
                            continue;
                        }
                        let d = dst.index();
                        let s = src.index();
                        if func.vreg_classes[VReg(d as u32)] != func.vreg_classes[VReg(s as u32)] {
                            continue;
                        }
                        if self.span[d].0 <= self.span[s].1 && self.span[s].0 <= self.span[d].1 {
                            continue;
                        }
                        any_vv = true;
                        let hs = &mut self.hints[s];
                        let was_empty = hs.is_empty();
                        if hs.vreg == VREG_NONE {
                            hs.vreg = dst.0;
                            if was_empty {
                                self.hint_dirty.push(src.0);
                            }
                        }
                        let hd = &mut self.hints[d];
                        let d_empty = hd.is_empty();
                        if hd.param == VREG_NONE {
                            hd.param = src.0;
                            if d_empty {
                                self.hint_dirty.push(dst.0);
                            }
                        }
                    }
                    (Reg::Physical(_), Reg::Physical(_)) => {}
                }
            }
            if has_edge_args {
                for back_only in [true, false] {
                    for block_index in 0..func.blocks.len() {
                        for edge in func.block_edges(block_index as u32) {
                            let is_back = edge.block <= block_index as u32;
                            if is_back != back_only {
                                continue;
                            }
                            let params = func.block_params(edge.block);
                            if params.is_empty() {
                                continue;
                            }
                            for (param, arg) in params.iter().zip(func.edge_args_of(edge)) {
                                let p = param.index();
                                let a = arg.index();
                                if p == a
                                    || self.span[p].0 == POSITION_NONE
                                    || self.span[a].0 == POSITION_NONE
                                    || func.vreg_classes[VReg(p as u32)] != func.vreg_classes[VReg(a as u32)]
                                {
                                    continue;
                                }
                                if self.span[p].0 <= self.span[a].1 && self.span[a].0 <= self.span[p].1 {
                                    continue;
                                }
                                let (first, second) = if self.span[a].0 <= self.span[p].0 { (a, p) } else { (p, a) };
                                any_vv = true;
                                let hf = &mut self.hints[first];
                                let f_empty = hf.is_empty();
                                if hf.vreg == VREG_NONE || back_only {
                                    hf.vreg = second as u32;
                                    if f_empty {
                                        self.hint_dirty.push(first as u32);
                                    }
                                }
                                let hs = &mut self.hints[second];
                                let s_empty = hs.is_empty();
                                if hs.param == VREG_NONE || back_only {
                                    hs.param = first as u32;
                                    if s_empty {
                                        self.hint_dirty.push(second as u32);
                                    }
                                }
                            }
                        }
                    }
                }
            }
            if any_preg && any_vv {
                for &(dst, src, _) in self.copy_insts.iter().rev() {
                    if let (Reg::Virtual(dst), Reg::Virtual(src)) = (dst, src) {
                        if dst == src {
                            continue;
                        }
                        let d = dst.index();
                        let s = src.index();
                        if func.vreg_classes[VReg(d as u32)] != func.vreg_classes[VReg(s as u32)] {
                            continue;
                        }
                        if self.span[d].0 <= self.span[s].1 && self.span[s].0 <= self.span[d].1 {
                            continue;
                        }
                        let pd = self.hints[d].preg;
                        if pd != PREG_NONE && self.hints[s].preg == PREG_NONE {
                            let p_idx = pd as usize;
                            let sf = self.span[s].0;
                            let st = self.span[s].1;
                            let blocked =
                                (self.fixed_end[p_idx] >= sf && {
                                    let list = self.fixed_slice(p_idx);
                                    let at = list.partition_point(|e| e.1 < sf);
                                    at < list.len() && list[at].0 <= st
                                }) || (self.call_clobber_set.contains(PReg::from_index(p_idx)) && self.call_clobber_end >= sf && {
                                    let at = self.call_clobbers.partition_point(|e| e.0 < sf);
                                    at < self.call_clobbers.len() && self.call_clobbers[at].0 <= st
                                });
                            if !blocked {
                                let hs = &mut self.hints[s];
                                let was_empty = hs.is_empty();
                                hs.preg = pd;
                                hs.preg_weight = HOT_BASE_WEIGHT as u32;
                                if was_empty {
                                    self.hint_dirty.push(src.0);
                                }
                            }
                        }
                    }
                }
                for &(dst, src, _) in &self.copy_insts {
                    if let (Reg::Virtual(dst), Reg::Virtual(src)) = (dst, src) {
                        if dst == src {
                            continue;
                        }
                        let d = dst.index();
                        let s = src.index();
                        if func.vreg_classes[VReg(d as u32)] != func.vreg_classes[VReg(s as u32)] {
                            continue;
                        }
                        if self.span[d].0 <= self.span[s].1 && self.span[s].0 <= self.span[d].1 {
                            continue;
                        }
                        let ps = self.hints[s].preg;
                        if ps != PREG_NONE && self.hints[d].preg == PREG_NONE {
                            let p_idx = ps as usize;
                            let df = self.span[d].0;
                            let dt = self.span[d].1;
                            let blocked =
                                (self.fixed_end[p_idx] >= df && {
                                    let list = self.fixed_slice(p_idx);
                                    let at = list.partition_point(|e| e.1 < df);
                                    at < list.len() && list[at].0 <= dt
                                }) || (self.call_clobber_set.contains(PReg::from_index(p_idx)) && self.call_clobber_end >= df && {
                                    let at = self.call_clobbers.partition_point(|e| e.0 < df);
                                    at < self.call_clobbers.len() && self.call_clobbers[at].0 <= dt
                                });
                            if !blocked {
                                let hd = &mut self.hints[d];
                                let was_empty = hd.is_empty();
                                hd.preg = ps;
                                hd.preg_weight = HOT_BASE_WEIGHT as u32;
                                if was_empty {
                                    self.hint_dirty.push(dst.0);
                                }
                            }
                        }
                    }
                }
            }
        }
        self.regular.clear();
        let mut sorted = true;
        let mut prev_s = 0u32;
        for vreg in 0..vreg_count {
            let s = self.span[vreg].0;
            if s != POSITION_NONE {
                if s < prev_s {
                    sorted = false;
                }
                prev_s = s;
                self.regular.push((s, vreg as u32));
            }
        }
        if !sorted {
            self.regular.sort_unstable();
        }
        let has_calls = !self.call_clobbers.is_empty();
        if has_calls && (self.saved_order_clobbers != self.call_clobber_set || self.saved_order_sets != self.order_sets) {
            self.saved_order_clobbers = self.call_clobber_set;
            self.saved_order_sets = self.order_sets;
            for class in REG_CLASSES {
                let ci = class.index();
                let mut len = 0usize;
                for &preg in &env.order[ci] {
                    if !self.call_clobber_set.contains(preg) {
                        self.saved_order[ci][len] = preg;
                        len += 1;
                    }
                }
                self.saved_order_len[ci] = len;
            }
        }
        let has_fixed = !self.fixed_touched.is_empty();
        let mut active_end = [0u32; PREG_COUNT];
        let mut fixed_cur = [0u32; PREG_COUNT];
        let mut call_cur = 0usize;
        let call_len = self.call_clobbers.len();
        let mut used_mask = out.used.0;
        for index in 0..self.regular.len() {
            let (from, vreg) = self.regular[index];
            let v_idx = vreg as usize;
            let to = self.span[v_idx].1;
            let class = func.vreg_classes[VReg(v_idx as u32)];
            let ci = class.index();
            let crosses_call = if has_calls {
                while call_cur < call_len && self.call_clobbers[call_cur].0 < from {
                    call_cur += 1;
                }
                call_cur < call_len && self.call_clobbers[call_cur].0 <= to
            } else {
                false
            };
            if has_cold && crosses_call {
                if has_copies {
                    self.clear_dyn_hints();
                }
                return false;
            }
            let mut chosen = None;
            let mut partner_calls = false;
            if has_copies {
                let h = self.hints[v_idx];
                if has_calls && !crosses_call && h.vreg != VREG_NONE {
                    let pt = h.vreg as usize;
                    if call_cur < call_len
                        && self.call_clobbers[call_cur].0 <= self.span[pt].1
                        && self.span[pt].0 <= self.call_clobbers[call_len - 1].0
                    {
                        let mut pc = call_cur;
                        while pc < call_len && self.call_clobbers[pc].0 < self.span[pt].0 {
                            pc += 1;
                        }
                        partner_calls = pc < call_len && self.call_clobbers[pc].0 <= self.span[pt].1;
                    }
                }
                let hp = h.preg;
                let hsrc = if h.param != VREG_NONE {
                    match self.homes[h.param as usize] {
                        Home::Reg(preg) => preg.index() as u8,
                        _ => PREG_NONE,
                    }
                } else {
                    PREG_NONE
                };
                let hd = self.dyn_hint[v_idx].0;
                let cands = [hp, hsrc, hd];
                for p_u8 in cands {
                    if p_u8 == PREG_NONE {
                        continue;
                    }
                    let preg = PReg::from_index(p_u8 as usize);
                    if !self.order_sets[ci].contains(preg) {
                        continue;
                    }
                    if (crosses_call || partner_calls) && self.call_clobber_set.contains(preg) {
                        continue;
                    }
                    let p_idx = preg.index();
                    if active_end[p_idx] >= from {
                        continue;
                    }
                    if has_fixed && self.fixed_end[p_idx] >= from {
                        let list = self.fixed_slice(p_idx);
                        let mut c = fixed_cur[p_idx] as usize;
                        while c < list.len() && list[c].1 < from {
                            c += 1;
                        }
                        fixed_cur[p_idx] = c as u32;
                        if c < list.len() && list[c].0 <= to {
                            continue;
                        }
                    }
                    chosen = Some(preg);
                    break;
                }
            }
            if chosen.is_none() && partner_calls && !crosses_call {
                let saved = &self.saved_order[ci][..self.saved_order_len[ci]];
                for &preg in saved {
                    let p_idx = preg.index();
                    if active_end[p_idx] >= from {
                        continue;
                    }
                    if has_fixed && self.fixed_end[p_idx] >= from {
                        let list = self.fixed_slice(p_idx);
                        let mut c = fixed_cur[p_idx] as usize;
                        while c < list.len() && list[c].1 < from {
                            c += 1;
                        }
                        fixed_cur[p_idx] = c as u32;
                        if c < list.len() && list[c].0 <= to {
                            continue;
                        }
                    }
                    chosen = Some(preg);
                    break;
                }
            }
            if chosen.is_none() {
                let order: &[PReg] = if crosses_call {
                    &self.saved_order[ci][..self.saved_order_len[ci]]
                } else {
                    &env.order[ci]
                };
                let partner_vreg = if has_copies { self.hints[v_idx].vreg } else { VREG_NONE };
                let (pf, pt) = if partner_vreg != VREG_NONE {
                    (self.span[partner_vreg as usize].0, self.span[partner_vreg as usize].1)
                } else {
                    (POSITION_NONE, 0)
                };
                let mut first_free: Option<PReg> = None;
                for &preg in order {
                    let p_idx = preg.index();
                    if active_end[p_idx] >= from {
                        continue;
                    }
                    if has_fixed && self.fixed_end[p_idx] >= from {
                        let list = self.fixed_slice(p_idx);
                        let mut c = fixed_cur[p_idx] as usize;
                        while c < list.len() && list[c].1 < from {
                            c += 1;
                        }
                        fixed_cur[p_idx] = c as u32;
                        if c < list.len() && list[c].0 <= to {
                            continue;
                        }
                    }
                    if pf != POSITION_NONE {
                        if first_free.is_none() {
                            first_free = Some(preg);
                        }
                        if has_fixed && self.fixed_end[p_idx] >= pf {
                            let list = self.fixed_slice(p_idx);
                            let at = list.partition_point(|e| e.1 < pf);
                            if at < list.len() && list[at].0 <= pt {
                                continue;
                            }
                        }
                    }
                    chosen = Some(preg);
                    break;
                }
                if chosen.is_none() {
                    chosen = first_free;
                }
            }
            let Some(preg) = chosen else {
                if has_copies {
                    self.clear_dyn_hints();
                }
                return false;
            };
            self.homes[v_idx] = Home::Reg(preg);
            active_end[preg.index()] = to;
            used_mask |= 1u64 << preg.index();
            if has_copies {
                let target = self.hints[v_idx].vreg;
                if target != VREG_NONE && self.dyn_hint[target as usize].0 == PREG_NONE {
                    self.dyn_hint[target as usize].0 = preg.index() as u8;
                    self.dyn_hint_dirty.push(target);
                }
            }
        }
        out.used.0 = used_mask;
        out.operand_pregs.clear();
        let homes = &self.homes;
        out.operand_pregs.extend(self.operands.iter().map(|operand| match operand.reg {
            Reg::Physical(preg) => preg,
            Reg::Virtual(vreg) => match homes[vreg.index()] {
                Home::Reg(preg) => preg,
                Home::Unassigned | Home::Spilled { .. } => unreachable!(),
            },
        }));
        if has_copies {
            self.clear_dyn_hints();
        }
        std::mem::swap(&mut out.operand_starts, &mut self.operand_starts);
        if has_edge_args {
            self.slot_ends.clear();
            self.preg_vregs_built = false;
            self.edge_moves(func, env, out);
            if !out.edits.is_empty() {
                self.sort_edits(&mut out.edits);
            }
        }
        true
    }

    fn collect<I: MachInst>(&mut self, func: &MachFunction<I>, out: &mut Allocation) {
        let vreg_count = func.vreg_classes.len();
        let inst_count = func.insts.len();
        let allocatable = self.allocatable_mask;
        let mut phys_used = 0u64;
        self.operands.clear();
        ensure_cap(&mut self.operands, inst_count.saturating_mul(3), 256);
        self.operand_starts.clear();
        ensure_cap(&mut self.operand_starts, inst_count + 1, 128);
        self.physical.clear();
        self.clobber_insts.clear();
        self.copy_insts.clear();
        self.block_pos.clear();
        ensure_cap(&mut self.span, vreg_count, 128);
        reset(&mut self.span, vreg_count, (POSITION_NONE, 0));
        if self.has_any_remat {
            for &v in &self.remat_dirty {
                self.remat_def[v as usize] = INST_NONE;
            }
            self.remat_dirty.clear();
            self.has_any_remat = false;
        }
        if self.remat_def.len() < vreg_count {
            self.remat_def.resize(vreg_count, INST_NONE);
        }
        let ignore_clobbers = nanorust_sim_core::armed(nanorust_sim_core::Canary::AllocatorIgnoresClobbers);
        if !self.multi_block {
            if let Some(block) = func.blocks.first() {
                self.block_pos.push((0, use_position(block.insts_end - 1, 0) + 1));
                for param in func.block_params(0) {
                    let idx = param.index();
                    let sp = &mut self.span[idx];
                    if sp.0 == POSITION_NONE {
                        *sp = (1, 1);
                    } else {
                        if 1 < sp.0 {
                            sp.0 = 1;
                        }
                        if 1 > sp.1 {
                            sp.1 = 1;
                        }
                    }
                }
                let start_inst = block.insts_start as usize;
                let end_inst = block.insts_end as usize;
                for (offset, machine) in func.insts[start_inst..end_inst].iter().enumerate() {
                    let inst = (start_inst + offset) as u32;
                    let before = self.operands.len();
                    self.operand_starts.push(before as u32);
                    machine.collect_operands(&mut self.operands);
                    let remat_cand = machine.is_rematerializable() && self.operands.len() - before == 1;
                    if !ignore_clobbers {
                        let clobbers = machine.clobbers();
                        if !clobbers.is_empty() {
                            self.clobber_insts.push((inst, clobbers));
                        }
                    }
                    if let Some((dst, src)) = machine.copy_regs() {
                        self.copy_insts.push((dst, src, 0));
                    }
                    let use_at = use_position(inst, 0);
                    for (index, &operand) in self.operands[before..].iter().enumerate() {
                        let op_idx = before + index;
                        let (from, to) = match operand.kind {
                            OperandKind::Use => (use_at, use_at),
                            OperandKind::Def => (use_at + 1, use_at + 1),
                            OperandKind::Mod => (use_at, use_at + 1),
                        };
                        match operand.reg {
                            Reg::Virtual(vreg) => {
                                let idx = vreg.index();
                                assert!(idx < vreg_count, "operand names a missing vreg");
                                let sp = &mut self.span[idx];
                                let first_seen = sp.0 == POSITION_NONE;
                                if operand.kind == OperandKind::Def {
                                    if remat_cand && first_seen {
                                        self.remat_def[idx] = inst;
                                        self.remat_dirty.push(vreg.0);
                                        self.has_any_remat = true;
                                    } else if self.has_any_remat && self.remat_def[idx] != INST_NONE {
                                        self.remat_def[idx] = INST_NONE;
                                    }
                                } else if operand.kind == OperandKind::Mod && self.has_any_remat && self.remat_def[idx] != INST_NONE {
                                    self.remat_def[idx] = INST_NONE;
                                }
                                if first_seen {
                                    *sp = (from, to);
                                } else {
                                    if from < sp.0 {
                                        sp.0 = from;
                                    }
                                    if to > sp.1 {
                                        sp.1 = to;
                                    }
                                }
                            }
                            Reg::Physical(preg) => {
                                let bit = 1u64 << preg.index();
                                phys_used |= bit;
                                if (allocatable & bit) != 0 {
                                    self.physical.push((op_idx as u32, inst));
                                }
                            }
                        }
                    }
                }
            }
            out.used.0 |= phys_used;
            self.operand_starts.push(self.operands.len() as u32);
            return;
        }
        self.inst_block.clear();
        if self.inst_block.capacity() < inst_count {
            self.inst_block.reserve(inst_count);
        }
        if self.track.len() < vreg_count {
            self.track.resize(vreg_count, VRegTrack::EMPTY);
        }
        self.has_backward_edge = false;
        self.multi_vregs.clear();
        self.any_multi_def = false;
        self.exposed.clear();
        self.def_blocks.clear();
        self.occurrences.clear();
        for (block_index, block) in func.blocks.iter().enumerate() {
            let block_index = block_index as u32;
            let entry = 2 * (block.insts_start + block_index);
            self.block_pos.push((entry, use_position(block.insts_end - 1, block_index) + 1));
            for param in func.block_params(block_index) {
                if self.has_any_remat {
                    let pidx = param.index();
                    if self.remat_def[pidx] != INST_NONE {
                        self.remat_def[pidx] = INST_NONE;
                    }
                }
                self.record_multi_operand(param.0, block_index, entry + 1, entry + 1, OperandKind::Def);
            }
            let start_inst = block.insts_start as usize;
            let end_inst = block.insts_end as usize;
            assert!(self.inst_block.len() == start_inst, "blocks cover instructions in order");
            self.inst_block.resize(end_inst, block_index);
            for (offset, machine) in func.insts[start_inst..end_inst].iter().enumerate() {
                let inst = (start_inst + offset) as u32;
                let before = self.operands.len();
                self.operand_starts.push(before as u32);
                machine.collect_operands(&mut self.operands);
                let remat_cand = machine.is_rematerializable() && self.operands.len() - before == 1;
                if !ignore_clobbers {
                    let clobbers = machine.clobbers();
                    if !clobbers.is_empty() {
                        self.clobber_insts.push((inst, clobbers));
                    }
                }
                if let Some((dst, src)) = machine.copy_regs() {
                    self.copy_insts.push((dst, src, block_index));
                }
                let use_at = use_position(inst, block_index);
                for index in before..self.operands.len() {
                    let operand = self.operands[index];
                    let (from, to) = match operand.kind {
                        OperandKind::Use => (use_at, use_at),
                        OperandKind::Def => (use_at + 1, use_at + 1),
                        OperandKind::Mod => (use_at, use_at + 1),
                    };
                    let vreg = match operand.reg {
                        Reg::Virtual(vreg) => vreg,
                        Reg::Physical(preg) => {
                            let bit = 1u64 << preg.index();
                            phys_used |= bit;
                            if (allocatable & bit) != 0 {
                                self.physical.push((index as u32, inst));
                            }
                            continue;
                        }
                    };
                    let vidx = vreg.index();
                    assert!(vidx < vreg_count, "operand names a missing vreg");
                    if operand.kind == OperandKind::Def {
                        let never_defined = self.span[vidx].0 == POSITION_NONE || self.track[vidx].def_block == DEF_BLOCK_NONE;
                        if remat_cand && never_defined {
                            self.remat_def[vidx] = inst;
                            self.remat_dirty.push(vreg.0);
                            self.has_any_remat = true;
                        } else if self.has_any_remat && self.remat_def[vidx] != INST_NONE {
                            self.remat_def[vidx] = INST_NONE;
                        }
                    } else if operand.kind == OperandKind::Mod && self.has_any_remat && self.remat_def[vidx] != INST_NONE {
                        self.remat_def[vidx] = INST_NONE;
                    }
                    self.record_multi_operand(vreg.0, block_index, from, to, operand.kind);
                }
            }
            let terminator_use = use_position(block.insts_end - 1, block_index);
            for edge in func.block_edges(block_index) {
                if edge.block <= block_index {
                    self.has_backward_edge = true;
                }
                for arg in func.edge_args_of(edge) {
                    self.record_multi_operand(arg.0, block_index, terminator_use, terminator_use, OperandKind::Use);
                }
            }
        }
        out.used.0 |= phys_used;
        assert!(self.inst_block.len() == func.insts.len());
        self.operand_starts.push(self.operands.len() as u32);
    }

    #[inline(always)]
    fn record_multi_operand(&mut self, vreg: u32, block: u32, from: u32, to: u32, kind: OperandKind) {
        let idx = vreg as usize;
        let sp = &mut self.span[idx];
        let tr = &mut self.track[idx];
        if sp.0 == POSITION_NONE {
            *sp = (from, to);
            tr.home_block = block;
            tr.last_occur_idx = u32::MAX;
            tr.multi_idx = u32::MAX;
            let stamp = block + 1;
            if kind == OperandKind::Def {
                tr.defined_stamp = stamp;
                tr.exposed_stamp = 0;
                tr.def_block = block;
            } else if kind == OperandKind::Mod {
                tr.defined_stamp = stamp;
                tr.exposed_stamp = stamp;
                tr.def_block = block;
                let id = self.multi_vregs.len() as u32;
                tr.multi_idx = id;
                self.multi_vregs.push(vreg);
                self.exposed.push((id, block));
            } else {
                tr.defined_stamp = 0;
                tr.exposed_stamp = stamp;
                tr.def_block = DEF_BLOCK_NONE;
                let id = self.multi_vregs.len() as u32;
                tr.multi_idx = id;
                self.multi_vregs.push(vreg);
                self.exposed.push((id, block));
            }
            return;
        }
        if tr.home_block == block {
            if from < sp.0 {
                sp.0 = from;
            }
            if to > sp.1 {
                sp.1 = to;
            }
            if kind == OperandKind::Use && tr.defined_stamp == block + 1 {
                return;
            }
        } else {
            let midx = if tr.multi_idx == u32::MAX {
                let id = self.multi_vregs.len() as u32;
                tr.multi_idx = id;
                self.multi_vregs.push(vreg);
                id
            } else {
                tr.multi_idx
            };
            if tr.last_occur_idx == u32::MAX {
                self.occurrences.push((midx, tr.home_block, sp.0, sp.1));
                tr.last_occur_idx = self.occurrences.len() as u32;
                self.occurrences.push((midx, block, from, to));
            } else {
                let slot = tr.last_occur_idx as usize;
                if self.occurrences[slot].1 == block {
                    let entry = &mut self.occurrences[slot];
                    if from < entry.2 {
                        entry.2 = from;
                    }
                    if to > entry.3 {
                        entry.3 = to;
                    }
                } else {
                    tr.last_occur_idx = self.occurrences.len() as u32;
                    self.occurrences.push((midx, block, from, to));
                }
            }
            if from < sp.0 {
                sp.0 = from;
            }
            if to > sp.1 {
                sp.1 = to;
            }
        }
        let stamp = block + 1;
        if kind != OperandKind::Def && tr.defined_stamp != stamp && tr.exposed_stamp != stamp {
            let midx = if tr.multi_idx == u32::MAX {
                let id = self.multi_vregs.len() as u32;
                tr.multi_idx = id;
                self.multi_vregs.push(vreg);
                id
            } else {
                tr.multi_idx
            };
            tr.exposed_stamp = stamp;
            self.exposed.push((midx, block));
        }
        if kind != OperandKind::Use {
            tr.defined_stamp = stamp;
            if tr.def_block == DEF_BLOCK_NONE {
                tr.def_block = block;
            } else if tr.def_block != block {
                if tr.def_block != DEF_BLOCK_MULTI {
                    self.def_blocks.push((vreg, tr.def_block));
                    tr.def_block = DEF_BLOCK_MULTI;
                    self.any_multi_def = true;
                }
                self.def_blocks.push((vreg, block));
            }
        }
    }

    #[inline(always)]
    fn operand_positions(&self, operand: usize) -> (u32, u32) {
        let inst = self.operand_inst[operand];
        let block = self.inst_block_of(inst);
        let use_at = use_position(inst, block);
        match self.operands[operand].kind {
            OperandKind::Use => (use_at, use_at),
            OperandKind::Def => (use_at + 1, use_at + 1),
            OperandKind::Mod => (use_at, use_at + 1),
        }
    }

    fn ensure_preds<I: MachInst>(&mut self, func: &MachFunction<I>) {
        if self.preds_built {
            return;
        }
        self.preds_built = true;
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

    fn liveness_and_ranges<I: MachInst>(&mut self, func: &MachFunction<I>) {
        let vreg_count = func.vreg_classes.len();
        let block_count = func.blocks.len();
        if self.exposed.is_empty() && self.occurrences.is_empty() {
            self.all_single_range = true;
            return;
        }
        let multi_count = self.multi_vregs.len();
        let has_occurrences = !self.occurrences.is_empty();
        if has_occurrences {
            let occurrences = std::mem::take(&mut self.occurrences);
            reset(&mut self.occurrence_start, multi_count + 1, 0);
            for &(midx, _, _, _) in &occurrences {
                self.occurrence_start[midx as usize + 1] += 1;
            }
            for index in 0..multi_count {
                self.occurrence_start[index + 1] += self.occurrence_start[index];
            }
            resize_dirty(&mut self.occurrence_list, self.occurrence_start[multi_count] as usize, (0, 0, 0));
            let mut cursor = std::mem::take(&mut self.cursor);
            cursor.clear();
            cursor.extend_from_slice(&self.occurrence_start[..multi_count]);
            for &(midx, block, from, to) in &occurrences {
                let slot = &mut cursor[midx as usize];
                self.occurrence_list[*slot as usize] = (block, from, to);
                *slot += 1;
            }
            self.cursor = cursor;
            self.occurrences = occurrences;
        }

        let has_exposed = !self.exposed.is_empty();
        if has_exposed {
            let exposed = std::mem::take(&mut self.exposed);
            group_by_first(&exposed, multi_count, &mut self.group_start, &mut self.group, &mut self.cursor);
            self.exposed = exposed;
        }
        let any_multi = self.any_multi_def;
        if any_multi && has_exposed {
            let mut def_blocks = std::mem::take(&mut self.def_blocks);
            let mut write = 0usize;
            for read in 0..def_blocks.len() {
                let (vreg, block) = def_blocks[read];
                let midx = self.track[vreg as usize].multi_idx;
                if midx != u32::MAX {
                    def_blocks[write] = (midx, block);
                    write += 1;
                }
            }
            def_blocks.truncate(write);
            group_by_first(
                &def_blocks,
                multi_count,
                &mut self.def_group_start,
                &mut self.def_group,
                &mut self.cursor,
            );
            self.def_blocks = def_blocks;
        }

        if has_exposed {
            if self.block_marks.len() < block_count {
                self.block_marks.resize(block_count, [0; 4]);
            }
            if self.liveness_stamp > u32::MAX - (multi_count as u32).saturating_add(4) {
                for m in &mut self.block_marks[..block_count] {
                    m[0] = 0;
                    m[1] = 0;
                    m[2] = 0;
                }
                self.liveness_stamp = 0;
            }
        }

        self.ranges.clear();
        for &dirty in &self.multi_range_vregs {
            self.range_span[dirty as usize] = (0, 0);
        }
        self.multi_range_vregs.clear();
        if self.range_span.len() < vreg_count {
            self.range_span.resize(vreg_count, (0, 0));
        }
        let back_edges_dropped = nanorust_sim_core::armed(nanorust_sim_core::Canary::AllocatorBackEdgeLiveness);
        let mut has_multi_range = false;
        let multi_vregs = std::mem::take(&mut self.multi_vregs);

        if !back_edges_dropped && has_exposed && multi_count >= 16 && block_count >= 4 {
            self.chunk_midx.clear();
            for (midx, &vreg_u32) in multi_vregs.iter().enumerate() {
                let vreg = vreg_u32 as usize;
                if self.span[vreg].0 == POSITION_NONE {
                    continue;
                }
                let first = self.group_start[midx] as usize;
                let last = self.group_start[midx + 1] as usize;
                if first < last {
                    self.chunk_midx.push(midx as u32);
                    continue;
                }
                let range_base = self.ranges.len();
                let occ_first = self.occurrence_start[midx] as usize;
                let occ_last = self.occurrence_start[midx + 1] as usize;
                let mut cur_from = POSITION_NONE;
                let mut cur_to = 0u32;
                for index in occ_first..occ_last {
                    let (_, from, to) = self.occurrence_list[index];
                    if cur_from == POSITION_NONE {
                        cur_from = from;
                        cur_to = to;
                    } else if cur_to + 1 >= from {
                        if to > cur_to {
                            cur_to = to;
                        }
                    } else {
                        self.ranges.push((cur_from, cur_to));
                        cur_from = from;
                        cur_to = to;
                    }
                }
                if self.ranges.len() == range_base {
                    if cur_from != POSITION_NONE {
                        self.span[vreg].0 = cur_from;
                        self.span[vreg].1 = cur_to;
                    }
                } else {
                    if cur_from != POSITION_NONE {
                        self.ranges.push((cur_from, cur_to));
                    }
                    let first_range = self.ranges[range_base];
                    let last_range = *self.ranges.last().expect("vreg has a range");
                    self.span[vreg].0 = first_range.0;
                    self.span[vreg].1 = last_range.1;
                    self.range_span[vreg] = (range_base as u32, (self.ranges.len() - range_base) as u32);
                    self.multi_range_vregs.push(vreg_u32);
                    has_multi_range = true;
                }
            }
            let exposed_count = self.chunk_midx.len();
            if exposed_count > 256 {
                let mut bit_slab = std::mem::take(&mut self.bit_slab);
                let total_u64 = 5 * block_count * 8;
                if bit_slab.len() < total_u64 {
                    bit_slab.resize(total_u64, 0);
                }
                let (chunks, _) = bit_slab[..total_u64].as_chunks_mut::<8>();
                let (bit8_use, rest) = chunks.split_at_mut(block_count);
                let (bit8_def, rest) = rest.split_at_mut(block_count);
                let (bit8_live_in, rest) = rest.split_at_mut(block_count);
                let (bit8_live_out, bit8_occ) = rest.split_at_mut(block_count);
                let acyclic = !self.has_backward_edge;
                let mut chunk_start = 0usize;
                while chunk_start < exposed_count {
                    let chunk_len = (exposed_count - chunk_start).min(512);
                    let words = chunk_len.div_ceil(64);
                    bit8_use[..block_count].fill([0; 8]);
                    bit8_def[..block_count].fill([0; 8]);
                    if !acyclic {
                        bit8_live_in[..block_count].fill([0; 8]);
                    }
                    bit8_occ[..block_count].fill([0; 8]);
                    let mut occ_cur = [0usize; 512];
                    let mut single_occ = [(0u32, 0u32, 0u32); 512];
                    let mut chunk_vregs = [0u32; 512];
                    let mut max_exposed_block = 0usize;
                    for k in 0..chunk_len {
                        let midx = self.chunk_midx[chunk_start + k] as usize;
                        let vreg_u32 = multi_vregs[midx];
                        chunk_vregs[k] = vreg_u32;
                        let vreg = vreg_u32 as usize;
                        let w = k >> 6;
                        let bit = 1u64 << (k & 63);
                        let first = self.group_start[midx] as usize;
                        let last = self.group_start[midx + 1] as usize;
                        for &blk_u32 in &self.group[first..last] {
                            let blk = blk_u32 as usize;
                            bit8_use[blk][w] |= bit;
                            if blk > max_exposed_block {
                                max_exposed_block = blk;
                            }
                        }
                        let single_def = self.track[vreg].def_block;
                        if any_multi && single_def == DEF_BLOCK_MULTI {
                            let d_first = self.def_group_start[midx] as usize;
                            let d_last = self.def_group_start[midx + 1] as usize;
                            for index in d_first..d_last {
                                bit8_def[self.def_group[index] as usize][w] |= bit;
                            }
                        } else if single_def != DEF_BLOCK_NONE {
                            bit8_def[single_def as usize][w] |= bit;
                        }
                        let (occ_first, occ_last) = if has_occurrences {
                            (self.occurrence_start[midx] as usize, self.occurrence_start[midx + 1] as usize)
                        } else {
                            (0, 0)
                        };
                        if occ_first < occ_last {
                            occ_cur[k] = occ_first;
                            for index in occ_first..occ_last {
                                bit8_occ[self.occurrence_list[index].0 as usize][w] |= bit;
                            }
                        } else if self.track[vreg].home_block != u32::MAX {
                            let hb = self.track[vreg].home_block;
                            occ_cur[k] = usize::MAX;
                            single_occ[k] = (hb, self.span[vreg].0, self.span[vreg].1);
                            bit8_occ[hb as usize][w] |= bit;
                        }
                    }
                    if acyclic {
                        let sweep = (max_exposed_block + 1).min(block_count);
                        if sweep < block_count {
                            bit8_live_in[sweep..block_count].fill([0; 8]);
                            bit8_live_out[sweep..block_count].fill([0; 8]);
                        }
                        for b in (0..sweep).rev() {
                            let edges = func.block_edges(b as u32);
                            let out = match edges.len() {
                                0 => [0u64; 8],
                                1 => bit8_live_in[edges[0].block as usize],
                                2 => {
                                    let s0 = bit8_live_in[edges[0].block as usize];
                                    let s1 = bit8_live_in[edges[1].block as usize];
                                    [
                                        s0[0] | s1[0],
                                        s0[1] | s1[1],
                                        s0[2] | s1[2],
                                        s0[3] | s1[3],
                                        s0[4] | s1[4],
                                        s0[5] | s1[5],
                                        s0[6] | s1[6],
                                        s0[7] | s1[7],
                                    ]
                                }
                                _ => {
                                    let mut o = [0u64; 8];
                                    for edge in edges {
                                        let s = bit8_live_in[edge.block as usize];
                                        for i in 0..8 {
                                            o[i] |= s[i];
                                        }
                                    }
                                    o
                                }
                            };
                            bit8_live_out[b] = out;
                            let u = bit8_use[b];
                            let d = bit8_def[b];
                            let mut ni = [0u64; 8];
                            for i in 0..8 {
                                ni[i] = u[i] | (out[i] & !d[i]);
                            }
                            bit8_live_in[b] = ni;
                        }
                    } else {
                        for _ in 0..=block_count {
                            let mut changed = false;
                            for b in (0..block_count).rev() {
                                let edges = func.block_edges(b as u32);
                                let out = match edges.len() {
                                    0 => [0u64; 8],
                                    1 => bit8_live_in[edges[0].block as usize],
                                    2 => {
                                        let s0 = bit8_live_in[edges[0].block as usize];
                                        let s1 = bit8_live_in[edges[1].block as usize];
                                        [
                                            s0[0] | s1[0],
                                            s0[1] | s1[1],
                                            s0[2] | s1[2],
                                            s0[3] | s1[3],
                                            s0[4] | s1[4],
                                            s0[5] | s1[5],
                                            s0[6] | s1[6],
                                            s0[7] | s1[7],
                                        ]
                                    }
                                    _ => {
                                        let mut o = [0u64; 8];
                                        for edge in edges {
                                            let s = bit8_live_in[edge.block as usize];
                                            for i in 0..8 {
                                                o[i] |= s[i];
                                            }
                                        }
                                        o
                                    }
                                };
                                bit8_live_out[b] = out;
                                let u = bit8_use[b];
                                let d = bit8_def[b];
                                let mut new_in = [0u64; 8];
                                for i in 0..8 {
                                    new_in[i] = u[i] | (out[i] & !d[i]);
                                }
                                if new_in != bit8_live_in[b] {
                                    bit8_live_in[b] = new_in;
                                    changed = true;
                                }
                            }
                            if !changed {
                                break;
                            }
                        }
                    }
                    assert!(bit8_live_in[0] == [0; 8], "vreg is used without a definition on some path");
                    for w in 0..words {
                        let w_base = w * 64;
                        let w_len = (chunk_len - w_base).min(64);
                        self.chunk_closed.clear();
                        let mut open_mask = 0u64;
                        let mut open_from = [0u32; 64];
                        let mut chunk_counts = [0u32; 64];
                        let mut single_range_val = [(0u32, 0u32); 64];
                        for b in 0..block_count {
                            let li = bit8_live_in[b][w];
                            let lo = bit8_live_out[b][w];
                            let occ = bit8_occ[b][w];
                            if (li | lo | occ | open_mask) == 0 {
                                continue;
                            }
                            let closing = open_mask & !li;
                            if closing != 0 {
                                let prev_end = self.block_pos[b - 1].1;
                                let mut m = closing;
                                while m != 0 {
                                    let k = m.trailing_zeros() as usize;
                                    m &= m - 1;
                                    let r = (open_from[k], prev_end);
                                    if chunk_counts[k] == 0 {
                                        single_range_val[k] = r;
                                    } else {
                                        if chunk_counts[k] == 1 {
                                            self.chunk_closed.push((k as u8, single_range_val[k].0, single_range_val[k].1));
                                        }
                                        self.chunk_closed.push((k as u8, r.0, r.1));
                                    }
                                    chunk_counts[k] += 1;
                                }
                                open_mask &= li;
                            }
                            let mut pass_occ = open_mask & li & lo & occ;
                            while pass_occ != 0 {
                                let k = pass_occ.trailing_zeros() as usize;
                                pass_occ &= pass_occ - 1;
                                let fk = w_base + k;
                                if occ_cur[fk] != usize::MAX {
                                    occ_cur[fk] += 1;
                                }
                            }
                            let was_open = open_mask;
                            let mut ending = was_open & !lo;
                            if ending != 0 {
                                open_mask &= lo;
                                while ending != 0 {
                                    let k = ending.trailing_zeros() as usize;
                                    ending &= ending - 1;
                                    let fk = w_base + k;
                                    let to = if (occ >> k) & 1 != 0 {
                                        if occ_cur[fk] == usize::MAX {
                                            single_occ[fk].2
                                        } else {
                                            let idx = occ_cur[fk];
                                            occ_cur[fk] += 1;
                                            self.occurrence_list[idx].2
                                        }
                                    } else {
                                        self.block_pos[b].0
                                    };
                                    let r = (open_from[k], to);
                                    if chunk_counts[k] == 0 {
                                        single_range_val[k] = r;
                                    } else {
                                        if chunk_counts[k] == 1 {
                                            self.chunk_closed.push((k as u8, single_range_val[k].0, single_range_val[k].1));
                                        }
                                        self.chunk_closed.push((k as u8, r.0, r.1));
                                    }
                                    chunk_counts[k] += 1;
                                }
                            }
                            let mut starting = !was_open & (li | lo | occ);
                            while starting != 0 {
                                let k = starting.trailing_zeros() as usize;
                                starting &= starting - 1;
                                let fk = w_base + k;
                                let (o_from, o_to) = if (occ >> k) & 1 != 0 {
                                    if occ_cur[fk] == usize::MAX {
                                        (single_occ[fk].1, single_occ[fk].2)
                                    } else {
                                        let idx = occ_cur[fk];
                                        occ_cur[fk] += 1;
                                        (self.occurrence_list[idx].1, self.occurrence_list[idx].2)
                                    }
                                } else {
                                    (POSITION_NONE, 0)
                                };
                                let from = if (li >> k) & 1 != 0 { self.block_pos[b].0 } else { o_from };
                                if (lo >> k) & 1 != 0 {
                                    open_from[k] = from;
                                    open_mask |= 1u64 << k;
                                } else {
                                    let r = (from, o_to);
                                    assert!(from != POSITION_NONE && from <= o_to, "every live block produces a non-empty range");
                                    if chunk_counts[k] == 0 {
                                        single_range_val[k] = r;
                                    } else {
                                        if chunk_counts[k] == 1 {
                                            self.chunk_closed.push((k as u8, single_range_val[k].0, single_range_val[k].1));
                                        }
                                        self.chunk_closed.push((k as u8, r.0, r.1));
                                    }
                                    chunk_counts[k] += 1;
                                }
                            }
                        }
                        if open_mask != 0 {
                            let last_end = self.block_pos[block_count - 1].1;
                            while open_mask != 0 {
                                let k = open_mask.trailing_zeros() as usize;
                                open_mask &= open_mask - 1;
                                let r = (open_from[k], last_end);
                                if chunk_counts[k] == 0 {
                                    single_range_val[k] = r;
                                } else {
                                    if chunk_counts[k] == 1 {
                                        self.chunk_closed.push((k as u8, single_range_val[k].0, single_range_val[k].1));
                                    }
                                    self.chunk_closed.push((k as u8, r.0, r.1));
                                }
                                chunk_counts[k] += 1;
                            }
                        }
                        let mut total_multi = 0usize;
                        let mut offsets = [0usize; 64];
                        let range_base = self.ranges.len();
                        for k in 0..w_len {
                            let c = chunk_counts[k];
                            let vreg_u32 = chunk_vregs[w_base + k];
                            let vreg = vreg_u32 as usize;
                            if c == 1 {
                                self.span[vreg].0 = single_range_val[k].0;
                                self.span[vreg].1 = single_range_val[k].1;
                            } else if c > 1 {
                                offsets[k] = range_base + total_multi;
                                total_multi += c as usize;
                            }
                        }
                        if total_multi > 0 {
                            self.ranges.resize(range_base + total_multi, (0, 0));
                            let mut cursors = offsets;
                            for &(k_u8, from, to) in &self.chunk_closed {
                                let k = k_u8 as usize;
                                let pos = cursors[k];
                                if pos > offsets[k] && self.ranges[pos - 1].1 + 1 >= from {
                                    if to > self.ranges[pos - 1].1 {
                                        self.ranges[pos - 1].1 = to;
                                    }
                                } else {
                                    self.ranges[pos] = (from, to);
                                    cursors[k] = pos + 1;
                                }
                            }
                            for k in 0..w_len {
                                if chunk_counts[k] > 1 {
                                    let vreg_u32 = chunk_vregs[w_base + k];
                                    let vreg = vreg_u32 as usize;
                                    let base = offsets[k];
                                    let len = cursors[k] - base;
                                    self.span[vreg].0 = self.ranges[base].0;
                                    self.span[vreg].1 = self.ranges[base + len - 1].1;
                                    if len > 1 {
                                        self.range_span[vreg] = (base as u32, len as u32);
                                        self.multi_range_vregs.push(vreg_u32);
                                        has_multi_range = true;
                                    }
                                }
                            }
                        }
                    }
                    chunk_start += chunk_len;
                }
                self.bit_slab = bit_slab;
                self.multi_vregs = multi_vregs;
                self.all_single_range = !has_multi_range;
                return;
            }
            if exposed_count > 64 {
                let mut bit_slab = std::mem::take(&mut self.bit_slab);
                let total_u64 = 5 * block_count * 4;
                if bit_slab.len() < total_u64 {
                    bit_slab.resize(total_u64, 0);
                }
                let (chunks, _) = bit_slab[..total_u64].as_chunks_mut::<4>();
                let (bit4_use, rest) = chunks.split_at_mut(block_count);
                let (bit4_def, rest) = rest.split_at_mut(block_count);
                let (bit4_live_in, rest) = rest.split_at_mut(block_count);
                let (bit4_live_out, bit4_occ) = rest.split_at_mut(block_count);
                let acyclic = !self.has_backward_edge;
                let mut chunk_start = 0usize;
                while chunk_start < exposed_count {
                    let chunk_len = (exposed_count - chunk_start).min(256);
                    let words = chunk_len.div_ceil(64);
                    bit4_use[..block_count].fill([0; 4]);
                    bit4_def[..block_count].fill([0; 4]);
                    if !acyclic {
                        bit4_live_in[..block_count].fill([0; 4]);
                    }
                    bit4_occ[..block_count].fill([0; 4]);
                    let mut occ_cur = [0usize; 256];
                    let mut single_occ = [(0u32, 0u32, 0u32); 256];
                    let mut chunk_vregs = [0u32; 256];
                    let mut max_exposed_block = 0usize;
                    for k in 0..chunk_len {
                        let midx = self.chunk_midx[chunk_start + k] as usize;
                        let vreg_u32 = multi_vregs[midx];
                        chunk_vregs[k] = vreg_u32;
                        let vreg = vreg_u32 as usize;
                        let w = k >> 6;
                        let bit = 1u64 << (k & 63);
                        let first = self.group_start[midx] as usize;
                        let last = self.group_start[midx + 1] as usize;
                        for &blk_u32 in &self.group[first..last] {
                            let blk = blk_u32 as usize;
                            bit4_use[blk][w] |= bit;
                            if blk > max_exposed_block {
                                max_exposed_block = blk;
                            }
                        }
                        let single_def = self.track[vreg].def_block;
                        if any_multi && single_def == DEF_BLOCK_MULTI {
                            let d_first = self.def_group_start[midx] as usize;
                            let d_last = self.def_group_start[midx + 1] as usize;
                            for index in d_first..d_last {
                                bit4_def[self.def_group[index] as usize][w] |= bit;
                            }
                        } else if single_def != DEF_BLOCK_NONE {
                            bit4_def[single_def as usize][w] |= bit;
                        }
                        let (occ_first, occ_last) = if has_occurrences {
                            (self.occurrence_start[midx] as usize, self.occurrence_start[midx + 1] as usize)
                        } else {
                            (0, 0)
                        };
                        if occ_first < occ_last {
                            occ_cur[k] = occ_first;
                            for index in occ_first..occ_last {
                                bit4_occ[self.occurrence_list[index].0 as usize][w] |= bit;
                            }
                        } else if self.track[vreg].home_block != u32::MAX {
                            let hb = self.track[vreg].home_block;
                            occ_cur[k] = usize::MAX;
                            single_occ[k] = (hb, self.span[vreg].0, self.span[vreg].1);
                            bit4_occ[hb as usize][w] |= bit;
                        }
                    }
                    if acyclic {
                        let sweep = (max_exposed_block + 1).min(block_count);
                        if sweep < block_count {
                            bit4_live_in[sweep..block_count].fill([0; 4]);
                            bit4_live_out[sweep..block_count].fill([0; 4]);
                        }
                        for b in (0..sweep).rev() {
                            let edges = func.block_edges(b as u32);
                            let out = match edges.len() {
                                0 => [0u64; 4],
                                1 => bit4_live_in[edges[0].block as usize],
                                2 => {
                                    let s0 = bit4_live_in[edges[0].block as usize];
                                    let s1 = bit4_live_in[edges[1].block as usize];
                                    [s0[0] | s1[0], s0[1] | s1[1], s0[2] | s1[2], s0[3] | s1[3]]
                                }
                                _ => {
                                    let mut o = [0u64; 4];
                                    for edge in edges {
                                        let s = bit4_live_in[edge.block as usize];
                                        o[0] |= s[0];
                                        o[1] |= s[1];
                                        o[2] |= s[2];
                                        o[3] |= s[3];
                                    }
                                    o
                                }
                            };
                            bit4_live_out[b] = out;
                            let u = bit4_use[b];
                            let d = bit4_def[b];
                            bit4_live_in[b] = [
                                u[0] | (out[0] & !d[0]),
                                u[1] | (out[1] & !d[1]),
                                u[2] | (out[2] & !d[2]),
                                u[3] | (out[3] & !d[3]),
                            ];
                        }
                    } else {
                        for _ in 0..=block_count {
                            let mut changed = false;
                            for b in (0..block_count).rev() {
                                let edges = func.block_edges(b as u32);
                                let out = match edges.len() {
                                    0 => [0u64; 4],
                                    1 => bit4_live_in[edges[0].block as usize],
                                    2 => {
                                        let s0 = bit4_live_in[edges[0].block as usize];
                                        let s1 = bit4_live_in[edges[1].block as usize];
                                        [s0[0] | s1[0], s0[1] | s1[1], s0[2] | s1[2], s0[3] | s1[3]]
                                    }
                                    _ => {
                                        let mut o = [0u64; 4];
                                        for edge in edges {
                                            let s = bit4_live_in[edge.block as usize];
                                            o[0] |= s[0];
                                            o[1] |= s[1];
                                            o[2] |= s[2];
                                            o[3] |= s[3];
                                        }
                                        o
                                    }
                                };
                                bit4_live_out[b] = out;
                                let u = bit4_use[b];
                                let d = bit4_def[b];
                                let new_in = [
                                    u[0] | (out[0] & !d[0]),
                                    u[1] | (out[1] & !d[1]),
                                    u[2] | (out[2] & !d[2]),
                                    u[3] | (out[3] & !d[3]),
                                ];
                                if new_in != bit4_live_in[b] {
                                    bit4_live_in[b] = new_in;
                                    changed = true;
                                }
                            }
                            if !changed {
                                break;
                            }
                        }
                    }
                    assert!(bit4_live_in[0] == [0; 4], "vreg is used without a definition on some path");
                    for w in 0..words {
                        let w_base = w * 64;
                        let w_len = (chunk_len - w_base).min(64);
                        self.chunk_closed.clear();
                        let mut open_mask = 0u64;
                        let mut open_from = [0u32; 64];
                        let mut chunk_counts = [0u32; 64];
                        let mut single_range_val = [(0u32, 0u32); 64];
                        for b in 0..block_count {
                            let li = bit4_live_in[b][w];
                            let lo = bit4_live_out[b][w];
                            let occ = bit4_occ[b][w];
                            if (li | lo | occ | open_mask) == 0 {
                                continue;
                            }
                            let closing = open_mask & !li;
                            if closing != 0 {
                                let prev_end = self.block_pos[b - 1].1;
                                let mut m = closing;
                                while m != 0 {
                                    let k = m.trailing_zeros() as usize;
                                    m &= m - 1;
                                    let r = (open_from[k], prev_end);
                                    if chunk_counts[k] == 0 {
                                        single_range_val[k] = r;
                                    } else {
                                        if chunk_counts[k] == 1 {
                                            self.chunk_closed.push((k as u8, single_range_val[k].0, single_range_val[k].1));
                                        }
                                        self.chunk_closed.push((k as u8, r.0, r.1));
                                    }
                                    chunk_counts[k] += 1;
                                }
                                open_mask &= li;
                            }
                            let mut pass_occ = open_mask & li & lo & occ;
                            while pass_occ != 0 {
                                let k = pass_occ.trailing_zeros() as usize;
                                pass_occ &= pass_occ - 1;
                                let fk = w_base + k;
                                if occ_cur[fk] != usize::MAX {
                                    occ_cur[fk] += 1;
                                }
                            }
                            let was_open = open_mask;
                            let mut ending = was_open & !lo;
                            if ending != 0 {
                                open_mask &= lo;
                                while ending != 0 {
                                    let k = ending.trailing_zeros() as usize;
                                    ending &= ending - 1;
                                    let fk = w_base + k;
                                    let to = if (occ >> k) & 1 != 0 {
                                        if occ_cur[fk] == usize::MAX {
                                            single_occ[fk].2
                                        } else {
                                            let idx = occ_cur[fk];
                                            occ_cur[fk] += 1;
                                            self.occurrence_list[idx].2
                                        }
                                    } else {
                                        self.block_pos[b].0
                                    };
                                    let r = (open_from[k], to);
                                    if chunk_counts[k] == 0 {
                                        single_range_val[k] = r;
                                    } else {
                                        if chunk_counts[k] == 1 {
                                            self.chunk_closed.push((k as u8, single_range_val[k].0, single_range_val[k].1));
                                        }
                                        self.chunk_closed.push((k as u8, r.0, r.1));
                                    }
                                    chunk_counts[k] += 1;
                                }
                            }
                            let mut starting = !was_open & (li | lo | occ);
                            while starting != 0 {
                                let k = starting.trailing_zeros() as usize;
                                starting &= starting - 1;
                                let fk = w_base + k;
                                let (o_from, o_to) = if (occ >> k) & 1 != 0 {
                                    if occ_cur[fk] == usize::MAX {
                                        (single_occ[fk].1, single_occ[fk].2)
                                    } else {
                                        let idx = occ_cur[fk];
                                        occ_cur[fk] += 1;
                                        (self.occurrence_list[idx].1, self.occurrence_list[idx].2)
                                    }
                                } else {
                                    (POSITION_NONE, 0)
                                };
                                let from = if (li >> k) & 1 != 0 { self.block_pos[b].0 } else { o_from };
                                if (lo >> k) & 1 != 0 {
                                    open_from[k] = from;
                                    open_mask |= 1u64 << k;
                                } else {
                                    let r = (from, o_to);
                                    assert!(from != POSITION_NONE && from <= o_to, "every live block produces a non-empty range");
                                    if chunk_counts[k] == 0 {
                                        single_range_val[k] = r;
                                    } else {
                                        if chunk_counts[k] == 1 {
                                            self.chunk_closed.push((k as u8, single_range_val[k].0, single_range_val[k].1));
                                        }
                                        self.chunk_closed.push((k as u8, r.0, r.1));
                                    }
                                    chunk_counts[k] += 1;
                                }
                            }
                        }
                        if open_mask != 0 {
                            let last_end = self.block_pos[block_count - 1].1;
                            while open_mask != 0 {
                                let k = open_mask.trailing_zeros() as usize;
                                open_mask &= open_mask - 1;
                                let r = (open_from[k], last_end);
                                if chunk_counts[k] == 0 {
                                    single_range_val[k] = r;
                                } else {
                                    if chunk_counts[k] == 1 {
                                        self.chunk_closed.push((k as u8, single_range_val[k].0, single_range_val[k].1));
                                    }
                                    self.chunk_closed.push((k as u8, r.0, r.1));
                                }
                                chunk_counts[k] += 1;
                            }
                        }
                        let mut total_multi = 0usize;
                        let mut offsets = [0usize; 64];
                        let range_base = self.ranges.len();
                        for k in 0..w_len {
                            let c = chunk_counts[k];
                            let vreg_u32 = chunk_vregs[w_base + k];
                            let vreg = vreg_u32 as usize;
                            if c == 1 {
                                self.span[vreg].0 = single_range_val[k].0;
                                self.span[vreg].1 = single_range_val[k].1;
                            } else if c > 1 {
                                offsets[k] = range_base + total_multi;
                                total_multi += c as usize;
                            }
                        }
                        if total_multi > 0 {
                            self.ranges.resize(range_base + total_multi, (0, 0));
                            let mut cursors = offsets;
                            for &(k_u8, from, to) in &self.chunk_closed {
                                let k = k_u8 as usize;
                                let pos = cursors[k];
                                if pos > offsets[k] && self.ranges[pos - 1].1 + 1 >= from {
                                    if to > self.ranges[pos - 1].1 {
                                        self.ranges[pos - 1].1 = to;
                                    }
                                } else {
                                    self.ranges[pos] = (from, to);
                                    cursors[k] = pos + 1;
                                }
                            }
                            for k in 0..w_len {
                                if chunk_counts[k] > 1 {
                                    let vreg_u32 = chunk_vregs[w_base + k];
                                    let vreg = vreg_u32 as usize;
                                    let base = offsets[k];
                                    let len = cursors[k] - base;
                                    self.span[vreg].0 = self.ranges[base].0;
                                    self.span[vreg].1 = self.ranges[base + len - 1].1;
                                    if len > 1 {
                                        self.range_span[vreg] = (base as u32, len as u32);
                                        self.multi_range_vregs.push(vreg_u32);
                                        has_multi_range = true;
                                    }
                                }
                            }
                        }
                    }
                    chunk_start += chunk_len;
                }
                self.bit_slab = bit_slab;
                self.multi_vregs = multi_vregs;
                self.all_single_range = !has_multi_range;
                return;
            }
            let mut bit_slab = std::mem::take(&mut self.bit_slab);
            let total_u64 = 5 * block_count;
            if bit_slab.len() < total_u64 {
                bit_slab.resize(total_u64, 0);
            }
            let (bit_use, rest) = bit_slab[..total_u64].split_at_mut(block_count);
            let (bit_def, rest) = rest.split_at_mut(block_count);
            let (bit_live_in, rest) = rest.split_at_mut(block_count);
            let (bit_live_out, bit_occ) = rest.split_at_mut(block_count);
            let mut chunk_start = 0usize;
            while chunk_start < exposed_count {
                let chunk_len = (exposed_count - chunk_start).min(64);
                bit_use[..block_count].fill(0);
                bit_def[..block_count].fill(0);
                if self.has_backward_edge {
                    bit_live_in[..block_count].fill(0);
                }
                bit_occ[..block_count].fill(0);
                let mut occ_cur = [0usize; 64];
                let mut single_occ = [(0u32, 0u32, 0u32); 64];
                let mut chunk_vregs = [0u32; 64];
                let mut max_exposed_block = 0usize;
                for k in 0..chunk_len {
                    let midx = self.chunk_midx[chunk_start + k] as usize;
                    let vreg_u32 = multi_vregs[midx];
                    chunk_vregs[k] = vreg_u32;
                    let vreg = vreg_u32 as usize;
                    let bit = 1u64 << k;
                    let first = self.group_start[midx] as usize;
                    let last = self.group_start[midx + 1] as usize;
                    for &blk_u32 in &self.group[first..last] {
                        let blk = blk_u32 as usize;
                        bit_use[blk] |= bit;
                        if blk > max_exposed_block {
                            max_exposed_block = blk;
                        }
                    }
                    let single_def = self.track[vreg].def_block;
                    if any_multi && single_def == DEF_BLOCK_MULTI {
                        let d_first = self.def_group_start[midx] as usize;
                        let d_last = self.def_group_start[midx + 1] as usize;
                        for index in d_first..d_last {
                            bit_def[self.def_group[index] as usize] |= bit;
                        }
                    } else if single_def != DEF_BLOCK_NONE {
                        bit_def[single_def as usize] |= bit;
                    }
                    let (occ_first, occ_last) = if has_occurrences {
                        (self.occurrence_start[midx] as usize, self.occurrence_start[midx + 1] as usize)
                    } else {
                        (0, 0)
                    };
                    if occ_first < occ_last {
                        occ_cur[k] = occ_first;
                        for index in occ_first..occ_last {
                            bit_occ[self.occurrence_list[index].0 as usize] |= bit;
                        }
                    } else if self.track[vreg].home_block != u32::MAX {
                        let hb = self.track[vreg].home_block;
                        occ_cur[k] = usize::MAX;
                        single_occ[k] = (hb, self.span[vreg].0, self.span[vreg].1);
                        bit_occ[hb as usize] |= bit;
                    }
                }
                if !self.has_backward_edge {
                    let sweep = (max_exposed_block + 1).min(block_count);
                    if sweep < block_count {
                        bit_live_in[sweep..block_count].fill(0);
                        bit_live_out[sweep..block_count].fill(0);
                    }
                    for b in (0..sweep).rev() {
                        let edges = func.block_edges(b as u32);
                        let out = match edges.len() {
                            0 => 0u64,
                            1 => bit_live_in[edges[0].block as usize],
                            2 => bit_live_in[edges[0].block as usize] | bit_live_in[edges[1].block as usize],
                            _ => {
                                let mut o = 0u64;
                                for edge in edges {
                                    o |= bit_live_in[edge.block as usize];
                                }
                                o
                            }
                        };
                        bit_live_out[b] = out;
                        bit_live_in[b] = bit_use[b] | (out & !bit_def[b]);
                    }
                } else {
                    for _ in 0..=block_count {
                        let mut changed = false;
                        for b in (0..block_count).rev() {
                            let edges = func.block_edges(b as u32);
                            let out = match edges.len() {
                                0 => 0u64,
                                1 => bit_live_in[edges[0].block as usize],
                                2 => bit_live_in[edges[0].block as usize] | bit_live_in[edges[1].block as usize],
                                _ => {
                                    let mut o = 0u64;
                                    for edge in edges {
                                        o |= bit_live_in[edge.block as usize];
                                    }
                                    o
                                }
                            };
                            bit_live_out[b] = out;
                            let new_in = bit_use[b] | (out & !bit_def[b]);
                            if new_in != bit_live_in[b] {
                                bit_live_in[b] = new_in;
                                changed = true;
                            }
                        }
                        if !changed {
                            break;
                        }
                    }
                }
                assert!(bit_live_in[0] == 0, "vreg is used without a definition on some path");
                self.chunk_closed.clear();
                let mut open_mask = 0u64;
                let mut open_from = [0u32; 64];
                let mut chunk_counts = [0u32; 64];
                let mut single_range_val = [(0u32, 0u32); 64];
                for b in 0..block_count {
                    let li = bit_live_in[b];
                    let lo = bit_live_out[b];
                    let occ = bit_occ[b];
                    if (li | lo | occ | open_mask) == 0 {
                        continue;
                    }
                    let closing = open_mask & !li;
                    if closing != 0 {
                        let prev_end = self.block_pos[b - 1].1;
                        let mut m = closing;
                        while m != 0 {
                            let k = m.trailing_zeros() as usize;
                            m &= m - 1;
                            let r = (open_from[k], prev_end);
                            if chunk_counts[k] == 0 {
                                single_range_val[k] = r;
                            } else {
                                if chunk_counts[k] == 1 {
                                    self.chunk_closed.push((k as u8, single_range_val[k].0, single_range_val[k].1));
                                }
                                self.chunk_closed.push((k as u8, r.0, r.1));
                            }
                            chunk_counts[k] += 1;
                        }
                        open_mask &= li;
                    }
                    let mut pass_occ = open_mask & li & lo & occ;
                    while pass_occ != 0 {
                        let k = pass_occ.trailing_zeros() as usize;
                        pass_occ &= pass_occ - 1;
                        if occ_cur[k] != usize::MAX {
                            occ_cur[k] += 1;
                        }
                    }
                    let was_open = open_mask;
                    let mut ending = was_open & !lo;
                    if ending != 0 {
                        open_mask &= lo;
                        while ending != 0 {
                            let k = ending.trailing_zeros() as usize;
                            ending &= ending - 1;
                            let to = if (occ >> k) & 1 != 0 {
                                if occ_cur[k] == usize::MAX {
                                    single_occ[k].2
                                } else {
                                    let idx = occ_cur[k];
                                    occ_cur[k] += 1;
                                    self.occurrence_list[idx].2
                                }
                            } else {
                                self.block_pos[b].0
                            };
                            let r = (open_from[k], to);
                            if chunk_counts[k] == 0 {
                                single_range_val[k] = r;
                            } else {
                                if chunk_counts[k] == 1 {
                                    self.chunk_closed.push((k as u8, single_range_val[k].0, single_range_val[k].1));
                                }
                                self.chunk_closed.push((k as u8, r.0, r.1));
                            }
                            chunk_counts[k] += 1;
                        }
                    }
                    let mut starting = !was_open & (li | lo | occ);
                    while starting != 0 {
                        let k = starting.trailing_zeros() as usize;
                        starting &= starting - 1;
                        let (o_from, o_to) = if (occ >> k) & 1 != 0 {
                            if occ_cur[k] == usize::MAX {
                                (single_occ[k].1, single_occ[k].2)
                            } else {
                                let idx = occ_cur[k];
                                occ_cur[k] += 1;
                                (self.occurrence_list[idx].1, self.occurrence_list[idx].2)
                            }
                        } else {
                            (POSITION_NONE, 0)
                        };
                        let from = if (li >> k) & 1 != 0 { self.block_pos[b].0 } else { o_from };
                        if (lo >> k) & 1 != 0 {
                            open_from[k] = from;
                            open_mask |= 1u64 << k;
                        } else {
                            let r = (from, o_to);
                            assert!(from != POSITION_NONE && from <= o_to, "every live block produces a non-empty range");
                            if chunk_counts[k] == 0 {
                                single_range_val[k] = r;
                            } else {
                                if chunk_counts[k] == 1 {
                                    self.chunk_closed.push((k as u8, single_range_val[k].0, single_range_val[k].1));
                                }
                                self.chunk_closed.push((k as u8, r.0, r.1));
                            }
                            chunk_counts[k] += 1;
                        }
                    }
                }
                if open_mask != 0 {
                    let last_end = self.block_pos[block_count - 1].1;
                    while open_mask != 0 {
                        let k = open_mask.trailing_zeros() as usize;
                        open_mask &= open_mask - 1;
                        let r = (open_from[k], last_end);
                        if chunk_counts[k] == 0 {
                            single_range_val[k] = r;
                        } else {
                            if chunk_counts[k] == 1 {
                                self.chunk_closed.push((k as u8, single_range_val[k].0, single_range_val[k].1));
                            }
                            self.chunk_closed.push((k as u8, r.0, r.1));
                        }
                        chunk_counts[k] += 1;
                    }
                }
                let mut total_multi = 0usize;
                let mut offsets = [0usize; 64];
                let range_base = self.ranges.len();
                for k in 0..chunk_len {
                    let c = chunk_counts[k];
                    let vreg_u32 = chunk_vregs[k];
                    let vreg = vreg_u32 as usize;
                    if c == 1 {
                        self.span[vreg].0 = single_range_val[k].0;
                        self.span[vreg].1 = single_range_val[k].1;
                    } else if c > 1 {
                        offsets[k] = range_base + total_multi;
                        total_multi += c as usize;
                    }
                }
                if total_multi > 0 {
                    self.ranges.resize(range_base + total_multi, (0, 0));
                    let mut cursors = offsets;
                    for &(k_u8, from, to) in &self.chunk_closed {
                        let k = k_u8 as usize;
                        let pos = cursors[k];
                        if pos > offsets[k] && self.ranges[pos - 1].1 + 1 >= from {
                            if to > self.ranges[pos - 1].1 {
                                self.ranges[pos - 1].1 = to;
                            }
                        } else {
                            self.ranges[pos] = (from, to);
                            cursors[k] = pos + 1;
                        }
                    }
                    for k in 0..chunk_len {
                        if chunk_counts[k] > 1 {
                            let vreg_u32 = chunk_vregs[k];
                            let vreg = vreg_u32 as usize;
                            let base = offsets[k];
                            let len = cursors[k] - base;
                            self.span[vreg].0 = self.ranges[base].0;
                            self.span[vreg].1 = self.ranges[base + len - 1].1;
                            if len > 1 {
                                self.range_span[vreg] = (base as u32, len as u32);
                                self.multi_range_vregs.push(vreg_u32);
                                has_multi_range = true;
                            }
                        }
                    }
                }
                chunk_start += chunk_len;
            }
            self.bit_slab = bit_slab;
            self.multi_vregs = multi_vregs;
            self.all_single_range = !has_multi_range;
            return;
        }

        if has_exposed {
            self.ensure_preds(func);
        }
        for (midx, &vreg_u32) in multi_vregs.iter().enumerate() {
            let vreg = vreg_u32 as usize;
            if self.span[vreg].0 == POSITION_NONE {
                continue;
            }
            let range_base = self.ranges.len();
            let (first, last) = if has_exposed {
                (self.group_start[midx] as usize, self.group_start[midx + 1] as usize)
            } else {
                (0, 0)
            };
            if first == last {
                let occ_first = self.occurrence_start[midx] as usize;
                let occ_last = self.occurrence_start[midx + 1] as usize;
                let mut cur_from = POSITION_NONE;
                let mut cur_to = 0u32;
                for index in occ_first..occ_last {
                    let (_, from, to) = self.occurrence_list[index];
                    if cur_from == POSITION_NONE {
                        cur_from = from;
                        cur_to = to;
                    } else if cur_to + 1 >= from {
                        if to > cur_to {
                            cur_to = to;
                        }
                    } else {
                        self.ranges.push((cur_from, cur_to));
                        cur_from = from;
                        cur_to = to;
                    }
                }
                if self.ranges.len() == range_base {
                    if cur_from != POSITION_NONE {
                        self.span[vreg].0 = cur_from;
                        self.span[vreg].1 = cur_to;
                    }
                } else {
                    if cur_from != POSITION_NONE {
                        self.ranges.push((cur_from, cur_to));
                    }
                    let first_range = self.ranges[range_base];
                    let last_range = *self.ranges.last().expect("vreg has a range");
                    self.span[vreg].0 = first_range.0;
                    self.span[vreg].1 = last_range.1;
                    self.range_span[vreg] = (range_base as u32, (self.ranges.len() - range_base) as u32);
                    self.multi_range_vregs.push(vreg_u32);
                    has_multi_range = true;
                }
                continue;
            }

            self.liveness_stamp += 1;
            let stamp = self.liveness_stamp;
            let single_def = self.track[vreg].def_block;
            let multi_def = any_multi && single_def == DEF_BLOCK_MULTI;
            if multi_def {
                let d_first = self.def_group_start[midx] as usize;
                let d_last = self.def_group_start[midx + 1] as usize;
                for index in d_first..d_last {
                    self.block_marks[self.def_group[index] as usize][2] = stamp;
                }
            }
            self.worklist.clear();
            self.vreg_live_in.clear();
            for index in first..last {
                let block = self.group[index];
                if self.block_marks[block as usize][0] != stamp {
                    self.block_marks[block as usize][0] = stamp;
                    self.worklist.push(block);
                }
            }
            while let Some(block) = self.worklist.pop() {
                assert!(block != 0, "vreg v{vreg} is used without a definition on some path");
                self.vreg_live_in.push(block);
                let preds_first = self.preds_start[block as usize] as usize;
                let preds_last = self.preds_start[block as usize + 1] as usize;
                for index in preds_first..preds_last {
                    let pred = self.preds[index];
                    if !(back_edges_dropped && pred >= block) {
                        self.block_marks[pred as usize][1] = stamp;
                    }
                    let defined_here = if multi_def {
                        self.block_marks[pred as usize][2] == stamp
                    } else {
                        pred == single_def
                    };
                    if !defined_here && self.block_marks[pred as usize][0] != stamp {
                        self.block_marks[pred as usize][0] = stamp;
                        self.worklist.push(pred);
                    }
                }
            }

            let live_len = self.vreg_live_in.len();
            if live_len == 2 {
                if self.vreg_live_in[0] > self.vreg_live_in[1] {
                    self.vreg_live_in.swap(0, 1);
                }
            } else if live_len > 2 && !self.vreg_live_in.is_sorted() {
                self.vreg_live_in.sort_unstable();
            }

            let (occ_first, occ_last) = if has_occurrences {
                (self.occurrence_start[midx] as usize, self.occurrence_start[midx + 1] as usize)
            } else {
                (0, 0)
            };
            let single_occ = [(self.track[vreg].home_block, self.span[vreg].0, self.span[vreg].1)];
            let occ: &[(u32, u32, u32)] = if occ_first < occ_last {
                &self.occurrence_list[occ_first..occ_last]
            } else if self.track[vreg].home_block != u32::MAX {
                &single_occ
            } else {
                &[]
            };

            let mut live_at = 0usize;
            let mut occ_at = 0usize;
            let mut cur_from = POSITION_NONE;
            let mut cur_to = 0u32;
            while live_at < live_len || occ_at < occ.len() {
                let live_b = if live_at < live_len { self.vreg_live_in[live_at] } else { u32::MAX };
                let occ_b = if occ_at < occ.len() { occ[occ_at].0 } else { u32::MAX };
                let block = live_b.min(occ_b);
                let is_live_in = live_b == block;
                if is_live_in {
                    live_at += 1;
                }
                let (first_o, last_o) = if occ_b == block {
                    let (_, f, l) = occ[occ_at];
                    occ_at += 1;
                    (f, l)
                } else {
                    (POSITION_NONE, 0)
                };
                let live_out = self.block_marks[block as usize][1] == stamp;
                let from = if is_live_in { self.block_pos[block as usize].0 } else { first_o };
                let to = if live_out { self.block_pos[block as usize].1 } else { last_o };
                assert!(from != POSITION_NONE && from <= to, "every live block produces a non-empty range");
                if cur_from == POSITION_NONE {
                    cur_from = from;
                    cur_to = to;
                } else if cur_to + 1 >= from {
                    if to > cur_to {
                        cur_to = to;
                    }
                } else {
                    self.ranges.push((cur_from, cur_to));
                    cur_from = from;
                    cur_to = to;
                }
            }
            if self.ranges.len() == range_base {
                if cur_from != POSITION_NONE {
                    self.span[vreg].0 = cur_from;
                    self.span[vreg].1 = cur_to;
                }
            } else {
                if cur_from != POSITION_NONE {
                    self.ranges.push((cur_from, cur_to));
                }
                let first_range = self.ranges[range_base];
                let last_range = *self.ranges.last().expect("vreg has a range");
                self.span[vreg].0 = first_range.0;
                self.span[vreg].1 = last_range.1;
                self.range_span[vreg] = (range_base as u32, (self.ranges.len() - range_base) as u32);
                self.multi_range_vregs.push(vreg_u32);
                has_multi_range = true;
            }
        }
        self.multi_vregs = multi_vregs;
        self.all_single_range = !has_multi_range;
    }

    #[inline(always)]
    fn vreg_ranges(&self, vreg: u32) -> std::ops::Range<usize> {
        let (base, len) = self.range_span[vreg as usize];
        base as usize..(base + len) as usize
    }

    #[inline(always)]
    fn vreg_is_single(&self, vreg: u32) -> bool {
        self.all_single_range || self.range_span[vreg as usize].1 == 0
    }

    fn build_refs<I: MachInst>(&mut self, func: &MachFunction<I>) {
        let vreg_count = func.vreg_classes.len();
        let total_ops = self.operands.len();
        self.operand_inst.clear();
        if self.operand_inst.capacity() < total_ops {
            self.operand_inst.reserve(total_ops);
        }
        reset(&mut self.refs_start, vreg_count + 1, 0);
        let track_mod = !self.use_weight_built;
        if track_mod {
            reset(&mut self.vreg_has_mod, vreg_count, 0);
        }
        let inst_count = func.insts.len();
        for inst in 0..inst_count {
            let s = self.operand_starts[inst] as usize;
            let e = self.operand_starts[inst + 1] as usize;
            let inst_u32 = inst as u32;
            for operand in &self.operands[s..e] {
                self.operand_inst.push(inst_u32);
                if let Reg::Virtual(vreg) = operand.reg {
                    let idx = vreg.index();
                    self.refs_start[idx + 1] += 1;
                    if track_mod && operand.kind == OperandKind::Mod {
                        self.vreg_has_mod[idx] = 1;
                    }
                }
            }
        }
        for index in 0..vreg_count {
            self.refs_start[index + 1] += self.refs_start[index];
        }
        resize_dirty(&mut self.refs, self.refs_start[vreg_count] as usize, 0);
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

    fn ensure_weights<I: MachInst>(&mut self, func: &MachFunction<I>) {
        if self.weights_built {
            return;
        }
        let vreg_count = func.vreg_classes.len();
        self.ensure_use_weight(func);
        resize_dirty(&mut self.weight, vreg_count, 0);
        for vreg in 0..vreg_count {
            if self.span[vreg].0 == POSITION_NONE {
                self.weight[vreg] = 0;
                continue;
            }
            let uses = self.use_weight[vreg];
            let length: u64 = if self.vreg_is_single(vreg as u32) {
                u64::from(self.span[vreg].1 - self.span[vreg].0) + 1
            } else {
                self.ranges[self.vreg_ranges(vreg as u32)]
                    .iter()
                    .map(|(from, to)| u64::from(to - from) + 1)
                    .sum()
            };
            let eff_len = if self.vreg_max_depth[vreg] > 0 {
                length.min(LOOP_SPAN_DENOM_CAP)
            } else {
                length
            };
            let denom = spill_span_denom(eff_len);
            let mut w = uses.saturating_mul(SPILL_WEIGHT_SCALE) / denom;
            let remat = self.remat_def[vreg];
            if remat != INST_NONE {
                let rcost = func.insts[remat as usize].remat_cost();
                if rcost >= 3 && self.vreg_max_depth[vreg] > 0 {
                    w /= 2;
                } else if rcost >= 2 && self.vreg_max_depth[vreg] > 0 {
                    w /= 4;
                } else {
                    w /= 16;
                }
            }
            self.weight[vreg] = if uses > 0 { w.max(1) } else { 0 };
        }
        self.weights_built = true;
    }

    fn ensure_refs<I: MachInst>(&mut self, func: &MachFunction<I>) {
        if !self.refs_built {
            self.build_refs(func);
            reset(&mut self.operand_pregs, self.operands.len(), PREG_NONE);
            reset(&mut self.last_tiny_preg, func.vreg_classes.len(), PREG_NONE);
            if !self.weights_built {
                self.ensure_weights(func);
            }
            self.refs_built = true;
        }
    }

    fn ensure_use_weight<I: MachInst>(&mut self, func: &MachFunction<I>) {
        if self.use_weight_built {
            return;
        }
        self.use_weight_built = true;
        let vreg_count = func.vreg_classes.len();
        let has_edges = func.blocks.len() > 1 && (!func.params.is_empty() || !func.edge_args.is_empty());
        let track_mod = !self.refs_built;
        reset(&mut self.use_weight, vreg_count, 0);
        reset(&mut self.vreg_max_depth, vreg_count, 0);
        if track_mod {
            reset(&mut self.vreg_has_mod, vreg_count, 0);
        }
        for (block_index, block) in func.blocks.iter().enumerate() {
            let bw = self.block_weight(block_index);
            let bdepth = if self.multi_block && self.has_loop_depths && !self.block_info[block_index].cold {
                self.block_info[block_index].loop_depth.min(u16::from(u8::MAX)) as u8
            } else {
                0
            };
            let op_start = self.operand_starts[block.insts_start as usize] as usize;
            let op_end = self.operand_starts[block.insts_end as usize] as usize;
            for operand in &self.operands[op_start..op_end] {
                if let Reg::Virtual(vreg) = operand.reg {
                    let idx = vreg.index();
                    let add = if operand.kind == OperandKind::Mod {
                        if track_mod {
                            self.vreg_has_mod[idx] = 1;
                        }
                        bw.saturating_mul(2)
                    } else {
                        bw
                    };
                    let slot = &mut self.use_weight[idx];
                    *slot = slot.saturating_add(add);
                    if bdepth > self.vreg_max_depth[idx] {
                        self.vreg_max_depth[idx] = bdepth;
                    }
                }
            }
            if has_edges {
                for param in func.block_params(block_index as u32) {
                    let idx = param.index();
                    let slot = &mut self.use_weight[idx];
                    *slot = slot.saturating_add(bw);
                    if bdepth > self.vreg_max_depth[idx] {
                        self.vreg_max_depth[idx] = bdepth;
                    }
                }
                for edge in func.block_edges(block_index as u32) {
                    let ew = if edge.block <= block_index as u32 {
                        bw.saturating_mul(2)
                    } else {
                        bw.min(self.block_weight(edge.block as usize))
                    };
                    let target_params = func.block_params(edge.block);
                    for (param, arg) in target_params.iter().zip(func.edge_args_of(edge)) {
                        if param == arg {
                            continue;
                        }
                        let aidx = arg.index();
                        let aslot = &mut self.use_weight[aidx];
                        *aslot = aslot.saturating_add(ew);
                        if bdepth > self.vreg_max_depth[aidx] {
                            self.vreg_max_depth[aidx] = bdepth;
                        }
                        let pidx = param.index();
                        let pslot = &mut self.use_weight[pidx];
                        *pslot = pslot.saturating_add(ew);
                        if bdepth > self.vreg_max_depth[pidx] {
                            self.vreg_max_depth[pidx] = bdepth;
                        }
                    }
                }
            }
        }
    }

    fn elide_redundant_reloads<I: MachInst>(&mut self, func: &MachFunction<I>, out: &mut Allocation) {
        let edits = std::mem::take(&mut out.edits);
        let mut kept = std::mem::take(&mut self.edit_sort_buf);
        kept.clear();
        kept.reserve(edits.len());
        let keep_clobbered = nanorust_sim_core::armed(nanorust_sim_core::Canary::AllocatorReloadKeepsClobbered);
        let mut cursor = 0usize;
        let mut last_end = 0u32;
        for block in &func.blocks {
            assert!(block.insts_start >= last_end, "machine blocks are laid out in instruction order");
            last_end = block.insts_end;
            let mut holds = [SLOT_HELD_NONE; PREG_COUNT];
            while cursor < edits.len() && edits[cursor].inst < block.insts_start {
                kept.push(edits[cursor]);
                cursor += 1;
            }
            for inst in block.insts_start..block.insts_end {
                while cursor < edits.len() && edits[cursor].inst == inst && !edits[cursor].after {
                    let edit = edits[cursor];
                    cursor += 1;
                    if edit.stage == EDIT_STAGE_OPERAND
                        && let (Location::Slot(slot), Location::Reg(preg)) = (edit.from, edit.to)
                        && holds[preg.index()] == slot
                    {
                        continue;
                    }
                    track_held_slot(&mut holds, &edit);
                    kept.push(edit);
                }
                let start = out.operand_starts[inst as usize] as usize;
                let end = out.operand_starts[inst as usize + 1] as usize;
                for index in start..end {
                    if self.operands[index].kind != OperandKind::Use {
                        holds[out.operand_pregs[index].index()] = SLOT_HELD_NONE;
                    }
                }
                let mut clobbers = if keep_clobbered {
                    0
                } else {
                    func.insts[inst as usize].clobbers().0
                };
                while clobbers != 0 {
                    holds[clobbers.trailing_zeros() as usize] = SLOT_HELD_NONE;
                    clobbers &= clobbers - 1;
                }
                while cursor < edits.len() && edits[cursor].inst == inst {
                    let edit = edits[cursor];
                    cursor += 1;
                    track_held_slot(&mut holds, &edit);
                    kept.push(edit);
                }
            }
        }
        kept.extend_from_slice(&edits[cursor..]);
        assert!(kept.len() <= edits.len(), "reload elision only removes edits");
        out.edits = kept;
        self.edit_sort_buf = edits;
    }

    fn sort_edits(&mut self, edits: &mut Vec<Edit>) {
        let len = edits.len();
        if len <= 32 {
            for i in 1..len {
                let cur = edits[i];
                let key = (cur.inst, cur.after, cur.stage);
                let mut j = i;
                while j > 0 {
                    let prev = edits[j - 1];
                    if (prev.inst, prev.after, prev.stage) <= key {
                        break;
                    }
                    edits[j] = prev;
                    j -= 1;
                }
                edits[j] = cur;
            }
            return;
        }
        self.edit_sort_keys.clear();
        if self.edit_sort_keys.capacity() < len {
            self.edit_sort_keys.reserve(len);
        }
        for (idx, edit) in edits.iter().enumerate() {
            let key = (u64::from(edit.inst) << 16) | (u64::from(edit.after) << 8) | u64::from(edit.stage);
            self.edit_sort_keys.push((key, idx as u32));
        }
        self.edit_sort_keys.sort_unstable();
        self.edit_sort_buf.clear();
        if self.edit_sort_buf.capacity() < len {
            self.edit_sort_buf.reserve(len);
        }
        for &(_, idx) in &self.edit_sort_keys {
            self.edit_sort_buf.push(edits[idx as usize]);
        }
        std::mem::swap(edits, &mut self.edit_sort_buf);
    }

    #[inline(always)]
    fn current_contains(&self, pos: u32) -> bool {
        let cur = self.current_slice();
        if cur.len() == 1 {
            return cur[0].0 <= pos && pos <= cur[0].1;
        }
        let at = cur.partition_point(|r| r.1 < pos);
        at < cur.len() && cur[at].0 <= pos
    }

    #[inline(always)]
    fn vreg_contains_pos(&self, vreg: u32, pos: u32) -> bool {
        if self.vreg_is_single(vreg) {
            let s = self.span[vreg as usize].0;
            return s != POSITION_NONE && s <= pos && pos <= self.span[vreg as usize].1;
        }
        let ranges = &self.ranges[self.vreg_ranges(vreg)];
        let at = ranges.partition_point(|r| r.1 < pos);
        at < ranges.len() && ranges[at].0 <= pos
    }

    fn build_fixed<I: MachInst>(&mut self, func: &MachFunction<I>, out: &mut Allocation) {
        for preg in self.fixed_touched.iter() {
            let idx = preg.index();
            self.fixed_span[idx] = (0, 0);
            self.fixed_end[idx] = 0;
            self.next_busy_from[idx] = u32::MAX;
        }
        for preg in self.clobber_touched.iter() {
            let idx = preg.index();
            self.clobber_span[idx] = (0, 0);
            self.clobber_end[idx] = 0;
            self.next_busy_from[idx] = u32::MAX;
        }
        self.fixed_raw.clear();
        self.fixed_data.clear();
        self.fixed_meta.clear();
        self.clobber_raw.clear();
        self.clobber_data.clear();
        self.fixed_touched = PRegSet::EMPTY;
        self.clobber_touched = PRegSet::EMPTY;
        self.call_clobber_set = PRegSet::EMPTY;
        self.call_clobbers.clear();
        self.call_clobber_end = 0;
        self.invoke_pads.clear();
        self.pad_safe_built = false;
        self.non_uniform_pad = false;
        if self.physical.is_empty() && self.clobber_insts.is_empty() {
            return;
        }
        let mut open = PRegSet::EMPTY;
        let mut open_block = u32::MAX;
        let multi = self.multi_block;
        for position in 0..self.physical.len() {
            let (index_u32, inst) = self.physical[position];
            let operand = self.operands[index_u32 as usize];
            let Reg::Physical(preg) = operand.reg else {
                unreachable!("the physical list holds physical operands");
            };
            let block = if multi { self.inst_block[inst as usize] } else { 0 };
            if block != open_block {
                self.close_fixed(open);
                open = PRegSet::EMPTY;
                open_block = block;
            }
            let entry = self.block_pos[block as usize].0;
            out.used.insert(preg);
            open.insert(preg);
            let use_pos = use_position(inst, block);
            let (use_at, def_at) = match operand.kind {
                OperandKind::Use => (use_pos, use_pos),
                OperandKind::Def => (use_pos + 1, use_pos + 1),
                OperandKind::Mod => (use_pos, use_pos + 1),
            };
            let slot = preg.index();
            if operand.kind != OperandKind::Def {
                if self.fixed_open[slot].0 == POSITION_NONE {
                    self.fixed_open[slot] = (entry, use_at);
                    self.fixed_open_inst[slot] = (INST_NONE, inst);
                }
                if use_at > self.fixed_open[slot].1 {
                    self.fixed_open[slot].1 = use_at;
                    self.fixed_open_inst[slot].1 = inst;
                }
            }
            if operand.kind != OperandKind::Use {
                if operand.kind == OperandKind::Def && self.fixed_open[slot].0 != POSITION_NONE {
                    let range = self.fixed_open[slot];
                    let insts = self.fixed_open_inst[slot];
                    self.fixed_raw.push((slot as u8, range.0, range.1, insts.0, insts.1));
                    self.fixed_touched.insert(preg);
                }
                if operand.kind == OperandKind::Def || self.fixed_open[slot].0 == POSITION_NONE {
                    self.fixed_open[slot] = (def_at, def_at);
                    self.fixed_open_inst[slot] = (inst, inst);
                }
                if def_at > self.fixed_open[slot].1 {
                    self.fixed_open[slot].1 = def_at;
                    self.fixed_open_inst[slot].1 = inst;
                }
            }
        }
        self.close_fixed(open);
        if !self.clobber_insts.is_empty() {
            let mut targets = std::mem::take(&mut self.targets);
            let mut non_uniform_pad = false;
            for position in 0..self.clobber_insts.len() {
                let (inst, clobbers) = self.clobber_insts[position];
                let block = if multi { self.inst_block[inst as usize] } else { 0 };
                let def_at = use_position(inst, block) + 1;
                let is_term = func.insts[inst as usize].is_terminator();
                targets.clear();
                if multi {
                    func.insts[inst as usize].branch_targets(&mut targets);
                }
                let has_targets = !targets.is_empty();
                let hard_fixed = has_targets && is_term;
                if !hard_fixed && clobbers.0.count_ones() >= 4 {
                    if self.call_clobber_set.is_empty() {
                        self.call_clobber_set = clobbers;
                        out.used.0 |= clobbers.0;
                    }
                    if clobbers == self.call_clobber_set {
                        self.call_clobbers.push((def_at, inst));
                        if has_targets {
                            for &pad in &targets {
                                self.invoke_pads.push((def_at, pad, block));
                            }
                        }
                        continue;
                    }
                }
                out.used.0 |= clobbers.0;
                let relevant = PRegSet(clobbers.0 & self.allocatable_mask);
                for preg in relevant.iter() {
                    if !has_targets {
                        self.clobber_raw.push((preg.index() as u8, def_at, inst));
                        self.clobber_touched.insert(preg);
                    } else {
                        self.fixed_raw.push((preg.index() as u8, def_at, def_at, INST_NONE, INST_NONE));
                        self.fixed_touched.insert(preg);
                        non_uniform_pad = true;
                    }
                }
            }
            self.call_clobber_end = self.call_clobbers.last().map_or(0, |p| p.0);
            self.non_uniform_pad = non_uniform_pad;
            self.targets = targets;
        }
        if !self.fixed_raw.is_empty() {
            let raw_len = self.fixed_raw.len();
            if raw_len == self.fixed_touched.0.count_ones() as usize {
                resize_dirty(&mut self.fixed_data, raw_len, (0, 0));
                resize_dirty(&mut self.fixed_meta, raw_len, (INST_NONE, INST_NONE));
                for (i, &(p, from, to, fi, li)) in self.fixed_raw.iter().enumerate() {
                    let idx = p as usize;
                    self.fixed_data[i] = (from, to);
                    self.fixed_meta[i] = (fi, li);
                    self.fixed_span[idx] = (i as u32, i as u32 + 1);
                    self.fixed_end[idx] = to;
                }
            } else {
                let mut counts = [0u32; PREG_COUNT];
                for &(p, _, _, _, _) in &self.fixed_raw {
                    counts[p as usize] += 1;
                }
                let mut cursor = [0u32; PREG_COUNT];
                let mut total = 0u32;
                for preg in self.fixed_touched.iter() {
                    let idx = preg.index();
                    cursor[idx] = total;
                    self.fixed_span[idx] = (total, total + counts[idx]);
                    total += counts[idx];
                }
                resize_dirty(&mut self.fixed_data, total as usize, (0, 0));
                resize_dirty(&mut self.fixed_meta, total as usize, (INST_NONE, INST_NONE));
                for &(p, from, to, fi, li) in &self.fixed_raw {
                    let at = &mut cursor[p as usize];
                    self.fixed_data[*at as usize] = (from, to);
                    self.fixed_meta[*at as usize] = (fi, li);
                    *at += 1;
                }
                for preg in self.fixed_touched.iter() {
                    let idx = preg.index();
                    let (s, e) = self.fixed_span[idx];
                    let start = s as usize;
                    let end = e as usize;
                    let len = end - start;
                    if len == 1 {
                        self.fixed_end[idx] = self.fixed_data[start].1;
                        continue;
                    }
                    if !self.fixed_data[start..end].is_sorted() {
                        let mut combined: Vec<(u32, u32, u32, u32)> = (start..end)
                            .map(|k| {
                                (
                                    self.fixed_data[k].0,
                                    self.fixed_data[k].1,
                                    self.fixed_meta[k].0,
                                    self.fixed_meta[k].1,
                                )
                            })
                            .collect();
                        combined.sort_unstable();
                        for (k, &(a, b, fi, li)) in combined.iter().enumerate() {
                            self.fixed_data[start + k] = (a, b);
                            self.fixed_meta[start + k] = (fi, li);
                        }
                    }
                    let mut merged = 0usize;
                    for index in 0..len {
                        let range = self.fixed_data[start + index];
                        let meta = self.fixed_meta[start + index];
                        if merged > 0 && range.0 <= self.fixed_data[start + merged - 1].1 {
                            if range.1 > self.fixed_data[start + merged - 1].1 {
                                self.fixed_data[start + merged - 1].1 = range.1;
                            }
                            let pm = self.fixed_meta[start + merged - 1];
                            if pm.0 == INST_NONE || meta.0 == INST_NONE || self.inst_block_of(pm.0) != self.inst_block_of(meta.0) {
                                self.fixed_meta[start + merged - 1] = (INST_NONE, INST_NONE);
                            } else {
                                self.fixed_meta[start + merged - 1] = (pm.0.min(meta.0), pm.1.max(meta.1));
                            }
                        } else {
                            self.fixed_data[start + merged] = range;
                            self.fixed_meta[start + merged] = meta;
                            merged += 1;
                        }
                    }
                    self.fixed_span[idx] = (s, s + merged as u32);
                    self.fixed_end[idx] = if merged > 0 { self.fixed_data[start + merged - 1].1 } else { 0 };
                }
            }
        }
        if !self.clobber_raw.is_empty() {
            let mut counts = [0u32; PREG_COUNT];
            for &(p, _, _) in &self.clobber_raw {
                counts[p as usize] += 1;
            }
            let mut cursor = [0u32; PREG_COUNT];
            let mut total = 0u32;
            for preg in self.clobber_touched.iter() {
                let idx = preg.index();
                cursor[idx] = total;
                self.clobber_span[idx] = (total, total + counts[idx]);
                total += counts[idx];
            }
            resize_dirty(&mut self.clobber_data, total as usize, (0, 0));
            for &(p, def_at, inst) in &self.clobber_raw {
                let at = &mut cursor[p as usize];
                self.clobber_data[*at as usize] = (def_at, inst);
                *at += 1;
            }
            for preg in self.clobber_touched.iter() {
                let idx = preg.index();
                let (s, e) = self.clobber_span[idx];
                if e > s {
                    self.clobber_end[idx] = self.clobber_data[e as usize - 1].0;
                }
            }
        }
    }

    fn close_fixed(&mut self, open: PRegSet) {
        for preg in open.iter() {
            let slot = preg.index();
            if self.fixed_open[slot].0 != POSITION_NONE {
                let range = self.fixed_open[slot];
                let insts = self.fixed_open_inst[slot];
                self.fixed_raw.push((slot as u8, range.0, range.1, insts.0, insts.1));
                self.fixed_touched.insert(preg);
                self.fixed_open[slot] = (POSITION_NONE, 0);
                self.fixed_open_inst[slot] = (INST_NONE, INST_NONE);
            }
        }
    }

    fn build_weights<I: MachInst>(&mut self, func: &MachFunction<I>) {
        let block_count = func.blocks.len();
        self.any_cold_block = false;
        self.uniform_weights = false;
        self.has_loop_depths = false;
        if !self.multi_block {
            self.uniform_weights = true;
            if self.block_info.is_empty() {
                self.block_info.push(BlockInfo::EMPTY);
            }
            self.block_info[0].loop_weight = HOT_BASE_WEIGHT;
            self.block_info[0].cold = false;
            if !self.call_clobbers.is_empty() {
                let n = func.vreg_classes.len();
                if self.vreg_hot_call.len() < n {
                    self.vreg_hot_call.resize(n, 0);
                }
                for &v in &self.vreg_hot_call_dirty {
                    self.vreg_hot_call[v as usize] = 0;
                }
                self.vreg_hot_call_dirty.clear();
            }
            return;
        }
        let any_cold = !func.cold.is_empty();
        if !any_cold && !self.has_backward_edge {
            self.uniform_weights = true;
            if !self.call_clobbers.is_empty() {
                let n = func.vreg_classes.len();
                if self.vreg_hot_call.len() < n {
                    self.vreg_hot_call.resize(n, 0);
                }
                for &v in &self.vreg_hot_call_dirty {
                    self.vreg_hot_call[v as usize] = 0;
                }
                self.vreg_hot_call_dirty.clear();
            }
            return;
        }
        if self.block_info.len() < block_count {
            self.block_info.resize(block_count, BlockInfo::EMPTY);
        }
        if any_cold {
            for (block, slot) in self.block_info[..block_count].iter_mut().enumerate() {
                slot.cold = func.cold.contains(block);
                slot.loop_depth = 0;
            }
        } else {
            for slot in &mut self.block_info[..block_count] {
                slot.cold = false;
                slot.loop_depth = 0;
            }
        }
        self.block_info[0].cold = false;
        if any_cold {
            self.any_cold_block = true;
            for _ in 0..COLD_PROPAGATE_PASSES_MAX {
                let mut changed = false;
                for block in (1..block_count).rev() {
                    if self.block_info[block].cold {
                        continue;
                    }
                    let edges = func.block_edges(block as u32);
                    if !edges.is_empty() && edges.iter().all(|edge| self.block_info[edge.block as usize].cold) {
                        self.block_info[block].cold = true;
                        changed = true;
                    }
                }
                if !changed {
                    break;
                }
            }
        }
        if self.has_backward_edge {
            self.has_loop_depths = true;
            if self.dfs_epoch > u32::MAX - 4 {
                for b in &mut self.block_info[..block_count] {
                    b.dfs_stamp = 0;
                }
                self.dfs_epoch = 0;
            }
            let dfs_active = self.dfs_epoch + 1;
            let dfs_done = dfs_active + 1;
            self.dfs_epoch = dfs_done;
            self.dfs_stack.clear();
            self.back_edges.clear();
            self.block_info[0].dfs_stamp = dfs_active;
            self.dfs_stack.push((0, 0));
            while let Some((block, edge_idx)) = self.dfs_stack.last_mut() {
                let b = *block;
                let edges = func.block_edges(b);
                if *edge_idx < edges.len() {
                    let target = edges[*edge_idx].block;
                    *edge_idx += 1;
                    let st = self.block_info[target as usize].dfs_stamp;
                    if st < dfs_active {
                        self.block_info[target as usize].dfs_stamp = dfs_active;
                        self.dfs_stack.push((target, 0));
                    } else if st == dfs_active {
                        self.back_edges.push((b, target));
                    }
                } else {
                    self.block_info[b as usize].dfs_stamp = dfs_done;
                    self.dfs_stack.pop();
                }
            }
            if !self.back_edges.is_empty() {
                self.ensure_preds(func);
                if self.block_marks.len() < block_count {
                    self.block_marks.resize(block_count, [0; 4]);
                }
                if self.loop_stamp > u32::MAX - (self.back_edges.len() as u32).saturating_add(4) {
                    for m in &mut self.block_marks[..block_count] {
                        m[3] = 0;
                    }
                    self.loop_stamp = 0;
                }
                if self.back_edges.len() > 1 {
                    self.back_edges.sort_unstable_by_key(|&(latch, header)| (header, latch));
                }
                let mut index = 0usize;
                while index < self.back_edges.len() {
                    let header = self.back_edges[index].1;
                    let mut group_end = index + 1;
                    while group_end < self.back_edges.len() && self.back_edges[group_end].1 == header {
                        group_end += 1;
                    }
                    if self.block_info[header as usize].cold {
                        index = group_end;
                        continue;
                    }
                    self.loop_stamp += 1;
                    let stamp = self.loop_stamp;
                    self.loop_queue.clear();
                    let mut any_hot = false;
                    for edge_i in index..group_end {
                        let latch = self.back_edges[edge_i].0;
                        if self.block_info[latch as usize].cold {
                            continue;
                        }
                        if !any_hot {
                            any_hot = true;
                            self.block_marks[header as usize][3] = stamp;
                            self.block_info[header as usize].loop_depth = self.block_info[header as usize].loop_depth.saturating_add(1);
                        }
                        if latch != header && self.block_marks[latch as usize][3] != stamp {
                            self.block_marks[latch as usize][3] = stamp;
                            self.block_info[latch as usize].loop_depth = self.block_info[latch as usize].loop_depth.saturating_add(1);
                            self.loop_queue.push(latch);
                        }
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
                            let bi = &mut self.block_info[pi];
                            if (pi != 0 || header == 0) && bi.dfs_stamp == dfs_done && !bi.cold && self.block_marks[pi][3] != stamp {
                                self.block_marks[pi][3] = stamp;
                                bi.loop_depth = bi.loop_depth.saturating_add(1);
                                self.loop_queue.push(pred);
                            }
                        }
                    }
                    index = group_end;
                }
            }
            for bi in &mut self.block_info[..block_count] {
                if bi.cold {
                    bi.loop_weight = 1;
                    bi.save_weight = 1;
                } else {
                    let depth = u32::from(bi.loop_depth).min(LOOP_DEPTH_WEIGHTED_MAX);
                    let base = if depth > 0 {
                        HOT_BASE_WEIGHT.saturating_mul(6)
                    } else {
                        HOT_BASE_WEIGHT
                    };
                    let w = base << (5 * depth);
                    bi.loop_weight = w;
                    bi.save_weight = w;
                }
            }
            if self.preds_built {
                for b in 1..block_count {
                    let bi = self.block_info[b];
                    if bi.cold || bi.loop_depth == 0 {
                        continue;
                    }
                    let ps = self.preds_start[b] as usize;
                    let pe = self.preds_start[b + 1] as usize;
                    if pe - ps != 1 {
                        continue;
                    }
                    let pred = self.preds[ps];
                    if pred as usize == b || self.block_info[pred as usize].loop_depth != bi.loop_depth {
                        continue;
                    }
                    let pred_edges = func.block_edges(pred);
                    if pred_edges.len() != 2 {
                        continue;
                    }
                    let other = if pred_edges[0].block == b as u32 {
                        pred_edges[1].block
                    } else if pred_edges[1].block == b as u32 {
                        pred_edges[0].block
                    } else {
                        continue;
                    };
                    if other == b as u32 || self.block_info[other as usize].cold {
                        continue;
                    }
                    let other_stays = self.block_info[other as usize].loop_depth >= bi.loop_depth;
                    if !other_stays {
                        continue;
                    }
                    let mut chain = [0u32; 8];
                    let mut chain_len = 0usize;
                    let mut cur = b as u32;
                    let mut discount = 0u8;
                    while chain_len < chain.len() {
                        chain[chain_len] = cur;
                        chain_len += 1;
                        let edges = func.block_edges(cur);
                        let mut hot0 = u32::MAX;
                        let mut hot1 = u32::MAX;
                        let mut hot_cnt = 0usize;
                        for e in edges {
                            if !self.block_info[e.block as usize].cold {
                                if hot_cnt == 0 {
                                    hot0 = e.block;
                                } else if hot_cnt == 1 {
                                    hot1 = e.block;
                                }
                                hot_cnt += 1;
                            }
                        }
                        if hot_cnt == 1 {
                            if hot0 == other {
                                discount = 1;
                                break;
                            }
                            let next = hot0 as usize;
                            if next == b
                                || self.block_info[next].loop_depth != bi.loop_depth
                                || (self.preds_start[next + 1] - self.preds_start[next]) != 1
                                || self.preds[self.preds_start[next] as usize] != cur
                            {
                                break;
                            }
                            cur = hot0;
                        } else if hot_cnt == 2 {
                            let e0 = self.block_info[hot0 as usize].loop_depth < bi.loop_depth;
                            let e1 = self.block_info[hot1 as usize].loop_depth < bi.loop_depth;
                            let r0 = hot0 == other;
                            let r1 = hot1 == other;
                            if (e0 && r1) || (e1 && r0) {
                                discount = 2;
                            }
                            break;
                        } else {
                            break;
                        }
                    }
                    if discount == 2 {
                        for &cb in &chain[..chain_len] {
                            let w = (self.block_info[cb as usize].loop_weight / 2).max(HOT_BASE_WEIGHT);
                            self.block_info[cb as usize].loop_weight = w;
                            self.block_info[cb as usize].save_weight = self.block_info[cb as usize].save_weight.min(w);
                        }
                    } else if discount == 1 {
                        for &cb in &chain[..chain_len] {
                            let w = (self.block_info[cb as usize].loop_weight * 3 / 4).max(HOT_BASE_WEIGHT);
                            self.block_info[cb as usize].loop_weight = w;
                            self.block_info[cb as usize].save_weight = self.block_info[cb as usize].save_weight.min(w);
                        }
                    }
                }
            }
            if !self.call_clobbers.is_empty() && self.preds_built {
                if self.block_marks.len() < block_count {
                    self.block_marks.resize(block_count, [0; 4]);
                }
                if self.liveness_stamp >= u32::MAX - 4 {
                    for m in &mut self.block_marks[..block_count] {
                        m[0] = 0;
                        m[1] = 0;
                        m[2] = 0;
                    }
                    self.liveness_stamp = 0;
                }
                self.liveness_stamp += 1;
                let call_stamp = self.liveness_stamp;
                for &(_, call_inst) in &self.call_clobbers {
                    let b = self.inst_block[call_inst as usize] as usize;
                    self.block_marks[b][2] = call_stamp;
                }
                for s in 0..block_count {
                    let sbi = self.block_info[s];
                    if sbi.cold || sbi.loop_depth == 0 {
                        continue;
                    }
                    let s_edges = func.block_edges(s as u32);
                    if s_edges.len() < 4 {
                        continue;
                    }
                    if self.loop_stamp > u32::MAX - 8 {
                        for m in &mut self.block_marks[..block_count] {
                            m[3] = 0;
                        }
                        self.loop_stamp = 0;
                    }
                    self.loop_stamp += 1;
                    let arm_stamp = self.loop_stamp;
                    let mut distinct_arms = 0u64;
                    for e in s_edges {
                        let t = e.block as usize;
                        if t == s
                            || self.block_info[t].cold
                            || self.block_info[t].loop_depth < sbi.loop_depth
                            || self.block_marks[t][3] == arm_stamp
                        {
                            continue;
                        }
                        let ps = self.preds_start[t] as usize;
                        let pe = self.preds_start[t + 1] as usize;
                        if ps < pe
                            && self.preds[ps..pe]
                                .iter()
                                .all(|&p| p as usize == s || self.block_info[p as usize].cold)
                        {
                            self.block_marks[t][3] = arm_stamp;
                            distinct_arms += 1;
                        }
                    }
                    if distinct_arms < 4 {
                        continue;
                    }
                    self.loop_stamp += 1;
                    let pre_stamp = self.loop_stamp;
                    self.loop_queue.clear();
                    self.block_marks[0][3] = pre_stamp;
                    self.loop_queue.push(0);
                    let mut q_idx = 0usize;
                    while q_idx < self.loop_queue.len() {
                        let cur = self.loop_queue[q_idx] as usize;
                        q_idx += 1;
                        if cur == s {
                            continue;
                        }
                        for e in func.block_edges(cur as u32) {
                            let nxt = e.block as usize;
                            if !self.block_info[nxt].cold && self.block_marks[nxt][3] != pre_stamp {
                                self.block_marks[nxt][3] = pre_stamp;
                                self.loop_queue.push(nxt as u32);
                            }
                        }
                    }
                    let arm_div = distinct_arms.min(64);
                    let inner_div = distinct_arms.min(64);
                    let call_div = distinct_arms.min(64);
                    let merge_thresh = (distinct_arms as usize / 2).max(4);
                    let hdr_w = sbi.loop_weight;
                    for b in 1..block_count {
                        if b == s
                            || self.block_info[b].cold
                            || self.block_info[b].loop_depth < sbi.loop_depth
                            || self.block_marks[b][3] == pre_stamp
                        {
                            continue;
                        }
                        let is_call_blk = self.block_marks[b][2] == call_stamp;
                        let ps = self.preds_start[b] as usize;
                        let pe = self.preds_start[b + 1] as usize;
                        if !is_call_blk && pe - ps >= merge_thresh {
                            continue;
                        }
                        if self.block_info[b].loop_depth > sbi.loop_depth {
                            let scaled = (self.block_info[b].loop_weight / inner_div).max(hdr_w / 2);
                            self.block_info[b].loop_weight = scaled;
                        } else if distinct_arms >= 8 {
                            let scaled = (self.block_info[b].loop_weight / 4).max(HOT_BASE_WEIGHT);
                            self.block_info[b].loop_weight = scaled;
                        }
                        if is_call_blk {
                            let guarded = pe - ps == 1 && self.preds[ps] as usize != s && func.block_edges(self.preds[ps]).len() >= 2;
                            let div = if guarded { call_div.saturating_mul(4) } else { call_div };
                            self.block_info[b].save_weight = (hdr_w / div).max(1);
                        } else {
                            self.block_info[b].save_weight = (hdr_w / arm_div).max(4);
                        }
                    }
                }
                self.loop_stamp = self.loop_stamp.wrapping_add(1);
                if self.loop_stamp == 0 {
                    for m in &mut self.block_marks[..block_count] {
                        m[3] = 0;
                    }
                    self.loop_stamp = 1;
                }
                let disc_stamp = self.loop_stamp;
                for &(_, call_inst) in &self.call_clobbers {
                    let b = self.inst_block[call_inst as usize] as usize;
                    if self.block_marks[b][3] == disc_stamp {
                        continue;
                    }
                    self.block_marks[b][3] = disc_stamp;
                    let bi = self.block_info[b];
                    if bi.cold || bi.loop_depth == 0 {
                        continue;
                    }
                    let ps = self.preds_start[b] as usize;
                    let pe = self.preds_start[b + 1] as usize;
                    if pe - ps != 1 {
                        continue;
                    }
                    let pred = self.preds[ps];
                    if pred as usize == b {
                        continue;
                    }
                    let pred_edges = func.block_edges(pred);
                    let b_edges = func.block_edges(b as u32);
                    let mut hot_target = u32::MAX;
                    let mut hot_count = 0usize;
                    for e in b_edges {
                        if !self.block_info[e.block as usize].cold {
                            hot_target = e.block;
                            hot_count += 1;
                        }
                    }
                    if pred_edges.len() >= 4 {
                        self.block_info[b].save_weight = (self.block_info[b].save_weight / 4).max(2);
                    } else if pred_edges.len() == 2 && hot_count == 1 {
                        let merge = hot_target;
                        let other = if pred_edges[0].block == b as u32 {
                            pred_edges[1].block
                        } else if pred_edges[1].block == b as u32 {
                            pred_edges[0].block
                        } else {
                            continue;
                        };
                        if other == b as u32 || self.block_marks[other as usize][2] == call_stamp {
                            continue;
                        }
                        let is_side_arm = other == merge || {
                            let oe = func.block_edges(other);
                            oe.iter().filter(|e| !self.block_info[e.block as usize].cold).count() == 1
                                && oe.iter().any(|e| e.block == merge)
                        };
                        if is_side_arm {
                            self.block_info[b].loop_weight = (bi.loop_weight / 4).max(HOT_BASE_WEIGHT);
                            self.block_info[b].save_weight = (self.block_info[b].save_weight / 4).max(2);
                        }
                    }
                }
            }
        } else {
            for bi in &mut self.block_info[..block_count] {
                let w = if bi.cold { 1 } else { HOT_BASE_WEIGHT };
                bi.loop_weight = w;
                bi.save_weight = w;
            }
        }
        if !self.call_clobbers.is_empty() {
            let n = func.vreg_classes.len();
            if self.vreg_hot_call.len() < n {
                self.vreg_hot_call.resize(n, 0);
            }
            for &v in &self.vreg_hot_call_dirty {
                self.vreg_hot_call[v as usize] = 0;
            }
            self.vreg_hot_call_dirty.clear();
        }
    }

    fn build_hints<I: MachInst>(&mut self, func: &MachFunction<I>) {
        for &dirty in &self.avoid_dirty {
            self.avoid_vreg[dirty as usize] = VREG_NONE;
        }
        self.avoid_dirty.clear();
        self.has_avoid_hints = false;

        self.has_copy_adj = false;
        if self.copy_insts.is_empty() && (!self.multi_block || func.edge_args.is_empty()) {
            self.has_hints = false;
            return;
        }
        self.has_hints = true;
        let mut has_multi_in_phi = false;
        let vreg_count = func.vreg_classes.len();
        for &dirty in &self.hint_dirty {
            self.hints[dirty as usize] = VRegHint::EMPTY;
        }
        self.hint_dirty.clear();
        if self.hints.len() < vreg_count {
            self.hints.resize(vreg_count, VRegHint::EMPTY);
        }
        self.copy_edges.clear();
        let mut any_hint_preg = false;
        let has_calls = !self.call_clobbers.is_empty();
        for index in 0..self.copy_insts.len() {
            let (dst, src, block) = self.copy_insts[index];
            let w = self.block_weight(block as usize).min(u32::MAX as u64) as u32;
            match (dst, src) {
                (Reg::Virtual(dst), Reg::Physical(src)) => {
                    if (self.allocatable_mask & (1u64 << src.index())) == 0 {
                        continue;
                    }
                    if has_calls && self.call_clobber_set.contains(src) && self.vreg_crosses_hot_call_cached(dst.0) {
                        continue;
                    }
                    let h = &mut self.hints[dst.index()];
                    let was_empty = h.is_empty();
                    let p = src.index() as u8;
                    if h.preg == p {
                        h.preg_weight = h.preg_weight.saturating_add(w);
                    } else if w > h.preg_weight {
                        h.preg = p;
                        h.preg_weight = w;
                        any_hint_preg = true;
                    }
                    if was_empty && !h.is_empty() {
                        self.hint_dirty.push(dst.0);
                    }
                }
                (Reg::Physical(dst), Reg::Virtual(src)) => {
                    if (self.allocatable_mask & (1u64 << dst.index())) == 0 {
                        continue;
                    }
                    if has_calls && self.call_clobber_set.contains(dst) && self.vreg_crosses_hot_call_cached(src.0) {
                        continue;
                    }
                    let h = &mut self.hints[src.index()];
                    let was_empty = h.is_empty();
                    let p = dst.index() as u8;
                    if h.preg == p {
                        h.preg_weight = h.preg_weight.saturating_add(w);
                    } else if w > h.preg_weight {
                        h.preg = p;
                        h.preg_weight = w;
                        any_hint_preg = true;
                    }
                    if was_empty && !h.is_empty() {
                        self.hint_dirty.push(src.0);
                    }
                }
                (Reg::Virtual(dst), Reg::Virtual(src)) => {
                    if dst == src {
                        continue;
                    }
                    let d_idx = dst.index();
                    let s_idx = src.index();
                    if self.vreg_is_single(dst.0)
                        && self.vreg_is_single(src.0)
                        && self.span[d_idx].0 <= self.span[s_idx].1
                        && self.span[s_idx].0 <= self.span[d_idx].1
                    {
                        continue;
                    }
                    self.copy_edges.push((dst.0, src.0, w));
                    let hd = &mut self.hints[dst.index()];
                    let d_empty = hd.is_empty();
                    if w > hd.vreg_weight {
                        hd.vreg = src.0;
                        hd.vreg_weight = w;
                    }
                    if d_empty && !hd.is_empty() {
                        self.hint_dirty.push(dst.0);
                    }
                    let hs = &mut self.hints[src.index()];
                    let s_empty = hs.is_empty();
                    if w > hs.param_weight {
                        hs.param = dst.0;
                        hs.param_weight = w;
                    }
                    if s_empty && !hs.is_empty() {
                        self.hint_dirty.push(src.0);
                    }
                }
                (Reg::Physical(_), Reg::Physical(_)) => {}
            }
        }
        if self.multi_block && !func.edge_args.is_empty() {
            for block in 0..func.blocks.len() as u32 {
                let base = self.block_weight(block as usize).min(u32::MAX as u64) as u32;
                for edge in func.block_edges(block) {
                    let params = func.block_params(edge.block);
                    if params.is_empty() {
                        continue;
                    }
                    let w = if edge.block <= block { base.saturating_mul(4) } else { base };
                    let args = func.edge_args_of(edge);
                    if edge.block <= block && params.len() >= 2 && params.len() <= 32 {
                        for i in 0..params.len() {
                            let param = params[i];
                            let arg = args[i];
                            if arg == param {
                                continue;
                            }
                            for j in 0..params.len() {
                                if j != i && args[j] == param && params[j] != param {
                                    if self.avoid_vreg.len() < vreg_count {
                                        self.avoid_vreg.resize(vreg_count, VREG_NONE);
                                    }
                                    let slot = &mut self.avoid_vreg[arg.index()];
                                    if *slot == VREG_NONE {
                                        *slot = params[j].0;
                                        self.avoid_dirty.push(arg.0);
                                        self.has_avoid_hints = true;
                                    }
                                    break;
                                }
                            }
                        }
                    }
                    for (param, arg) in params.iter().zip(args) {
                        if param == arg {
                            continue;
                        }
                        let p_idx = param.index();
                        let a_idx = arg.index();
                        if self.vreg_is_single(param.0)
                            && self.vreg_is_single(arg.0)
                            && self.span[p_idx].0 <= self.span[a_idx].1
                            && self.span[a_idx].0 <= self.span[p_idx].1
                        {
                            continue;
                        }
                        self.copy_edges.push((param.0, arg.0, w));
                        let hp = &mut self.hints[param.index()];
                        let p_empty = hp.is_empty();
                        if self.has_backward_edge
                            && hp.vreg != VREG_NONE
                            && hp.vreg != arg.0
                            && w >= hp.vreg_weight / 2
                            && hp.vreg_weight >= w / 2
                        {
                            has_multi_in_phi = true;
                        }
                        if w > hp.vreg_weight {
                            hp.vreg = arg.0;
                            hp.vreg_weight = w;
                        }
                        if edge.block > block && base > hp.entry_weight {
                            hp.entry = arg.0;
                            hp.entry_weight = base;
                        }
                        if p_empty && !hp.is_empty() {
                            self.hint_dirty.push(param.0);
                        }
                        let ha = &mut self.hints[arg.index()];
                        let a_empty = ha.is_empty();
                        if w > ha.param_weight {
                            ha.param = param.0;
                            ha.param_weight = w;
                        }
                        if a_empty && !ha.is_empty() {
                            self.hint_dirty.push(arg.0);
                        }
                    }
                }
            }
        }
        if any_hint_preg && !self.copy_edges.is_empty() {
            if self.hint_gen.len() < vreg_count {
                self.hint_gen.resize(vreg_count, 0);
            }
            if self.hint_epoch > u32::MAX - (HINT_PROPAGATE_PASSES as u32 + 4) {
                self.hint_gen.fill(0);
                self.hint_epoch = 0;
            }
            let base_epoch = self.hint_epoch + 1;
            self.hint_epoch = base_epoch + HINT_PROPAGATE_PASSES as u32;
            for pass in 0..HINT_PROPAGATE_PASSES {
                let mut changed = false;
                let prev_gen = base_epoch + pass as u32 - 1;
                let cur_gen = base_epoch + pass as u32;
                let check_gen = pass > 0;
                for index in 0..self.copy_edges.len() {
                    let (a, b, w) = self.copy_edges[index];
                    let a_active = !check_gen || self.hint_gen[a as usize] == prev_gen;
                    let b_active = !check_gen || self.hint_gen[b as usize] == prev_gen;
                    if !a_active && !b_active {
                        continue;
                    }
                    let pa = self.hints[a as usize].preg;
                    if a_active && pa != PREG_NONE {
                        let pw = self.hints[a as usize].preg_weight.min(w);
                        if pw > self.hints[b as usize].preg_weight
                            && self.span[b as usize].0 != POSITION_NONE
                            && self.vreg_accepts_preg_cached(b, PReg::from_index(pa as usize))
                        {
                            let hb = &mut self.hints[b as usize];
                            let was_empty = hb.is_empty();
                            hb.preg = pa;
                            hb.preg_weight = pw;
                            if was_empty {
                                self.hint_dirty.push(b);
                            }
                            self.hint_gen[b as usize] = cur_gen;
                            changed = true;
                        }
                    }
                    let pb = self.hints[b as usize].preg;
                    if b_active && pb != PREG_NONE {
                        let pw = self.hints[b as usize].preg_weight.min(w);
                        if pw > self.hints[a as usize].preg_weight
                            && self.span[a as usize].0 != POSITION_NONE
                            && self.vreg_accepts_preg_cached(a, PReg::from_index(pb as usize))
                        {
                            let ha = &mut self.hints[a as usize];
                            let was_empty = ha.is_empty();
                            ha.preg = pb;
                            ha.preg_weight = pw;
                            if was_empty {
                                self.hint_dirty.push(a);
                            }
                            self.hint_gen[a as usize] = cur_gen;
                            changed = true;
                        }
                    }
                }
                if !changed {
                    break;
                }
            }
        }
        if has_multi_in_phi && !self.copy_edges.is_empty() {
            reset(&mut self.copy_adj_start, vreg_count + 1, 0);
            for &(a, b, _) in &self.copy_edges {
                self.copy_adj_start[a as usize + 1] += 1;
                self.copy_adj_start[b as usize + 1] += 1;
            }
            for i in 0..vreg_count {
                self.copy_adj_start[i + 1] += self.copy_adj_start[i];
            }
            let total = self.copy_adj_start[vreg_count] as usize;
            resize_dirty(&mut self.copy_adj, total, (0, 0));
            self.cursor.clear();
            self.cursor.extend_from_slice(&self.copy_adj_start[..vreg_count]);
            for &(a, b, w) in &self.copy_edges {
                let ia = &mut self.cursor[a as usize];
                self.copy_adj[*ia as usize] = (b, w);
                *ia += 1;
                let ib = &mut self.cursor[b as usize];
                self.copy_adj[*ib as usize] = (a, w);
                *ib += 1;
            }
            self.has_copy_adj = true;
        }
    }

    fn vreg_accepts_preg_no_calls(&self, vreg: u32, preg: PReg) -> bool {
        let p_idx = preg.index();
        if self.vreg_is_single(vreg) {
            let from = self.span[vreg as usize].0;
            if from == POSITION_NONE {
                return false;
            }
            let to = self.span[vreg as usize].1;
            if self.fixed_end[p_idx] >= from {
                let fixed = self.fixed_slice(p_idx);
                let mut c = (self.fixed_cursor[p_idx] as usize).min(fixed.len());
                if c > 0 && fixed[c - 1].1 >= from {
                    c = 0;
                }
                let at = advance_range_ge(fixed, c, from);
                if at < fixed.len() && fixed[at].0 <= to {
                    return false;
                }
            }
            if self.clobber_end[p_idx] >= from {
                let clobbers = self.clobber_slice(p_idx);
                let mut c = (self.clobber_cursor[p_idx] as usize).min(clobbers.len());
                if c > 0 && clobbers[c - 1].0 >= from {
                    c = 0;
                }
                let mut at = advance_point_ge(clobbers, c, from);
                while at < clobbers.len() && clobbers[at].0 <= to {
                    let (pos, inst) = clobbers[at];
                    if pos == from || pos == to || !self.is_inst_cold(inst) {
                        return false;
                    }
                    at += 1;
                }
            }
            return true;
        }
        let ranges = &self.ranges[self.vreg_ranges(vreg)];
        if ranges.is_empty() {
            return false;
        }
        if self.fixed_end[p_idx] >= ranges[0].0 {
            let fixed = self.fixed_slice(p_idx);
            let fixed_end = self.fixed_end[p_idx];
            let mut at = 0usize;
            for &(from, to) in ranges {
                if from > fixed_end {
                    break;
                }
                if at < fixed.len() && fixed[at].1 < from {
                    at += fixed[at..].partition_point(|entry| entry.1 < from);
                }
                if at < fixed.len() && fixed[at].0 <= to {
                    return false;
                }
            }
        }
        if self.clobber_end[p_idx] >= ranges[0].0 {
            let clobbers = self.clobber_slice(p_idx);
            let clobber_end = self.clobber_end[p_idx];
            let mut at = 0usize;
            for &(from, to) in ranges {
                if from > clobber_end {
                    break;
                }
                if at < clobbers.len() && clobbers[at].0 < from {
                    at += clobbers[at..].partition_point(|&(pos, _)| pos < from);
                }
                while at < clobbers.len() && clobbers[at].0 <= to {
                    let (pos, inst) = clobbers[at];
                    if pos == from || pos == to || !self.is_inst_cold(inst) {
                        return false;
                    }
                    at += 1;
                }
            }
        }
        true
    }

    fn vreg_accepts_preg_cached(&mut self, vreg: u32, preg: PReg) -> bool {
        let p_idx = preg.index();
        let v_start = self.span[vreg as usize].0;
        if self.fixed_end[p_idx] < v_start
            && self.clobber_end[p_idx] < v_start
            && (!self.call_clobber_set.contains(preg) || self.call_clobbers.last().is_none_or(|last| last.0 < v_start))
        {
            return true;
        }
        if self.call_clobber_set.contains(preg) && self.vreg_crosses_hot_call_cached(vreg) {
            return false;
        }
        if self.vreg_is_single(vreg) {
            let from = self.span[vreg as usize].0;
            if from == POSITION_NONE {
                return false;
            }
            let to = self.span[vreg as usize].1;
            if self.fixed_end[p_idx] >= from {
                let fixed = self.fixed_slice(p_idx);
                let mut c = (self.fixed_cursor[p_idx] as usize).min(fixed.len());
                if c > 0 && fixed[c - 1].1 >= from {
                    c = 0;
                }
                let at = advance_range_ge(fixed, c, from);
                if at < fixed.len() && fixed[at].0 <= to {
                    return false;
                }
            }
            if self.clobber_end[p_idx] >= from {
                let clobbers = self.clobber_slice(p_idx);
                let mut c = (self.clobber_cursor[p_idx] as usize).min(clobbers.len());
                if c > 0 && clobbers[c - 1].0 >= from {
                    c = 0;
                }
                let mut at = advance_point_ge(clobbers, c, from);
                while at < clobbers.len() && clobbers[at].0 <= to {
                    let (pos, inst) = clobbers[at];
                    if pos == from || pos == to || !self.is_inst_cold(inst) {
                        return false;
                    }
                    at += 1;
                }
            }
            return true;
        }
        let ranges = &self.ranges[self.vreg_ranges(vreg)];
        if ranges.is_empty() {
            return false;
        }
        if self.fixed_end[p_idx] >= ranges[0].0 {
            let fixed = self.fixed_slice(p_idx);
            let fixed_end = self.fixed_end[p_idx];
            let mut at = 0usize;
            for &(from, to) in ranges {
                if from > fixed_end {
                    break;
                }
                if at < fixed.len() && fixed[at].1 < from {
                    at += fixed[at..].partition_point(|entry| entry.1 < from);
                }
                if at < fixed.len() && fixed[at].0 <= to {
                    return false;
                }
            }
        }
        if self.clobber_end[p_idx] >= ranges[0].0 {
            let clobbers = self.clobber_slice(p_idx);
            let clobber_end = self.clobber_end[p_idx];
            let mut at = 0usize;
            for &(from, to) in ranges {
                if from > clobber_end {
                    break;
                }
                if at < clobbers.len() && clobbers[at].0 < from {
                    at += clobbers[at..].partition_point(|&(pos, _)| pos < from);
                }
                while at < clobbers.len() && clobbers[at].0 <= to {
                    let (pos, inst) = clobbers[at];
                    if pos == from || pos == to || !self.is_inst_cold(inst) {
                        return false;
                    }
                    at += 1;
                }
            }
        }
        true
    }

    fn vreg_call_state(&mut self, vreg: u32) -> u8 {
        if self.call_clobbers.is_empty() {
            return 1;
        }
        let cached = self.vreg_hot_call[vreg as usize];
        if cached != 0 {
            return cached;
        }
        let single_buf = [(self.span[vreg as usize].0, self.span[vreg as usize].1)];
        let ranges: &[(u32, u32)] = if self.vreg_is_single(vreg) {
            if single_buf[0].0 == POSITION_NONE { &[] } else { &single_buf }
        } else {
            &self.ranges[self.vreg_ranges(vreg)]
        };
        if ranges.is_empty() || self.call_clobber_end < ranges[0].0 {
            self.vreg_hot_call[vreg as usize] = 1;
            self.vreg_hot_call_dirty.push(vreg);
            return 1;
        }
        let points = self.call_clobbers.as_slice();
        let mut c = self.call_clobber_cursor.min(points.len());
        if c > 0 && points[c - 1].0 >= ranges[0].0 {
            c = 0;
        }
        let tail = &points[c..];
        let last_call = self.call_clobber_end;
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
            if !self.any_cold_block {
                if at < tail.len() && tail[at].0 <= to {
                    self.vreg_hot_call[vreg as usize] = 2;
                    self.vreg_hot_call_dirty.push(vreg);
                    return 2;
                }
            } else {
                while at < tail.len() && tail[at].0 <= to {
                    let (pos, inst) = tail[at];
                    if pos == from || pos == to || !self.is_inst_cold(inst) {
                        self.vreg_hot_call[vreg as usize] = 2;
                        self.vreg_hot_call_dirty.push(vreg);
                        return 2;
                    }
                    any_cold = true;
                    at += 1;
                }
            }
        }
        let state = if any_cold { 3 } else { 1 };
        self.vreg_hot_call[vreg as usize] = state;
        self.vreg_hot_call_dirty.push(vreg);
        state
    }

    fn vreg_crosses_hot_call_cached(&mut self, vreg: u32) -> bool {
        self.vreg_call_state(vreg) == 2
    }

    #[inline(always)]
    fn vreg_crosses_any_call_cached(&mut self, vreg: u32) -> bool {
        if self.call_clobbers.is_empty() {
            return false;
        }
        let cached = self.vreg_hot_call[vreg as usize];
        if cached != 0 {
            return cached >= 2;
        }
        if self.vreg_is_single(vreg) {
            let f = self.span[vreg as usize].0;
            if f == POSITION_NONE || (f >= self.now && self.span[vreg as usize].1 < self.next_call_pos) {
                return false;
            }
        }
        self.vreg_call_state(vreg) >= 2
    }

    #[inline]
    fn vreg_union_conflict(&self, vreg: u32, preg: PReg) -> bool {
        let idx = preg.index();
        let v_start = self.span[vreg as usize].0;
        if v_start == POSITION_NONE {
            return false;
        }
        if self.active_end[idx] >= v_start {
            return true;
        }
        let union_end = self.union_end[idx];
        if union_end < v_start {
            return false;
        }
        let list = &self.union[idx];
        let mut c = (self.union_cursor[idx] as usize).min(list.len());
        if c > 0 && list[c - 1].1 >= v_start {
            c = 0;
        }
        let tail = &list[c..];
        if self.vreg_is_single(vreg) {
            let at = advance_union_ge(tail, 0, v_start);
            return at < tail.len() && tail[at].0 <= self.span[vreg as usize].1;
        }
        let ranges = &self.ranges[self.vreg_ranges(vreg)];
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

    #[inline(always)]
    fn fixed_conflict(&self, preg: PReg) -> bool {
        let idx = preg.index();
        let cur = self.current_slice();
        let first_from = cur[0].0;
        let fixed_end = self.fixed_end[idx];
        if fixed_end < first_from {
            return false;
        }
        let fixed = self.fixed_slice(idx);
        let mut scan = self.fixed_cursor[idx] as usize;
        if scan > fixed.len() || (scan > 0 && fixed[scan - 1].1 >= first_from) {
            scan = 0;
        }
        for &(from, to) in cur {
            if from > fixed_end {
                break;
            }
            scan = advance_range_ge(fixed, scan, from);
            if scan < fixed.len() && fixed[scan].0 <= to {
                return true;
            }
        }
        false
    }

    #[inline(always)]
    fn clobber_conflict(&self, preg: PReg) -> bool {
        if self.current_crosses_call && self.call_clobber_set.contains(preg) {
            return true;
        }
        let idx = preg.index();
        let cur = self.current_slice();
        let first_from = cur[0].0;
        let clobber_end = self.clobber_end[idx];
        if clobber_end < first_from {
            return false;
        }
        let points = self.clobber_slice(idx);
        let mut scan = self.clobber_cursor[idx] as usize;
        if scan > points.len() || (scan > 0 && points[scan - 1].0 >= first_from) {
            scan = 0;
        }
        for &(from, to) in cur {
            if from > clobber_end {
                break;
            }
            scan = advance_point_ge(points, scan, from);
            if scan < points.len() && points[scan].0 <= to {
                return true;
            }
        }
        false
    }

    #[inline(always)]
    fn union_conflict(&self, preg: PReg) -> bool {
        let idx = preg.index();
        let cur = self.current_slice();
        let first_from = cur[0].0;
        if self.active_end[idx] >= first_from {
            return true;
        }
        let union_end = self.union_end[idx];
        if union_end < first_from {
            return false;
        }
        let list = &self.union[idx];
        let future = self.check_future;
        let mut scan = self.union_cursor[idx] as usize;
        if scan > list.len() || (scan > 0 && list[scan - 1].1 >= first_from) {
            scan = 0;
        }
        for &(from, to) in cur {
            if from > union_end {
                break;
            }
            scan = advance_union_ge(list, scan, from);
            if scan < list.len() && list[scan].0 <= to && (future || list[scan].0 <= self.now) {
                return true;
            }
        }
        false
    }

    fn union_insert_tail(&mut self, preg: PReg, owner: u32, ranges: std::ops::Range<usize>) {
        let p_idx = preg.index();
        let list = &mut self.union[p_idx];
        let mut cur = self.union_cursor[p_idx] as usize;
        if cur >= list.len() {
            list.clear();
            cur = 0;
            self.union_end[p_idx] = 0;
        } else if cur >= 64 && cur * 2 >= list.len() {
            list.drain_prefix(cur);
            cur = 0;
        }
        let add_slice = &self.ranges[ranges];
        let k = add_slice.len();
        if k == 0 {
            self.union_cursor[p_idx] = cur as u32;
            self.refresh_next_busy(p_idx);
            return;
        }
        let mut max_to = self.union_end[p_idx];
        let last_to = add_slice[k - 1].1;
        if last_to > max_to {
            max_to = last_to;
        }
        let first_from = add_slice[0].0;
        if list.last().is_none_or(|last| last.0 < first_from) {
            list.reserve(k);
            for &(from, to) in add_slice {
                list.push((from, to, owner));
            }
        } else if k == 1 {
            let (from, to) = add_slice[0];
            let len = list.len();
            let mut at = len;
            let scan_floor = len.saturating_sub(8);
            while at > scan_floor && list[at - 1].0 >= from {
                at -= 1;
            }
            let at = if at > scan_floor || at == 0 {
                at
            } else {
                let start = cur.min(at);
                if start > 0 && list[start - 1].0 >= from {
                    list[..start].partition_point(|entry| entry.0 < from)
                } else {
                    start + list[start..at].partition_point(|entry| entry.0 < from)
                }
            };
            list.insert(at, (from, to, owner));
            if at < cur {
                cur = at;
            }
        } else {
            let old_len = list.len();
            let start = cur.min(old_len);
            let first_at = if start > 0 && list[start - 1].0 >= first_from {
                list[..start].partition_point(|entry| entry.0 < first_from)
            } else {
                start + list[start..].partition_point(|entry| entry.0 < first_from)
            };
            if first_at < cur {
                cur = first_at;
            }
            list.resize_zero(old_len + k);
            let mut r_old = old_len;
            let mut r_new = k;
            let mut w = old_len + k;
            while r_new > 0 {
                w -= 1;
                if r_old > first_at && list[r_old - 1].0 >= add_slice[r_new - 1].0 {
                    r_old -= 1;
                    list[w] = list[r_old];
                } else {
                    r_new -= 1;
                    let (from, to) = add_slice[r_new];
                    list[w] = (from, to, owner);
                }
            }
        }
        self.union_end[p_idx] = max_to;
        self.union_cursor[p_idx] = cur as u32;
        self.refresh_next_busy(p_idx);
    }

    fn blockers(&mut self, preg: PReg) {
        self.victims.clear();
        let idx = preg.index();
        let cur = if self.cur_is_tiny || self.all_single_range {
            &self.cur_tiny[..]
        } else {
            &self.ranges[self.cur_start..self.cur_end]
        };
        let first_from = cur[0].0;
        if self.active_end[idx] >= first_from {
            let owner = self.active_owner[idx];
            if owner != VREG_NONE {
                self.victims.push(owner);
            }
        }
        let union_end = self.union_end[idx];
        if union_end < first_from {
            return;
        }
        let list = &self.union[idx];
        let mut scan = self.union_cursor[idx] as usize;
        if scan > list.len() || (scan > 0 && list[scan - 1].1 >= first_from) {
            scan = 0;
        }
        for &(from, to) in cur {
            if from > union_end {
                break;
            }
            scan = advance_union_ge(list, scan, from);
            let mut at = scan;
            while at < list.len() && list[at].0 <= to {
                let owner = list[at].2;
                if !self.victims.contains(&owner) {
                    self.victims.push(owner);
                }
                at += 1;
            }
            scan = at;
        }
    }

    #[inline(always)]
    fn refresh_next_busy(&mut self, idx: usize) {
        let mut next = u32::MAX;
        if !self.clobber_touched.is_empty() && self.clobber_end[idx] > 0 {
            let points = self.clobber_slice(idx);
            let c = self.clobber_cursor[idx] as usize;
            if c < points.len() && points[c].0 < next {
                next = points[c].0;
            }
        }
        if !self.fixed_touched.is_empty() && self.fixed_end[idx] > 0 {
            let fixed = self.fixed_slice(idx);
            let c = self.fixed_cursor[idx] as usize;
            if c < fixed.len() && fixed[c].0 < next {
                next = fixed[c].0;
            }
        }
        if !self.all_single_range && self.union_end[idx] > 0 {
            let list = self.union[idx].as_slice();
            let c = self.union_cursor[idx] as usize;
            if c < list.len() && list[c].0 < next {
                next = list[c].0;
            }
        }
        self.next_busy_from[idx] = next;
    }

    #[inline(always)]
    fn free_for(&mut self, preg: PReg) -> bool {
        if self.current_crosses_call && self.call_clobber_set.contains(preg) {
            return false;
        }
        let idx = preg.index();
        let single = self.cur_is_tiny || self.all_single_range;
        let (first_from, last_to) = if single {
            self.cur_tiny[0]
        } else {
            (self.ranges[self.cur_start].0, self.ranges[self.cur_end - 1].1)
        };
        if self.active_end[idx] >= first_from {
            return false;
        }
        if last_to < self.next_busy_from[idx] {
            return true;
        }
        if single {
            self.free_for_single_slow(idx, first_from, last_to)
        } else {
            self.free_for_multi_slow(idx, first_from)
        }
    }

    #[inline(always)]
    fn free_for_single_slow(&mut self, idx: usize, from: u32, to: u32) -> bool {
        if self.union_end[idx] < from && self.clobber_end[idx] < from {
            if self.fixed_end[idx] >= from {
                let (fs, fe) = self.fixed_span[idx];
                let list = &self.fixed_data[fs as usize..fe as usize];
                let mut c = self.fixed_cursor[idx] as usize;
                if c < list.len() && list[c].1 < from {
                    c += 1;
                    if c < list.len() && list[c].1 < from {
                        let mut step = 2usize;
                        while c + step < list.len() && list[c + step].1 < from {
                            c += step;
                            step <<= 1;
                        }
                        let hi = (c + step).min(list.len());
                        c += list[c..hi].partition_point(|entry| entry.1 < from);
                    }
                    self.fixed_cursor[idx] = c as u32;
                    self.next_busy_from[idx] = if c < list.len() { list[c].0 } else { u32::MAX };
                }
                return c >= list.len() || list[c].0 > to;
            }
            self.next_busy_from[idx] = u32::MAX;
            return true;
        }
        let mut advanced = false;
        if self.clobber_end[idx] >= from {
            let (cs, ce) = self.clobber_span[idx];
            let points = &self.clobber_data[cs as usize..ce as usize];
            let mut c = self.clobber_cursor[idx] as usize;
            if c < points.len() && points[c].0 < from {
                c += 1;
                if c < points.len() && points[c].0 < from {
                    let mut step = 2usize;
                    while c + step < points.len() && points[c + step].0 < from {
                        c += step;
                        step <<= 1;
                    }
                    let hi = (c + step).min(points.len());
                    c += points[c..hi].partition_point(|p| p.0 < from);
                }
                self.clobber_cursor[idx] = c as u32;
                advanced = true;
            }
            if c < points.len() && points[c].0 <= to {
                if advanced {
                    self.refresh_next_busy(idx);
                }
                return false;
            }
        }
        if self.union_end[idx] >= from {
            let list = self.union[idx].as_slice();
            let mut c = self.union_cursor[idx] as usize;
            if c < list.len() && list[c].1 < from {
                c += 1;
                if c < list.len() && list[c].1 < from {
                    let mut step = 2usize;
                    while c + step < list.len() && list[c + step].1 < from {
                        c += step;
                        step <<= 1;
                    }
                    let hi = (c + step).min(list.len());
                    c += list[c..hi].partition_point(|entry| entry.1 < from);
                }
                self.union_cursor[idx] = c as u32;
                advanced = true;
            }
            if c < list.len() && list[c].0 <= to {
                if advanced {
                    self.refresh_next_busy(idx);
                }
                return false;
            }
        }
        if self.fixed_end[idx] >= from {
            let (fs, fe) = self.fixed_span[idx];
            let list = &self.fixed_data[fs as usize..fe as usize];
            let mut c = self.fixed_cursor[idx] as usize;
            if c < list.len() && list[c].1 < from {
                c += 1;
                if c < list.len() && list[c].1 < from {
                    let mut step = 2usize;
                    while c + step < list.len() && list[c + step].1 < from {
                        c += step;
                        step <<= 1;
                    }
                    let hi = (c + step).min(list.len());
                    c += list[c..hi].partition_point(|entry| entry.1 < from);
                }
                self.fixed_cursor[idx] = c as u32;
                advanced = true;
            }
            if c < list.len() && list[c].0 <= to {
                if advanced {
                    self.refresh_next_busy(idx);
                }
                return false;
            }
        }
        if advanced {
            self.refresh_next_busy(idx);
        }
        true
    }

    #[inline(never)]
    fn free_for_multi_slow(&mut self, idx: usize, first_from: u32) -> bool {
        let cur = &self.ranges[self.cur_start..self.cur_end];
        let first_to = cur[0].1;
        let mut advanced = false;
        let mut conflict = false;
        if self.clobber_end[idx] >= first_from {
            let (cs, ce) = self.clobber_span[idx];
            let points = &self.clobber_data[cs as usize..ce as usize];
            let old_c = self.clobber_cursor[idx] as usize;
            let mut c = old_c;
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
            if c != old_c {
                self.clobber_cursor[idx] = c as u32;
                advanced = true;
            }
            if c < points.len() && points[c].0 <= first_to {
                conflict = true;
            } else if cur.len() > 1 {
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
                        conflict = true;
                        break;
                    }
                }
            }
        }
        if !conflict && self.union_end[idx] >= first_from {
            let list = self.union[idx].as_slice();
            let future = self.check_future;
            let old_c = self.union_cursor[idx] as usize;
            let mut c = old_c;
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
            if c != old_c {
                self.union_cursor[idx] = c as u32;
                advanced = true;
            }
            if c < list.len() && list[c].0 <= first_to && (future || list[c].0 <= self.now) {
                conflict = true;
            } else if cur.len() > 1 {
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
                        conflict = true;
                        break;
                    }
                }
            }
        }
        if !conflict && self.fixed_end[idx] >= first_from {
            let (fs, fe) = self.fixed_span[idx];
            let fixed = &self.fixed_data[fs as usize..fe as usize];
            let old_c = self.fixed_cursor[idx] as usize;
            let mut c = old_c;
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
            if c != old_c {
                self.fixed_cursor[idx] = c as u32;
                advanced = true;
            }
            if c < fixed.len() && fixed[c].0 <= first_to {
                conflict = true;
            } else if cur.len() > 1 {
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
                        conflict = true;
                        break;
                    }
                }
            }
        }
        if advanced {
            self.refresh_next_busy(idx);
        }
        !conflict
    }

    fn ensure_pad_safe<I: MachInst>(&mut self, func: &MachFunction<I>) {
        if self.pad_safe_built || self.invoke_pads.is_empty() {
            return;
        }
        self.pad_safe_built = true;
        if self.block_info.len() < func.blocks.len() {
            self.block_info.resize(func.blocks.len(), BlockInfo::EMPTY);
        }
        for b in &mut self.block_info[..func.blocks.len()] {
            b.pad_safe = 0;
        }
        if self.non_uniform_pad {
            return;
        }
        self.ensure_preds(func);
        let mut targets = std::mem::take(&mut self.targets);
        for i in 0..self.invoke_pads.len() {
            let pad = self.invoke_pads[i].1;
            if self.block_info[pad as usize].pad_safe != 0 {
                continue;
            }
            let pad_block = &func.blocks[pad as usize];
            if !func.block_params(pad).is_empty() || pad_block.insts_start >= pad_block.insts_end {
                continue;
            }
            let p_start = self.preds_start[pad as usize] as usize;
            let p_end = self.preds_start[pad as usize + 1] as usize;
            let mut safe = p_start < p_end;
            for pi in p_start..p_end {
                let pred = self.preds[pi];
                let mut has_invoke = false;
                for &(_, ip, ib) in &self.invoke_pads {
                    if ip == pad && ib == pred {
                        has_invoke = true;
                        break;
                    }
                }
                if !has_invoke {
                    safe = false;
                    break;
                }
                for edge in func.block_edges(pred) {
                    if edge.block == pad && !func.edge_args_of(edge).is_empty() {
                        safe = false;
                        break;
                    }
                }
                if !safe {
                    break;
                }
                let term_inst = func.blocks[pred as usize].insts_end - 1;
                targets.clear();
                func.insts[term_inst as usize].branch_targets(&mut targets);
                if targets.contains(&pad) {
                    safe = false;
                    break;
                }
            }
            if safe {
                self.block_info[pad as usize].pad_safe = 1;
            }
        }
        self.targets = targets;
    }

    fn invoke_pad_save_cost<I: MachInst>(&mut self, func: &MachFunction<I>, position: u32) -> Option<u64> {
        let mut extra = 0u64;
        let mut i = self.invoke_pads.partition_point(|e| e.0 < position);
        while i < self.invoke_pads.len() {
            let (inv_pos, pad, _) = self.invoke_pads[i];
            if inv_pos != position {
                break;
            }
            i += 1;
            if !self.current_contains(self.block_pos[pad as usize].0) {
                continue;
            }
            if !self.pad_safe_built {
                self.ensure_pad_safe(func);
            }
            if self.block_info[pad as usize].pad_safe == 0 {
                return None;
            }
            if self.invoke_pads.len() > 1 {
                for &(other_pos, other_pad, _) in &self.invoke_pads {
                    if other_pad == pad && !self.current_contains(other_pos) {
                        return None;
                    }
                }
            }
            extra = extra.saturating_add(self.block_weight(pad as usize));
        }
        Some(extra)
    }

    fn points_save_cost_no_invokes(&self, points: &[(u32, u32)], start_hint: usize) -> Option<u64> {
        let cur = self.current_slice();
        let first_from = cur[0].0;
        if points.last().is_none_or(|last| last.0 < first_from) {
            return Some(0);
        }
        let mut cost = 0u64;
        let mut hits = 0u32;
        let mut scan = start_hint;
        if scan > points.len() || (scan > 0 && points[scan - 1].0 >= first_from) {
            scan = 0;
        }
        for &(from, to) in cur {
            scan += points[scan..].partition_point(|point| point.0 < from);
            while scan < points.len() && points[scan].0 <= to {
                let (position, inst) = points[scan];
                if position == from || position == to {
                    return None;
                }
                hits += 1;
                if hits > 128 {
                    return None;
                }
                cost = cost.saturating_add(2 * self.block_save_weight(self.inst_block_of(inst) as usize));
                scan += 1;
            }
        }
        Some(cost)
    }

    fn call_save_cost<I: MachInst>(&mut self, func: &MachFunction<I>) -> Option<u64> {
        if !self.current_crosses_call {
            return Some(0);
        }
        if self.invoke_pads.is_empty() {
            return self.points_save_cost_no_invokes(self.call_clobbers.as_slice(), self.call_clobber_cursor);
        }
        let first_from = self.current_slice()[0].0;
        if self.call_clobbers.last().is_none_or(|last| last.0 < first_from) {
            return Some(0);
        }
        let mut cost = 0u64;
        let mut hits = 0u32;
        let mut scan = self.call_clobber_cursor;
        if scan > self.call_clobbers.len() || (scan > 0 && self.call_clobbers[scan - 1].0 >= first_from) {
            scan = 0;
        }
        let cur_len = self.current_slice().len();
        for ci in 0..cur_len {
            let (from, to) = self.current_slice()[ci];
            scan += self.call_clobbers[scan..].partition_point(|point| point.0 < from);
            while scan < self.call_clobbers.len() && self.call_clobbers[scan].0 <= to {
                let (position, inst) = self.call_clobbers[scan];
                if position == from || position == to {
                    return None;
                }
                hits += 1;
                if hits > 128 {
                    return None;
                }
                cost = cost.saturating_add(2 * self.block_save_weight(self.inst_block_of(inst) as usize));
                cost = cost.saturating_add(self.invoke_pad_save_cost(func, position)?);
                scan += 1;
            }
        }
        Some(cost)
    }

    fn fixed_save_cost<I: MachInst>(&mut self, func: &MachFunction<I>, vreg: u32, preg: PReg, budget: u64) -> Option<u64> {
        if !self.fixed_conflict(preg) {
            return Some(0);
        }
        if !self.call_clobber_set.contains(preg) {
            return None;
        }
        if !self.refs_built {
            self.ensure_refs(func);
        }
        let p_idx = preg.index();
        let (fs, fe) = self.fixed_span[p_idx];
        let fs = fs as usize;
        let fe = fe as usize;
        let ref_first = self.refs_start[vreg as usize] as usize;
        let ref_last = self.refs_start[vreg as usize + 1] as usize;
        let cur_len = self.current_slice().len();
        let mut cost = 0u64;
        let mut at = fs;
        for ci in 0..cur_len {
            let (from, to) = self.current_slice()[ci];
            if at < fe {
                at += self.fixed_data[at..fe].partition_point(|r| r.1 < from);
            }
            while at < fe && self.fixed_data[at].0 <= to {
                let (f_from, f_to) = self.fixed_data[at];
                let (fi, li) = self.fixed_meta[at];
                if fi == INST_NONE || fi > li || from >= f_from || f_to >= to {
                    return None;
                }
                let blk = self.inst_block_of(fi);
                if self.inst_block_of(li) != blk || func.insts[li as usize].is_terminator() {
                    return None;
                }
                let r_pos = self.refs[ref_first..ref_last].partition_point(|&op_idx| self.operand_inst[op_idx as usize] < fi);
                if r_pos < ref_last - ref_first && self.operand_inst[self.refs[ref_first + r_pos] as usize] <= li {
                    return None;
                }
                let p_lo = use_position(fi, blk);
                let p_hi = use_position(li, blk) + 1;
                let has_call = if self.call_clobbers.is_empty() {
                    false
                } else {
                    let c_at = self.call_clobbers.partition_point(|p| p.0 < p_lo);
                    c_at < self.call_clobbers.len() && self.call_clobbers[c_at].0 <= p_hi
                };
                if !has_call {
                    cost = cost.saturating_add(2 * self.block_save_weight(blk as usize));
                    if cost >= budget {
                        return None;
                    }
                }
                at += 1;
            }
        }
        Some(cost)
    }

    fn save_cost_with_call(&self, preg: PReg, call_cost: Option<u64>) -> Option<u64> {
        let idx = preg.index();
        let mut cost = if self.call_clobber_set.contains(preg) { call_cost? } else { 0 };
        if self.clobber_end[idx] >= self.current_slice()[0].0 {
            cost = cost.saturating_add(self.points_save_cost_no_invokes(self.clobber_slice(idx), self.clobber_cursor[idx] as usize)?);
        }
        Some(cost)
    }

    fn save_cost<I: MachInst>(&mut self, func: &MachFunction<I>, preg: PReg) -> Option<u64> {
        let call_cost = if self.call_clobber_set.contains(preg) {
            self.call_save_cost(func)
        } else {
            Some(0)
        };
        self.save_cost_with_call(preg, call_cost)
    }

    fn cold_only_clobbers<I: MachInst>(&mut self, func: &MachFunction<I>, preg: PReg) -> bool {
        let mut found = false;
        let first_from = self.current_slice()[0].0;
        let cur_len = self.current_slice().len();
        let p_idx = preg.index();
        if self.clobber_slice(p_idx).last().is_some_and(|last| last.0 >= first_from) {
            for ci in 0..cur_len {
                let (from, to) = self.current_slice()[ci];
                let points = self.clobber_slice(p_idx);
                let mut at = points.partition_point(|point| point.0 < from);
                while at < points.len() && points[at].0 <= to {
                    let (position, inst) = points[at];
                    if position == from || position == to || !self.is_inst_cold(inst) {
                        return false;
                    }
                    found = true;
                    at += 1;
                }
            }
        }
        if self.call_clobber_set.contains(preg) && self.call_clobbers.last().is_some_and(|last| last.0 >= first_from) {
            let has_invokes = !self.invoke_pads.is_empty();
            for ci in 0..cur_len {
                let (from, to) = self.current_slice()[ci];
                let mut at = self.call_clobbers.partition_point(|point| point.0 < from);
                while at < self.call_clobbers.len() && self.call_clobbers[at].0 <= to {
                    let (position, inst) = self.call_clobbers[at];
                    if position == from || position == to || !self.is_inst_cold(inst) {
                        return false;
                    }
                    if has_invokes {
                        let mut i = self.invoke_pads.partition_point(|e| e.0 < position);
                        while i < self.invoke_pads.len() {
                            let (inv_pos, pad, _) = self.invoke_pads[i];
                            if inv_pos != position {
                                break;
                            }
                            i += 1;
                            if !self.current_contains(self.block_pos[pad as usize].0) {
                                continue;
                            }
                            if !self.pad_safe_built {
                                self.ensure_pad_safe(func);
                            }
                            if self.block_info[pad as usize].pad_safe == 0 || !self.block_info[pad as usize].cold {
                                return false;
                            }
                            if self.invoke_pads.len() > 1 {
                                for &(other_pos, other_pad, _) in &self.invoke_pads {
                                    if other_pad == pad && !self.current_contains(other_pos) {
                                        return false;
                                    }
                                }
                            }
                        }
                    }
                    found = true;
                    at += 1;
                }
            }
        }
        found
    }

    fn record_saves(&mut self, vreg: u32, preg: PReg) {
        let single = self.cur_is_tiny || self.all_single_range;
        let len = if single { 1 } else { self.cur_end - self.cur_start };
        let p_idx = preg.index();
        let is_call_clobbered = self.call_clobber_set.contains(preg);
        let (fs, fe) = self.fixed_span[p_idx];
        let fs = fs as usize;
        let fe = fe as usize;
        for offset in 0..len {
            let (from, to) = if single {
                self.cur_tiny[0]
            } else {
                self.ranges[self.cur_start + offset]
            };
            if self.clobber_end[p_idx] >= from {
                let (cs, ce) = self.clobber_span[p_idx];
                let points = &self.clobber_data[cs as usize..ce as usize];
                let mut at = points.partition_point(|point| point.0 < from);
                while at < points.len() && points[at].0 <= to {
                    let inst = points[at].1;
                    self.call_saves.push((vreg, inst, inst));
                    at += 1;
                }
            }
            if is_call_clobbered {
                let mut at = self.call_clobbers.partition_point(|point| point.0 < from);
                while at < self.call_clobbers.len() && self.call_clobbers[at].0 <= to {
                    let inst = self.call_clobbers[at].1;
                    self.call_saves.push((vreg, inst, inst));
                    at += 1;
                }
                if self.fixed_end[p_idx] >= from && fs < fe {
                    let mut at = fs + self.fixed_data[fs..fe].partition_point(|r| r.1 < from);
                    while at < fe && self.fixed_data[at].0 <= to {
                        let (fi, li) = self.fixed_meta[at];
                        if fi != INST_NONE {
                            self.call_saves.push((vreg, fi, li));
                        }
                        at += 1;
                    }
                }
            }
        }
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

    fn evict_cached<I: MachInst>(&mut self, func: &MachFunction<I>, out: &mut Allocation, now: u32) {
        let victims = std::mem::take(&mut self.best_victims);
        for &owner in &victims {
            assert!(owner != OWNER_TINY, "tiny intervals are never evicted");
            self.spill(func, out, owner, now);
        }
        self.best_victims = victims;
    }

    fn scan<I: MachInst>(&mut self, func: &MachFunction<I>, env: &MachineEnv, out: &mut Allocation) {
        let vreg_count = func.vreg_classes.len();
        ensure_cap(&mut self.homes, vreg_count, 128);
        reset(&mut self.homes, vreg_count, Home::Unassigned);
        if self.has_hints {
            if self.dyn_hint.len() < vreg_count {
                self.dyn_hint.resize(vreg_count, (PREG_NONE, 0));
            }
            for &v in &self.dyn_hint_dirty {
                self.dyn_hint[v as usize] = (PREG_NONE, 0);
            }
            self.dyn_hint_dirty.clear();
        }
        self.regular.clear();
        let mut sorted = true;
        let mut prev_s = 0u32;
        for vreg in 0..vreg_count {
            let s = self.span[vreg].0;
            if s != POSITION_NONE {
                if s < prev_s {
                    sorted = false;
                }
                prev_s = s;
                self.regular.push((s, vreg as u32));
            }
        }
        if !sorted {
            self.regular.sort_unstable();
        }
        self.tiny.clear();
        for preg in self.union_touched.iter() {
            let idx = preg.index();
            self.union[idx].clear();
            self.active_end[idx] = 0;
            self.active_owner[idx] = VREG_NONE;
            self.union_end[idx] = 0;
            self.union_cursor[idx] = 0;
            self.next_busy_from[idx] = u32::MAX;
        }
        self.union_touched = PRegSet::EMPTY;
        while self.hint_reserve_mask != 0 {
            let idx = self.hint_reserve_mask.trailing_zeros() as usize;
            self.hint_reserve_mask &= self.hint_reserve_mask - 1;
            self.hint_reserve_vreg[idx] = VREG_NONE;
        }
        for preg in self.fixed_touched.iter() {
            self.fixed_cursor[preg.index()] = 0;
        }
        for preg in self.clobber_touched.iter() {
            self.clobber_cursor[preg.index()] = 0;
        }
        for preg in PRegSet(self.clobber_touched.0 | self.fixed_touched.0).iter() {
            self.refresh_next_busy(preg.index());
        }
        if !self.call_clobber_set.is_empty()
            && (self.saved_order_clobbers != self.call_clobber_set || self.saved_order_sets != self.order_sets)
        {
            for class in REG_CLASSES {
                let ci = class.index();
                let mut len = 0usize;
                for &preg in &env.order[ci] {
                    if !self.call_clobber_set.contains(preg) {
                        self.saved_order[ci][len] = preg;
                        len += 1;
                    }
                }
                self.saved_order_len[ci] = len;
            }
            self.saved_order_clobbers = self.call_clobber_set;
            self.saved_order_sets = self.order_sets;
        }
        self.call_clobber_cursor = 0;
        self.next_call_pos = self.call_clobbers.first().map_or(u32::MAX, |p| p.0);
        self.current_crosses_call = false;
        self.check_future = !nanorust_sim_core::armed(nanorust_sim_core::Canary::AllocatorIgnoresInactive);
        self.now = 0;
        self.call_saves.clear();
        self.slot_ends.clear();
        let mut next_regular = 0usize;
        let regular_len = self.regular.len();
        loop {
            if self.tiny.is_empty() {
                if next_regular >= regular_len {
                    break;
                }
                let (from, vreg) = self.regular[next_regular];
                next_regular += 1;
                assert!(from >= self.now, "intervals are taken in start order");
                self.now = from;
                self.allocate_regular(func, env, out, vreg, from);
                continue;
            }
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

    fn hinted(&self, vreg: u32, class: RegClass) -> ([Option<PReg>; 4], Option<(PReg, u32)>) {
        let mut out = [None; 4];
        let h = self.hints[vreg as usize];
        if h.preg != PREG_NONE {
            let preg = PReg::from_index(h.preg as usize);
            if preg.class() == class {
                out[0] = Some(preg);
            }
        }
        let mut dyn_fallback: Option<(PReg, u32)> = None;
        let mut dyn_best_weight: u32 = 0;
        let entry_other = if self.multi_block { h.entry } else { VREG_NONE };
        for (slot, other, w) in [
            (1usize, h.param, h.param_weight),
            (2usize, h.vreg, h.vreg_weight),
            (3usize, entry_other, h.entry_weight),
        ] {
            if other != VREG_NONE {
                match self.homes[other as usize] {
                    Home::Reg(preg) if preg.class() == class => {
                        out[slot] = Some(preg);
                    }
                    Home::Unassigned if w > dyn_best_weight => {
                        let (dh, dh_w) = self.dyn_hint[other as usize];
                        let (p_byte, pw) = if dh != PREG_NONE {
                            (dh, w.min(dh_w))
                        } else {
                            (self.hints[other as usize].preg, w.min(self.hints[other as usize].preg_weight))
                        };
                        if p_byte != PREG_NONE {
                            let preg = PReg::from_index(p_byte as usize);
                            if preg.class() == class {
                                dyn_fallback = Some((preg, pw));
                                dyn_best_weight = w;
                            }
                        }
                    }
                    _ => {}
                }
            }
        }
        let (self_dh, self_dh_w) = self.dyn_hint[vreg as usize];
        if self_dh != PREG_NONE && (dyn_fallback.is_none() || self_dh_w > dyn_best_weight) {
            let preg = PReg::from_index(self_dh as usize);
            if preg.class() == class {
                dyn_fallback = Some((preg, self_dh_w));
            }
        }
        if out[1].is_some() || out[2].is_some() {
            let mut w1 = if out[1].is_some() { h.param_weight } else { 0 };
            let mut w2 = if out[2].is_some() { h.vreg_weight } else { 0 };
            if w2 > w1 {
                out.swap(1, 2);
                std::mem::swap(&mut w1, &mut w2);
            }
            if out[0].is_some() && w1 >= h.preg_weight.saturating_mul(8) {
                out.swap(0, 1);
                if w2 >= h.preg_weight.saturating_mul(8) {
                    out.swap(1, 2);
                }
            }
        }
        (out, dyn_fallback)
    }

    #[inline(always)]
    fn update_current_crosses_call(&mut self, first_from: u32, first_to: u32) {
        if self.call_clobber_end < first_from {
            self.current_crosses_call = false;
            return;
        }
        let points = self.call_clobbers.as_slice();
        let mut c = self.call_clobber_cursor;
        while c < points.len() && points[c].0 < first_from {
            c += 1;
        }
        self.call_clobber_cursor = c;
        self.next_call_pos = if c < points.len() { points[c].0 } else { u32::MAX };
        if c < points.len() && points[c].0 <= first_to {
            self.current_crosses_call = true;
            return;
        }
        if !self.cur_is_tiny && !self.all_single_range && self.cur_end - self.cur_start > 1 {
            let last_call = self.call_clobber_end;
            let mut scan = c;
            for &(from, to) in &self.ranges[self.cur_start + 1..self.cur_end] {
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
        let to = self.span[vreg as usize].1;
        let class = func.vreg_classes[VReg(vreg)];
        let order = &env.order[class.index()];
        let order_set = self.order_sets[class.index()];
        let first_to = if self.vreg_is_single(vreg) {
            self.cur_tiny[0] = (from, to);
            self.cur_is_tiny = true;
            to
        } else {
            let range = self.vreg_ranges(vreg);
            self.cur_start = range.start;
            self.cur_end = range.end;
            self.cur_is_tiny = false;
            self.ranges[range.start].1
        };
        if to < self.next_call_pos {
            self.current_crosses_call = false;
        } else {
            self.update_current_crosses_call(from, first_to);
        }
        let mut hints = [None; 4];
        let mut partner: Option<u32> = None;
        let mut partner_weight = 0u32;
        if self.has_hints && !self.hints[vreg as usize].is_empty() {
            let h = self.hints[vreg as usize];
            let pure_preg = h.param == VREG_NONE && h.vreg == VREG_NONE && h.entry == VREG_NONE;
            if pure_preg {
                if h.preg != PREG_NONE {
                    let preg = PReg::from_index(h.preg as usize);
                    if preg.class() == class && order_set.contains(preg) {
                        if self.free_for(preg) {
                            self.assign(vreg, preg, first_to);
                            return;
                        }
                        hints[0] = Some(preg);
                    }
                }
                let self_dh = self.dyn_hint[vreg as usize].0;
                if self_dh != PREG_NONE {
                    let preg = PReg::from_index(self_dh as usize);
                    if preg.class() == class && order_set.contains(preg) && self.free_for(preg) {
                        self.assign(vreg, preg, first_to);
                        return;
                    }
                }
                if self.any_cold_block && hints[0].is_some() {
                    self.ensure_use_weight(func);
                    let own_uses = self.use_weight[vreg as usize];
                    if own_uses >= HOT_BASE_WEIGHT * 2
                        && let Some(preg) = hints[0]
                        && !self.union_conflict(preg)
                        && !self.fixed_conflict(preg)
                        && self.cold_only_clobbers(func, preg)
                        && let Some(cost) = self.save_cost(func, preg)
                        && cost < own_uses
                    {
                        self.record_saves(vreg, preg);
                        self.assign(vreg, preg, first_to);
                        return;
                    }
                }
            } else {
                let p = h.param;
                let v = h.vreg;
                let pw = if p != VREG_NONE && self.homes[p as usize] == Home::Unassigned && self.span[p as usize].0 != POSITION_NONE {
                    h.param_weight
                } else {
                    0
                };
                let vw = if v != VREG_NONE && self.homes[v as usize] == Home::Unassigned && self.span[v as usize].0 != POSITION_NONE {
                    h.vreg_weight
                } else {
                    0
                };
                if pw >= vw && pw > 0 {
                    partner = Some(p);
                    partner_weight = pw;
                } else if vw > 0 {
                    partner = Some(v);
                    partner_weight = vw;
                }
                let (direct_hints, dyn_fallback) = self.hinted(vreg, class);
                hints = direct_hints;
                for (slot, maybe_preg) in hints.into_iter().enumerate() {
                    let Some(preg) = maybe_preg else {
                        continue;
                    };
                    if !order_set.contains(preg) || !self.free_for(preg) {
                        continue;
                    }
                    if ((slot == 3 && partner_weight >= h.entry_weight.saturating_mul(4))
                        || (slot == 0 && partner_weight >= h.preg_weight.saturating_mul(4)))
                        && let Some(part) = partner
                    {
                        let part_hot = if self.any_cold_block {
                            self.vreg_crosses_hot_call_cached(part)
                        } else {
                            self.vreg_crosses_any_call_cached(part)
                        };
                        if (part_hot && self.call_clobber_set.contains(preg))
                            || self.vreg_union_conflict(part, preg)
                            || !self.vreg_accepts_preg_no_calls(part, preg)
                        {
                            continue;
                        }
                    }
                    self.assign(vreg, preg, first_to);
                    return;
                }
                if let Some((preg, fb_weight)) = dyn_fallback
                    && order_set.contains(preg)
                    && self.free_for(preg)
                {
                    let mut accept = true;
                    if partner_weight >= fb_weight.saturating_mul(4)
                        && let Some(part) = partner
                    {
                        let part_hot = if self.any_cold_block {
                            self.vreg_crosses_hot_call_cached(part)
                        } else {
                            self.vreg_crosses_any_call_cached(part)
                        };
                        if (part_hot && self.call_clobber_set.contains(preg))
                            || self.vreg_union_conflict(part, preg)
                            || !self.vreg_accepts_preg_no_calls(part, preg)
                        {
                            accept = false;
                        }
                    }
                    if accept {
                        self.assign(vreg, preg, first_to);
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
                                && self.cold_only_clobbers(func, preg)
                                && let Some(cost) = self.save_cost(func, preg)
                                && cost < own_uses
                            {
                                self.record_saves(vreg, preg);
                                self.assign(vreg, preg, first_to);
                                return;
                            }
                        }
                    }
                }
            }
        }
        let avoid_preg = if self.has_avoid_hints {
            let av = self.avoid_vreg[vreg as usize];
            if av != VREG_NONE {
                match self.homes[av as usize] {
                    Home::Reg(p) if p.class() == class => Some(p),
                    _ => None,
                }
            } else {
                None
            }
        } else {
            None
        };
        let skip_clobbered = self.current_crosses_call;
        let single_cur = self.cur_is_tiny || self.all_single_range;
        let ci = class.index();
        if let Some(partner) = partner {
            let partner_hot_call = if self.call_clobbers.is_empty() {
                false
            } else if self.any_cold_block {
                self.vreg_crosses_hot_call_cached(partner)
            } else {
                self.vreg_crosses_any_call_cached(partner)
            };
            let partner_single = self.vreg_is_single(partner);
            let partner_from = self.span[partner as usize].0;
            let partner_to = self.span[partner as usize].1;
            let partner_after_cur = partner_single && partner_from != POSITION_NONE && partner_from >= from;
            let mut first_free: Option<PReg> = None;
            if skip_clobbered {
                let scan_len = self.saved_order_len[ci];
                let cold_only = self.any_cold_block && self.vreg_call_state(vreg) == 3;
                let mut unused_match: Option<PReg> = None;
                let mut unused_any: Option<PReg> = None;
                for pos in 0..scan_len {
                    let preg = self.saved_order[ci][pos];
                    let idx = preg.index();
                    if self.active_end[idx] >= from {
                        continue;
                    }
                    if to >= self.next_busy_from[idx]
                        && !(if single_cur {
                            self.free_for_single_slow(idx, from, to)
                        } else {
                            self.free_for_multi_slow(idx, from)
                        })
                    {
                        continue;
                    }
                    let fits_partner = (partner_after_cur && partner_to < self.next_busy_from[idx])
                        || (partner_from != POSITION_NONE
                            && self.active_end[idx] < partner_from
                            && self.union_end[idx] < partner_from
                            && self.fixed_end[idx] < partner_from
                            && self.clobber_end[idx] < partner_from)
                        || ((self.all_single_range || !self.vreg_union_conflict(partner, preg))
                            && self.vreg_accepts_preg_no_calls(partner, preg));
                    if cold_only && !self.union_touched.contains(preg) {
                        if fits_partner && unused_match.is_none() {
                            unused_match = Some(preg);
                        }
                        if unused_any.is_none() {
                            unused_any = Some(preg);
                        }
                        continue;
                    }
                    if first_free.is_none() {
                        first_free = Some(preg);
                    }
                    if fits_partner {
                        self.assign(vreg, preg, first_to);
                        return;
                    }
                }
                if first_free.is_none() && cold_only {
                    self.ensure_use_weight(func);
                    let cold_budget = (self.use_weight[vreg as usize] / 2).max(16);
                    let call_save = self.call_save_cost(func);
                    if call_save.is_some_and(|cs| cs <= cold_budget) {
                        let mut caller_fallback: Option<PReg> = None;
                        for &preg in order {
                            if !self.call_clobber_set.contains(preg) {
                                continue;
                            }
                            let idx = preg.index();
                            if self.active_end[idx] >= from {
                                continue;
                            }
                            if !self.union_conflict(preg)
                                && !self.fixed_conflict(preg)
                                && self.cold_only_clobbers(func, preg)
                                && let Some(cost) = self.save_cost_with_call(preg, call_save)
                                && cost <= cold_budget
                            {
                                if !partner_hot_call
                                    && ((self.all_single_range || !self.vreg_union_conflict(partner, preg))
                                        && self.vreg_accepts_preg_no_calls(partner, preg))
                                {
                                    self.record_saves(vreg, preg);
                                    self.assign(vreg, preg, first_to);
                                    return;
                                }
                                if caller_fallback.is_none() {
                                    caller_fallback = Some(preg);
                                }
                            }
                        }
                        if let Some(preg) = caller_fallback {
                            self.record_saves(vreg, preg);
                            self.assign(vreg, preg, first_to);
                            return;
                        }
                    }
                    if let Some(preg) = unused_match.or(unused_any) {
                        self.assign(vreg, preg, first_to);
                        return;
                    }
                }
            } else {
                let mut avoid_free: Option<PReg> = None;
                for &preg in order {
                    let partner_clobbered = partner_hot_call && self.call_clobber_set.contains(preg);
                    if partner_clobbered && first_free.is_some() {
                        continue;
                    }
                    let idx = preg.index();
                    if self.active_end[idx] >= from {
                        continue;
                    }
                    if to >= self.next_busy_from[idx]
                        && !(if single_cur {
                            self.free_for_single_slow(idx, from, to)
                        } else {
                            self.free_for_multi_slow(idx, from)
                        })
                    {
                        continue;
                    }
                    let is_avoid = avoid_preg == Some(preg) || self.preg_hint_reserved(idx, vreg, from, to);
                    if !is_avoid && first_free.is_none() {
                        first_free = Some(preg);
                    } else if is_avoid && avoid_free.is_none() {
                        avoid_free = Some(preg);
                    }
                    if !partner_clobbered
                        && !is_avoid
                        && ((partner_after_cur && partner_to < self.next_busy_from[idx])
                            || (partner_from != POSITION_NONE
                                && self.active_end[idx] < partner_from
                                && self.union_end[idx] < partner_from
                                && self.fixed_end[idx] < partner_from
                                && self.clobber_end[idx] < partner_from)
                            || ((self.all_single_range || !self.vreg_union_conflict(partner, preg))
                                && self.vreg_accepts_preg_no_calls(partner, preg)))
                    {
                        if let Some(ap) = avoid_free
                            && self.call_clobber_set.contains(ap)
                            && !self.call_clobber_set.contains(preg)
                            && !self.union_touched.contains(preg)
                        {
                            self.assign(vreg, ap, first_to);
                            return;
                        }
                        self.assign(vreg, preg, first_to);
                        return;
                    }
                }
                if first_free.is_none() {
                    first_free = avoid_free;
                } else if let (Some(ff), Some(ap)) = (first_free, avoid_free)
                    && self.call_clobber_set.contains(ap)
                    && !self.call_clobber_set.contains(ff)
                    && !self.union_touched.contains(ff)
                {
                    first_free = Some(ap);
                }
            }
            if let Some(preg) = first_free {
                self.assign(vreg, preg, first_to);
                return;
            }
        } else if skip_clobbered {
            let scan_len = self.saved_order_len[ci];
            if self.any_cold_block && self.vreg_call_state(vreg) == 3 {
                let mut unused_saved: Option<PReg> = None;
                for pos in 0..scan_len {
                    let preg = self.saved_order[ci][pos];
                    let idx = preg.index();
                    if self.active_end[idx] >= from {
                        continue;
                    }
                    if to < self.next_busy_from[idx]
                        || if single_cur {
                            self.free_for_single_slow(idx, from, to)
                        } else {
                            self.free_for_multi_slow(idx, from)
                        }
                    {
                        if self.union_touched.contains(preg) {
                            self.assign(vreg, preg, first_to);
                            return;
                        }
                        if unused_saved.is_none() {
                            unused_saved = Some(preg);
                        }
                    }
                }

                self.ensure_use_weight(func);
                let cold_budget = (self.use_weight[vreg as usize] / 2).max(16);
                let call_save = self.call_save_cost(func);
                if call_save.is_some_and(|cs| cs <= cold_budget) {
                    for &preg in order {
                        if !self.call_clobber_set.contains(preg) {
                            continue;
                        }
                        let idx = preg.index();
                        if self.active_end[idx] >= from {
                            continue;
                        }
                        if !self.union_conflict(preg)
                            && !self.fixed_conflict(preg)
                            && self.cold_only_clobbers(func, preg)
                            && let Some(cost) = self.save_cost_with_call(preg, call_save)
                            && cost <= cold_budget
                        {
                            self.record_saves(vreg, preg);
                            self.assign(vreg, preg, first_to);
                            return;
                        }
                    }
                }
                if let Some(preg) = unused_saved {
                    self.assign(vreg, preg, first_to);
                    return;
                }
            } else {
                for pos in 0..scan_len {
                    let preg = self.saved_order[ci][pos];
                    let idx = preg.index();
                    if self.active_end[idx] >= from {
                        continue;
                    }
                    if to < self.next_busy_from[idx]
                        || if single_cur {
                            self.free_for_single_slow(idx, from, to)
                        } else {
                            self.free_for_multi_slow(idx, from)
                        }
                    {
                        self.assign(vreg, preg, first_to);
                        return;
                    }
                }
            }
        } else {
            let mut avoid_free: Option<PReg> = None;
            for &preg in order {
                let idx = preg.index();
                if self.active_end[idx] >= from {
                    continue;
                }
                if to < self.next_busy_from[idx]
                    || if single_cur {
                        self.free_for_single_slow(idx, from, to)
                    } else {
                        self.free_for_multi_slow(idx, from)
                    }
                {
                    if avoid_preg == Some(preg) || self.preg_hint_reserved(idx, vreg, from, to) {
                        if avoid_free.is_none() {
                            avoid_free = Some(preg);
                        }
                        continue;
                    }
                    if let Some(ap) = avoid_free
                        && self.call_clobber_set.contains(ap)
                        && !self.call_clobber_set.contains(preg)
                        && !self.union_touched.contains(preg)
                    {
                        self.assign(vreg, ap, first_to);
                        return;
                    }
                    self.assign(vreg, preg, first_to);
                    return;
                }
            }
            if let Some(preg) = avoid_free {
                self.assign(vreg, preg, first_to);
                return;
            }
        }
        self.ensure_weights(func);
        let own_uses = self.use_weight[vreg as usize];
        let own_weight = self.weight[vreg as usize];
        let own_depth = self.vreg_max_depth[vreg as usize];
        let own_len = if self.vreg_is_single(vreg) {
            u64::from(to - from) + 1
        } else {
            self.ranges[self.vreg_ranges(vreg)].iter().map(|&(s, e)| u64::from(e - s) + 1).sum()
        };
        let own_eff_len = if own_depth > 0 { own_len.min(LOOP_SPAN_DENOM_CAP) } else { own_len };
        let own_denom = spill_span_denom(own_eff_len);
        let mut call_save_cache: Option<Option<u64>> = if !self.current_crosses_call { Some(Some(0)) } else { None };
        let mut skip_caller = false;
        let no_non_call_clobbers = self.clobber_touched.is_empty();
        let mut saved: Option<(u64, bool, bool, PReg)> = None;
        let mut best_evict: Option<(u64, u64, u32, bool, PReg, bool, bool)> = None;
        for &preg in order {
            let call_clob = self.current_crosses_call && self.call_clobber_set.contains(preg);
            if call_clob && skip_caller {
                continue;
            }
            let p_idx = preg.index();
            let limit = best_evict.map_or(own_weight, |(lowest, _, _, _, _, _, _)| lowest.saturating_add(1));
            if self.active_end[p_idx] >= from {
                let owner = self.active_owner[p_idx];
                if owner == OWNER_TINY || (owner != VREG_NONE && self.weight[owner as usize] >= limit) {
                    continue;
                }
            }
            let clobbered;
            let save_raw;
            if to < self.next_busy_from[p_idx] && !call_clob {
                clobbered = false;
                save_raw = None;
                self.victims.clear();
                if self.active_end[p_idx] >= from {
                    let owner = self.active_owner[p_idx];
                    if owner != VREG_NONE {
                        self.victims.push(owner);
                    }
                }
            } else {
                if call_clob {
                    let cs = match call_save_cache {
                        Some(v) => v,
                        None => {
                            let v = self.call_save_cost(func);
                            call_save_cache = Some(v);
                            v
                        }
                    };
                    let Some(c_cost) = cs else {
                        skip_caller = true;
                        continue;
                    };
                    let save_budget = own_uses.saturating_mul(3) / 4;
                    if c_cost >= save_budget {
                        skip_caller = true;
                        continue;
                    }
                    let Some(f_cost) = self.fixed_save_cost(func, vreg, preg, save_budget.saturating_sub(c_cost)) else {
                        continue;
                    };
                    let base_call = c_cost.saturating_add(f_cost);
                    if base_call >= save_budget {
                        continue;
                    }
                    clobbered = true;
                    if no_non_call_clobbers {
                        save_raw = Some(base_call);
                    } else {
                        let Some(sc) = self.save_cost_with_call(preg, Some(base_call)) else {
                            continue;
                        };
                        if sc >= save_budget {
                            continue;
                        }
                        save_raw = Some(sc);
                    }
                } else {
                    let has_fixed = self.fixed_conflict(preg);
                    let f_cost = if has_fixed {
                        let Some(fc) = self.fixed_save_cost(func, vreg, preg, own_uses) else {
                            continue;
                        };
                        fc
                    } else {
                        0
                    };
                    let non_call = !no_non_call_clobbers && self.clobber_conflict(preg);
                    clobbered = has_fixed || non_call;
                    save_raw = if clobbered {
                        let Some(sc) = self.save_cost_with_call(preg, Some(0)) else {
                            continue;
                        };
                        let total = sc.saturating_add(f_cost);
                        if total >= own_uses {
                            continue;
                        }
                        Some(total)
                    } else {
                        None
                    };
                }
                self.blockers(preg);
            }
            if self.victims.is_empty() {
                if let Some(sc) = save_raw {
                    let hinted = hints.contains(&Some(preg));
                    let no_fixed = !self.fixed_conflict(preg);
                    if saved.is_none_or(|(lowest, was_hinted, was_no_fixed, _)| {
                        sc < lowest
                            || (sc == lowest && ((no_fixed && !was_no_fixed) || (no_fixed == was_no_fixed && hinted && !was_hinted)))
                    }) {
                        saved = Some((sc, hinted, no_fixed, preg));
                    }
                }
                continue;
            }
            let save_penalty = match save_raw {
                Some(sc) => sc.saturating_mul(SPILL_WEIGHT_SCALE) / own_denom,
                None => 0,
            };
            if save_penalty >= limit {
                continue;
            }
            let mut cost = save_penalty;
            let mut raw_cost = save_raw.unwrap_or(0);
            let mut min_next_use = u32::MAX;
            let mut loop_victim_uses = 0u64;
            let mut all_cheap_remat = true;
            let mut evictable = true;
            let check_mod = (from & 1) != 0;
            for idx_v in 0..self.victims.len() {
                let owner = self.victims[idx_v];
                if owner == OWNER_TINY {
                    evictable = false;
                    break;
                }
                let oidx = owner as usize;
                let owner_remat_inst = self.remat_def[oidx];
                let owner_remat = owner_remat_inst != INST_NONE;
                let owner_rcost = if owner_remat {
                    func.insts[owner_remat_inst as usize].remat_cost()
                } else {
                    0
                };
                if !owner_remat || (owner_rcost >= 3 && self.vreg_max_depth[oidx] > 0) {
                    all_cheap_remat = false;
                }
                let mut w_owner = self.weight[oidx];
                if !owner_remat && own_depth > 0 && self.vreg_max_depth[oidx] == own_depth {
                    if !self.refs_built {
                        self.ensure_refs(func);
                    }
                    let rf = self.refs_start[oidx] as usize;
                    let rl = self.refs_start[oidx + 1] as usize;
                    let pos_idx = self.refs[rf..rl].partition_point(|&op| self.operand_positions(op as usize).0 < from);
                    let nu = if pos_idx < rl - rf {
                        self.operand_positions(self.refs[rf + pos_idx] as usize).0
                    } else {
                        u32::MAX
                    };
                    if nu < min_next_use {
                        min_next_use = nu;
                    }
                    let dist = nu.saturating_sub(from);
                    if dist <= 16 {
                        w_owner = w_owner.saturating_mul(3) / 2;
                    } else if dist >= 64 {
                        w_owner = (w_owner.saturating_mul(3) / 4).max(1);
                    }
                }
                cost = cost.saturating_add(w_owner);
                if !owner_remat && self.vreg_max_depth[oidx] > 0 {
                    if self.vreg_max_depth[oidx] > own_depth && self.use_weight[oidx] > own_uses {
                        evictable = false;
                        break;
                    }
                    if self.vreg_max_depth[oidx] == own_depth {
                        loop_victim_uses = loop_victim_uses.saturating_add(self.use_weight[oidx]);
                        if loop_victim_uses > own_uses.saturating_mul(3) {
                            evictable = false;
                            break;
                        }
                    }
                }
                let owner_raw = if owner_remat {
                    if owner_rcost >= 3 && self.vreg_max_depth[oidx] > 0 {
                        self.use_weight[oidx] / 2
                    } else {
                        self.use_weight[oidx] / 4
                    }
                } else {
                    self.use_weight[oidx]
                };
                raw_cost = raw_cost.saturating_add(owner_raw);
                if cost >= limit {
                    evictable = false;
                    break;
                }
                if check_mod && self.vreg_has_mod[owner as usize] != 0 {
                    if !self.refs_built {
                        self.ensure_refs(func);
                    }
                    if self.straddles(owner, from) {
                        evictable = false;
                        break;
                    }
                }
            }
            if evictable && cost < own_weight {
                let hinted = hints.contains(&Some(preg));
                let prefer_clean_remat = all_cheap_remat && !clobbered;
                if best_evict.is_none_or(|(lowest, _, prev_nu, was_hinted, _, was_clob, was_remat)| {
                    let prev_clean = was_remat && !was_clob;
                    if prefer_clean_remat != prev_clean {
                        prefer_clean_remat
                    } else {
                        cost < lowest
                            || (cost == lowest && min_next_use > prev_nu)
                            || (cost == lowest && min_next_use == prev_nu && hinted && !was_hinted)
                    }
                }) {
                    best_evict = Some((cost, raw_cost, min_next_use, hinted, preg, clobbered, all_cheap_remat));
                    self.best_victims.clear();
                    self.best_victims.extend_from_slice(&self.victims);
                }
            }
        }
        let saved_candidate = saved.map(|(raw_sc, _, _, preg)| (raw_sc, raw_sc.saturating_mul(SPILL_WEIGHT_SCALE) / own_denom, preg));
        match (saved_candidate, best_evict) {
            (Some((save_raw, save_penalty, save_preg)), Some((evict_cost, evict_raw, _, _, _, evict_clob, evict_remat)))
                if !(evict_remat && !evict_clob) && (save_raw <= evict_raw || save_penalty <= evict_cost) =>
            {
                self.record_saves(vreg, save_preg);
                self.assign(vreg, save_preg, first_to);
            }
            (Some((_, _, save_preg)), None) => {
                self.record_saves(vreg, save_preg);
                self.assign(vreg, save_preg, first_to);
            }
            (_, Some((_, _, _, _, preg, needs_save, _))) => {
                self.evict_cached(func, out, from);
                if needs_save {
                    self.record_saves(vreg, preg);
                }
                self.assign(vreg, preg, first_to);
            }
            (None, None) => self.spill(func, out, vreg, from),
        }
    }

    #[inline(always)]
    fn preg_hint_reserved(&self, idx: usize, vreg: u32, from: u32, to: u32) -> bool {
        if (self.hint_reserve_mask & (1u64 << idx)) == 0 {
            return false;
        }
        let owner = self.hint_reserve_vreg[idx];
        owner != VREG_NONE
            && owner != vreg
            && self.homes[owner as usize] == Home::Unassigned
            && from <= self.hint_reserve_to[idx]
            && self.hint_reserve_from[idx] <= to
    }

    #[inline(always)]
    fn reserve_hint_partner(&mut self, idx: usize, partner: u32, weight: u32) {
        let partner_idx = partner as usize;
        let partner_from = self.span[partner_idx].0;
        if self.homes[partner_idx] == Home::Unassigned
            && partner_from != POSITION_NONE
            && partner_from > self.now
            && weight >= (HOT_BASE_WEIGHT as u32).saturating_mul(4)
        {
            self.hint_reserve_vreg[idx] = partner;
            self.hint_reserve_from[idx] = partner_from;
            self.hint_reserve_to[idx] = self.span[partner_idx].1;
            self.hint_reserve_mask |= 1u64 << idx;
        }
    }

    #[inline(always)]
    fn assign(&mut self, vreg: u32, preg: PReg, to: u32) {
        assert!(self.homes[vreg as usize] == Home::Unassigned);
        self.homes[vreg as usize] = Home::Reg(preg);
        let idx = preg.index();
        if self.hint_reserve_vreg[idx] == vreg {
            self.hint_reserve_vreg[idx] = VREG_NONE;
            self.hint_reserve_mask &= !(1u64 << idx);
        }
        if self.has_hints {
            let p_idx = idx as u8;
            let h = self.hints[vreg as usize];
            if h.param != VREG_NONE && h.param_weight > self.dyn_hint[h.param as usize].1 {
                if self.dyn_hint[h.param as usize].0 == PREG_NONE {
                    self.dyn_hint_dirty.push(h.param);
                }
                self.dyn_hint[h.param as usize] = (p_idx, h.param_weight);
                self.reserve_hint_partner(idx, h.param, h.param_weight);
            }
            if h.vreg != VREG_NONE && h.vreg_weight > self.dyn_hint[h.vreg as usize].1 {
                if self.dyn_hint[h.vreg as usize].0 == PREG_NONE {
                    self.dyn_hint_dirty.push(h.vreg);
                }
                self.dyn_hint[h.vreg as usize] = (p_idx, h.vreg_weight);
                self.reserve_hint_partner(idx, h.vreg, h.vreg_weight);
            }
            if h.entry != VREG_NONE && h.entry_weight > self.dyn_hint[h.entry as usize].1 {
                if self.dyn_hint[h.entry as usize].0 == PREG_NONE {
                    self.dyn_hint_dirty.push(h.entry);
                }
                self.dyn_hint[h.entry as usize] = (p_idx, h.entry_weight);
            }
            if self.has_copy_adj {
                let adj_s = self.copy_adj_start[vreg as usize] as usize;
                let adj_e = self.copy_adj_start[vreg as usize + 1] as usize;
                if adj_s < adj_e {
                    let v_single = self.vreg_is_single(vreg);
                    let (v_from, v_to) = self.span[vreg as usize];
                    let check_call = !self.call_clobbers.is_empty() && self.call_clobber_set.contains(preg);
                    let mut queue = [(0u32, 0u32, 0u8); DYN_HINT_QUEUE_CAP];
                    queue[0] = (vreg, u32::MAX, 0);
                    let mut q_head = 0usize;
                    let mut q_tail = 1usize;
                    while q_head < q_tail {
                        let (cur, cur_w, hop) = queue[q_head];
                        q_head += 1;
                        let ns = self.copy_adj_start[cur as usize] as usize;
                        let ne = self.copy_adj_start[cur as usize + 1] as usize;
                        for edge_i in ns..ne {
                            let (nb, edge_w) = self.copy_adj[edge_i];
                            if nb == vreg || self.homes[nb as usize] != Home::Unassigned {
                                continue;
                            }
                            let next_w = cur_w.min(edge_w).saturating_sub(u32::from(hop));
                            let (nb_from, nb_to) = self.span[nb as usize];
                            if nb_from == POSITION_NONE {
                                continue;
                            }
                            if v_single && self.vreg_is_single(nb) && v_from <= nb_to && nb_from <= v_to {
                                continue;
                            }
                            if check_call && self.vreg_crosses_hot_call_cached(nb) {
                                continue;
                            }
                            if (self.fixed_end[idx] >= nb_from || self.clobber_end[idx] >= nb_from)
                                && !self.vreg_accepts_preg_no_calls(nb, preg)
                            {
                                continue;
                            }
                            let updated = if next_w > self.dyn_hint[nb as usize].1 {
                                if self.dyn_hint[nb as usize].0 == PREG_NONE {
                                    self.dyn_hint_dirty.push(nb);
                                }
                                self.dyn_hint[nb as usize] = (p_idx, next_w);
                                true
                            } else {
                                hop == 0 && self.dyn_hint[nb as usize] == (p_idx, next_w)
                            };
                            if updated && hop + 1 < DYN_HINT_MAX_HOPS && q_tail < DYN_HINT_QUEUE_CAP {
                                queue[q_tail] = (nb, next_w, hop + 1);
                                q_tail += 1;
                            }
                        }
                    }
                }
            }
        }
        self.union_touched.insert(preg);
        self.active_end[idx] = to;
        self.active_owner[idx] = vreg;
        if !self.cur_is_tiny && !self.all_single_range && self.cur_end - self.cur_start > 1 {
            self.union_insert_tail(preg, vreg, (self.cur_start + 1)..self.cur_end);
        }
    }

    fn straddles(&self, vreg: u32, now: u32) -> bool {
        if (now & 1) == 0 || self.vreg_has_mod[vreg as usize] == 0 {
            return false;
        }
        let first = self.refs_start[vreg as usize] as usize;
        let last = self.refs_start[vreg as usize + 1] as usize;
        let count = last - first;
        if count > 8 {
            let at = self.refs[first..last].partition_point(|&op_idx| self.operand_positions(op_idx as usize).1 < now);
            if at < count {
                let (from, to) = self.operand_positions(self.refs[first + at] as usize);
                return from < now && to >= now;
            }
            return false;
        }
        for index in first..last {
            let (from, to) = self.operand_positions(self.refs[index] as usize);
            if from < now && to >= now {
                return true;
            }
        }
        false
    }

    fn spill_slot(&mut self, class: RegClass, _from: u32, to: u32, out: &mut Allocation) -> u32 {
        self.slot_ends.push((class, to));
        out.spill_slots = self.slot_ends.len() as u32;
        self.slot_ends.len() as u32 - 1
    }

    fn spill<I: MachInst>(&mut self, func: &MachFunction<I>, out: &mut Allocation, vreg: u32, now: u32) {
        if !self.refs_built {
            self.ensure_refs(func);
        }
        let class = func.vreg_classes[VReg(vreg)];
        let held = match self.homes[vreg as usize] {
            Home::Reg(preg) => Some(preg),
            Home::Unassigned => None,
            Home::Spilled { .. } => unreachable!("a vreg is spilled once"),
        };
        if let Some(preg) = held {
            self.last_tiny_preg[vreg as usize] = preg.index() as u8;
            let p_idx = preg.index();
            if self.active_owner[p_idx] == vreg {
                self.active_end[p_idx] = 0;
                self.active_owner[p_idx] = VREG_NONE;
            }
            if !self.vreg_is_single(vreg) {
                let range = self.vreg_ranges(vreg);
                let tail_start = self.ranges[range.start + 1].0;
                let list = &mut self.union[p_idx];
                let first_at = list.partition_point(|entry| entry.0 < tail_start);
                let mut write = first_at;
                for read in first_at..list.len() {
                    if list[read].2 != vreg {
                        list[write] = list[read];
                        write += 1;
                    }
                }
                list.truncate(write);
                self.union_end[p_idx] = list.last().map_or(0, |entry| entry.1);
                if first_at < self.union_cursor[p_idx] as usize {
                    self.union_cursor[p_idx] = first_at as u32;
                }
                self.refresh_next_busy(p_idx);
            }
        }
        let remat = self.remat_def[vreg as usize];
        let slot = if remat != INST_NONE {
            out.remat_defs.push(remat);
            REMAT_SLOT_BASE | remat
        } else {
            self.spill_slot(class, self.span[vreg as usize].0, self.span[vreg as usize].1, out)
        };
        self.homes[vreg as usize] = Home::Spilled { slot };
        let first = self.refs_start[vreg as usize] as usize;
        let last = self.refs_start[vreg as usize + 1] as usize;
        for index in first..last {
            let operand = self.refs[index];
            if remat != INST_NONE && self.operands[operand as usize].kind == OperandKind::Def {
                self.operand_pregs[operand as usize] = PReg::new(class, 0).index() as u8;
                continue;
            }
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
        let class = func.vreg_classes[vreg];
        let Home::Spilled { slot } = self.homes[vreg.index()] else {
            unreachable!("tiny intervals belong to spilled vregs");
        };
        let order = &env.order[class.index()];
        let order_set = self.order_sets[class.index()];
        self.cur_tiny[0] = (from, to);
        self.cur_is_tiny = true;
        self.update_current_crosses_call(from, to);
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
        if chosen.is_none() && self.has_hints {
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
                let ci = class.index();
                let use_saved = !self.call_clobber_set.is_empty();
                let len = if use_saved { self.saved_order_len[ci] } else { order.len() };
                for pos in 0..len {
                    let preg = if use_saved { self.saved_order[ci][pos] } else { order[pos] };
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
        let p_idx = preg.index();
        self.union_touched.insert(preg);
        self.active_end[p_idx] = to;
        self.active_owner[p_idx] = OWNER_TINY;
        self.place_tiny(out, operand, preg, slot, class);
    }

    fn save_around_clobbers<I: MachInst>(&mut self, func: &MachFunction<I>, out: &mut Allocation) {
        let skip_restore = nanorust_sim_core::armed(nanorust_sim_core::Canary::AllocatorSkipsClobberRestore);
        let mut saves = std::mem::take(&mut self.call_saves);
        let mut write = 0usize;
        for read in 0..saves.len() {
            let (vreg, first_inst, last_inst) = saves[read];
            if matches!(self.homes[vreg as usize], Home::Reg(_)) {
                saves[write] = (vreg, first_inst, last_inst);
                write += 1;
            }
        }
        saves.truncate(write);
        if !saves.is_empty() {
            if !saves.is_sorted() {
                saves.sort_unstable();
            }
            saves.dedup();
            self.vreg_dedicated_slots.clear();
            if !self.invoke_pads.is_empty() {
                let mut si = 0usize;
                while si < saves.len() {
                    let vreg = saves[si].0;
                    self.vreg_reload_pads.clear();
                    while si < saves.len() && saves[si].0 == vreg {
                        let (_, fi, li) = saves[si];
                        let blk = self.inst_block_of(fi);
                        let p_lo = use_position(fi, blk);
                        let p_hi = use_position(li, blk) + 1;
                        let mut ip = self.invoke_pads.partition_point(|e| e.0 < p_lo);
                        while ip < self.invoke_pads.len() && self.invoke_pads[ip].0 <= p_hi {
                            let pad = self.invoke_pads[ip].1;
                            if self.vreg_contains_pos(vreg, self.block_pos[pad as usize].0) && !self.vreg_reload_pads.contains(&pad) {
                                self.vreg_reload_pads.push(pad);
                            }
                            ip += 1;
                        }
                        si += 1;
                    }
                    if !self.vreg_reload_pads.is_empty()
                        && let Home::Reg(preg) = self.homes[vreg as usize]
                    {
                        let class = func.vreg_classes[VReg(vreg)];
                        let remat = self.remat_def[vreg as usize];
                        let slot = if remat != INST_NONE {
                            REMAT_SLOT_BASE | remat
                        } else {
                            let s = out.spill_slots;
                            out.spill_slots += 1;
                            self.slot_ends.push((class, POSITION_NONE));
                            if self.vreg_is_single(vreg) {
                                self.slot_extra_ivs
                                    .push((s, self.span[vreg as usize].0, self.span[vreg as usize].1));
                            } else {
                                let range = self.vreg_ranges(vreg);
                                for &(a, b) in &self.ranges[range] {
                                    self.slot_extra_ivs.push((s, a, b));
                                }
                            }
                            s
                        };
                        self.vreg_dedicated_slots.push((vreg, slot));
                        if !skip_restore {
                            for &pad in &self.vreg_reload_pads {
                                out.edits.push(Edit {
                                    inst: func.blocks[pad as usize].insts_start,
                                    after: false,
                                    stage: EDIT_STAGE_EDGE,
                                    class,
                                    from: Location::Slot(slot),
                                    to: Location::Reg(preg),
                                });
                            }
                        }
                    }
                }
            }
            let mut runs_buf = std::mem::take(&mut self.save_runs);
            runs_buf.clear();
            let mut sub_runs = std::mem::take(&mut self.save_sub_runs);
            sub_runs.clear();
            let mut i = 0usize;
            while i < saves.len() {
                let vreg = saves[i].0;
                let mut chain_first = saves[i].1;
                let mut cur_last = saves[i].2;
                let mut cur_block = self.inst_block_of(chain_first);
                let mut sub_start = sub_runs.len() as u32;
                i += 1;
                while i < saves.len() && saves[i].0 == vreg {
                    let (_, next_first, next_last) = saves[i];
                    let next_block = self.inst_block_of(next_first);
                    let mut mode = 0u8;
                    if next_block == cur_block {
                        if next_first <= cur_last {
                            mode = 1;
                        } else {
                            if !self.refs_built {
                                self.ensure_refs(func);
                            }
                            let ref_first = self.refs_start[vreg as usize] as usize;
                            let ref_last = self.refs_start[vreg as usize + 1] as usize;
                            let at =
                                self.refs[ref_first..ref_last].partition_point(|&op_idx| self.operand_inst[op_idx as usize] <= cur_last);
                            if at >= ref_last - ref_first || self.operand_inst[self.refs[ref_first + at] as usize] > next_first {
                                mode = 1;
                            } else {
                                let mut read_only = true;
                                let mut k = ref_first + at;
                                while k < ref_last {
                                    let op_idx = self.refs[k] as usize;
                                    if self.operand_inst[op_idx] > next_first {
                                        break;
                                    }
                                    if self.operands[op_idx].kind != OperandKind::Use {
                                        read_only = false;
                                        break;
                                    }
                                    k += 1;
                                }
                                if read_only {
                                    mode = 2;
                                }
                            }
                        }
                    }
                    if mode == 1 {
                        if next_last > cur_last {
                            cur_last = next_last;
                        }
                    } else if mode == 2 {
                        sub_runs.push(cur_last);
                        cur_last = next_last;
                    } else {
                        sub_runs.push(cur_last);
                        runs_buf.push((chain_first, cur_last, vreg, sub_start, sub_runs.len() as u32));
                        chain_first = next_first;
                        cur_last = next_last;
                        cur_block = next_block;
                        sub_start = sub_runs.len() as u32;
                    }
                    i += 1;
                }
                sub_runs.push(cur_last);
                runs_buf.push((chain_first, cur_last, vreg, sub_start, sub_runs.len() as u32));
            }
            runs_buf.sort_unstable();
            for &(first_inst, last_inst, vreg, sub_start, sub_end) in &runs_buf {
                let Home::Reg(preg) = self.homes[vreg as usize] else {
                    continue;
                };
                let class = func.vreg_classes[VReg(vreg)];
                let from_pos = use_position(first_inst, self.inst_block_of(first_inst));
                let to_pos = use_position(last_inst, self.inst_block_of(last_inst)) + 1;
                let dedicated = if self.vreg_dedicated_slots.is_empty() {
                    None
                } else {
                    self.vreg_dedicated_slots.iter().find(|&&(v, _)| v == vreg).map(|&(_, s)| s)
                };
                let remat = self.remat_def[vreg as usize];
                let slot = if remat != INST_NONE {
                    REMAT_SLOT_BASE | remat
                } else if let Some(s) = dedicated {
                    self.slot_extra_ivs.push((s, from_pos, to_pos));
                    s
                } else {
                    let s = out.spill_slots;
                    out.spill_slots += 1;
                    self.slot_ends.push((class, POSITION_NONE));
                    self.slot_extra_ivs.push((s, from_pos, to_pos));
                    s
                };
                if remat == INST_NONE {
                    out.edits.push(Edit {
                        inst: first_inst,
                        after: false,
                        stage: EDIT_STAGE_CALL_SAVE,
                        class,
                        from: Location::Reg(preg),
                        to: Location::Slot(slot),
                    });
                }
                if !skip_restore {
                    for &restore_inst in &sub_runs[sub_start as usize..sub_end as usize] {
                        out.edits.push(Edit {
                            inst: restore_inst,
                            after: true,
                            stage: EDIT_STAGE_CALL_SAVE,
                            class,
                            from: Location::Slot(slot),
                            to: Location::Reg(preg),
                        });
                    }
                }
            }
            runs_buf.clear();
            sub_runs.clear();
            self.save_runs = runs_buf;
            self.save_sub_runs = sub_runs;
        }
        saves.clear();
        self.call_saves = saves;
    }

    fn finish_operands<I: MachInst>(&mut self, _func: &MachFunction<I>, out: &mut Allocation) {
        out.operand_pregs.clear();
        let homes = &self.homes;
        if !self.refs_built {
            out.operand_pregs.extend(self.operands.iter().map(|operand| match operand.reg {
                Reg::Physical(preg) => preg,
                Reg::Virtual(vreg) => match homes[vreg.index()] {
                    Home::Reg(preg) => preg,
                    _ => unreachable!("every referenced vreg is allocated"),
                },
            }));
            out.used.0 |= self.union_touched.0;
            return;
        }
        let mut used_mask = out.used.0;
        {
            let op_pregs = &self.operand_pregs;
            out.operand_pregs.extend(self.operands.iter().enumerate().map(|(index, operand)| {
                let preg = match operand.reg {
                    Reg::Physical(preg) => preg,
                    Reg::Virtual(vreg) => match homes[vreg.index()] {
                        Home::Reg(preg) => {
                            assert!(op_pregs[index] == PREG_NONE);
                            preg
                        }
                        Home::Spilled { slot } => {
                            let placed = op_pregs[index];
                            assert!(placed != PREG_NONE, "every spilled operand got a register");
                            let preg = PReg::from_index(placed as usize);
                            if is_remat_slot(slot).is_some() && operand.kind == OperandKind::Def {
                                return preg;
                            }
                            preg
                        }
                        Home::Unassigned => unreachable!("every referenced vreg is allocated"),
                    },
                };
                used_mask |= 1u64 << preg.index();
                preg
            }));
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

    fn ensure_preg_vregs(&mut self) {
        if self.preg_vregs_built {
            return;
        }
        self.preg_vregs_start = [0; PREG_COUNT + 1];
        for &(_, vreg) in &self.regular {
            if let Home::Reg(preg) = self.homes[vreg as usize] {
                self.preg_vregs_start[preg.index() + 1] += 1;
            }
        }
        for i in 0..PREG_COUNT {
            self.preg_vregs_start[i + 1] += self.preg_vregs_start[i];
        }
        let total = self.preg_vregs_start[PREG_COUNT] as usize;
        self.preg_vregs.clear();
        self.preg_vregs.resize(total, (0, 0, 0));
        let mut cur = self.preg_vregs_start;
        for &(s, vreg) in &self.regular {
            if let Home::Reg(preg) = self.homes[vreg as usize] {
                let p = preg.index();
                let pos = cur[p] as usize;
                self.preg_vregs[pos] = (s, self.span[vreg as usize].1, vreg);
                cur[p] += 1;
            }
        }
        self.preg_vregs_built = true;
    }

    fn preg_free_at(&self, preg: PReg, from: u32, to: u32, target_entry: u32) -> bool {
        let p_idx = preg.index();
        let fixed = self.fixed_slice(p_idx);
        let at = fixed.partition_point(|range| range.1 < from);
        if at < fixed.len() && fixed[at].0 <= to {
            return false;
        }
        let target_at = fixed.partition_point(|range| range.1 < target_entry);
        if target_at < fixed.len() && fixed[target_at].0 <= target_entry {
            return false;
        }
        let first = self.preg_vregs_start[p_idx] as usize;
        let last = self.preg_vregs_start[p_idx + 1] as usize;
        for &(s, e, vreg) in &self.preg_vregs[first..last] {
            if s > to {
                break;
            }
            if e < from {
                continue;
            }
            if self.vreg_is_single(vreg) {
                return false;
            }
            let ranges = &self.ranges[self.vreg_ranges(vreg)];
            let r_at = ranges.partition_point(|entry| entry.1 < from);
            if r_at < ranges.len() && ranges[r_at].0 <= to {
                return false;
            }
        }
        true
    }

    fn mark_edge_remats<I: MachInst>(&mut self, func: &MachFunction<I>, out: &mut Allocation) -> bool {
        if !self.has_any_remat {
            return false;
        }
        let vreg_count = func.vreg_classes.len();
        if self.edge_remat_stamp.len() < vreg_count {
            self.edge_remat_stamp.resize(vreg_count, 0);
        }
        if self.edge_remat_epoch > u32::MAX - 4 {
            self.edge_remat_stamp.fill(0);
            self.edge_remat_epoch = 0;
        }
        let cand_stamp = self.edge_remat_epoch + 1;
        let blocked_stamp = cand_stamp + 1;
        self.edge_remat_epoch = blocked_stamp;
        let mut any = false;
        for block_index in 0..func.blocks.len() {
            let edges = func.block_edges(block_index as u32);
            for edge in edges {
                let params = func.block_params(edge.block);
                for (param, arg) in params.iter().zip(func.edge_args_of(edge)) {
                    let a = arg.index();
                    if self.edge_remat_stamp[a] == blocked_stamp {
                        continue;
                    }
                    let param_home = self.homes[param.index()];
                    let eligible = edges.len() == 1
                        && self.remat_def[a] != INST_NONE
                        && matches!(self.homes[a], Home::Reg(_))
                        && (param_home == Home::Unassigned || self.location(param.0) != self.location(arg.0));
                    if !eligible {
                        self.edge_remat_stamp[a] = blocked_stamp;
                    } else if param_home != Home::Unassigned {
                        self.edge_remat_stamp[a] = cand_stamp;
                        any = true;
                    }
                }
            }
        }
        if !any {
            return false;
        }
        for operand in &self.operands {
            if let Reg::Virtual(vreg) = operand.reg
                && operand.kind != OperandKind::Def
            {
                self.edge_remat_stamp[vreg.index()] = blocked_stamp;
            }
        }
        let mut kept = false;
        for &vreg_u32 in &self.remat_dirty {
            let vreg = vreg_u32 as usize;
            if self.edge_remat_stamp[vreg] == cand_stamp {
                out.remat_defs.push(self.remat_def[vreg]);
                kept = true;
            }
        }
        kept
    }

    fn edge_moves<I: MachInst>(&mut self, func: &MachFunction<I>, env: &MachineEnv, out: &mut Allocation) {
        let edge_remats = self.mark_edge_remats(func, out);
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
                for (param, arg) in params.iter().zip(func.edge_args_of(&edge)) {
                    if func.vreg_classes[*param] != class {
                        continue;
                    }
                    assert!(func.vreg_classes[*arg] == class, "edge argument class matches its parameter");
                    if self.homes[param.index()] == Home::Unassigned {
                        continue;
                    }
                    let from = if edge_remats && self.edge_remat_stamp[arg.index()] == self.edge_remat_epoch - 1 {
                        Location::Slot(REMAT_SLOT_BASE | self.remat_def[arg.index()])
                    } else {
                        self.location(arg.0)
                    };
                    let to = self.location(param.0);
                    if from != to {
                        self.edge_pending.push(Move { from, to });
                    }
                }
                if self.edge_pending.is_empty() {
                    continue;
                }
                if self.edge_pending.len() == 1 {
                    let item = self.edge_pending[0];
                    out.edits.push(Edit {
                        inst: terminator,
                        after: false,
                        stage: EDIT_STAGE_EDGE,
                        class,
                        from: item.from,
                        to: item.to,
                    });
                    continue;
                }
                let mut forbidden = PRegSet::EMPTY;
                for item in &self.edge_pending {
                    if let Location::Reg(preg) = item.from {
                        forbidden.insert(preg);
                    }
                    if let Location::Reg(preg) = item.to {
                        forbidden.insert(preg);
                    }
                }
                let mut edge_pending = std::mem::take(&mut self.edge_pending);
                let mut edge_out = std::mem::take(&mut self.edge_out);
                edge_out.clear();
                let used_scratch = resolve_parallel_lazy(
                    &mut edge_pending,
                    |_pending| match env.scratch[class.index()] {
                        Some(preg) => Location::Reg(preg),
                        None => {
                            self.ensure_preg_vregs();
                            let from = use_position(terminator, block_index as u32);
                            let to = self.block_pos[block_index].1;
                            let target_entry = self.block_pos[edge.block as usize].0;
                            let term_pregs = out.inst_pregs(terminator);
                            let usable = |preg: PReg| -> bool {
                                !term_pregs.contains(&preg) && !forbidden.contains(preg) && self.preg_free_at(preg, from, to, target_entry)
                            };
                            let order = &env.order[class.index()];
                            order
                                .iter()
                                .copied()
                                .find(|&preg| out.used.contains(preg) && usable(preg))
                                .or_else(|| order.iter().copied().find(|&preg| usable(preg)))
                                .map_or(Location::Slot(out.spill_slots), Location::Reg)
                        }
                    },
                    &mut edge_out,
                );
                if let Some(scratch) = used_scratch {
                    match scratch {
                        Location::Reg(preg) => out.used.insert(preg),
                        Location::Slot(slot) if slot == out.spill_slots => {
                            out.spill_slots += 1;
                            self.slot_ends.push((class, POSITION_NONE));
                            self.slot_extra_ivs
                                .push((slot, use_position(terminator, block_index as u32), self.block_pos[block_index].1));
                        }
                        Location::Slot(_) => {}
                    }
                }
                for item in &edge_out {
                    out.edits.push(Edit {
                        inst: terminator,
                        after: false,
                        stage: EDIT_STAGE_EDGE,
                        class,
                        from: item.from,
                        to: item.to,
                    });
                }
                self.edge_pending = edge_pending;
                self.edge_out = edge_out;
            }
        }
    }

    fn coalesce_edge_spill_slots<I: MachInst>(&mut self, func: &MachFunction<I>, out: &mut Allocation) {
        let slot_count = out.spill_slots as usize;
        if slot_count <= 1 {
            return;
        }
        struct EdgeTransfer {
            term_use: u32,
            term_end: u32,
            pairs: Vec<(Option<u32>, Option<u32>)>,
        }
        let mut candidates: Vec<(u32, u32)> = Vec::new();
        let mut edge_transfers: Vec<EdgeTransfer> = Vec::new();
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
            let term = block.insts_end - 1;
            let term_use = use_position(term, block_index as u32);
            let term_end = self.block_pos[block_index].1;
            let mut pairs: Vec<(Option<u32>, Option<u32>)> = Vec::new();
            for (param, arg) in params.iter().zip(func.edge_args_of(&edge)) {
                let ps = match self.homes[param.index()] {
                    Home::Spilled { slot } if is_remat_slot(slot).is_none() => Some(slot),
                    _ => None,
                };
                let aslot = match self.homes[arg.index()] {
                    Home::Spilled { slot } if is_remat_slot(slot).is_none() => Some(slot),
                    _ => None,
                };
                if ps.is_some() || aslot.is_some() {
                    pairs.push((ps, aslot));
                }
                if let (Some(p_s), Some(a_s)) = (ps, aslot)
                    && p_s != a_s
                    && self.slot_ends[p_s as usize].0 == self.slot_ends[a_s as usize].0
                {
                    candidates.push((a_s, p_s));
                }
            }
            if !pairs.is_empty() {
                edge_transfers.push(EdgeTransfer { term_use, term_end, pairs });
            }
        }
        if candidates.is_empty() {
            return;
        }
        let mut raw_ivs: Vec<Vec<(u32, u32)>> = vec![Vec::new(); slot_count];
        for vreg in 0..func.vreg_classes.len() {
            if let Home::Spilled { slot } = self.homes[vreg]
                && is_remat_slot(slot).is_none()
            {
                let si = slot as usize;
                if self.vreg_is_single(vreg as u32) {
                    if self.span[vreg].0 != POSITION_NONE {
                        raw_ivs[si].push(self.span[vreg]);
                    }
                } else {
                    let range = self.vreg_ranges(vreg as u32);
                    raw_ivs[si].extend_from_slice(&self.ranges[range]);
                }
            }
        }
        for edit in &out.edits {
            let block = self.inst_block_of(edit.inst);
            let pos = use_position(edit.inst, block) + u32::from(edit.after);
            if let Location::Slot(s) = edit.from
                && is_remat_slot(s).is_none()
            {
                raw_ivs[s as usize].push((pos, pos));
            }
            if let Location::Slot(s) = edit.to
                && is_remat_slot(s).is_none()
            {
                raw_ivs[s as usize].push((pos, pos));
            }
        }
        for &(slot, a, b) in &self.slot_extra_ivs {
            if (slot as usize) < slot_count {
                raw_ivs[slot as usize].push((a, b));
            }
        }
        let mut group_ivs: Vec<Vec<(u32, u32)>> = Vec::with_capacity(slot_count);
        for mut ivs in raw_ivs {
            ivs.sort_unstable();
            let mut merged: Vec<(u32, u32)> = Vec::with_capacity(ivs.len());
            for (a, b) in ivs {
                if let Some(last) = merged.last_mut()
                    && a <= last.1.saturating_add(1)
                {
                    if b > last.1 {
                        last.1 = b;
                    }
                } else {
                    merged.push((a, b));
                }
            }
            group_ivs.push(merged);
        }
        let mut parent: Vec<u32> = (0..slot_count as u32).collect();
        let find = |parent: &mut [u32], mut x: u32| -> u32 {
            while parent[x as usize] != x {
                parent[x as usize] = parent[parent[x as usize] as usize];
                x = parent[x as usize];
            }
            x
        };
        let mut merged_any = false;
        let mut tmp_merge: Vec<(u32, u32)> = Vec::new();
        for (s_from, s_to) in candidates {
            let ra = find(&mut parent, s_from);
            let rb = find(&mut parent, s_to);
            if ra == rb || self.slot_ends[ra as usize].0 != self.slot_ends[rb as usize].0 {
                continue;
            }
            if sorted_intervals_overlap(&group_ivs[ra as usize], &group_ivs[rb as usize]) {
                continue;
            }
            let mut edge_ok = true;
            for transfer in &edge_transfers {
                let term_use = transfer.term_use;
                let term_end = transfer.term_end;
                let pairs = &transfer.pairs;
                let mut ra_param = false;
                let mut rb_param = false;
                let mut ra_arg = false;
                let mut rb_arg = false;
                for &(ps, aslot) in pairs {
                    let pr = ps.map(|s| find(&mut parent, s));
                    let ar = aslot.map(|s| find(&mut parent, s));
                    if pr == Some(ra) {
                        ra_param = true;
                    }
                    if pr == Some(rb) {
                        rb_param = true;
                    }
                    if ar == Some(ra) {
                        ra_arg = true;
                    }
                    if ar == Some(rb) {
                        rb_arg = true;
                    }
                }
                if (ra_param && rb_param) || (ra_arg && rb_arg) {
                    edge_ok = false;
                    break;
                }
                if ra_param {
                    let mut paired_with_rb = false;
                    for &(ps, aslot) in pairs {
                        if ps.map(|s| find(&mut parent, s)) == Some(ra) && aslot.map(|s| find(&mut parent, s)) == Some(rb) {
                            paired_with_rb = true;
                            break;
                        }
                    }
                    if !paired_with_rb && (rb_arg || sorted_intervals_overlap(&group_ivs[rb as usize], &[(term_use, term_end)])) {
                        edge_ok = false;
                        break;
                    }
                }
                if rb_param {
                    let mut paired_with_ra = false;
                    for &(ps, aslot) in pairs {
                        if ps.map(|s| find(&mut parent, s)) == Some(rb) && aslot.map(|s| find(&mut parent, s)) == Some(ra) {
                            paired_with_ra = true;
                            break;
                        }
                    }
                    if !paired_with_ra && (ra_arg || sorted_intervals_overlap(&group_ivs[ra as usize], &[(term_use, term_end)])) {
                        edge_ok = false;
                        break;
                    }
                }
            }
            if !edge_ok {
                continue;
            }
            let root = ra.min(rb);
            let other = ra.max(rb);
            parent[other as usize] = root;
            tmp_merge.clear();
            merge_sorted_intervals(&group_ivs[root as usize], &group_ivs[other as usize], &mut tmp_merge);
            group_ivs[root as usize].clear();
            group_ivs[root as usize].extend_from_slice(&tmp_merge);
            group_ivs[other as usize].clear();
            merged_any = true;
        }
        if !merged_any {
            return;
        }
        for home in &mut self.homes[..func.vreg_classes.len()] {
            if let Home::Spilled { slot } = home
                && is_remat_slot(*slot).is_none()
            {
                *slot = find(&mut parent, *slot);
            }
        }
        for edit in &mut out.edits {
            if let Location::Slot(s) = edit.from
                && is_remat_slot(s).is_none()
            {
                edit.from = Location::Slot(find(&mut parent, s));
            }
            if let Location::Slot(s) = edit.to
                && is_remat_slot(s).is_none()
            {
                edit.to = Location::Slot(find(&mut parent, s));
            }
        }
        for item in &mut self.slot_extra_ivs {
            if (item.0 as usize) < slot_count {
                item.0 = find(&mut parent, item.0);
            }
        }
    }

    fn compact_spill_slots<I: MachInst>(&mut self, func: &MachFunction<I>, out: &mut Allocation) {
        let old_count = out.spill_slots as usize;
        if old_count <= 1 {
            return;
        }
        self.compact_used.clear();
        self.compact_used.resize(old_count, 0);
        self.compact_raw.clear();
        for edit in &out.edits {
            let block = self.inst_block_of(edit.inst);
            let pos = use_position(edit.inst, block) + u32::from(edit.after);
            if let Location::Slot(s) = edit.from
                && is_remat_slot(s).is_none()
            {
                let si = s as usize;
                self.compact_used[si] = 1;
                self.compact_raw.push((s, pos, pos));
            }
            if let Location::Slot(s) = edit.to
                && is_remat_slot(s).is_none()
            {
                let si = s as usize;
                self.compact_used[si] = 1;
                self.compact_raw.push((s, pos, pos));
            }
        }
        for vreg in 0..func.vreg_classes.len() {
            if let Home::Spilled { slot } = self.homes[vreg]
                && is_remat_slot(slot).is_none()
            {
                let si = slot as usize;
                if self.compact_used[si] == 0 {
                    continue;
                }
                if self.vreg_is_single(vreg as u32) {
                    if self.span[vreg].0 != POSITION_NONE {
                        self.compact_raw.push((slot, self.span[vreg].0, self.span[vreg].1));
                    }
                } else {
                    let range = self.vreg_ranges(vreg as u32);
                    for &(a, b) in &self.ranges[range] {
                        self.compact_raw.push((slot, a, b));
                    }
                }
            }
        }
        if self.multi_block && !func.edge_args.is_empty() {
            for (block_index, block) in func.blocks.iter().enumerate() {
                let term = block.insts_end - 1;
                let term_use = use_position(term, block_index as u32);
                let term_end = self.block_pos[block_index].1;
                for edge in func.block_edges(block_index as u32) {
                    for (param, arg) in func.block_params(edge.block).iter().zip(func.edge_args_of(edge)) {
                        if let Home::Spilled { slot } = self.homes[param.index()]
                            && is_remat_slot(slot).is_none()
                            && self.compact_used[slot as usize] != 0
                        {
                            self.compact_raw.push((slot, term_use, term_end));
                        }
                        if let Home::Spilled { slot } = self.homes[arg.index()]
                            && is_remat_slot(slot).is_none()
                            && self.compact_used[slot as usize] != 0
                        {
                            self.compact_raw.push((slot, term_use, term_end));
                        }
                    }
                }
            }
        }
        for &(slot, a, b) in &self.slot_extra_ivs {
            let si = slot as usize;
            if si < old_count && self.compact_used[si] != 0 {
                self.compact_raw.push((slot, a, b));
            }
        }
        self.compact_raw.sort_unstable();
        self.compact_slot_ivs.clear();
        self.compact_slot_span.clear();
        self.compact_slot_span.resize(old_count, (0, 0));
        self.compact_order.clear();
        let raw_len = self.compact_raw.len();
        let mut idx = 0usize;
        while idx < raw_len {
            let si = self.compact_raw[idx].0 as usize;
            let start_pos = self.compact_slot_ivs.len() as u32;
            let mut cur_a = self.compact_raw[idx].1;
            let mut cur_b = self.compact_raw[idx].2;
            let first = cur_a;
            let mut span = 0u32;
            idx += 1;
            while idx < raw_len && self.compact_raw[idx].0 as usize == si {
                let a = self.compact_raw[idx].1;
                let b = self.compact_raw[idx].2;
                if a <= cur_b.saturating_add(1) {
                    if b > cur_b {
                        cur_b = b;
                    }
                } else {
                    self.compact_slot_ivs.push((cur_a, cur_b));
                    span = span.saturating_add(cur_b.saturating_sub(cur_a).saturating_add(1));
                    cur_a = a;
                    cur_b = b;
                }
                idx += 1;
            }
            self.compact_slot_ivs.push((cur_a, cur_b));
            span = span.saturating_add(cur_b.saturating_sub(cur_a).saturating_add(1));
            let end_pos = self.compact_slot_ivs.len() as u32;
            self.compact_slot_span[si] = (start_pos, end_pos);
            self.compact_order.push((first, u32::MAX - span, si as u32));
        }
        self.compact_order.sort_unstable();
        self.compact_remap.clear();
        self.compact_remap.resize(old_count, 0);
        self.compact_color_class.clear();
        self.compact_color_ivs.clear();
        self.compact_color_span.clear();
        let mut color_count = 0usize;
        for oi in 0..self.compact_order.len() {
            let si = self.compact_order[oi].2 as usize;
            let class = self.slot_ends[si].0;
            let (ivs_start, ivs_end) = self.compact_slot_span[si];
            let ivs = &self.compact_slot_ivs[ivs_start as usize..ivs_end as usize];
            let mut chosen = None;
            for ci in 0..color_count {
                let (cs, ce) = self.compact_color_span[ci];
                if self.compact_color_class[ci] == class
                    && !sorted_intervals_overlap(&self.compact_color_ivs[cs as usize..ce as usize], ivs)
                {
                    chosen = Some(ci);
                    break;
                }
            }
            let ci = if let Some(ci) = chosen {
                let (cs, ce) = self.compact_color_span[ci];
                self.compact_merge_buf.clear();
                merge_sorted_intervals(&self.compact_color_ivs[cs as usize..ce as usize], ivs, &mut self.compact_merge_buf);
                let new_start = self.compact_color_ivs.len() as u32;
                self.compact_color_ivs.extend_from_slice(&self.compact_merge_buf);
                let new_end = self.compact_color_ivs.len() as u32;
                self.compact_color_span[ci] = (new_start, new_end);
                ci
            } else {
                let ci = color_count;
                color_count += 1;
                self.compact_color_class.push(class);
                let new_start = self.compact_color_ivs.len() as u32;
                self.compact_color_ivs.extend_from_slice(ivs);
                let new_end = self.compact_color_ivs.len() as u32;
                self.compact_color_span.push((new_start, new_end));
                ci
            };
            self.compact_remap[si] = ci as u32;
        }
        for edit in &mut out.edits {
            if let Location::Slot(s) = edit.from
                && is_remat_slot(s).is_none()
            {
                edit.from = Location::Slot(self.compact_remap[s as usize]);
            }
            if let Location::Slot(s) = edit.to
                && is_remat_slot(s).is_none()
            {
                edit.to = Location::Slot(self.compact_remap[s as usize]);
            }
        }
        out.spill_slots = color_count as u32;
    }
}

fn merge_sorted_intervals(a: &[(u32, u32)], b: &[(u32, u32)], out: &mut Vec<(u32, u32)>) {
    let (mut i, mut j) = (0usize, 0usize);
    let mut push_merged = |iv: (u32, u32)| {
        if let Some(last) = out.last_mut()
            && iv.0 <= last.1.saturating_add(1)
        {
            if iv.1 > last.1 {
                last.1 = iv.1;
            }
            return;
        }
        out.push(iv);
    };
    while i < a.len() && j < b.len() {
        if a[i] <= b[j] {
            push_merged(a[i]);
            i += 1;
        } else {
            push_merged(b[j]);
            j += 1;
        }
    }
    while i < a.len() {
        push_merged(a[i]);
        i += 1;
    }
    while j < b.len() {
        push_merged(b[j]);
        j += 1;
    }
}
fn sorted_intervals_overlap(a: &[(u32, u32)], b: &[(u32, u32)]) -> bool {
    let (mut i, mut j) = (0usize, 0usize);
    while i < a.len() && j < b.len() {
        if a[i].1 < b[j].0 {
            i += 1;
        } else if b[j].1 < a[i].0 {
            j += 1;
        } else {
            return true;
        }
    }
    false
}

fn track_held_slot(holds: &mut [u32; PREG_COUNT], edit: &Edit) {
    match (edit.from, edit.to) {
        (Location::Slot(slot), Location::Reg(preg)) => holds[preg.index()] = slot,
        (Location::Reg(preg), Location::Slot(slot)) => {
            for held in holds.iter_mut() {
                if *held == slot {
                    *held = SLOT_HELD_NONE;
                }
            }
            holds[preg.index()] = slot;
        }
        (Location::Reg(from), Location::Reg(to)) => holds[to.index()] = holds[from.index()],
        (Location::Slot(_), Location::Slot(slot)) => {
            for held in holds.iter_mut() {
                if *held == slot {
                    *held = SLOT_HELD_NONE;
                }
            }
        }
    }
}
