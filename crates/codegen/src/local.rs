use crate::function::{MachFunction, MachInst, Operand, OperandKind};
use crate::moves::{Location, Move, resolve_parallel};
use crate::reg::{PREG_COUNT, PReg, PRegSet, REG_CLASSES, Reg, RegClass, VReg};
use crate::regalloc::{Allocation, EDIT_STAGE_EDGE, EDIT_STAGE_OPERAND, Edit, MachineEnv, VREG_NONE};
use nanorust_index::{DenseBitSet, Idx, IndexVec};

const NONE: u32 = u32::MAX;
const BLOCK_MANY: u32 = u32::MAX - 1;
const HOME_NONE: u8 = u8::MAX;
const PIN_WEIGHT_MIN: u32 = 2;
const PIN_WEIGHT_SAVED_MIN: u32 = 4;
const USE_HINT_DISTANCE_MAX: u32 = 16;
const LOCAL_REGISTERS_MIN: usize = 8;
const LOCAL_REGISTERS_MARGIN: usize = 2;

#[derive(Clone, Copy)]
struct LocalVReg {
    block_of: u32,
    last_use: u32,
    slot: u32,
    weight: u32,
    use_blocks: [u32; 2],
    home: u8,
    pin: u8,
    dirty: bool,
}

impl LocalVReg {
    const EMPTY: LocalVReg = LocalVReg {
        block_of: NONE,
        last_use: 0,
        slot: NONE,
        weight: 0,
        use_blocks: [NONE; 2],
        home: HOME_NONE,
        pin: HOME_NONE,
        dirty: false,
    };
}

pub struct LocalAllocator {
    operands: Vec<Operand>,
    starts: Vec<u32>,
    vregs: IndexVec<VReg, LocalVReg>,
    occupant: [VReg; PREG_COUNT],
    pending: Vec<PRegSet>,
    block_has_phys: DenseBitSet<usize>,
    sole_pred: Vec<u32>,
    ranked: Vec<(u32, VReg)>,
    order_sets: [PRegSet; REG_CLASSES.len()],
    order_ascending: [bool; REG_CLASSES.len()],
    order_two_tier: [bool; REG_CLASSES.len()],
    order_prefix_mask: [u64; REG_CLASSES.len()],
    cached_order: [[PReg; PREG_COUNT]; REG_CLASSES.len()],
    cached_order_len: [usize; REG_CLASSES.len()],
    targets: Vec<u32>,
    touched: PRegSet,
    calls: bool,
    any_global: bool,
    any_phys_or_clobber: bool,
    pressure: usize,
    reserved: PRegSet,
    free_slots: Vec<u32>,
    moves: [Vec<Move>; 2],
    resolved: Vec<Move>,
    dying: Vec<VReg>,
    stolen: Vec<VReg>,
    occupied: PRegSet,
    used_mask: u64,
    next_slot: u32,
    saved: PRegSet,
}

impl Default for LocalAllocator {
    fn default() -> LocalAllocator {
        LocalAllocator {
            operands: Vec::new(),
            starts: Vec::new(),
            vregs: IndexVec::new(),
            occupant: [VREG_NONE; PREG_COUNT],
            pending: Vec::new(),
            block_has_phys: DenseBitSet::new_empty(0),
            sole_pred: Vec::new(),
            ranked: Vec::new(),
            order_sets: [PRegSet::EMPTY; REG_CLASSES.len()],
            order_ascending: [false; REG_CLASSES.len()],
            order_two_tier: [false; REG_CLASSES.len()],
            order_prefix_mask: [0; REG_CLASSES.len()],
            cached_order: [[PReg::from_index(0); PREG_COUNT]; REG_CLASSES.len()],
            cached_order_len: [0; REG_CLASSES.len()],
            targets: Vec::new(),
            touched: PRegSet::EMPTY,
            calls: false,
            any_global: false,
            any_phys_or_clobber: false,
            pressure: 0,
            reserved: PRegSet::EMPTY,
            free_slots: Vec::new(),
            moves: [Vec::new(), Vec::new()],
            resolved: Vec::new(),
            dying: Vec::new(),
            stolen: Vec::new(),
            occupied: PRegSet::EMPTY,
            used_mask: 0,
            next_slot: 0,
            saved: PRegSet::EMPTY,
        }
    }
}

impl LocalAllocator {
    pub fn new() -> LocalAllocator {
        LocalAllocator::default()
    }

    pub fn allocate<I: MachInst>(&mut self, func: &MachFunction<I>, env: &MachineEnv, out: &mut Allocation) {
        let mut cache_hit = true;
        for class in REG_CLASSES {
            let ci = class.index();
            let order = &env.order[ci];
            if order.len() != self.cached_order_len[ci] || self.cached_order[ci][..order.len()] != *order {
                cache_hit = false;
                break;
            }
        }
        if !cache_hit {
            for class in REG_CLASSES {
                let ci = class.index();
                let scratch = env.scratch[ci].expect("the local allocator needs scratch registers");
                assert!(!env.order[ci].contains(&scratch));
                let mut set = PRegSet::EMPTY;
                let mut ascending = true;
                let mut two_tier = true;
                let mut prefix_mask = 0u64;
                let mut in_prefix = true;
                let mut prev = 0usize;
                for (i, &preg) in env.order[ci].iter().enumerate() {
                    set.insert(preg);
                    let idx = preg.index();
                    if i > 0 && idx <= prev {
                        ascending = false;
                        if in_prefix {
                            in_prefix = false;
                        } else {
                            two_tier = false;
                        }
                    }
                    if in_prefix {
                        prefix_mask |= 1u64 << idx;
                    }
                    prev = idx;
                    self.cached_order[ci][i] = preg;
                }
                self.cached_order_len[ci] = env.order[ci].len();
                self.order_sets[ci] = set;
                self.order_ascending[ci] = ascending;
                self.order_two_tier[ci] = !ascending && two_tier;
                self.order_prefix_mask[ci] = prefix_mask;
            }
        }
        out.edits.clear();
        out.spill_slots = 0;
        out.used = PRegSet::EMPTY;
        out.operand_starts.clear();
        out.operand_pregs.clear();
        self.used_mask = 0;
        if func.vreg_classes.is_empty() {
            self.allocate_no_vregs(func, out);
            return;
        }
        self.collect_and_scan(func);
        self.next_slot = 0;
        self.free_slots.clear();
        if self.any_global {
            self.choose_pins(func, env);
            for v in &mut self.vregs {
                if v.block_of == BLOCK_MANY && v.pin == HOME_NONE {
                    v.slot = self.next_slot;
                    self.next_slot += 1;
                }
            }
        }
        if !self.occupied.is_empty() {
            for preg in bits(self.occupied) {
                self.occupant[preg.index()] = VREG_NONE;
            }
            self.occupied = PRegSet::EMPTY;
        }
        if out.operand_pregs.capacity() < self.operands.len() {
            out.operand_pregs.reserve(self.operands.len());
        }
        for block in 0..func.blocks.len() as u32 {
            self.allocate_block(func, env, block, out);
        }
        std::mem::swap(&mut out.operand_starts, &mut self.starts);
        out.spill_slots = self.next_slot;
        out.used.0 = if nanorust_sim_core::armed(nanorust_sim_core::Canary::LocalAllocatorUsedSkipsClobbers) {
            self.used_mask
        } else {
            self.used_mask | self.saved.0
        };
    }

    fn allocate_no_vregs<I: MachInst>(&mut self, func: &MachFunction<I>, out: &mut Allocation) {
        let inst_count = func.insts.len();
        out.operand_starts.reserve(inst_count + 1);
        let mut used_mask = 0u64;
        for machine in &func.insts {
            out.operand_starts.push(out.operand_pregs.len() as u32);
            if !nanorust_sim_core::armed(nanorust_sim_core::Canary::LocalAllocatorUsedSkipsClobbers) {
                used_mask |= machine.saved_clobbers().0;
            }
            self.operands.clear();
            machine.collect_operands(&mut self.operands);
            for &op in &self.operands {
                if let Reg::Physical(preg) = op.reg {
                    out.operand_pregs.push(preg);
                    used_mask |= 1u64 << preg.index();
                } else {
                    unreachable!("no virtual registers");
                }
            }
        }
        out.operand_starts.push(out.operand_pregs.len() as u32);
        out.used.0 = used_mask;
    }

    #[inline(always)]
    fn note(&mut self, vreg: VReg, block: u32, inst: u32, defines: bool, track_uses: bool) {
        let v = &mut self.vregs[vreg];
        let seen = v.block_of;
        let next_block = if seen == NONE && !defines {
            self.any_global = true;
            BLOCK_MANY
        } else if seen == NONE || seen == block {
            block
        } else {
            self.any_global = true;
            BLOCK_MANY
        };
        v.block_of = next_block;
        if inst > v.last_use {
            v.last_use = inst;
        }
        v.weight += 1;
        if track_uses && !defines {
            let blocks = &mut v.use_blocks;
            if blocks[0] == NONE || blocks[0] == block {
                blocks[0] = block;
            } else if blocks[1] == NONE || blocks[1] == block {
                blocks[1] = block;
            } else {
                *blocks = [BLOCK_MANY; 2];
            }
        }
    }

    fn choose_pins<I: MachInst>(&mut self, func: &MachFunction<I>, env: &MachineEnv) {
        let class = RegClass::Int;
        let order = &env.order[class.index()];
        let ignores_writes = nanorust_sim_core::armed(nanorust_sim_core::Canary::LocalPinsClobbered);
        let touched = self.touched;
        let mut free = order.iter().copied().filter(|preg| ignores_writes || !touched.contains(*preg));
        let limit = order
            .len()
            .saturating_sub(LOCAL_REGISTERS_MIN.max(self.pressure + LOCAL_REGISTERS_MARGIN));
        if limit == 0 {
            return;
        }
        let weight_min = if self.calls { PIN_WEIGHT_SAVED_MIN } else { PIN_WEIGHT_MIN };
        self.ranked.clear();
        for (vreg, v) in self.vregs.iter_enumerated() {
            if v.block_of == BLOCK_MANY && v.weight >= weight_min && func.vreg_classes[vreg] == class {
                self.ranked.push((u32::MAX - v.weight, vreg));
            }
        }
        if self.ranked.len() > limit.saturating_mul(2) {
            self.ranked.select_nth_unstable(limit);
            self.ranked[..limit].sort_unstable();
        } else {
            self.ranked.sort_unstable();
        }
        for index in 0..self.ranked.len().min(limit) {
            let Some(preg) = free.next() else {
                break;
            };
            let vreg = self.ranked[index].1;
            let p_idx = preg.index() as u8;
            self.vregs[vreg].pin = p_idx;
            self.vregs[vreg].home = p_idx;
            self.reserved.insert(preg);
        }
    }

    fn collect_and_scan<I: MachInst>(&mut self, func: &MachFunction<I>) {
        let inst_count = func.insts.len();
        self.operands.clear();
        if self.operands.capacity() < inst_count.saturating_mul(3) {
            self.operands.reserve(inst_count.saturating_mul(3));
        }
        self.starts.clear();
        if self.starts.capacity() < inst_count + 1 {
            self.starts.reserve(inst_count + 1);
        }
        let vregs = func.vreg_classes.len();
        reset_indexed(&mut self.vregs, vregs, LocalVReg::EMPTY);
        self.block_has_phys.clear_to(func.blocks.len());
        let multi_block = func.blocks.len() > 1;
        if multi_block {
            reset(&mut self.sole_pred, func.blocks.len(), NONE);
        } else {
            self.sole_pred.clear();
        }
        self.touched = PRegSet::EMPTY;
        self.saved = PRegSet::EMPTY;
        self.calls = false;
        self.any_global = false;
        self.any_phys_or_clobber = false;
        self.pressure = 0;
        self.reserved = PRegSet::EMPTY;
        for (index, block) in func.blocks.iter().enumerate() {
            let index = index as u32;
            for param in func.block_params(index) {
                let v = &mut self.vregs[*param];
                v.block_of = BLOCK_MANY;
                v.weight += 1;
                self.any_global = true;
            }
            let mut block_has_phys = false;
            let mut max_operands = 0usize;
            for inst in block.insts_start..block.insts_end {
                let first = self.operands.len();
                self.starts.push(first as u32);
                let machine = &func.insts[inst as usize];
                machine.collect_operands(&mut self.operands);
                let last = self.operands.len();
                let count = last - first;
                if count > max_operands {
                    max_operands = count;
                }
                let clobbers = machine.clobbers();
                if !clobbers.is_empty() {
                    self.calls = true;
                    self.touched.0 |= clobbers.0;
                    self.saved.0 |= machine.saved_clobbers().0;
                    self.any_phys_or_clobber = true;
                }
                for position in first..last {
                    let operand = self.operands[position];
                    match operand.reg {
                        Reg::Virtual(vreg) => {
                            self.note(vreg, index, inst, operand.kind == OperandKind::Def, multi_block);
                        }
                        Reg::Physical(preg) => {
                            block_has_phys = true;
                            self.any_phys_or_clobber = true;
                            self.touched.insert(preg);
                            self.saved.insert(preg);
                        }
                    }
                }
            }
            if max_operands > self.pressure {
                self.pressure = max_operands;
            }
            if multi_block {
                let terminator = block.insts_end - 1;
                for edge in func.block_edges(index) {
                    for arg in func.edge_args_of(edge) {
                        self.note(*arg, index, terminator, false, true);
                    }
                    let pred = &mut self.sole_pred[edge.block as usize];
                    *pred = if *pred == NONE { index } else { BLOCK_MANY };
                }
            }
            if block_has_phys {
                self.block_has_phys.insert(index as usize);
                if self.pending.len() < func.insts.len() {
                    self.pending.resize(func.insts.len(), PRegSet::EMPTY);
                }
                let mut pending = PRegSet::EMPTY;
                for inst in (block.insts_start..block.insts_end).rev() {
                    let mut defined = PRegSet::EMPTY;
                    let mut used = PRegSet::EMPTY;
                    let first = self.starts[inst as usize] as usize;
                    let last = if inst + 1 < block.insts_end {
                        self.starts[inst as usize + 1] as usize
                    } else {
                        self.operands.len()
                    };
                    for &operand in &self.operands[first..last] {
                        if let Reg::Physical(preg) = operand.reg {
                            match operand.kind {
                                OperandKind::Def => defined.insert(preg),
                                OperandKind::Use => used.insert(preg),
                                OperandKind::Mod => {
                                    defined.insert(preg);
                                    used.insert(preg);
                                }
                            }
                        }
                    }
                    pending = PRegSet((pending.0 & !defined.0) | used.0);
                    self.pending[inst as usize] = pending;
                    let p = (last - first) + pending.0.count_ones() as usize;
                    if p > self.pressure {
                        self.pressure = p;
                    }
                }
            }
        }
        self.starts.push(self.operands.len() as u32);
    }

    #[inline(always)]
    fn live_dirty(&self, vreg: VReg, inst: u32) -> bool {
        let v = &self.vregs[vreg];
        v.dirty && (v.block_of == BLOCK_MANY || v.last_use > inst)
    }

    fn slot_of(&mut self, vreg: VReg) -> u32 {
        let slot = self.vregs[vreg].slot;
        if slot != NONE {
            return slot;
        }
        let assigned = match self.free_slots.pop() {
            Some(s) => s,
            None => {
                self.next_slot += 1;
                self.next_slot - 1
            }
        };
        self.vregs[vreg].slot = assigned;
        assigned
    }

    #[inline(always)]
    fn push_edit(&mut self, out: &mut Allocation, edit: Edit) {
        if let Location::Reg(preg) = edit.from {
            self.used_mask |= 1u64 << preg.index();
        }
        if let Location::Reg(preg) = edit.to {
            self.used_mask |= 1u64 << preg.index();
        }
        out.edits.push(edit);
    }

    #[inline(always)]
    fn release(&mut self, vreg: VReg) {
        let v = &mut self.vregs[vreg];
        if v.pin != HOME_NONE {
            return;
        }
        let home = v.home;
        if home != HOME_NONE {
            self.occupant[home as usize] = VREG_NONE;
            self.occupied.0 &= !(1u64 << home);
            v.home = HOME_NONE;
        }
    }

    #[inline(always)]
    fn retire(&mut self, vreg: VReg) {
        self.release(vreg);
        let v = &mut self.vregs[vreg];
        if v.block_of != BLOCK_MANY && v.slot != NONE {
            self.free_slots.push(v.slot);
            v.slot = NONE;
        }
    }

    fn evict(&mut self, preg: PReg, inst: u32, class: RegClass, out: &mut Allocation) {
        let vreg = self.occupant[preg.index()];
        if vreg == VREG_NONE {
            return;
        }
        let operands = &self.operands[self.starts[inst as usize] as usize..self.starts[inst as usize + 1] as usize];
        assert!(
            !operands
                .iter()
                .any(|operand| operand.kind != OperandKind::Def && operand.reg == Reg::Virtual(vreg)),
            "an operand of the instruction keeps its register"
        );
        if self.live_dirty(vreg, inst) {
            let slot = self.slot_of(vreg);
            self.push_edit(
                out,
                Edit {
                    inst,
                    after: false,
                    stage: EDIT_STAGE_OPERAND,
                    class,
                    from: Location::Reg(preg),
                    to: Location::Slot(slot),
                },
            );
            self.vregs[vreg].dirty = false;
        }
        self.release(vreg);
    }

    fn choose(&mut self, class: RegClass, env: &MachineEnv, blocked: PRegSet, inst: u32, out: &mut Allocation) -> PReg {
        let ci = class.index();
        let order = &env.order[ci];
        let blocked = PRegSet(blocked.0 | self.reserved.0);
        let taken = PRegSet(blocked.0 | self.occupied.0);
        let avail = self.order_sets[ci].0 & !taken.0;
        if avail != 0 {
            if self.order_ascending[ci] {
                return PReg::from_index(avail.trailing_zeros() as usize);
            }
            if self.order_two_tier[ci] {
                let first = avail & self.order_prefix_mask[ci];
                let pick = if first != 0 { first } else { avail };
                return PReg::from_index(pick.trailing_zeros() as usize);
            }
            for &preg in order {
                if !taken.contains(preg) {
                    return preg;
                }
            }
        }
        let clean = order.iter().copied().find(|preg| {
            let vreg = self.occupant[preg.index()];
            !blocked.contains(*preg) && !self.live_dirty(vreg, inst)
        });
        let victim = clean
            .or_else(|| {
                order
                    .iter()
                    .copied()
                    .filter(|preg| !blocked.contains(*preg))
                    .max_by_key(|preg| self.vregs[self.occupant[preg.index()]].last_use)
            })
            .expect("a register to evict");
        self.evict(victim, inst, class, out);
        victim
    }

    fn allocate_block<I: MachInst>(&mut self, func: &MachFunction<I>, env: &MachineEnv, block: u32, out: &mut Allocation) {
        let multi_block = func.blocks.len() > 1;
        if block > 0 {
            let inherits =
                self.sole_pred[block as usize] == block - 1 || nanorust_sim_core::armed(nanorust_sim_core::Canary::LocalInheritsAnyBlock);
            if inherits {
                for param in func.block_params(block) {
                    self.release(*param);
                }
            } else {
                for preg in bits(self.occupied) {
                    let vreg = self.occupant[preg.index()];
                    self.vregs[vreg].home = HOME_NONE;
                    self.occupant[preg.index()] = VREG_NONE;
                }
                self.occupied = PRegSet::EMPTY;
            }
        }
        let data = func.blocks[block as usize];
        let terminator = data.insts_end - 1;
        let scratch = PRegSet::EMPTY
            .with(env.scratch[0].expect("the local allocator needs scratch registers"))
            .with(env.scratch[1].expect("the local allocator needs scratch registers"));
        let has_phys = self.block_has_phys.contains(block as usize);
        for inst in data.insts_start..data.insts_end {
            if inst == terminator && (multi_block || self.any_global) {
                self.edge_moves(func, env, block, inst, out);
                self.flush(func, block, inst, out);
            }
            let (first, last) = (self.starts[inst as usize] as usize, self.starts[inst as usize + 1] as usize);
            let mut written = if self.any_phys_or_clobber {
                func.insts[inst as usize].clobbers()
            } else {
                PRegSet::EMPTY
            };
            let pending_mask = if has_phys { self.pending[inst as usize].0 } else { 0 };
            let mut locked = PRegSet(scratch.0 | pending_mask);
            let mut any_virtual_use_unhomed = false;
            if self.any_phys_or_clobber {
                for position in first..last {
                    let operand = self.operands[position];
                    match operand.reg {
                        Reg::Physical(preg) => {
                            locked.insert(preg);
                            if operand.kind != OperandKind::Use {
                                written.insert(preg);
                            }
                        }
                        Reg::Virtual(vreg) if operand.kind != OperandKind::Def => {
                            let h = self.vregs[vreg].home;
                            if h != HOME_NONE {
                                locked.insert(PReg::from_index(h as usize));
                            } else {
                                any_virtual_use_unhomed = true;
                            }
                        }
                        _ => {}
                    }
                }
            } else {
                for position in first..last {
                    let operand = self.operands[position];
                    if let Reg::Virtual(vreg) = operand.reg
                        && operand.kind != OperandKind::Def
                    {
                        let h = self.vregs[vreg].home;
                        if h != HOME_NONE {
                            locked.insert(PReg::from_index(h as usize));
                        } else {
                            any_virtual_use_unhomed = true;
                        }
                    }
                }
            }
            if multi_block && inst != terminator && !written.is_empty() && !self.occupied.is_empty() {
                self.targets.clear();
                func.insts[inst as usize].branch_targets(&mut self.targets);
                if !self.targets.is_empty() {
                    for preg in bits(self.occupied) {
                        let vreg = self.occupant[preg.index()];
                        if vreg != VREG_NONE
                            && self.vregs[vreg].block_of == BLOCK_MANY
                            && self.vregs[vreg].pin == HOME_NONE
                            && self.vregs[vreg].dirty
                        {
                            let slot = self.slot_of(vreg);
                            let class = preg.class();
                            self.push_edit(
                                out,
                                Edit {
                                    inst,
                                    after: false,
                                    stage: EDIT_STAGE_OPERAND,
                                    class,
                                    from: Location::Reg(preg),
                                    to: Location::Slot(slot),
                                },
                            );
                            self.vregs[vreg].dirty = false;
                        }
                    }
                }
            }
            let written_occ = PRegSet(written.0 & self.occupied.0);
            if !written_occ.is_empty() {
                for preg in bits(written_occ) {
                    let vreg = self.occupant[preg.index()];
                    if vreg != VREG_NONE && self.live_dirty(vreg, inst) {
                        let slot = self.slot_of(vreg);
                        let class = preg.class();
                        self.push_edit(
                            out,
                            Edit {
                                inst,
                                after: false,
                                stage: EDIT_STAGE_OPERAND,
                                class,
                                from: Location::Reg(preg),
                                to: Location::Slot(slot),
                            },
                        );
                        self.vregs[vreg].dirty = false;
                    }
                }
            }
            if any_virtual_use_unhomed {
                for position in first..last {
                    let operand = self.operands[position];
                    let Reg::Virtual(vreg) = operand.reg else {
                        continue;
                    };
                    if operand.kind == OperandKind::Def || self.vregs[vreg].home != HOME_NONE {
                        continue;
                    }
                    let class = func.vreg_classes[vreg];
                    let preg = match if has_phys { self.load_hint(func, env, inst, vreg) } else { None } {
                        Some(preg) => preg,
                        None => self.choose(class, env, locked, inst, out),
                    };
                    let slot = self.slot_of(vreg);
                    self.push_edit(
                        out,
                        Edit {
                            inst,
                            after: false,
                            stage: EDIT_STAGE_OPERAND,
                            class,
                            from: Location::Slot(slot),
                            to: Location::Reg(preg),
                        },
                    );
                    let v = &mut self.vregs[vreg];
                    v.home = preg.index() as u8;
                    v.dirty = false;
                    self.occupant[preg.index()] = vreg;
                    self.occupied.insert(preg);
                    locked.insert(preg);
                }
            }
            let mut dying_buf = [VReg(0); 8];
            let mut dying_len = 0usize;
            let mut dying_overflow = false;
            if !self.stolen.is_empty() {
                self.stolen.clear();
            }
            let mut def_blocked = PRegSet(locked.0 | written.0);
            for position in first..last {
                let operand = self.operands[position];
                if let Reg::Virtual(vreg) = operand.reg
                    && operand.kind == OperandKind::Use
                {
                    let v = &self.vregs[vreg];
                    if v.block_of != BLOCK_MANY && v.last_use == inst {
                        let mut also_written = false;
                        for &other in &self.operands[first..last] {
                            if other.reg == operand.reg && other.kind != OperandKind::Use {
                                also_written = true;
                                break;
                            }
                        }
                        if also_written {
                            continue;
                        }
                        let dup = dying_buf[..dying_len].contains(&vreg) || (dying_overflow && self.dying.contains(&vreg));
                        if !dup {
                            if dying_len < dying_buf.len() {
                                dying_buf[dying_len] = vreg;
                                dying_len += 1;
                            } else {
                                if !dying_overflow {
                                    self.dying.clear();
                                    dying_overflow = true;
                                }
                                self.dying.push(vreg);
                            }
                            let home = v.home;
                            if home != HOME_NONE {
                                let bit = 1u64 << home;
                                if (written.0 & bit) == 0 {
                                    def_blocked.0 &= !bit;
                                }
                                self.occupant[home as usize] = VREG_NONE;
                                self.occupied.0 &= !bit;
                            }
                        }
                    }
                }
            }
            for position in first..last {
                let operand = self.operands[position];
                let Reg::Virtual(vreg) = operand.reg else {
                    continue;
                };
                let cur_home = self.vregs[vreg].home;
                if operand.kind != OperandKind::Def
                    || self.vregs[vreg].pin != HOME_NONE
                    || cur_home != HOME_NONE && self.occupant[cur_home as usize] == vreg
                {
                    if operand.kind != OperandKind::Use {
                        def_blocked.insert(PReg::from_index(cur_home as usize));
                    }
                    continue;
                }
                let class = func.vreg_classes[vreg];
                let hint = match self.copy_hint(func, env, block, inst, vreg, def_blocked) {
                    Some(preg) => Some(preg),
                    None if has_phys => self.use_hint(func, env, inst, vreg, def_blocked),
                    None => None,
                };
                let preg = match hint {
                    Some(preg) => preg,
                    None => self.choose(class, env, def_blocked, inst, out),
                };
                self.vregs[vreg].home = preg.index() as u8;
                self.occupant[preg.index()] = vreg;
                self.occupied.insert(preg);
                def_blocked.insert(preg);
            }
            let mut used_mask = self.used_mask;
            for position in first..last {
                let operand = self.operands[position];
                let preg = match operand.reg {
                    Reg::Physical(preg) => preg,
                    Reg::Virtual(vreg) => {
                        let home = self.vregs[vreg].home;
                        assert!(home != HOME_NONE, "every virtual operand has a register");
                        PReg::from_index(home as usize)
                    }
                };
                used_mask |= 1u64 << preg.index();
                out.operand_pregs.push(preg);
            }
            self.used_mask = used_mask;
            if !self.stolen.is_empty() {
                for &vreg in &self.stolen {
                    self.vregs[vreg].home = HOME_NONE;
                }
            }
            for &vreg in &dying_buf[..dying_len] {
                let v = &mut self.vregs[vreg];
                v.home = HOME_NONE;
                if v.slot != NONE {
                    self.free_slots.push(v.slot);
                    v.slot = NONE;
                }
            }
            if dying_overflow {
                for &vreg in &self.dying {
                    let v = &mut self.vregs[vreg];
                    v.home = HOME_NONE;
                    if v.slot != NONE {
                        self.free_slots.push(v.slot);
                        v.slot = NONE;
                    }
                }
            }
            for position in first..last {
                let operand = self.operands[position];
                let Reg::Virtual(vreg) = operand.reg else {
                    continue;
                };
                if operand.kind == OperandKind::Use {
                    continue;
                }
                if position > first {
                    let mut dup = false;
                    for &other in &self.operands[first..position] {
                        if other.reg == operand.reg && other.kind != OperandKind::Use {
                            dup = true;
                            break;
                        }
                    }
                    if dup {
                        continue;
                    }
                }
                if self.vregs[vreg].pin != HOME_NONE {
                    continue;
                }
                let home = PReg::from_index(self.vregs[vreg].home as usize);
                let is_global = self.vregs[vreg].block_of == BLOCK_MANY;
                if is_global && inst != terminator {
                    self.vregs[vreg].dirty = true;
                } else if is_global && !nanorust_sim_core::armed(nanorust_sim_core::Canary::LocalSkipsGlobalStore) {
                    let slot = self.slot_of(vreg);
                    let class = func.vreg_classes[vreg];
                    self.push_edit(
                        out,
                        Edit {
                            inst,
                            after: true,
                            stage: EDIT_STAGE_OPERAND,
                            class,
                            from: Location::Reg(home),
                            to: Location::Slot(slot),
                        },
                    );
                } else if self.vregs[vreg].last_use <= inst {
                    self.retire(vreg);
                } else {
                    self.vregs[vreg].dirty = true;
                }
            }
            let written_occ_after = PRegSet(written.0 & self.occupied.0);
            if !written_occ_after.is_empty() {
                for preg in bits(written_occ_after) {
                    let vreg = self.occupant[preg.index()];
                    if vreg != VREG_NONE {
                        self.release(vreg);
                    }
                }
            }
        }
    }

    #[inline(always)]
    fn hintable(&self, class: RegClass, preg: PReg) -> bool {
        preg.class() == class
            && !self.reserved.contains(preg)
            && self.occupant[preg.index()] == VREG_NONE
            && self.order_sets[class.index()].contains(preg)
    }

    fn load_hint<I: MachInst>(&self, func: &MachFunction<I>, _env: &MachineEnv, inst: u32, vreg: VReg) -> Option<PReg> {
        let (Reg::Physical(target), Reg::Virtual(source)) = func.insts[inst as usize].copy_regs()? else {
            return None;
        };
        let class = func.vreg_classes[vreg];
        (source == vreg && self.hintable(class, target) && !self.pending[inst as usize].contains(target)).then_some(target)
    }

    fn use_hint<I: MachInst>(&self, func: &MachFunction<I>, _env: &MachineEnv, inst: u32, vreg: VReg, blocked: PRegSet) -> Option<PReg> {
        let v = &self.vregs[vreg];
        let last = v.last_use;
        if v.block_of == BLOCK_MANY || last <= inst || last - inst > USE_HINT_DISTANCE_MAX {
            return None;
        }
        let (Reg::Physical(target), Reg::Virtual(source)) = func.insts[last as usize].copy_regs()? else {
            return None;
        };
        let class = func.vreg_classes[vreg];
        if source != vreg || blocked.contains(target) || !self.hintable(class, target) {
            return None;
        }
        for between in inst + 1..last {
            if self.pending[between as usize].contains(target) || func.insts[between as usize].clobbers().contains(target) {
                return None;
            }
            let operands = &self.operands[self.starts[between as usize] as usize..self.starts[between as usize + 1] as usize];
            if operands.iter().any(|operand| operand.reg == Reg::Physical(target)) {
                return None;
            }
        }
        Some(target)
    }

    fn copy_hint<I: MachInst>(
        &mut self,
        func: &MachFunction<I>,
        _env: &MachineEnv,
        block: u32,
        inst: u32,
        vreg: VReg,
        blocked: PRegSet,
    ) -> Option<PReg> {
        let (Reg::Virtual(target), source) = func.insts[inst as usize].copy_regs()? else {
            return None;
        };
        if target != vreg {
            return None;
        }
        let class = func.vreg_classes[vreg];
        match source {
            Reg::Physical(preg) => {
                let next = inst + 1;
                let live_after = next < func.blocks[block as usize].insts_end && self.pending[next as usize].contains(preg);
                (self.hintable(class, preg) && !live_after).then_some(preg)
            }
            Reg::Virtual(source) => {
                let sv = &self.vregs[source];
                let home = sv.home;
                if home == HOME_NONE || sv.pin != HOME_NONE {
                    return None;
                }
                let preg = PReg::from_index(home as usize);
                if self.occupant[preg.index()] == VREG_NONE && !blocked.contains(preg) {
                    return Some(preg);
                }
                if self.occupant[preg.index()] == source && sv.block_of == BLOCK_MANY && !sv.dirty {
                    self.occupant[preg.index()] = VREG_NONE;
                    self.occupied.0 &= !(1u64 << preg.index());
                    self.stolen.push(source);
                    return Some(preg);
                }
                None
            }
        }
    }

    fn flush<I: MachInst>(&mut self, func: &MachFunction<I>, block: u32, inst: u32, out: &mut Allocation) {
        let edges = func.block_edges(block);
        let inherited = matches!(edges, [edge] if edge.block == block + 1 && self.sole_pred[edge.block as usize] == block);
        if edges.is_empty() || inherited || nanorust_sim_core::armed(nanorust_sim_core::Canary::LocalSkipsGlobalStore) {
            return;
        }
        let next = block + 1;
        let carried = (next as usize) < self.sole_pred.len() && self.sole_pred[next as usize] == block;
        for preg in bits(self.occupied) {
            let vreg = self.occupant[preg.index()];
            let v = &self.vregs[vreg];
            let used_here = v.use_blocks.iter().all(|used| *used == NONE || *used == block || *used == next);
            if carried && used_here {
                continue;
            }
            if v.block_of == BLOCK_MANY && v.dirty {
                let slot = self.slot_of(vreg);
                self.push_edit(
                    out,
                    Edit {
                        inst,
                        after: false,
                        stage: EDIT_STAGE_OPERAND,
                        class: preg.class(),
                        from: Location::Reg(preg),
                        to: Location::Slot(slot),
                    },
                );
                self.vregs[vreg].dirty = false;
            }
        }
    }

    fn edge_moves<I: MachInst>(&mut self, func: &MachFunction<I>, env: &MachineEnv, block: u32, inst: u32, out: &mut Allocation) {
        let edges = func.block_edges(block);
        let [edge] = edges else {
            return;
        };
        let params = func.block_params(edge.block);
        let args = func.edge_args_of(edge);
        if args.is_empty() {
            return;
        }
        self.moves[0].clear();
        self.moves[1].clear();
        for (arg, param) in args.iter().zip(params) {
            let home = self.vregs[*arg].home;
            let from = if home != HOME_NONE {
                Location::Reg(PReg::from_index(home as usize))
            } else {
                Location::Slot(self.slot_of(*arg))
            };
            let pin = self.vregs[*param].pin;
            let to = if pin != HOME_NONE {
                Location::Reg(PReg::from_index(pin as usize))
            } else {
                Location::Slot(self.slot_of(*param))
            };
            let class = func.vreg_classes[*param];
            self.moves[class.index()].push(Move { from, to });
        }
        for class in REG_CLASSES {
            if self.moves[class.index()].is_empty() {
                continue;
            }
            let mut resolved = std::mem::take(&mut self.resolved);
            resolved.clear();
            let scratch = env.scratch[class.index()].expect("the local allocator needs scratch registers");
            resolve_parallel(&mut self.moves[class.index()], Location::Reg(scratch), &mut resolved);
            for item in &resolved {
                self.push_edit(
                    out,
                    Edit {
                        inst,
                        after: false,
                        stage: EDIT_STAGE_EDGE,
                        class,
                        from: item.from,
                        to: item.to,
                    },
                );
            }
            self.resolved = resolved;
        }
    }
}

fn bits(set: PRegSet) -> Bits {
    Bits(set.0)
}

struct Bits(u64);

impl Iterator for Bits {
    type Item = PReg;

    #[inline]
    fn next(&mut self) -> Option<PReg> {
        if self.0 == 0 {
            return None;
        }
        let index = self.0.trailing_zeros() as usize;
        self.0 &= self.0 - 1;
        Some(PReg::from_index(index))
    }
}

#[inline(always)]
fn reset<T: Clone>(vector: &mut Vec<T>, len: usize, value: T) {
    vector.clear();
    vector.resize(len, value);
}

fn reset_indexed<I: Idx, T: Clone>(vector: &mut IndexVec<I, T>, len: usize, value: T) {
    vector.clear();
    vector.resize(len, value);
}
