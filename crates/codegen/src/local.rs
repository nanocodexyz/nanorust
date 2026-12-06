use crate::function::{MachFunction, MachInst, Operand, OperandKind};
use crate::moves::{Location, Move, resolve_parallel};
use crate::reg::{PREG_COUNT, PReg, PRegSet, REG_CLASSES, Reg, RegClass};
use crate::regalloc::{Allocation, EDIT_STAGE_EDGE, EDIT_STAGE_OPERAND, Edit, MachineEnv};

const NONE: u32 = u32::MAX;
const BLOCK_MANY: u32 = u32::MAX - 1;
const HOME_NONE: u8 = u8::MAX;
const PIN_WEIGHT_MIN: u32 = 2;
const PIN_WEIGHT_SAVED_MIN: u32 = 4;
const USE_HINT_DISTANCE_MAX: u32 = 16;
const LOCAL_REGISTERS_MIN: usize = 8;
const LOCAL_REGISTERS_MARGIN: usize = 2;

#[derive(Default)]
pub struct LocalAllocator {
    operands: Vec<Operand>,
    starts: Vec<u32>,
    block_of: Vec<u32>,
    last_use: Vec<u32>,
    slot: Vec<u32>,
    home: Vec<u8>,
    dirty: Vec<bool>,
    occupant: Vec<u32>,
    pending: Vec<PRegSet>,
    sole_pred: Vec<u32>,
    weight: Vec<u32>,
    use_blocks: Vec<[u32; 2]>,
    pin: Vec<u8>,
    ranked: Vec<(u32, u32)>,
    touched: PRegSet,
    calls: bool,
    pressure: usize,
    reserved: PRegSet,
    free_slots: Vec<u32>,
    moves: [Vec<Move>; 2],
    resolved: Vec<Move>,
    dying: Vec<u32>,
    stolen: Vec<u32>,
    occupied: PRegSet,
    next_slot: u32,
}

impl LocalAllocator {
    pub fn new() -> LocalAllocator {
        LocalAllocator::default()
    }

    pub fn allocate<I: MachInst>(&mut self, func: &MachFunction<I>, env: &MachineEnv, out: &mut Allocation) {
        for class in REG_CLASSES {
            let scratch = env.scratch[class.index()].expect("the local allocator needs scratch registers");
            assert!(!env.order[class.index()].contains(&scratch));
        }
        out.edits.clear();
        out.spill_slots = 0;
        out.used = PRegSet::EMPTY;
        out.operand_starts.clear();
        out.operand_pregs.clear();
        self.collect(func);
        self.scan_blocks(func);
        self.choose_pins(func, env);
        self.next_slot = 0;
        self.free_slots.clear();
        for vreg in 0..self.block_of.len() {
            if self.block_of[vreg] == BLOCK_MANY && self.pin[vreg] == HOME_NONE {
                self.slot[vreg] = self.next_slot;
                self.next_slot += 1;
            }
        }
        self.occupant.clear();
        self.occupant.resize(PREG_COUNT, NONE);
        self.occupied = PRegSet::EMPTY;
        for block in 0..func.blocks.len() as u32 {
            self.allocate_block(func, env, block, out);
        }
        out.operand_starts.extend_from_slice(&self.starts);
        out.spill_slots = self.next_slot;
        for preg in &out.operand_pregs {
            out.used.insert(*preg);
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
        self.operands.clear();
        self.starts.clear();
        for inst in &func.insts {
            self.starts.push(self.operands.len() as u32);
            inst.collect_operands(&mut self.operands);
        }
        self.starts.push(self.operands.len() as u32);
        let vregs = func.vreg_classes.len();
        reset(&mut self.block_of, vregs, NONE);
        reset(&mut self.last_use, vregs, 0);
        reset(&mut self.slot, vregs, NONE);
        reset(&mut self.home, vregs, HOME_NONE);
        reset(&mut self.dirty, vregs, false);
        reset(&mut self.pending, func.insts.len(), PRegSet::EMPTY);
        reset(&mut self.sole_pred, func.blocks.len(), NONE);
        reset(&mut self.weight, vregs, 0);
        reset(&mut self.use_blocks, vregs, [NONE; 2]);
        reset(&mut self.pin, vregs, HOME_NONE);
        self.touched = PRegSet::EMPTY;
        self.calls = false;
        self.pressure = 0;
        self.reserved = PRegSet::EMPTY;
    }

    fn note(&mut self, vreg: u32, block: u32, inst: u32, defines: bool) {
        let seen = self.block_of[vreg as usize];
        self.block_of[vreg as usize] = if seen == NONE && !defines {
            BLOCK_MANY
        } else if seen == NONE || seen == block {
            block
        } else {
            BLOCK_MANY
        };
        let last = &mut self.last_use[vreg as usize];
        *last = (*last).max(inst);
        self.weight[vreg as usize] += 1;
        if !defines {
            let blocks = &mut self.use_blocks[vreg as usize];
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
        let weight_min = if self.calls { PIN_WEIGHT_SAVED_MIN } else { PIN_WEIGHT_MIN };
        self.ranked.clear();
        for vreg in 0..self.weight.len() {
            if self.block_of[vreg] == BLOCK_MANY && self.weight[vreg] >= weight_min && func.vreg_classes[vreg] == class {
                self.ranked.push((u32::MAX - self.weight[vreg], vreg as u32));
            }
        }
        self.ranked.sort_unstable();
        for index in 0..self.ranked.len().min(limit) {
            let Some(preg) = free.next() else {
                break;
            };
            let vreg = self.ranked[index].1 as usize;
            self.pin[vreg] = preg.index() as u8;
            self.home[vreg] = preg.index() as u8;
            self.reserved.insert(preg);
        }
    }

    fn scan_blocks<I: MachInst>(&mut self, func: &MachFunction<I>) {
        for (index, block) in func.blocks.iter().enumerate() {
            let index = index as u32;
            for param in func.block_params(index) {
                self.block_of[param.index()] = BLOCK_MANY;
                self.weight[param.index()] += 1;
            }
            for inst in block.insts_start..block.insts_end {
                for position in self.starts[inst as usize]..self.starts[inst as usize + 1] {
                    let operand = self.operands[position as usize];
                    if let Reg::Virtual(vreg) = operand.reg {
                        self.note(vreg.0, index, inst, operand.kind == OperandKind::Def);
                    }
                }
            }
            let terminator = block.insts_end - 1;
            for edge in func.block_edges(index) {
                for arg in func.edge_args_of(edge) {
                    self.note(arg.0, index, terminator, false);
                }
                let pred = &mut self.sole_pred[edge.block as usize];
                *pred = if *pred == NONE { index } else { BLOCK_MANY };
            }
            let mut pending = PRegSet::EMPTY;
            for inst in (block.insts_start..block.insts_end).rev() {
                let mut defined = PRegSet::EMPTY;
                let mut used = PRegSet::EMPTY;
                let clobbers = func.insts[inst as usize].clobbers();
                self.calls |= !clobbers.is_empty();
                self.touched = self.touched.union(clobbers);
                for position in self.starts[inst as usize]..self.starts[inst as usize + 1] {
                    let operand = self.operands[position as usize];
                    if let Reg::Physical(preg) = operand.reg {
                        self.touched.insert(preg);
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
                let operands = (self.starts[inst as usize + 1] - self.starts[inst as usize]) as usize;
                self.pressure = self.pressure.max(operands + pending.0.count_ones() as usize);
            }
        }
    }

    fn global(&self, vreg: u32) -> bool {
        self.block_of[vreg as usize] == BLOCK_MANY
    }

    fn live_dirty(&self, vreg: u32, inst: u32) -> bool {
        self.dirty[vreg as usize] && (self.global(vreg) || self.last_use[vreg as usize] > inst)
    }

    fn slot_of(&mut self, vreg: u32) -> u32 {
        if self.slot[vreg as usize] == NONE {
            let slot = match self.free_slots.pop() {
                Some(slot) => slot,
                None => {
                    self.next_slot += 1;
                    self.next_slot - 1
                }
            };
            self.slot[vreg as usize] = slot;
        }
        self.slot[vreg as usize]
    }

    fn edit(out: &mut Allocation, inst: u32, after: bool, stage: u8, class: RegClass, from: Location, to: Location) {
        out.edits.push(Edit {
            inst,
            after,
            stage,
            class,
            from,
            to,
        });
    }

    fn release(&mut self, vreg: u32) {
        if self.pin[vreg as usize] != HOME_NONE {
            return;
        }
        let home = self.home[vreg as usize];
        if home != HOME_NONE {
            self.occupant[home as usize] = NONE;
            self.occupied.0 &= !(1u64 << home);
            self.home[vreg as usize] = HOME_NONE;
        }
    }

    fn retire(&mut self, vreg: u32) {
        self.release(vreg);
        if !self.global(vreg) && self.slot[vreg as usize] != NONE {
            self.free_slots.push(self.slot[vreg as usize]);
            self.slot[vreg as usize] = NONE;
        }
    }

    fn evict(&mut self, preg: PReg, inst: u32, class: RegClass, out: &mut Allocation) {
        let vreg = self.occupant[preg.index()];
        if vreg == NONE {
            return;
        }
        let operands = &self.operands[self.starts[inst as usize] as usize..self.starts[inst as usize + 1] as usize];
        assert!(
            !operands
                .iter()
                .any(|operand| operand.kind != OperandKind::Def && operand.reg == Reg::Virtual(crate::reg::VReg(vreg))),
            "an operand of the instruction keeps its register"
        );
        if self.live_dirty(vreg, inst) {
            let slot = self.slot_of(vreg);
            Self::edit(
                out,
                inst,
                false,
                EDIT_STAGE_OPERAND,
                class,
                Location::Reg(preg),
                Location::Slot(slot),
            );
            self.dirty[vreg as usize] = false;
        }
        self.release(vreg);
    }

    fn choose(&mut self, class: RegClass, env: &MachineEnv, blocked: PRegSet, inst: u32, out: &mut Allocation) -> PReg {
        let order = &env.order[class.index()];
        let blocked = blocked.union(self.reserved);
        let taken = blocked.union(self.occupied);
        if let Some(preg) = order.iter().copied().find(|preg| !taken.contains(*preg)) {
            return preg;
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
                    .max_by_key(|preg| self.last_use[self.occupant[preg.index()] as usize])
            })
            .expect("a register to evict");
        self.evict(victim, inst, class, out);
        victim
    }

    fn allocate_block<I: MachInst>(&mut self, func: &MachFunction<I>, env: &MachineEnv, block: u32, out: &mut Allocation) {
        let inherits = block > 0
            && (self.sole_pred[block as usize] == block - 1 || nanorust_sim_core::armed(nanorust_sim_core::Canary::LocalInheritsAnyBlock));
        if inherits {
            for param in func.block_params(block) {
                self.release(param.0);
            }
        } else {
            for preg in bits(self.occupied) {
                let vreg = self.occupant[preg.index()];
                self.home[vreg as usize] = HOME_NONE;
                self.occupant[preg.index()] = NONE;
            }
            self.occupied = PRegSet::EMPTY;
        }
        let data = func.blocks[block as usize];
        let terminator = data.insts_end - 1;
        let scratch = PRegSet::EMPTY
            .with(env.scratch[0].expect("the local allocator needs scratch registers"))
            .with(env.scratch[1].expect("the local allocator needs scratch registers"));
        for inst in data.insts_start..data.insts_end {
            if inst == terminator {
                self.edge_moves(func, env, block, inst, out);
                self.flush(func, block, inst, out);
            }
            let (first, last) = (self.starts[inst as usize] as usize, self.starts[inst as usize + 1] as usize);
            let mut written = func.insts[inst as usize].clobbers();
            let mut locked = scratch.union(self.pending[inst as usize]);
            for operand in &self.operands[first..last] {
                if let Reg::Physical(preg) = operand.reg {
                    locked.insert(preg);
                    if operand.kind != OperandKind::Use {
                        written.insert(preg);
                    }
                }
            }
            for preg in bits(written) {
                let vreg = self.occupant[preg.index()];
                if vreg == NONE {
                    continue;
                }
                if self.live_dirty(vreg, inst) {
                    let slot = self.slot_of(vreg);
                    let class = preg.class();
                    Self::edit(
                        out,
                        inst,
                        false,
                        EDIT_STAGE_OPERAND,
                        class,
                        Location::Reg(preg),
                        Location::Slot(slot),
                    );
                    self.dirty[vreg as usize] = false;
                }
            }
            for operand in &self.operands[first..last] {
                if let Reg::Virtual(vreg) = operand.reg
                    && operand.kind != OperandKind::Def
                    && self.home[vreg.index()] != HOME_NONE
                {
                    locked.insert(PReg::from_index(self.home[vreg.index()] as usize));
                }
            }
            for position in first..last {
                let operand = self.operands[position];
                let Reg::Virtual(vreg) = operand.reg else {
                    continue;
                };
                if operand.kind == OperandKind::Def || self.home[vreg.index()] != HOME_NONE {
                    continue;
                }
                let class = func.vreg_classes[vreg.index()];
                let preg = match self.load_hint(func, env, inst, vreg.0) {
                    Some(preg) => preg,
                    None => self.choose(class, env, locked, inst, out),
                };
                let slot = self.slot_of(vreg.0);
                Self::edit(
                    out,
                    inst,
                    false,
                    EDIT_STAGE_OPERAND,
                    class,
                    Location::Slot(slot),
                    Location::Reg(preg),
                );
                self.home[vreg.index()] = preg.index() as u8;
                self.occupant[preg.index()] = vreg.0;
                self.occupied.insert(preg);
                self.dirty[vreg.index()] = false;
                locked.insert(preg);
            }
            self.dying.clear();
            self.stolen.clear();
            for position in first..last {
                let operand = self.operands[position];
                if let Reg::Virtual(vreg) = operand.reg
                    && operand.kind == OperandKind::Use
                    && !self.global(vreg.0)
                    && self.last_use[vreg.index()] == inst
                    && !self.operands[first..last]
                        .iter()
                        .any(|other| other.reg == operand.reg && other.kind != OperandKind::Use)
                    && !self.dying.contains(&vreg.0)
                {
                    self.dying.push(vreg.0);
                }
            }
            let mut def_blocked = locked.union(written);
            for index in 0..self.dying.len() {
                let home = self.home[self.dying[index] as usize];
                if home != HOME_NONE && !written.contains(PReg::from_index(home as usize)) {
                    def_blocked.0 &= !(1u64 << home);
                }
            }
            for &vreg in &self.dying {
                let home = self.home[vreg as usize];
                if home != HOME_NONE {
                    self.occupant[home as usize] = NONE;
                    self.occupied.0 &= !(1u64 << home);
                }
            }
            for position in first..last {
                let operand = self.operands[position];
                let Reg::Virtual(vreg) = operand.reg else {
                    continue;
                };
                if operand.kind != OperandKind::Def
                    || self.pin[vreg.index()] != HOME_NONE
                    || self.home[vreg.index()] != HOME_NONE && self.occupant[self.home[vreg.index()] as usize] == vreg.0
                {
                    if operand.kind != OperandKind::Use {
                        let home = self.home[vreg.index()];
                        def_blocked.insert(PReg::from_index(home as usize));
                    }
                    continue;
                }
                let class = func.vreg_classes[vreg.index()];
                let hint = match self.copy_hint(func, env, block, inst, vreg.0, def_blocked) {
                    Some(preg) => Some(preg),
                    None => self.use_hint(func, env, inst, vreg.0, def_blocked),
                };
                let preg = match hint {
                    Some(preg) => preg,
                    None => self.choose(class, env, def_blocked, inst, out),
                };
                self.home[vreg.index()] = preg.index() as u8;
                self.occupant[preg.index()] = vreg.0;
                self.occupied.insert(preg);
                def_blocked.insert(preg);
            }
            for position in first..last {
                let operand = self.operands[position];
                let preg = match operand.reg {
                    Reg::Physical(preg) => preg,
                    Reg::Virtual(vreg) => {
                        let home = self.home[vreg.index()];
                        assert!(home != HOME_NONE, "every virtual operand has a register");
                        PReg::from_index(home as usize)
                    }
                };
                out.operand_pregs.push(preg);
            }
            for &vreg in &self.stolen {
                self.home[vreg as usize] = HOME_NONE;
            }
            for &vreg in &self.dying {
                self.home[vreg as usize] = HOME_NONE;
                if self.slot[vreg as usize] != NONE {
                    self.free_slots.push(self.slot[vreg as usize]);
                    self.slot[vreg as usize] = NONE;
                }
            }
            for position in first..last {
                let operand = self.operands[position];
                let Reg::Virtual(vreg) = operand.reg else {
                    continue;
                };
                if operand.kind == OperandKind::Use
                    || position > first
                        && self.operands[first..position]
                            .iter()
                            .any(|other| other.reg == operand.reg && other.kind != OperandKind::Use)
                {
                    continue;
                }
                if self.pin[vreg.index()] != HOME_NONE {
                    continue;
                }
                let home = PReg::from_index(self.home[vreg.index()] as usize);
                if self.global(vreg.0) && inst != terminator {
                    self.dirty[vreg.index()] = true;
                } else if self.global(vreg.0) && !nanorust_sim_core::armed(nanorust_sim_core::Canary::LocalSkipsGlobalStore) {
                    let slot = self.slot_of(vreg.0);
                    let class = func.vreg_classes[vreg.index()];
                    Self::edit(
                        out,
                        inst,
                        true,
                        EDIT_STAGE_OPERAND,
                        class,
                        Location::Reg(home),
                        Location::Slot(slot),
                    );
                } else if self.last_use[vreg.index()] <= inst {
                    self.retire(vreg.0);
                } else {
                    self.dirty[vreg.index()] = true;
                }
            }
            for preg in bits(written) {
                let vreg = self.occupant[preg.index()];
                if vreg != NONE {
                    self.release(vreg);
                }
            }
        }
    }

    fn hintable(&self, env: &MachineEnv, class: RegClass, preg: PReg) -> bool {
        preg.class() == class
            && !self.reserved.contains(preg)
            && self.occupant[preg.index()] == NONE
            && env.order[class.index()].contains(&preg)
    }

    fn load_hint<I: MachInst>(&self, func: &MachFunction<I>, env: &MachineEnv, inst: u32, vreg: u32) -> Option<PReg> {
        let (Reg::Physical(target), Reg::Virtual(source)) = func.insts[inst as usize].copy_regs()? else {
            return None;
        };
        let class = func.vreg_classes[vreg as usize];
        (source.0 == vreg && self.hintable(env, class, target) && !self.pending[inst as usize].contains(target)).then_some(target)
    }

    fn use_hint<I: MachInst>(&self, func: &MachFunction<I>, env: &MachineEnv, inst: u32, vreg: u32, blocked: PRegSet) -> Option<PReg> {
        let last = self.last_use[vreg as usize];
        if self.global(vreg) || last <= inst || last - inst > USE_HINT_DISTANCE_MAX {
            return None;
        }
        let (Reg::Physical(target), Reg::Virtual(source)) = func.insts[last as usize].copy_regs()? else {
            return None;
        };
        let class = func.vreg_classes[vreg as usize];
        if source.0 != vreg || blocked.contains(target) || !self.hintable(env, class, target) {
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
        env: &MachineEnv,
        block: u32,
        inst: u32,
        vreg: u32,
        blocked: PRegSet,
    ) -> Option<PReg> {
        let (Reg::Virtual(target), source) = func.insts[inst as usize].copy_regs()? else {
            return None;
        };
        if target.0 != vreg {
            return None;
        }
        let class = func.vreg_classes[vreg as usize];
        match source {
            Reg::Physical(preg) => {
                let next = inst + 1;
                let live_after = next < func.blocks[block as usize].insts_end && self.pending[next as usize].contains(preg);
                (self.hintable(env, class, preg) && !live_after).then_some(preg)
            }
            Reg::Virtual(source) => {
                let home = self.home[source.index()];
                if home == HOME_NONE || self.pin[source.index()] != HOME_NONE {
                    return None;
                }
                let preg = PReg::from_index(home as usize);
                if self.occupant[preg.index()] == NONE && !blocked.contains(preg) {
                    return Some(preg);
                }
                if self.occupant[preg.index()] == source.0 && self.global(source.0) && !self.dirty[source.index()] {
                    self.occupant[preg.index()] = NONE;
                    self.occupied.0 &= !(1u64 << preg.index());
                    self.stolen.push(source.0);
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
            let used_here = self.use_blocks[vreg as usize]
                .iter()
                .all(|used| *used == NONE || *used == block || *used == next);
            if carried && used_here {
                continue;
            }
            if self.global(vreg) && self.dirty[vreg as usize] {
                let slot = self.slot_of(vreg);
                Self::edit(
                    out,
                    inst,
                    false,
                    EDIT_STAGE_OPERAND,
                    preg.class(),
                    Location::Reg(preg),
                    Location::Slot(slot),
                );
                self.dirty[vreg as usize] = false;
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
            let home = self.home[arg.index()];
            let from = if home != HOME_NONE {
                Location::Reg(PReg::from_index(home as usize))
            } else {
                Location::Slot(self.slot_of(arg.0))
            };
            let to = if self.pin[param.index()] != HOME_NONE {
                Location::Reg(PReg::from_index(self.pin[param.index()] as usize))
            } else {
                Location::Slot(self.slot_of(param.0))
            };
            let class = func.vreg_classes[param.index()];
            self.moves[class.index()].push(Move { from, to });
        }
        for class in REG_CLASSES {
            self.resolved.clear();
            let scratch = env.scratch[class.index()].expect("the local allocator needs scratch registers");
            resolve_parallel(&mut self.moves[class.index()], Location::Reg(scratch), &mut self.resolved);
            for item in &self.resolved {
                Self::edit(out, inst, false, EDIT_STAGE_EDGE, class, item.from, item.to);
            }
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

fn reset<T: Clone>(vector: &mut Vec<T>, len: usize, value: T) {
    vector.clear();
    vector.resize(len, value);
}
