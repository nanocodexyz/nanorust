use crate::function::{MachFunction, MachInst, Operand, OperandKind};
use crate::moves::{Location, Move, resolve_parallel};
use crate::reg::{PREG_COUNT, PReg, PRegSet, REG_CLASSES, Reg, RegClass};
use crate::regalloc::{Allocation, EDIT_STAGE_EDGE, EDIT_STAGE_OPERAND, Edit, MachineEnv};

const NONE: u32 = u32::MAX;
const BLOCK_MANY: u32 = u32::MAX - 1;
const HOME_NONE: u8 = u8::MAX;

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
    free_slots: Vec<u32>,
    moves: [Vec<Move>; 2],
    resolved: Vec<Move>,
    dying: Vec<u32>,
    occupied: PRegSet,
    next_slot: u32,
}

impl LocalAllocator {
    pub fn new() -> LocalAllocator {
        LocalAllocator::default()
    }

    pub fn allocate<I: MachInst>(&mut self, func: &MachFunction<I>, env: &MachineEnv, out: &mut Allocation) {
        for class in REG_CLASSES {
            assert!(!env.order[class.index()].contains(&env.scratch[class.index()]));
        }
        out.edits.clear();
        out.spill_slots = 0;
        out.used = PRegSet::EMPTY;
        out.operand_starts.clear();
        out.operand_pregs.clear();
        self.collect(func);
        self.scan_blocks(func);
        self.next_slot = 0;
        self.free_slots.clear();
        for vreg in 0..self.block_of.len() {
            if self.block_of[vreg] == BLOCK_MANY {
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
    }

    fn scan_blocks<I: MachInst>(&mut self, func: &MachFunction<I>) {
        for (index, block) in func.blocks.iter().enumerate() {
            let index = index as u32;
            for param in func.block_params(index) {
                self.block_of[param.index()] = BLOCK_MANY;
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
                for position in self.starts[inst as usize]..self.starts[inst as usize + 1] {
                    let operand = self.operands[position as usize];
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
        let scratch = PRegSet::EMPTY.with(env.scratch[0]).with(env.scratch[1]);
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
                let preg = self.choose(class, env, locked, inst, out);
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
                    || self.home[vreg.index()] != HOME_NONE && self.occupant[self.home[vreg.index()] as usize] == vreg.0
                {
                    if operand.kind != OperandKind::Use {
                        let home = self.home[vreg.index()];
                        def_blocked.insert(PReg::from_index(home as usize));
                    }
                    continue;
                }
                let class = func.vreg_classes[vreg.index()];
                let preg = self.choose(class, env, def_blocked, inst, out);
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

    fn flush<I: MachInst>(&mut self, func: &MachFunction<I>, block: u32, inst: u32, out: &mut Allocation) {
        let edges = func.block_edges(block);
        let inherited = matches!(edges, [edge] if edge.block == block + 1 && self.sole_pred[edge.block as usize] == block);
        if edges.is_empty() || inherited || nanorust_sim_core::armed(nanorust_sim_core::Canary::LocalSkipsGlobalStore) {
            return;
        }
        for preg in bits(self.occupied) {
            let vreg = self.occupant[preg.index()];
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
            let to = Location::Slot(self.slot_of(param.0));
            let class = func.vreg_classes[param.index()];
            self.moves[class.index()].push(Move { from, to });
        }
        for class in REG_CLASSES {
            self.resolved.clear();
            resolve_parallel(&mut self.moves[class.index()], env.scratch[class.index()], &mut self.resolved);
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
