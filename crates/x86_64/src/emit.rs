use crate::encode::Encoder;
use crate::inst::{AluOp, ExtendFrom, Inst, Label, LogicOp, Mem};
use crate::minst::{Amode, CallTarget, Extend, LANDING_PAD_NONE, MInst};
use crate::regs::{Gpr, Precision, Width, Xmm};
use nanorust_codegen::reg::PREG_COUNT;
use nanorust_codegen::{Allocation, Location, MachFunction, MachInst, OperandKind, PReg, PRegSet, Reg, RegClass};
use nanorust_object::unwind::{Cfi, X86_64_RBP};
use nanorust_sim_core::{Canary, armed};

pub const CALLEE_SAVED: [Gpr; 6] = [Gpr::Rbx, Gpr::Rbp, Gpr::R12, Gpr::R13, Gpr::R14, Gpr::R15];
pub const SPILL_SLOT_BYTES: u32 = 16;
pub const STACK_ALIGN_BYTES: u32 = 16;
pub const FRAME_BYTES_MAX: u32 = 1 << 30;
pub const JUMP_TABLE_ALIGN_BYTES: u32 = 4;
pub const VECTOR_CONSTANT_ALIGN_BYTES: u32 = 16;
pub const TAIL_DUPLICATE_INSTS_MAX: u32 = 4;
pub const FORWARDING_STEPS_MAX: u32 = 64;
pub const RETURN_ADDRESS_BYTES: u64 = 8;
pub const MIRROR_SLOT_NONE: u32 = u32::MAX;
pub const MIRROR_ALIAS_NONE: u8 = u8::MAX;

#[derive(Clone, Copy)]
pub struct Mirrors {
    slots: [u32; PREG_COUNT],
    held: PRegSet,
    alias: [u8; PREG_COUNT],
    aliased: PRegSet,
    zeroed: PRegSet,
}

impl Mirrors {
    fn new() -> Mirrors {
        Mirrors {
            slots: [MIRROR_SLOT_NONE; PREG_COUNT],
            held: PRegSet::EMPTY,
            alias: [MIRROR_ALIAS_NONE; PREG_COUNT],
            aliased: PRegSet::EMPTY,
            zeroed: PRegSet::EMPTY,
        }
    }

    fn clear(&mut self) {
        for preg in self.held.iter() {
            self.slots[preg.index()] = MIRROR_SLOT_NONE;
        }
        self.held = PRegSet::EMPTY;
        for preg in self.aliased.iter() {
            self.alias[preg.index()] = MIRROR_ALIAS_NONE;
        }
        self.aliased = PRegSet::EMPTY;
        self.zeroed = PRegSet::EMPTY;
    }

    fn slot_of(&self, preg: PReg) -> u32 {
        self.slots[preg.index()]
    }

    fn set(&mut self, preg: PReg, slot: u32) {
        if slot == MIRROR_SLOT_NONE {
            self.forget(preg);
        } else {
            self.slots[preg.index()] = slot;
            self.held.insert(preg);
        }
    }

    fn is_alias(&self, dst: PReg, src: PReg) -> bool {
        self.aliased.contains(dst) && self.alias[dst.index()] == src.index() as u8
    }

    fn set_alias(&mut self, dst: PReg, src: PReg) {
        if dst == src {
            return;
        }
        self.alias[dst.index()] = src.index() as u8;
        self.aliased.insert(dst);
        if !self.aliased.contains(src) {
            self.alias[src.index()] = dst.index() as u8;
            self.aliased.insert(src);
        }
    }

    fn record_copy(&mut self, dst: PReg, src: PReg) {
        let slot = self.slot_of(src);
        let was_zero = self.zeroed.contains(src);
        self.forget(dst);
        if slot != MIRROR_SLOT_NONE {
            self.slots[dst.index()] = slot;
            self.held.insert(dst);
        }
        self.set_alias(dst, src);
        if was_zero {
            self.zeroed.insert(dst);
        }
    }

    fn forget(&mut self, preg: PReg) {
        self.slots[preg.index()] = MIRROR_SLOT_NONE;
        self.held = PRegSet(self.held.0 & !(1u64 << preg.index()));
        self.zeroed = PRegSet(self.zeroed.0 & !(1u64 << preg.index()));
        let idx = preg.index() as u8;
        if self.aliased.contains(preg) {
            self.alias[preg.index()] = MIRROR_ALIAS_NONE;
            self.aliased = PRegSet(self.aliased.0 & !(1u64 << preg.index()));
        }
        if !self.aliased.is_empty() {
            let mut clear_mask = 0u64;
            for other in self.aliased.iter() {
                if self.alias[other.index()] == idx {
                    self.alias[other.index()] = MIRROR_ALIAS_NONE;
                    clear_mask |= 1u64 << other.index();
                }
            }
            self.aliased = PRegSet(self.aliased.0 & !clear_mask);
        }
    }

    fn forget_slot(&mut self, slot: u32) {
        for preg in self.held.iter() {
            if self.slots[preg.index()] == slot {
                self.slots[preg.index()] = MIRROR_SLOT_NONE;
                self.held = PRegSet(self.held.0 & !(1u64 << preg.index()));
            }
        }
    }

    fn holder(&self, slot: u32, class: RegClass) -> Option<PReg> {
        self.held
            .iter()
            .find(|preg| self.slots[preg.index()] == slot && preg.class() == class)
    }

    fn after_inst(&mut self, inst: &MInst) {
        if self.held.is_empty() && self.aliased.is_empty() && self.zeroed.is_empty() {
            return;
        }
        let mut copy = *inst;
        copy.visit(&mut |reg, kind| {
            if kind != OperandKind::Use
                && let Reg::Physical(preg) = *reg
                && !armed(Canary::X86MirrorKeepsDefs)
            {
                self.forget(preg);
            }
        });
        let clobbers = inst.clobbers();
        if !clobbers.is_empty() {
            for preg in clobbers.iter() {
                self.forget(preg);
            }
        }
    }
}

#[derive(Default)]
pub struct EmitScratch {
    direct: Vec<u32>,
    forward: Vec<u32>,
    order: Vec<u32>,
    position: Vec<u32>,
    inherit: Vec<u32>,
    heirs: Vec<u32>,
    many: Vec<bool>,
    referenced: Vec<bool>,
    plain: Vec<bool>,
    cold: Vec<bool>,
    placed: Vec<bool>,
    targets: Vec<u32>,
    edges: Vec<u32>,
    saved: Vec<(u32, Mirrors)>,
    duplicate: Vec<u32>,
    loop_heads: Vec<bool>,
    pub calls: Vec<(u32, u32, u32)>,
    pub stencil: bool,
}

fn refill<T: Clone>(vector: &mut Vec<T>, len: usize, value: T) {
    vector.clear();
    vector.resize(len, value);
}

fn inherited_states(func: &MachFunction<MInst>, tables: &[Vec<u32>], s: &mut EmitScratch) {
    let count = func.blocks.len();
    let position = std::mem::take(&mut s.position);
    let forward = std::mem::take(&mut s.forward);
    let mut preds = std::mem::take(&mut s.inherit);
    refill(&mut preds, count, BLOCK_NONE);
    let mut many = std::mem::take(&mut s.many);
    refill(&mut many, count, false);
    let mut referenced = std::mem::take(&mut s.referenced);
    refill(&mut referenced, count, false);
    let mut plain = std::mem::take(&mut s.plain);
    refill(&mut plain, count, false);
    let mut targets = std::mem::take(&mut s.targets);
    let mut edges = std::mem::take(&mut s.edges);
    referenced[0] = true;
    for table in tables {
        for target in table {
            referenced[*target as usize] = true;
        }
    }
    for (index, block) in func.blocks.iter().enumerate() {
        for inst in block.insts_start..block.insts_end {
            if let MInst::Call { landing_pad, .. } = func.insts[inst as usize]
                && landing_pad != LANDING_PAD_NONE
            {
                referenced[landing_pad as usize] = true;
            }
        }
        let terminator = &func.insts[block.insts_end as usize - 1];
        targets.clear();
        terminator.branch_targets(&mut targets);
        edges.clear();
        edges.extend(func.block_edges(index as u32).iter().map(|edge| edge.block));
        edges.sort_unstable();
        targets.sort_unstable();
        plain[index] = edges == targets && !terminator.has_table_targets();
        if !plain[index] {
            for &successor in &edges {
                referenced[successor as usize] = true;
                many[successor as usize] = true;
                many[forward[successor as usize] as usize] = true;
            }
        }
    }
    for index in 0..count {
        if !plain[index] || (forward[index] as usize != index && !referenced[index]) {
            continue;
        }
        for edge in func.block_edges(index as u32) {
            let slot = forward[edge.block as usize] as usize;
            if preds[slot] != BLOCK_NONE || position[slot] <= position[index] {
                many[slot] = true;
            }
            preds[slot] = index as u32;
        }
    }
    let mut heirs = std::mem::take(&mut s.heirs);
    refill(&mut heirs, count, 0);
    for index in 0..count {
        if many[index] || referenced[index] {
            preds[index] = BLOCK_NONE;
        } else if preds[index] != BLOCK_NONE {
            heirs[preds[index] as usize] += 1;
        }
    }
    s.position = position;
    s.forward = forward;
    s.inherit = preds;
    s.heirs = heirs;
    s.many = many;
    s.referenced = referenced;
    s.plain = plain;
    s.targets = targets;
    s.edges = edges;
}

fn duplicable(func: &MachFunction<MInst>, allocation: &Allocation, block: u32) -> bool {
    let block = func.blocks[block as usize];
    if block.insts_end - block.insts_start > TAIL_DUPLICATE_INSTS_MAX {
        return false;
    }
    let last = block.insts_end - 1;
    if !matches!(func.insts[last as usize], MInst::Jcc { .. }) {
        return false;
    }
    let simple = func.insts[block.insts_start as usize..last as usize].iter().all(|inst| {
        matches!(
            inst,
            MInst::Alu { .. }
                | MInst::AluImm { .. }
                | MInst::AluMem { .. }
                | MInst::CmpMemImm { .. }
                | MInst::Test { .. }
                | MInst::TestImm { .. }
                | MInst::Copy { .. }
                | MInst::MovImm { .. }
                | MInst::Load { .. }
                | MInst::Extend { .. }
                | MInst::Lea { .. }
                | MInst::Shift { .. }
                | MInst::Setcc { .. }
                | MInst::Cmov { .. }
        )
    });
    let first_edit = allocation.edits.partition_point(|edit| edit.inst < last);
    simple && !allocation.edits[first_edit..].iter().any(|edit| edit.inst == last && edit.after)
}

fn tail_duplicates(func: &MachFunction<MInst>, allocation: &Allocation, s: &mut EmitScratch) {
    let mut duplicate = std::mem::take(&mut s.duplicate);
    refill(&mut duplicate, func.blocks.len(), BLOCK_NONE);
    if !s.stencil {
        for (at, &block) in s.order.iter().enumerate() {
            let end = func.blocks[block as usize].insts_end;
            let MInst::Jmp { target } = func.insts[end as usize - 1] else {
                continue;
            };
            let target = s.forward[target as usize];
            if target != block && s.order.get(at + 1) != Some(&target) && duplicable(func, allocation, target) {
                duplicate[block as usize] = target;
            }
        }
    }
    s.duplicate = duplicate;
}

struct Code<'a> {
    func: &'a MachFunction<MInst>,
    allocation: &'a Allocation,
    forward: &'a [u32],
    order: &'a [u32],
    position: &'a [u32],
    cold: &'a [bool],
}

fn emit_insts(
    emitter: &mut Emitter,
    code: &Code,
    cur_pos: u32,
    copied: u32,
    insts: (u32, u32),
    next_block: Option<u32>,
    mirrors: &mut Mirrors,
) {
    let allocation = code.allocation;
    let mut edit_cursor = allocation.edits.partition_point(|edit| edit.inst < insts.0);
    for inst in insts.0..insts.1 {
        let edit_first = edit_cursor;
        while edit_cursor < allocation.edits.len() && allocation.edits[edit_cursor].inst == inst {
            edit_cursor += 1;
        }
        let inst_edits = &allocation.edits[edit_first..edit_cursor];
        for edit in inst_edits.iter().filter(|edit| !edit.after) {
            emitter.edit_move(edit.class, edit.from, edit.to, mirrors);
        }
        if inst + 1 == insts.1 && copied != BLOCK_NONE {
            let block = code.func.blocks[copied as usize];
            let next_block = if armed(Canary::X86TailDuplicateFallthrough) {
                code.order.get(code.position[copied as usize] as usize + 1).copied()
            } else {
                next_block
            };
            emit_insts(
                emitter,
                code,
                cur_pos,
                BLOCK_NONE,
                (block.insts_start, block.insts_end),
                next_block,
                mirrors,
            );
            return;
        }
        let mut physical = code.func.insts[inst as usize];
        let pregs = allocation.inst_pregs(inst);
        let mut cursor = 0usize;
        physical.visit(&mut |reg, _| {
            *reg = Reg::Physical(pregs[cursor]);
            cursor += 1;
        });
        assert!(cursor == pregs.len(), "operand order is stable");
        match &mut physical {
            MInst::Jmp { target } => *target = code.forward[*target as usize],
            MInst::Jcc { cond, taken, not_taken } => {
                *taken = code.forward[*taken as usize];
                *not_taken = code.forward[*not_taken as usize];
                if next_block != Some(*taken) && next_block != Some(*not_taken) {
                    let taken_back = code.position[*taken as usize] <= cur_pos;
                    let fall_back = code.position[*not_taken as usize] <= cur_pos;
                    let taken_cold = code.cold[*taken as usize];
                    let fall_cold = code.cold[*not_taken as usize];
                    if (fall_back && !taken_back) || (taken_cold && !fall_cold) {
                        *cond = cond.invert();
                        std::mem::swap(taken, not_taken);
                    }
                }
            }
            _ => {}
        }
        match physical {
            MInst::Copy {
                dst: Reg::Physical(dst_p),
                src: Reg::Physical(src_p),
                ..
            } => {
                if dst_p != src_p && !mirrors.is_alias(dst_p, src_p) {
                    emitter.inst(&physical, next_block);
                    if !armed(Canary::X86MirrorKeepsDefs) {
                        mirrors.record_copy(dst_p, src_p);
                    }
                }
            }
            MInst::FloatZero { dst: Reg::Physical(dst_p) } => {
                if !mirrors.zeroed.contains(dst_p) {
                    emitter.inst(&physical, next_block);
                    if !armed(Canary::X86MirrorKeepsDefs) {
                        mirrors.forget(dst_p);
                        mirrors.zeroed.insert(dst_p);
                    }
                }
            }
            _ => {
                emitter.inst(&physical, next_block);
                mirrors.after_inst(&physical);
            }
        }
        let next_inst = inst + 1;
        let next_is_simple = next_inst < insts.1
            && copied == BLOCK_NONE
            && !matches!(
                code.func.insts[next_inst as usize],
                MInst::Call { .. }
                    | MInst::Jmp { .. }
                    | MInst::Jcc { .. }
                    | MInst::Ret { .. }
                    | MInst::Trap
                    | MInst::JumpTable { .. }
                    | MInst::TlsGetAddr { .. }
            );
        let next_edits = if next_is_simple { allocation.inst_edits(next_inst) } else { &[] };
        for edit in inst_edits.iter().filter(|edit| edit.after) {
            if next_is_simple
                && let (Location::Reg(from_reg), Location::Slot(slot)) = (edit.from, edit.to)
                && !inst_edits.iter().any(|other| other.after && other.from == Location::Slot(slot))
                && next_edits.iter().any(|other| other.after && other.to == Location::Slot(slot))
                && !next_edits.iter().any(|other| {
                    !other.after
                        && (other.from == Location::Slot(slot) && matches!(other.to, Location::Slot(_))
                            || (other.to == Location::Reg(from_reg) && other.from != Location::Slot(slot)))
                })
            {
                mirrors.forget_slot(slot);
                mirrors.set(from_reg, slot);
                continue;
            }
            emitter.edit_move(edit.class, edit.from, edit.to, mirrors);
        }
    }
}

const BLOCK_NONE: u32 = u32::MAX;
const LOOP_ALIGN_BYTES: u32 = 16;

fn compute_machine_loops(func: &MachFunction<MInst>, forward: &[u32]) -> (Vec<u16>, Vec<u32>) {
    let count = func.blocks.len();
    let mut depth = vec![0u16; count];
    let mut header_of = vec![u32::MAX; count];
    if count <= 1 {
        return (depth, header_of);
    }
    let mut succs: Vec<[u32; 2]> = vec![[u32::MAX; 2]; count];
    let mut succ_len: Vec<u8> = vec![0; count];
    let mut preds: Vec<Vec<u32>> = vec![Vec::new(); count];
    for (index, block) in func.blocks.iter().enumerate() {
        match func.insts[block.insts_end as usize - 1] {
            MInst::Jmp { target } => {
                let t = forward[target as usize];
                succs[index][0] = t;
                succ_len[index] = 1;
                preds[t as usize].push(index as u32);
            }
            MInst::Jcc { taken, not_taken, .. } => {
                let a = forward[not_taken as usize];
                let b = forward[taken as usize];
                succs[index][0] = a;
                succs[index][1] = b;
                succ_len[index] = 2;
                preds[a as usize].push(index as u32);
                if b != a {
                    preds[b as usize].push(index as u32);
                }
            }
            _ => {}
        }
    }
    let mut state = vec![0u8; count];
    let mut stack: Vec<(u32, u8)> = Vec::with_capacity(count);
    let mut backedges: Vec<(u32, u32)> = Vec::new();
    state[0] = 1;
    stack.push((0, 0));
    while let Some((b, idx)) = stack.last_mut() {
        let bi = *b as usize;
        if *idx < succ_len[bi] {
            let next = succs[bi][*idx as usize];
            *idx += 1;
            match state[next as usize] {
                0 => {
                    state[next as usize] = 1;
                    stack.push((next, 0));
                }
                1 => backedges.push((*b, next)),
                _ => {}
            }
        } else {
            state[bi] = 2;
            stack.pop();
        }
    }
    if backedges.is_empty() {
        return (depth, header_of);
    }
    let mut best_size = vec![usize::MAX; count];
    let mut seen = vec![0u32; count];
    let mut bfs: Vec<u32> = Vec::new();
    let mut gen_id = 0u32;
    for (latch, header) in backedges {
        gen_id += 1;
        bfs.clear();
        seen[header as usize] = gen_id;
        if latch != header {
            seen[latch as usize] = gen_id;
            bfs.push(latch);
        }
        let mut cursor = 0;
        while cursor < bfs.len() {
            let cur = bfs[cursor];
            cursor += 1;
            for &pred in &preds[cur as usize] {
                if state[pred as usize] == 2 && seen[pred as usize] != gen_id {
                    seen[pred as usize] = gen_id;
                    bfs.push(pred);
                }
            }
        }
        let size = bfs.len() + 1;
        depth[header as usize] = depth[header as usize].saturating_add(1);
        if size < best_size[header as usize] {
            best_size[header as usize] = size;
            header_of[header as usize] = header;
        }
        for &b in &bfs {
            depth[b as usize] = depth[b as usize].saturating_add(1);
            if size < best_size[b as usize] {
                best_size[b as usize] = size;
                header_of[b as usize] = header;
            }
        }
    }
    (depth, header_of)
}

fn block_order(func: &MachFunction<MInst>, cold_blocks: &[bool], s: &mut EmitScratch) {
    let count = func.blocks.len();
    let forward = std::mem::take(&mut s.forward);
    let mut cold = std::mem::take(&mut s.cold);
    refill(&mut cold, count, false);
    for (index, flag) in cold_blocks.iter().enumerate() {
        if index < count && *flag {
            cold[index] = true;
        }
    }
    let mut targets = std::mem::take(&mut s.targets);
    for block in &func.blocks {
        for inst in block.insts_start..block.insts_end {
            if let MInst::Call { landing_pad, .. } = func.insts[inst as usize]
                && landing_pad != LANDING_PAD_NONE
            {
                cold[landing_pad as usize] = true;
            }
        }
    }
    for (index, block) in func.blocks.iter().enumerate() {
        if matches!(func.insts[block.insts_end as usize - 1], MInst::Trap) {
            cold[index] = true;
        }
    }
    for _ in 0..8 {
        let mut changed = false;
        for index in (1..count).rev() {
            if cold[index] {
                continue;
            }
            let block = func.blocks[index];
            let all_cold = match func.insts[block.insts_end as usize - 1] {
                MInst::Jmp { target } => cold[forward[target as usize] as usize],
                MInst::Jcc { taken, not_taken, .. } => cold[forward[taken as usize] as usize] && cold[forward[not_taken as usize] as usize],
                _ => false,
            };
            if all_cold {
                cold[index] = true;
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
    for index in 1..count {
        if forward[index] != index as u32 {
            cold[index] = true;
        }
    }
    cold[0] = false;
    let (loop_depth, loop_header) = compute_machine_loops(func, &forward);
    let mut loop_heads = std::mem::take(&mut s.loop_heads);
    refill(&mut loop_heads, count, false);
    for &header in &loop_header {
        if header != u32::MAX && !cold[header as usize] {
            loop_heads[header as usize] = true;
        }
    }
    s.loop_heads = loop_heads;
    let mut placed = std::mem::take(&mut s.placed);
    refill(&mut placed, count, false);
    let mut order = std::mem::take(&mut s.order);
    order.clear();
    let mut seed = 0usize;
    let mut cold_pass = false;
    let mut last_header = u32::MAX;
    while order.len() < count {
        let mut chosen: Option<u32> = None;
        if !cold_pass && last_header != u32::MAX {
            for candidate in 0..count {
                if !placed[candidate] && !cold[candidate] && loop_header[candidate] == last_header {
                    chosen = Some(candidate as u32);
                    break;
                }
            }
        }
        let mut current = match chosen {
            Some(block) => block,
            None => {
                while seed < count && (placed[seed] || cold[seed] != cold_pass) {
                    seed += 1;
                }
                if seed == count {
                    assert!(!cold_pass, "every block is placed");
                    cold_pass = true;
                    last_header = u32::MAX;
                    seed = 0;
                    continue;
                }
                seed as u32
            }
        };
        loop {
            placed[current as usize] = true;
            order.push(current);
            last_header = loop_header[current as usize];
            let block = func.blocks[current as usize];
            targets.clear();
            match func.insts[block.insts_end as usize - 1] {
                MInst::Jmp { target } => targets.push(forward[target as usize]),
                MInst::Jcc { taken, not_taken, .. } => {
                    let a = forward[not_taken as usize];
                    let b = forward[taken as usize];
                    let cur_hdr = loop_header[current as usize];
                    let score_a = (loop_depth[a as usize], loop_header[a as usize] == cur_hdr);
                    let score_b = (loop_depth[b as usize], loop_header[b as usize] == cur_hdr);
                    if score_b > score_a {
                        targets.push(b);
                        targets.push(a);
                    } else {
                        targets.push(a);
                        targets.push(b);
                    }
                }
                _ => {}
            }
            let Some(&next) = targets
                .iter()
                .find(|target| !placed[**target as usize] && cold[**target as usize] == cold_pass)
            else {
                break;
            };
            current = next;
        }
    }
    s.forward = forward;
    s.cold = cold;
    s.targets = targets;
    s.placed = placed;
    s.order = order;
}

#[derive(Clone, Debug, Default)]
pub struct Frame {
    pub saved: Vec<Gpr>,
    pub slot_offsets: Vec<u32>,
    pub spill_slots: u32,
    pub spill_offsets: Vec<u32>,
    pub align_max: u32,
    pub frame_bytes: u32,
    pub frame_pointer: bool,
}

impl Frame {
    pub fn layout(
        slots: &[(u32, u32)],
        spill_slots: u32,
        edits: &[nanorust_codegen::Edit],
        outgoing_bytes: u32,
        outgoing_align: u32,
        used: PRegSet,
        leaf: bool,
    ) -> Option<Frame> {
        let saved: Vec<Gpr> = CALLEE_SAVED
            .iter()
            .copied()
            .filter(|gpr| used.contains(crate::minst::gpr_preg(*gpr)))
            .collect();
        let saved_bytes = 8 * saved.len() as u64;
        let mut wide_slot = vec![false; spill_slots as usize];
        for edit in edits {
            if edit.class == RegClass::Float {
                if let Location::Slot(slot) = edit.from
                    && (slot as usize) < wide_slot.len()
                {
                    wide_slot[slot as usize] = true;
                }
                if let Location::Slot(slot) = edit.to
                    && (slot as usize) < wide_slot.len()
                {
                    wide_slot[slot as usize] = true;
                }
            }
        }
        let mut cursor = u64::from(outgoing_bytes);
        let mut spill_offsets = vec![0u32; spill_slots as usize];
        for (slot, &wide) in wide_slot.iter().enumerate() {
            if wide {
                cursor = cursor.next_multiple_of(u64::from(SPILL_SLOT_BYTES));
                spill_offsets[slot] = cursor as u32;
                cursor += u64::from(SPILL_SLOT_BYTES);
            }
        }
        for (slot, &wide) in wide_slot.iter().enumerate() {
            if !wide {
                cursor = cursor.next_multiple_of(8);
                spill_offsets[slot] = cursor as u32;
                cursor += 8;
            }
        }
        if cursor > u64::from(FRAME_BYTES_MAX) {
            return None;
        }
        let mut align_max = STACK_ALIGN_BYTES.max(outgoing_align);
        let mut slot_offsets = Vec::with_capacity(slots.len());
        for &(size, align) in slots {
            assert!(align.is_power_of_two());
            align_max = align_max.max(align);
            cursor = cursor.next_multiple_of(u64::from(align.max(1)));
            slot_offsets.push(cursor as u32);
            cursor += u64::from(size);
            if cursor > u64::from(FRAME_BYTES_MAX) {
                return None;
            }
        }
        let frame_pointer = align_max > STACK_ALIGN_BYTES;
        assert!(
            !frame_pointer || !saved.contains(&Gpr::Rbp) || nanorust_sim_core::armed(Canary::X86RbpUnderFramePointer),
            "rbp is allocated only without a frame pointer"
        );
        let frame_bytes = if frame_pointer {
            (cursor + saved_bytes).next_multiple_of(u64::from(STACK_ALIGN_BYTES)) - saved_bytes
        } else if leaf && cursor == 0 {
            0
        } else {
            (cursor + saved_bytes + RETURN_ADDRESS_BYTES).next_multiple_of(u64::from(STACK_ALIGN_BYTES))
                - saved_bytes
                - RETURN_ADDRESS_BYTES
        };
        if frame_bytes + saved_bytes > u64::from(FRAME_BYTES_MAX) {
            return None;
        }
        Some(Frame {
            saved,
            slot_offsets,
            spill_slots,
            spill_offsets,
            align_max,
            frame_bytes: frame_bytes as u32,
            frame_pointer,
        })
    }

    fn saved_bytes(&self) -> u32 {
        8 * self.saved.len() as u32
    }

    pub fn spill_mem(&self, slot: u32) -> Mem {
        self.spill_mem_at(slot, 0)
    }

    pub fn spill_mem_at(&self, slot: u32, offset: u32) -> Mem {
        assert!(slot < self.spill_slots);
        assert!(offset < SPILL_SLOT_BYTES);
        Mem::base(Gpr::Rsp, (self.spill_offsets[slot as usize] + offset) as i32)
    }

    pub fn slot_mem(&self, slot: u32, offset: i32) -> Mem {
        let base = self.slot_offsets[slot as usize] as i32;
        Mem::base(Gpr::Rsp, base + offset)
    }
}

fn gpr(reg: Reg) -> Gpr {
    let preg = reg.as_physical().expect("allocated register");
    assert!(preg.class() == RegClass::Int);
    Gpr::from_number(preg.hardware())
}

fn xmm(reg: Reg) -> Xmm {
    let preg = reg.as_physical().expect("allocated register");
    assert!(preg.class() == RegClass::Float);
    Xmm::new(preg.hardware())
}

fn preg_gpr(preg: PReg) -> Gpr {
    assert!(preg.class() == RegClass::Int);
    Gpr::from_number(preg.hardware())
}

fn preg_xmm(preg: PReg) -> Xmm {
    assert!(preg.class() == RegClass::Float);
    Xmm::new(preg.hardware())
}

pub struct Emitter<'a> {
    pub blocks: u32,
    pub tables: u32,
    pub encoder: &'a mut Encoder,
    pub frame: &'a Frame,
    pub calls: &'a mut Vec<(u32, u32, u32)>,
    pub stencil: bool,
}

impl Emitter<'_> {
    fn mem(&self, amode: &Amode) -> Mem {
        match *amode {
            Amode::Base { base, index, disp } => Mem::Base {
                base: gpr(base),
                index: index.map(|(index, scale)| (gpr(index), scale)),
                disp,
            },
            Amode::Slot { slot, offset } => self.frame.slot_mem(slot, offset),
            Amode::SlotIndexed {
                slot,
                offset,
                index,
                scale,
            } => {
                let Mem::Base { base, disp, .. } = self.frame.slot_mem(slot, offset) else {
                    unreachable!("slots are rsp-relative");
                };
                Mem::Base {
                    base,
                    index: Some((gpr(index), scale)),
                    disp,
                }
            }
            Amode::Incoming { offset } => {
                if self.frame.frame_pointer {
                    Mem::base(Gpr::Rbp, 16 + offset)
                } else {
                    let saved = if armed(Canary::X86FramelessIncoming) {
                        0
                    } else {
                        self.frame.saved_bytes()
                    };
                    let above = self.frame.frame_bytes + saved + RETURN_ADDRESS_BYTES as u32;
                    Mem::base(Gpr::Rsp, above as i32 + offset)
                }
            }
            Amode::Outgoing { offset } => Mem::base(Gpr::Rsp, offset),
            Amode::Symbol { symbol, addend, access } => Mem::Symbol { symbol, addend, access },
            Amode::Label { label, addend } if label.0 >= crate::lower_inst::VECTOR_CONSTANT_LABEL_BASE => Mem::Label {
                label: Label(self.blocks + self.tables + label.0 - crate::lower_inst::VECTOR_CONSTANT_LABEL_BASE),
                addend,
            },
            Amode::Label { label, addend } => {
                assert!(
                    label.0 >= crate::lower_inst::BLOCK_LABEL_TABLE_BASE,
                    "only jump tables and vector constants are addressed by label"
                );
                Mem::Label {
                    label: Label(self.blocks + label.0 - crate::lower_inst::BLOCK_LABEL_TABLE_BASE),
                    addend,
                }
            }
        }
    }

    fn put(&mut self, inst: Inst) {
        self.encoder.emit(&inst);
    }

    pub fn prologue(&mut self, cfi: &mut Vec<(u32, Cfi)>) {
        if !self.frame.frame_pointer {
            for index in 0..self.frame.saved.len() {
                let src = self.frame.saved[index];
                self.put(Inst::Push { src });
                let pushed = 8 * (index as i64 + 1);
                cfi.push((self.encoder.offset(), Cfi::DefCfaOffset(8 + pushed)));
                cfi.push((
                    self.encoder.offset(),
                    Cfi::Offset {
                        register: dwarf_register(src),
                        cfa_offset: -8 - pushed,
                    },
                ));
            }
            if self.frame.frame_bytes > 0 {
                self.put(Inst::AluRI {
                    op: AluOp::Sub,
                    width: Width::W64,
                    dst: Gpr::Rsp,
                    imm: self.frame.frame_bytes as i32,
                });
                let total = 8 + i64::from(self.frame.saved_bytes()) + i64::from(self.frame.frame_bytes);
                cfi.push((self.encoder.offset(), Cfi::DefCfaOffset(total)));
            }
            return;
        }
        self.put(Inst::Push { src: Gpr::Rbp });
        cfi.push((self.encoder.offset(), Cfi::DefCfaOffset(16)));
        cfi.push((
            self.encoder.offset(),
            Cfi::Offset {
                register: X86_64_RBP,
                cfa_offset: -16,
            },
        ));
        self.put(Inst::MovRR {
            width: Width::W64,
            dst: Gpr::Rbp,
            src: Gpr::Rsp,
        });
        cfi.push((self.encoder.offset(), Cfi::DefCfaRegister(X86_64_RBP)));
        for index in 0..self.frame.saved.len() {
            let src = self.frame.saved[index];
            self.put(Inst::Push { src });
            let cfa_offset = -16 - 8 * (index as i64 + 1);
            cfi.push((
                self.encoder.offset(),
                Cfi::Offset {
                    register: dwarf_register(src),
                    cfa_offset,
                },
            ));
        }
        if self.frame.frame_bytes > 0 {
            self.put(Inst::AluRI {
                op: AluOp::Sub,
                width: Width::W64,
                dst: Gpr::Rsp,
                imm: self.frame.frame_bytes as i32,
            });
        }
        if self.frame.align_max > STACK_ALIGN_BYTES && !nanorust_sim_core::armed(nanorust_sim_core::Canary::X86FrameRealign) {
            self.put(Inst::AluRI {
                op: AluOp::And,
                width: Width::W64,
                dst: Gpr::Rsp,
                imm: -(self.frame.align_max as i32),
            });
        }
    }

    pub fn epilogue(&mut self) {
        if !self.frame.frame_pointer {
            if self.frame.frame_bytes > 0 {
                self.put(Inst::AluRI {
                    op: AluOp::Add,
                    width: Width::W64,
                    dst: Gpr::Rsp,
                    imm: self.frame.frame_bytes as i32,
                });
            }
            for index in (0..self.frame.saved.len()).rev() {
                let dst = self.frame.saved[index];
                self.put(Inst::Pop { dst });
            }
            self.put(Inst::Ret);
            return;
        }
        if self.frame.saved.is_empty() {
            self.put(Inst::MovRR {
                width: Width::W64,
                dst: Gpr::Rsp,
                src: Gpr::Rbp,
            });
        } else {
            let disp = -(self.frame.saved_bytes() as i32);
            self.put(Inst::Lea {
                width: Width::W64,
                dst: Gpr::Rsp,
                src: Mem::base(Gpr::Rbp, disp),
            });
            for index in (0..self.frame.saved.len()).rev() {
                let dst = self.frame.saved[index];
                self.put(Inst::Pop { dst });
            }
        }
        self.put(Inst::Pop { dst: Gpr::Rbp });
        self.put(Inst::Ret);
    }

    pub fn edit_move(&mut self, class: RegClass, from: Location, to: Location, mirrors: &mut Mirrors) {
        match (from, to) {
            (Location::Slot(slot), Location::Reg(to_reg)) => {
                if mirrors.slot_of(to_reg) == slot {
                    return;
                }
                let holder = mirrors.holder(slot, class);
                match holder {
                    Some(held) => self.location_move(class, Location::Reg(held), to),
                    None => self.location_move(class, from, to),
                }
                mirrors.forget(to_reg);
                mirrors.set(to_reg, slot);
                if let Some(held) = holder {
                    mirrors.set_alias(to_reg, held);
                }
            }
            (Location::Reg(from_reg), Location::Slot(slot)) => {
                if mirrors.slot_of(from_reg) == slot {
                    return;
                }
                self.location_move(class, from, to);
                mirrors.forget_slot(slot);
                mirrors.set(from_reg, slot);
            }
            (Location::Reg(from_reg), Location::Reg(to_reg)) => {
                if from_reg == to_reg || mirrors.is_alias(to_reg, from_reg) {
                    return;
                }
                self.location_move(class, from, to);
                mirrors.record_copy(to_reg, from_reg);
            }
            (Location::Slot(_), Location::Slot(slot)) => {
                self.location_move(class, from, to);
                mirrors.forget_slot(slot);
            }
        }
    }

    pub fn location_move(&mut self, class: RegClass, from: Location, to: Location) {
        match (from, to) {
            (Location::Reg(from), Location::Reg(to)) => match class {
                RegClass::Int => self.put(Inst::MovRR {
                    width: Width::W64,
                    dst: preg_gpr(to),
                    src: preg_gpr(from),
                }),
                RegClass::Float => self.put(Inst::MovapsRR {
                    dst: preg_xmm(to),
                    src: preg_xmm(from),
                }),
            },
            (Location::Slot(slot), Location::Reg(to)) => {
                let src = self.frame.spill_mem(slot);
                match class {
                    RegClass::Int => self.put(Inst::Load {
                        width: Width::W64,
                        dst: preg_gpr(to),
                        src,
                    }),
                    RegClass::Float => self.put(Inst::LoadVector { dst: preg_xmm(to), src }),
                }
            }
            (Location::Reg(from), Location::Slot(slot)) => {
                let dst = self.frame.spill_mem(slot);
                match class {
                    RegClass::Int => self.put(Inst::Store {
                        width: Width::W64,
                        dst,
                        src: preg_gpr(from),
                    }),
                    RegClass::Float => self.put(Inst::StoreVector { dst, src: preg_xmm(from) }),
                }
            }
            (Location::Slot(from), Location::Slot(to)) => {
                let words = if class == RegClass::Float { 2 } else { 1 };
                for word in 0..words {
                    let src = self.frame.spill_mem_at(from, 8 * word);
                    let dst = self.frame.spill_mem_at(to, 8 * word);
                    self.put(Inst::PushM { src });
                    self.put(Inst::PopM { dst });
                }
            }
        }
    }

    pub fn inst(&mut self, inst: &MInst, next_block: Option<u32>) {
        match *inst {
            MInst::Alu { op, width, dst, src } => self.put(Inst::AluRR {
                op,
                width,
                dst: gpr(dst),
                src: gpr(src),
            }),
            MInst::AluImm { op, width, dst, imm } => self.put(Inst::AluRI {
                op,
                width,
                dst: gpr(dst),
                imm,
            }),
            MInst::AluMem { op, width, dst, src } => {
                let src = self.mem(&src);
                self.put(Inst::AluRM {
                    op,
                    width,
                    dst: gpr(dst),
                    src,
                });
            }
            MInst::CmpMemImm { width, dst, imm } => {
                let dst = self.mem(&dst);
                self.put(Inst::AluMI {
                    op: AluOp::Cmp,
                    width,
                    dst,
                    imm,
                });
            }
            MInst::Test { width, left, right } => self.put(Inst::TestRR {
                width,
                dst: gpr(left),
                src: gpr(right),
            }),
            MInst::TestImm { width, left, imm } => self.put(Inst::TestRI {
                width,
                dst: gpr(left),
                imm,
            }),
            MInst::Copy { class, dst, src } => {
                if dst != src {
                    match class {
                        RegClass::Int => self.put(Inst::MovRR {
                            width: Width::W64,
                            dst: gpr(dst),
                            src: gpr(src),
                        }),
                        RegClass::Float => self.put(Inst::MovapsRR {
                            dst: xmm(dst),
                            src: xmm(src),
                        }),
                    }
                }
            }
            MInst::MovImm { width, dst, imm } => {
                if imm == 0 {
                    self.put(Inst::AluRR {
                        op: AluOp::Xor,
                        width: Width::W32,
                        dst: gpr(dst),
                        src: gpr(dst),
                    });
                } else {
                    let width = if width == Width::W64 { Width::W64 } else { Width::W32 };
                    let imm = if width == Width::W32 { imm as u32 as i64 } else { imm };
                    self.put(Inst::MovRI { width, dst: gpr(dst), imm });
                }
            }
            MInst::Load { width, extend, dst, src } => {
                let src = self.mem(&src);
                let dst = gpr(dst);
                let inst = match (width, extend) {
                    (Width::W64, _) => Inst::Load { width, dst, src },
                    (Width::W32, Extend::Sign) => Inst::MovsxRM {
                        from: ExtendFrom::W32,
                        to: Width::W64,
                        dst,
                        src,
                    },
                    (Width::W32, _) => Inst::Load { width, dst, src },
                    (Width::W16, Extend::Sign) => Inst::MovsxRM {
                        from: ExtendFrom::W16,
                        to: Width::W64,
                        dst,
                        src,
                    },
                    (Width::W16, _) => Inst::MovzxRM {
                        from: ExtendFrom::W16,
                        to: Width::W32,
                        dst,
                        src,
                    },
                    (Width::W8, Extend::Sign) => Inst::MovsxRM {
                        from: ExtendFrom::W8,
                        to: Width::W64,
                        dst,
                        src,
                    },
                    (Width::W8, _) => Inst::MovzxRM {
                        from: ExtendFrom::W8,
                        to: Width::W32,
                        dst,
                        src,
                    },
                };
                self.put(inst);
            }
            MInst::Store { width, src, dst } => {
                let dst = self.mem(&dst);
                self.put(Inst::Store { width, dst, src: gpr(src) });
            }
            MInst::StoreImm { width, imm, dst } => {
                let dst = self.mem(&dst);
                self.put(Inst::StoreI { width, dst, imm });
            }
            MInst::Extend {
                signed,
                from,
                to,
                dst,
                src,
            } => self.extend(signed, from, to, gpr(dst), gpr(src)),
            MInst::Lea { dst, src } => {
                let src = self.mem(&src);
                self.put(Inst::Lea {
                    width: Width::W64,
                    dst: gpr(dst),
                    src,
                });
            }
            MInst::Shift { op, width, dst, amount } => self.put(Inst::ShiftRI {
                op,
                width,
                dst: gpr(dst),
                amount,
            }),
            MInst::ShiftCl { op, width, dst } => self.put(Inst::ShiftRCl { op, width, dst: gpr(dst) }),
            MInst::DoubleShift {
                op,
                width,
                dst,
                src,
                amount,
            } => self.put(Inst::DoubleShiftRI {
                op,
                width,
                dst: gpr(dst),
                src: gpr(src),
                amount,
            }),
            MInst::DoubleShiftCl { op, width, dst, src } => self.put(Inst::DoubleShiftRCl {
                op,
                width,
                dst: gpr(dst),
                src: gpr(src),
            }),
            MInst::Unary { op, width, dst } | MInst::MulDiv { op, width, src: dst } => self.put(Inst::Unary { op, width, dst: gpr(dst) }),
            MInst::Imul { width, dst, src } => self.put(Inst::ImulRR {
                width,
                dst: gpr(dst),
                src: gpr(src),
            }),
            MInst::ImulImm { width, dst, src, imm } => self.put(Inst::ImulRRI {
                width,
                dst: gpr(dst),
                src: gpr(src),
                imm,
            }),
            MInst::SignExtendAccumulator { width } => self.put(Inst::SignExtendAccumulator { width }),
            MInst::Setcc { cond, dst } => self.put(Inst::Setcc { cond, dst: gpr(dst) }),
            MInst::Cmov { cond, width, dst, src } => self.put(Inst::CmovRR {
                cond,
                width,
                dst: gpr(dst),
                src: gpr(src),
            }),
            MInst::BitScan { op, width, dst, src } => self.put(Inst::BitCount {
                op,
                width,
                dst: gpr(dst),
                src: gpr(src),
            }),
            MInst::Bswap { width, dst } => self.put(Inst::Bswap { width, dst: gpr(dst) }),
            MInst::Xchg { width, src, dst } => {
                let dst = self.mem(&dst);
                self.put(Inst::XchgMR { width, dst, src: gpr(src) });
            }
            MInst::LockXadd { width, src, dst } => {
                let dst = self.mem(&dst);
                self.put(Inst::LockXadd { width, dst, src: gpr(src) });
            }
            MInst::LockCmpxchg { width, src, dst } => {
                let dst = self.mem(&dst);
                self.put(Inst::LockCmpxchg { width, dst, src: gpr(src) });
            }
            MInst::LockAlu { op, width, src, dst } => {
                let dst = self.mem(&dst);
                self.put(Inst::LockAluMR {
                    op,
                    width,
                    dst,
                    src: gpr(src),
                });
            }
            MInst::Mfence => self.put(Inst::Mfence),
            MInst::Jmp { target } => {
                if next_block != Some(target) {
                    self.put(Inst::Jmp { target: Label(target) });
                }
            }
            MInst::Jcc { cond, taken, not_taken } => {
                if next_block == Some(taken) {
                    self.put(Inst::Jcc {
                        cond: cond.invert(),
                        target: Label(not_taken),
                    });
                } else {
                    self.put(Inst::Jcc {
                        cond,
                        target: Label(taken),
                    });
                    if next_block != Some(not_taken) {
                        self.put(Inst::Jmp { target: Label(not_taken) });
                    }
                }
            }
            MInst::Call { target, landing_pad, .. } => {
                let start = self.encoder.offset();
                match target {
                    CallTarget::Symbol(symbol) => self.put(Inst::Call { target: symbol }),
                    CallTarget::Reg(reg) => self.put(Inst::CallR { target: gpr(reg) }),
                }
                let end = self.encoder.offset();
                self.calls.push((start, end, landing_pad));
            }
            MInst::Ret { .. } => {
                if !self.stencil {
                    self.epilogue();
                }
            }
            MInst::Trap => self.put(Inst::Ud2),
            _ => self.float_inst(inst),
        }
    }

    fn float_inst(&mut self, inst: &MInst) {
        match *inst {
            MInst::Sse { op, precision, dst, src } => self.put(Inst::SseRR {
                op,
                precision,
                dst: xmm(dst),
                src: xmm(src),
            }),
            MInst::FloatLoad { precision, dst, src } => {
                let src = self.mem(&src);
                self.put(Inst::LoadScalar {
                    precision,
                    dst: xmm(dst),
                    src,
                });
            }
            MInst::FloatStore { precision, src, dst } => {
                let dst = self.mem(&dst);
                self.put(Inst::StoreScalar {
                    precision,
                    dst,
                    src: xmm(src),
                });
            }
            MInst::MovToXmm { width, dst, src } => self.put(Inst::MovToXmm {
                width,
                dst: xmm(dst),
                src: gpr(src),
            }),
            MInst::MovFromXmm { width, dst, src } => self.put(Inst::MovFromXmm {
                width,
                dst: gpr(dst),
                src: xmm(src),
            }),
            MInst::Ucomi { precision, left, right } => self.put(Inst::Ucomi {
                precision,
                left: xmm(left),
                right: xmm(right),
            }),
            MInst::CvtIntToFloat {
                width,
                precision,
                dst,
                src,
            } => {
                self.put(Inst::Logic {
                    op: LogicOp::Xor,
                    precision: Precision::F32,
                    dst: xmm(dst),
                    src: xmm(dst),
                });
                self.put(Inst::CvtIntToFloat {
                    width,
                    precision,
                    dst: xmm(dst),
                    src: gpr(src),
                });
            }
            MInst::CvtFloatToInt {
                width,
                precision,
                dst,
                src,
            } => self.put(Inst::CvtFloatToInt {
                width,
                precision,
                dst: gpr(dst),
                src: xmm(src),
            }),
            MInst::CvtFloatToFloat { from, dst, src } => self.put(Inst::CvtFloatToFloat {
                from,
                dst: xmm(dst),
                src: xmm(src),
            }),
            MInst::Logic { op, precision, dst, src } => self.put(Inst::Logic {
                op,
                precision,
                dst: xmm(dst),
                src: xmm(src),
            }),
            MInst::CmpScalar {
                predicate,
                precision,
                dst,
                src,
            } => self.put(Inst::CmpScalar {
                predicate,
                precision,
                dst: xmm(dst),
                src: xmm(src),
            }),
            MInst::RepMovsb => self.put(Inst::RepMovsb),
            MInst::RepStosb => self.put(Inst::RepStosb),
            MInst::Std => self.put(Inst::Std),
            MInst::Packed { op, dst, src } => self.put(Inst::Packed {
                op,
                dst: xmm(dst),
                src: xmm(src),
            }),
            MInst::PackedImm { op, dst, src, imm } => self.put(Inst::PackedImm {
                op,
                dst: xmm(dst),
                src: xmm(src),
                imm,
            }),
            MInst::PackedShiftImm { op, dst, imm } => self.put(Inst::PackedShiftImm { op, dst: xmm(dst), imm }),
            MInst::Pextrw { dst, src, imm } => self.put(Inst::Pextrw {
                dst: gpr(dst),
                src: xmm(src),
                imm,
            }),
            MInst::Pinsrw { dst, src, imm } => self.put(Inst::Pinsrw {
                dst: xmm(dst),
                src: gpr(src),
                imm,
            }),
            MInst::Movmsk { op, dst, src } => self.put(Inst::Movmsk {
                op,
                dst: gpr(dst),
                src: xmm(src),
            }),
            MInst::Crc32 { width, dst, src } => self.put(Inst::Crc32 {
                width,
                dst: gpr(dst),
                src: gpr(src),
            }),
            MInst::VectorLoad { dst, src } => {
                let src = self.mem(&src);
                self.put(Inst::LoadVector { dst: xmm(dst), src });
            }
            MInst::VectorStore { src, dst } => {
                let dst = self.mem(&dst);
                self.put(Inst::StoreVector { dst, src: xmm(src) });
            }
            MInst::LockCmpxchg16b { dst } => {
                let dst = self.mem(&dst);
                self.put(Inst::LockCmpxchg16b { dst });
            }
            MInst::JumpTable { target, .. } => self.put(Inst::JmpR { target: gpr(target) }),
            MInst::Punpcklqdq { dst, src } => self.put(Inst::Punpcklqdq {
                dst: xmm(dst),
                src: xmm(src),
            }),
            MInst::Movhlps { dst, src } => self.put(Inst::Movhlps {
                dst: xmm(dst),
                src: xmm(src),
            }),
            MInst::TlsGetAddr { symbol, get_addr, .. } => self.put(Inst::TlsGd { symbol, get_addr }),
            MInst::FloatZero { dst } => self.put(Inst::Logic {
                op: LogicOp::Xor,
                precision: Precision::F32,
                dst: xmm(dst),
                src: xmm(dst),
            }),
            MInst::Cld => self.put(Inst::Cld),
            _ => unreachable!("integer instructions are emitted by inst"),
        }
    }

    fn extend(&mut self, signed: bool, from: Width, to: Width, dst: Gpr, src: Gpr) {
        assert!(from < to);
        let inst = match (signed, from) {
            (false, Width::W32) => Inst::MovRR {
                width: Width::W32,
                dst,
                src,
            },
            (false, Width::W8) => Inst::MovzxRR {
                from: ExtendFrom::W8,
                to: Width::W32,
                dst,
                src,
            },
            (false, Width::W16) => Inst::MovzxRR {
                from: ExtendFrom::W16,
                to: Width::W32,
                dst,
                src,
            },
            (true, Width::W8) => Inst::MovsxRR {
                from: ExtendFrom::W8,
                to: to.max(Width::W32),
                dst,
                src,
            },
            (true, Width::W16) => Inst::MovsxRR {
                from: ExtendFrom::W16,
                to: to.max(Width::W32),
                dst,
                src,
            },
            (true, Width::W32) => Inst::MovsxRR {
                from: ExtendFrom::W32,
                to: Width::W64,
                dst,
                src,
            },
            (_, Width::W64) => unreachable!("nothing extends from 64 bits"),
        };
        self.put(inst);
    }
}

pub fn dwarf_register(gpr: Gpr) -> u16 {
    const NUMBERS: [u16; 16] = [0, 2, 1, 3, 7, 6, 4, 5, 8, 9, 10, 11, 12, 13, 14, 15];
    NUMBERS[gpr.number() as usize]
}

fn forwarding_targets(func: &MachFunction<MInst>, allocation: &Allocation, s: &mut EmitScratch) {
    let count = func.blocks.len();
    let mut direct = std::mem::take(&mut s.direct);
    direct.clear();
    direct.extend(0..count as u32);
    for (index, block) in func.blocks.iter().enumerate() {
        if block.insts_end <= block.insts_start {
            continue;
        }
        let last = block.insts_end - 1;
        let MInst::Jmp { target } = func.insts[last as usize] else {
            continue;
        };
        if target as usize == index {
            continue;
        }
        let mut empty = allocation.inst_edits(last).iter().all(|edit| edit.from == edit.to);
        if empty {
            for inst in block.insts_start..last {
                if !allocation.inst_edits(inst).iter().all(|edit| edit.from == edit.to) {
                    empty = false;
                    break;
                }
                match func.insts[inst as usize] {
                    MInst::Copy { .. } => {
                        let pregs = allocation.inst_pregs(inst);
                        if pregs[0] != pregs[1] {
                            empty = false;
                            break;
                        }
                    }
                    _ => {
                        empty = false;
                        break;
                    }
                }
            }
        }
        if empty {
            direct[index] = target;
        }
    }
    let mut resolved = std::mem::take(&mut s.forward);
    resolved.clear();
    resolved.extend_from_slice(&direct);
    for (index, slot) in resolved.iter_mut().enumerate() {
        let mut target = index as u32;
        for _ in 0..FORWARDING_STEPS_MAX {
            let next = direct[target as usize];
            if next == target {
                break;
            }
            target = next;
        }
        *slot = target;
    }
    s.direct = direct;
    s.forward = resolved;
}

pub fn emit_function(
    lowered: &crate::lower::LoweredFunction,
    allocation: &Allocation,
    frame: &Frame,
    encoder: &mut Encoder,
    cfi: &mut Vec<(u32, Cfi)>,
    scratch: &mut EmitScratch,
) {
    let func = &lowered.func;
    let tables = &lowered.tables;
    let constants = &lowered.constants;
    encoder.labels_reserve(func.blocks.len() as u32 + tables.len() as u32 + constants.len() as u32);
    let mut calls = std::mem::take(&mut scratch.calls);
    calls.clear();
    let mut emitter = Emitter {
        stencil: scratch.stencil,
        blocks: func.blocks.len() as u32,
        tables: tables.len() as u32,
        encoder,
        frame,
        calls: &mut calls,
    };
    if !scratch.stencil {
        emitter.prologue(cfi);
    }
    forwarding_targets(func, allocation, scratch);
    block_order(func, &lowered.cold_blocks, scratch);
    refill(&mut scratch.position, func.blocks.len(), 0);
    for at in 0..scratch.order.len() {
        let block = scratch.order[at];
        scratch.position[block as usize] = at as u32;
    }
    tail_duplicates(func, allocation, scratch);
    inherited_states(func, tables, scratch);
    let forward = std::mem::take(&mut scratch.forward);
    let order = std::mem::take(&mut scratch.order);
    let inherit = std::mem::take(&mut scratch.inherit);
    let mut heirs = std::mem::take(&mut scratch.heirs);
    let mut saved = std::mem::take(&mut scratch.saved);
    saved.clear();
    let duplicate = std::mem::take(&mut scratch.duplicate);
    let position = std::mem::take(&mut scratch.position);
    let code = Code {
        func,
        allocation,
        forward: &forward,
        order: &order,
        position: &position,
        cold: &scratch.cold,
    };
    let mut mirrors = Mirrors::new();
    for (at, &block_index) in order.iter().enumerate() {
        let block_index = block_index as usize;
        let block = &func.blocks[block_index];
        if at > 0 && !scratch.stencil && scratch.loop_heads[block_index] {
            emitter.encoder.align_code(LOOP_ALIGN_BYTES);
        }
        emitter.encoder.bind(Label(block_index as u32));
        mirrors.clear();
        let pred = inherit[block_index];
        if pred != BLOCK_NONE {
            let position = saved
                .iter()
                .position(|(owner, _)| *owner == pred)
                .expect("a single predecessor is emitted first");
            mirrors = saved[position].1;
            heirs[pred as usize] -= 1;
            if heirs[pred as usize] == 0 {
                saved.swap_remove(position);
            }
        }
        let next_block = if armed(Canary::X86LayoutFallthrough) {
            Some(block_index as u32 + 1).filter(|next| (*next as usize) < func.blocks.len())
        } else {
            order.get(at + 1).copied()
        };
        emit_insts(
            &mut emitter,
            &code,
            at as u32,
            duplicate[block_index],
            (block.insts_start, block.insts_end),
            next_block,
            &mut mirrors,
        );
        if heirs[block_index] > 0 {
            saved.push((block_index as u32, mirrors));
        }
    }
    assert!(order.len() == func.blocks.len(), "every block is emitted");
    for (index, table) in tables.iter().enumerate() {
        emitter.encoder.pad_to(JUMP_TABLE_ALIGN_BYTES);
        let base = emitter.encoder.offset();
        emitter.encoder.bind(Label(func.blocks.len() as u32 + index as u32));
        for target in table {
            emitter.encoder.put_label_delta(Label(*target), base);
        }
    }
    if !constants.is_empty() {
        emitter.encoder.pad_to(VECTOR_CONSTANT_ALIGN_BYTES);
    }
    for (index, constant) in constants.iter().enumerate() {
        emitter
            .encoder
            .bind(Label(func.blocks.len() as u32 + tables.len() as u32 + index as u32));
        let constant = if armed(Canary::X86VectorConstantHalves) {
            constant & u128::from(u64::MAX)
        } else {
            *constant
        };
        emitter.encoder.put_data(&constant.to_le_bytes());
    }
    scratch.forward = forward;
    scratch.order = order;
    scratch.inherit = inherit;
    scratch.heirs = heirs;
    scratch.saved = saved;
    scratch.duplicate = duplicate;
    scratch.position = position;
    scratch.calls = calls;
}
