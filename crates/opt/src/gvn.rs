use crate::alias::{Loc, Memory, borrow_memory, is_readonly_call, root_of};
use crate::cfg::Cfg;
use crate::util::{borrow_repl, can_trap, iconst_of, is_pure, remove_unreachable, set_call};
use nanorust_ir::{BinaryOp, Block, Body, CastOp, Inst, InstData, MemFlags, Module, Type, Value, ValueDef};
use nanorust_sim_core::{Canary, armed};
use std::cell::RefCell;
use std::hash::BuildHasher;

pub const AVAILABLE_MAX: usize = 256;
const PHI_PROMOTE_MAX: usize = 24;
const MEMSET_AVAIL_MAX: usize = 16;
const MERGE_PREDS_MAX: usize = 8;
const REGION_BLOCKS_MAX: usize = 96;
const EMPTY_RANGE: u32 = u32::MAX;

fn append_edge_arg(body: &mut Body, pred: Block, target: Block, arg: Value) {
    let term = body.terminator(pred).expect("pred terminator");
    let mut found = None;
    crate::cfg::for_each_successor(body, term, |call| {
        if body.block_call(call).block == target {
            found = Some(call);
        }
    });
    let call = found.expect("edge to target");
    let mut args = body.block_call_args(call).to_vec();
    args.push(arg);
    set_call(body, call, target, &args);
}

fn value_def_block(body: &Body, inst_block: &[u32], value: Value) -> Option<Block> {
    match body.values[value.index()].def {
        ValueDef::Param(block, _) => Some(block),
        ValueDef::Result(inst, _) => {
            let b = inst_block.get(inst.index()).copied().unwrap_or(u32::MAX);
            if b == u32::MAX { None } else { Some(Block(b)) }
        }
        _ => None,
    }
}

fn find_avail(list: &[Avail], loc: Loc, ty: Type) -> Option<Value> {
    list.iter()
        .rev()
        .find(|entry| entry.ty == ty && entry.loc.root == loc.root && entry.loc.offset == loc.offset)
        .map(|entry| entry.value)
}

fn block_anticipates_load(body: &Body, block: Block, ty: Type, offset: i32, addr: Value) -> Option<MemFlags> {
    let target_addr = body.resolve(addr);
    for &inst in &body.blocks[block.index()].insts {
        let data = body.insts[inst.index()];
        if let InstData::Load {
            ty: lty,
            flags: lflags,
            offset: loff,
            addr: laddr,
        } = data
        {
            if !lflags.volatile && lty == ty && loff == offset && body.resolve(laddr) == target_addr {
                return Some(lflags);
            }
            return None;
        }
        if can_trap(body, &data)
            || matches!(
                data,
                InstData::Store { .. }
                    | InstData::Memcpy { .. }
                    | InstData::Memmove { .. }
                    | InstData::Memset { .. }
                    | InstData::Call { .. }
                    | InstData::TailCall { .. }
                    | InstData::Invoke { .. }
                    | InstData::AtomicLoad { .. }
                    | InstData::AtomicStore { .. }
                    | InstData::AtomicRmw { .. }
                    | InstData::AtomicCas { .. }
                    | InstData::Fence { .. }
                    | InstData::Trap
                    | InstData::Unreachable
            )
        {
            return None;
        }
    }
    None
}

#[derive(Clone, Copy)]
struct Avail {
    ty: Type,
    value: Value,
    loc: Loc,
    store: Option<Inst>,
}

#[derive(Clone, Copy)]
struct MemsetAvail {
    loc: Loc,
    byte: u8,
}

fn commutative(op: BinaryOp) -> bool {
    matches!(
        op,
        BinaryOp::Iadd | BinaryOp::Imul | BinaryOp::Band | BinaryOp::Bor | BinaryOp::Bxor | BinaryOp::Umulhi | BinaryOp::Smulhi
    )
}

fn swap_operands(body: &Body, args: [Value; 2]) -> bool {
    match (iconst_of(body, args[0]).is_some(), iconst_of(body, args[1]).is_some()) {
        (true, false) => true,
        (false, true) => false,
        _ => args[1] < args[0],
    }
}

fn canonical(body: &Body, data: InstData) -> InstData {
    match data {
        InstData::Binary { op, args } if armed(Canary::OptGvn) && op == BinaryOp::Isub && args[1] < args[0] => InstData::Binary {
            op,
            args: [args[1], args[0]],
        },
        InstData::Binary { op, args } if commutative(op) && swap_operands(body, args) => InstData::Binary {
            op,
            args: [args[1], args[0]],
        },
        InstData::Icmp { cond, args } if swap_operands(body, args) => InstData::Icmp {
            cond: crate::fold::swap_cond(cond),
            args: [args[1], args[0]],
        },
        other => other,
    }
}

const EMPTY_INST: Inst = Inst(u32::MAX);

#[derive(Clone, Copy)]
struct GvnSlot {
    stamp: u32,
    hash: u64,
    key: InstData,
    inst: Inst,
}

struct GvnTable {
    slots: Vec<GvnSlot>,
    stamp: u32,
    used: usize,
}

impl GvnTable {
    const fn new() -> Self {
        Self {
            slots: Vec::new(),
            stamp: 0,
            used: 0,
        }
    }

    fn clear_for(&mut self, expected: usize) {
        if self.slots.len() > 8192 && expected < 256 {
            self.slots.clear();
            self.slots.shrink_to(512);
            self.stamp = 0;
        }
        let want = (expected.saturating_mul(2)).max(32).next_power_of_two();
        if self.slots.len() < want {
            self.slots.resize(
                want,
                GvnSlot {
                    stamp: 0,
                    hash: 0,
                    key: InstData::Trap,
                    inst: EMPTY_INST,
                },
            );
        }
        self.used = 0;
        self.stamp = self.stamp.wrapping_add(1);
        if self.stamp == 0 {
            for slot in &mut self.slots {
                slot.stamp = 0;
            }
            self.stamp = 1;
        }
    }

    #[inline(always)]
    fn hash_key(key: &InstData) -> u64 {
        crate::util::FxBuild::default().hash_one(key)
    }

    fn grow(&mut self) {
        let new_len = (self.slots.len() * 2).max(64);
        let stamp = self.stamp;
        let mut next = vec![
            GvnSlot {
                stamp: 0,
                hash: 0,
                key: InstData::Trap,
                inst: EMPTY_INST,
            };
            new_len
        ];
        let mask = new_len - 1;
        for &slot in &self.slots {
            if slot.stamp == stamp && slot.inst != EMPTY_INST {
                let mut idx = (slot.hash as usize) & mask;
                while next[idx].stamp == stamp {
                    idx = (idx + 1) & mask;
                }
                next[idx] = slot;
            }
        }
        self.slots = next;
        self.used = self.slots.iter().filter(|s| s.stamp == stamp).count();
    }

    #[inline(always)]
    fn get_or_insert(&mut self, key: InstData, inst: Inst) -> Result<Inst, (u32, Inst)> {
        if self.used.saturating_mul(2) >= self.slots.len() {
            self.grow();
        }
        let hash = Self::hash_key(&key);
        let stamp = self.stamp;
        let mask = self.slots.len() - 1;
        let mut idx = (hash as usize) & mask;
        loop {
            let slot = &mut self.slots[idx];
            if slot.stamp != stamp {
                *slot = GvnSlot { stamp, hash, key, inst };
                self.used += 1;
                return Err((idx as u32, EMPTY_INST));
            }
            if slot.hash == hash && slot.key == key {
                if slot.inst != EMPTY_INST {
                    return Ok(slot.inst);
                }
                slot.inst = inst;
                return Err((idx as u32, EMPTY_INST));
            }
            idx = (idx + 1) & mask;
        }
    }

    #[inline(always)]
    fn undo_set(&mut self, idx: u32, prev: Inst) {
        let i = idx as usize;
        if i < self.slots.len() && self.slots[i].stamp == self.stamp {
            self.slots[i].inst = prev;
        }
    }

    fn undo_remove_key(&mut self, key: &InstData, prev: Inst) {
        if self.slots.is_empty() {
            return;
        }
        let hash = Self::hash_key(key);
        let stamp = self.stamp;
        let mask = self.slots.len() - 1;
        let mut idx = (hash as usize) & mask;
        loop {
            let slot = &mut self.slots[idx];
            if slot.stamp != stamp {
                return;
            }
            if slot.hash == hash && slot.key == *key {
                slot.inst = prev;
                return;
            }
            idx = (idx + 1) & mask;
        }
    }
}

struct GvnScratch {
    table: GvnTable,
    undo: Vec<(u32, InstData, Inst)>,
    undo_table_len: usize,
    marks: Vec<usize>,
    avail_pool: Vec<Avail>,
    exit_avail_start: Vec<u32>,
    exit_avail_len: Vec<u32>,
    memset_pool: Vec<MemsetAvail>,
    exit_memset_start: Vec<u32>,
    exit_memset_len: Vec<u32>,
    cur_avail: Vec<Avail>,
    cur_memsets: Vec<MemsetAvail>,
    scratch: Vec<Inst>,
    stack: Vec<(Block, bool)>,
    block_writes: Vec<Loc>,
    dead_stores: Vec<Inst>,
    children: Vec<Block>,
    seen_mark: Vec<u32>,
    seen_gen: u32,
    work: Vec<Block>,
    region: Vec<Block>,
    mod_built: bool,
    mod_calls: Vec<bool>,
    mod_unknown: Vec<bool>,
    mod_start: Vec<u32>,
    mod_end: Vec<u32>,
    mod_stores: Vec<Loc>,
    mod_any_calls: bool,
    mod_any_unknown: bool,
    inst_block: Vec<u32>,
    inst_block_built: bool,
    constants: Vec<Inst>,
}

impl GvnScratch {
    fn new() -> Self {
        Self {
            table: GvnTable::new(),
            undo: Vec::new(),
            undo_table_len: 0,
            marks: Vec::new(),
            avail_pool: Vec::new(),
            exit_avail_start: Vec::new(),
            exit_avail_len: Vec::new(),
            memset_pool: Vec::new(),
            exit_memset_start: Vec::new(),
            exit_memset_len: Vec::new(),
            cur_avail: Vec::new(),
            cur_memsets: Vec::new(),
            scratch: Vec::new(),
            stack: Vec::new(),
            block_writes: Vec::new(),
            dead_stores: Vec::new(),
            children: Vec::new(),
            seen_mark: Vec::new(),
            seen_gen: 0,
            work: Vec::new(),
            region: Vec::new(),
            mod_built: false,
            mod_calls: Vec::new(),
            mod_unknown: Vec::new(),
            mod_start: Vec::new(),
            mod_end: Vec::new(),
            mod_stores: Vec::new(),
            mod_any_calls: false,
            mod_any_unknown: false,
            inst_block: Vec::new(),
            inst_block_built: false,
            constants: Vec::new(),
        }
    }

    fn reset(&mut self, block_count: usize, expected_insts: usize) {
        self.table.clear_for(expected_insts);
        self.undo_table_len = self.table.slots.len();
        self.undo.clear();
        self.marks.clear();
        self.avail_pool.clear();
        self.exit_avail_start.clear();
        self.exit_avail_start.resize(block_count, EMPTY_RANGE);
        self.exit_avail_len.clear();
        self.exit_avail_len.resize(block_count, 0);
        self.memset_pool.clear();
        self.exit_memset_start.clear();
        self.exit_memset_start.resize(block_count, EMPTY_RANGE);
        self.exit_memset_len.clear();
        self.exit_memset_len.resize(block_count, 0);
        self.cur_avail.clear();
        self.cur_memsets.clear();
        self.scratch.clear();
        self.stack.clear();
        self.block_writes.clear();
        self.dead_stores.clear();
        self.children.clear();
        if self.seen_mark.len() < block_count {
            self.seen_mark.resize(block_count, 0);
        }
        self.work.clear();
        self.region.clear();
        self.mod_built = false;
        self.inst_block_built = false;
        self.constants.clear();
    }

    fn ensure_mod_table(&mut self, module: &Module, body: &Body, memory: &Memory, readonly: &[bool]) {
        if self.mod_built {
            return;
        }
        self.mod_built = true;
        let count = body.blocks.len();
        self.mod_calls.clear();
        self.mod_calls.resize(count, false);
        self.mod_unknown.clear();
        self.mod_unknown.resize(count, false);
        self.mod_start.clear();
        self.mod_start.resize(count, 0);
        self.mod_end.clear();
        self.mod_end.resize(count, 0);
        self.mod_stores.clear();
        self.mod_any_calls = false;
        self.mod_any_unknown = false;
        for &block in &body.layout {
            let b = block.index();
            let start = self.mod_stores.len() as u32;
            self.mod_start[b] = start;
            let mut calls = false;
            let mut unknown = false;
            for &inst in &body.blocks[b].insts {
                let data = body.insts[inst.index()];
                match data {
                    InstData::Store { offset, args, .. } => {
                        let ty = body.value_type(args[0]);
                        let (root, base) = root_of(body, args[1], i64::from(offset));
                        self.mod_stores.push(Loc {
                            root,
                            offset: base,
                            size: ty.bytes(),
                        });
                    }
                    InstData::Memcpy { args, .. } | InstData::Memmove { args, .. } | InstData::Memset { args, .. } => {
                        let (root, offset) = root_of(body, args[0], 0);
                        let size = iconst_of(body, args[2]).and_then(|len| u32::try_from(len).ok()).unwrap_or(u32::MAX);
                        self.mod_stores.push(Loc { root, offset, size });
                    }
                    InstData::Call { .. } | InstData::TailCall { .. } | InstData::Invoke { .. } => {
                        if !is_readonly_call(module, readonly, data) {
                            calls = true;
                            for arg in body.inst_args(inst) {
                                let s = memory.slot_of_value(arg);
                                if s != crate::alias::NO_OWNER && !memory.escaped[s as usize] {
                                    self.mod_stores.push(Loc {
                                        root: crate::alias::Root::Slot(s),
                                        offset: 0,
                                        size: u32::MAX,
                                    });
                                }
                            }
                        }
                    }
                    InstData::AtomicLoad { .. }
                    | InstData::AtomicStore { .. }
                    | InstData::AtomicRmw { .. }
                    | InstData::AtomicCas { .. }
                    | InstData::Fence { .. } => {
                        unknown = true;
                    }
                    _ => {}
                }
            }
            self.mod_end[b] = self.mod_stores.len() as u32;
            self.mod_calls[b] = calls;
            self.mod_unknown[b] = unknown;
            self.mod_any_calls |= calls;
            self.mod_any_unknown |= unknown;
        }
    }

    fn exit_avail(&self, block: Block) -> Option<&[Avail]> {
        let start = self.exit_avail_start[block.index()];
        if start == EMPTY_RANGE {
            return None;
        }
        let s = start as usize;
        let len = self.exit_avail_len[block.index()] as usize;
        Some(&self.avail_pool[s..s + len])
    }

    fn exit_memsets(&self, block: Block) -> Option<&[MemsetAvail]> {
        let start = self.exit_memset_start[block.index()];
        if start == EMPTY_RANGE {
            return None;
        }
        let s = start as usize;
        let len = self.exit_memset_len[block.index()] as usize;
        Some(&self.memset_pool[s..s + len])
    }

    fn clobbers_all(&self, memory: &Memory, loc: Loc) -> bool {
        if memory.is_readonly_data(loc) {
            return false;
        }
        if self.mod_any_unknown {
            return true;
        }
        if self.mod_any_calls && memory.call_clobbers(loc) {
            return true;
        }
        self.mod_stores.iter().any(|&w| memory.may_alias(w, loc))
    }

    fn clobbers_region(&self, memory: &Memory, loc: Loc) -> bool {
        if memory.is_readonly_data(loc) {
            return false;
        }
        for &b in &self.region {
            let bi = b.index();
            if self.mod_unknown[bi] {
                return true;
            }
            if self.mod_calls[bi] && memory.call_clobbers(loc) {
                return true;
            }
            let s = self.mod_start[bi] as usize;
            let e = self.mod_end[bi] as usize;
            for &w in &self.mod_stores[s..e] {
                if memory.may_alias(w, loc) {
                    return true;
                }
            }
        }
        false
    }

    fn merge_avail_into(&mut self, module: &Module, body: &Body, cfg: &Cfg, block: Block, memory: &Memory, readonly: &[bool]) {
        self.cur_avail.clear();
        if cfg.edges_in[block.index()] == 1 {
            if let Some(parent) = cfg.idom_of(block)
                && let Some(list) = self.exit_avail(parent)
            {
                let start = self.exit_avail_start[parent.index()] as usize;
                let len = list.len();
                for idx in start..start + len {
                    let entry = self.avail_pool[idx];
                    self.cur_avail.push(Avail {
                        ty: entry.ty,
                        value: entry.value,
                        loc: entry.loc,
                        store: None,
                    });
                }
            }
            return;
        }
        let preds = cfg.preds(block);
        let fast_join = preds.len() >= 2
            && preds.len() <= MERGE_PREDS_MAX
            && !preds
                .iter()
                .any(|pred| cfg.dominates(block, *pred) || self.exit_avail_start[pred.index()] == EMPTY_RANGE);
        if !fast_join {
            let Some(parent) = cfg.idom_of(block) else {
                return;
            };
            let p_start = self.exit_avail_start[parent.index()];
            if p_start == EMPTY_RANGE {
                return;
            }
            let p_len = self.exit_avail_len[parent.index()] as usize;
            if p_len == 0 {
                return;
            }
            self.ensure_mod_table(module, body, memory, readonly);
            self.seen_gen = self.seen_gen.wrapping_add(1);
            if self.seen_gen == 0 {
                self.seen_mark.fill(0);
                self.seen_gen = 1;
            }
            let stamp = self.seen_gen;
            self.work.clear();
            self.region.clear();
            let mut overflow = false;
            for &pred in preds {
                if pred != parent && self.seen_mark[pred.index()] != stamp {
                    self.seen_mark[pred.index()] = stamp;
                    self.work.push(pred);
                }
            }
            while let Some(cur) = self.work.pop() {
                self.region.push(cur);
                if self.region.len() > REGION_BLOCKS_MAX {
                    overflow = true;
                    break;
                }
                for &pred in cfg.preds(cur) {
                    if pred != parent && self.seen_mark[pred.index()] != stamp {
                        self.seen_mark[pred.index()] = stamp;
                        self.work.push(pred);
                    }
                }
            }
            let s = p_start as usize;
            for idx in s..s + p_len {
                let entry = self.avail_pool[idx];
                let clobbered = if overflow {
                    self.clobbers_all(memory, entry.loc)
                } else {
                    self.clobbers_region(memory, entry.loc)
                };
                if !clobbered {
                    self.cur_avail.push(Avail {
                        ty: entry.ty,
                        value: entry.value,
                        loc: entry.loc,
                        store: None,
                    });
                }
            }
            return;
        }
        let first_start = self.exit_avail_start[preds[0].index()] as usize;
        let first_len = self.exit_avail_len[preds[0].index()] as usize;
        if first_len == 0 {
            return;
        }
        for idx in first_start..first_start + first_len {
            let entry = self.avail_pool[idx];
            let common = preds[1..].iter().all(|pred| {
                let ps = self.exit_avail_start[pred.index()] as usize;
                let pl = self.exit_avail_len[pred.index()] as usize;
                self.avail_pool[ps..ps + pl].iter().any(|other| {
                    other.ty == entry.ty
                        && other.loc.root == entry.loc.root
                        && other.loc.offset == entry.loc.offset
                        && other.value == entry.value
                })
            });
            if common {
                self.cur_avail.push(Avail {
                    ty: entry.ty,
                    value: entry.value,
                    loc: entry.loc,
                    store: None,
                });
            }
        }
    }
}

thread_local! {
    static GVN_SCRATCH: RefCell<GvnScratch> = RefCell::new(GvnScratch::new());
}

fn bitcast_forwardable(from: Type, to: Type) -> bool {
    if from == to || from.bits() != to.bits() {
        return false;
    }
    (from.is_int() && to.is_int())
        || matches!(
            (from, to),
            (Type::I32, Type::F32) | (Type::F32, Type::I32) | (Type::I64, Type::F64) | (Type::F64, Type::I64)
        )
}

fn is_safe_slot_loc(body: &Body, loc: Loc) -> bool {
    matches!(
        loc.root,
        crate::alias::Root::Slot(s)
            if loc.offset >= 0
                && (loc.offset as u64)
                    .checked_add(u64::from(loc.size))
                    .is_some_and(|end| end <= u64::from(body.slots[s as usize].size))
    )
}

fn call_touches_slot(body: &Body, memory: &Memory, inst: Inst, slot: u32) -> bool {
    body.inst_args(inst).iter().any(|&arg| memory.slot_of_value(arg) == slot)
}

pub fn run(module: &Module, body: &mut Body, noalias: &[Option<u32>]) -> bool {
    run_with_facts(module, body, noalias, &[], &[])
}

pub fn run_with_facts(module: &Module, body: &mut Body, noalias: &[Option<u32>], readonly: &[bool], nocapture: &[u64]) -> bool {
    if crate::inline::is_stub(body) {
        return false;
    }
    let mut cfg = crate::cfg::borrow_cfg(body);
    if cfg.rpo.len() < body.layout.len() {
        remove_unreachable(body);
        cfg.rebuild(body);
    }
    if body.layout.len() > 1 {
        GVN_SCRATCH.with(|cell| {
            let mut st = cell.borrow_mut();
            hoist_constants(body, &mut st.constants);
        });
    }
    let mut load_count = 0u32;
    let mut needs_memory = false;
    'mem_scan: for &block in &cfg.rpo {
        for &inst in &body.blocks[block.index()].insts {
            match body.insts[inst.index()] {
                InstData::Load { flags, .. } if !flags.volatile => {
                    load_count += 1;
                    if load_count >= 2 {
                        needs_memory = true;
                        break 'mem_scan;
                    }
                }
                InstData::Store { .. } | InstData::Memcpy { .. } | InstData::Memmove { .. } | InstData::Memset { .. } => {
                    needs_memory = true;
                    break 'mem_scan;
                }
                _ => {}
            }
        }
    }
    if !needs_memory {
        let mut repl = borrow_repl(body);
        let mut changed = false;
        let single_block = body.layout.len() == 1;
        GVN_SCRATCH.with(|cell| {
            let mut st = cell.borrow_mut();
            st.table.clear_for(body.insts.len());
            st.undo_table_len = st.table.slots.len();
            st.undo.clear();
            st.marks.clear();
            st.stack.clear();
            st.stack.push((body.entry(), false));
            while let Some((block, leaving)) = st.stack.pop() {
                if leaving {
                    let mark = st.marks.pop().expect("scope mark");
                    let direct = st.table.slots.len() == st.undo_table_len;
                    while st.undo.len() > mark {
                        let (slot_idx, key, prev) = st.undo.pop().expect("undo entry");
                        if direct {
                            st.table.undo_set(slot_idx, prev);
                        } else {
                            st.table.undo_remove_key(&key, prev);
                        }
                    }
                    continue;
                }
                let undo_len = st.undo.len();
                if !single_block {
                    st.marks.push(undo_len);
                }
                let mut out = std::mem::take(&mut body.blocks[block.index()].insts);
                st.scratch.clear();
                st.scratch.extend_from_slice(&out);
                out.clear();
                let scratch_len = st.scratch.len();
                for s_idx in 0..scratch_len {
                    let inst = st.scratch[s_idx];
                    repl.rewrite_inst(body, inst);
                    let data = canonical(body, body.insts[inst.index()]);
                    body.insts[inst.index()] = data;
                    if is_pure(&data) {
                        match st.table.get_or_insert(data, inst) {
                            Ok(existing) => {
                                let old = body.inst_results(inst);
                                let new = body.inst_results(existing);
                                for i in 0..old.len().min(new.len()) {
                                    repl.set(old[i], new[i]);
                                }
                                changed = true;
                                continue;
                            }
                            Err((slot_idx, prev)) => {
                                if !single_block {
                                    st.undo.push((slot_idx, data, prev));
                                }
                            }
                        }
                    }
                    out.push(inst);
                }
                body.blocks[block.index()].insts = out;
                if !single_block {
                    st.stack.push((block, true));
                    for &child in cfg.children(block).iter().rev() {
                        st.stack.push((child, false));
                    }
                }
            }
        });
        repl.apply(body);
        return changed;
    }
    let memory = borrow_memory(module, body, &cfg, noalias, nocapture);
    let mut repl = borrow_repl(body);
    let mut changed = false;
    let single_block = body.layout.len() == 1;
    GVN_SCRATCH.with(|cell| {
        let mut st = cell.borrow_mut();
        st.reset(body.blocks.len(), body.insts.len());
        st.stack.push((body.entry(), false));
        while let Some((block, leaving)) = st.stack.pop() {
            if leaving {
                let mark = st.marks.pop().expect("scope mark");
                let direct = st.table.slots.len() == st.undo_table_len;
                while st.undo.len() > mark {
                    let (slot_idx, key, prev) = st.undo.pop().expect("undo entry");
                    if direct {
                        st.table.undo_set(slot_idx, prev);
                    } else {
                        st.table.undo_remove_key(&key, prev);
                    }
                }
                continue;
            }
            let undo_len = st.undo.len();
            st.marks.push(undo_len);
            st.merge_avail_into(module, body, &cfg, block, &memory, readonly);
            st.cur_memsets.clear();
            if cfg.edges_in[block.index()] == 1
                && let Some(parent) = cfg.idom_of(block)
                && let Some(ms) = st.exit_memsets(parent)
            {
                let start = st.exit_memset_start[parent.index()] as usize;
                let len = ms.len();
                for idx in start..start + len {
                    let entry = st.memset_pool[idx];
                    st.cur_memsets.push(entry);
                }
            }
            let join_preds: bool = {
                let preds = cfg.preds(block);
                cfg.edges_in[block.index()] as usize == preds.len()
                    && preds.len() >= 2
                    && preds.len() <= MERGE_PREDS_MAX
                    && !body.blocks[block.index()].catch
                    && !body.blocks[block.index()].cold
                    && preds
                        .iter()
                        .all(|&p| !cfg.dominates(block, p) && st.exit_avail_start[p.index()] != EMPTY_RANGE)
            };
            st.block_writes.clear();
            st.dead_stores.clear();
            let mut block_had_call = false;
            let mut block_had_unknown = false;
            let mut block_had_trap = false;
            let mut phis_added = 0usize;
            let mut out = std::mem::take(&mut body.blocks[block.index()].insts);
            st.scratch.clear();
            st.scratch.extend_from_slice(&out);
            out.clear();
            let scratch_len = st.scratch.len();
            for s_idx in 0..scratch_len {
                let inst = st.scratch[s_idx];
                repl.rewrite_inst(body, inst);
                let data = canonical(body, body.insts[inst.index()]);
                body.insts[inst.index()] = data;
                if is_pure(&data) {
                    match st.table.get_or_insert(data, inst) {
                        Ok(existing) => {
                            let old = body.inst_results(inst);
                            let new = body.inst_results(existing);
                            for i in 0..old.len().min(new.len()) {
                                repl.set(old[i], new[i]);
                            }
                            changed = true;
                            continue;
                        }
                        Err((slot_idx, prev)) => {
                            if !single_block {
                                st.undo.push((slot_idx, data, prev));
                            }
                        }
                    }
                    out.push(inst);
                    continue;
                }
                match data {
                    InstData::Load { ty, flags, offset, addr } if !flags.volatile => {
                        let (root, base) = root_of(body, addr, i64::from(offset));
                        let loc = Loc {
                            root,
                            offset: base,
                            size: ty.bytes(),
                        };
                        if memory.is_readonly_data(loc) {
                            if let Some(entry) = st
                                .cur_avail
                                .iter()
                                .rev()
                                .find(|entry| entry.ty == ty && entry.loc.root == loc.root && entry.loc.offset == loc.offset)
                                .copied()
                            {
                                let old = body.inst_results(inst)[0];
                                {
                                    let v = repl.get(entry.value);
                                    repl.set(old, v);
                                }
                                changed = true;
                                continue;
                            }
                            match st.table.get_or_insert(data, inst) {
                                Ok(existing) => {
                                    let old = body.inst_results(inst)[0];
                                    let new = body.inst_results(existing)[0];
                                    repl.set(old, new);
                                    changed = true;
                                    continue;
                                }
                                Err((slot_idx, prev)) => {
                                    if !single_block {
                                        st.undo.push((slot_idx, data, prev));
                                    }
                                }
                            }
                            push_avail(
                                &mut st.cur_avail,
                                Avail {
                                    ty,
                                    value: body.inst_results(inst)[0],
                                    loc,
                                    store: None,
                                },
                            );
                            out.push(inst);
                            continue;
                        }
                        let found = st
                            .cur_avail
                            .iter()
                            .rev()
                            .find(|entry| entry.ty == ty && entry.loc.root == loc.root && entry.loc.offset == loc.offset)
                            .copied();
                        if let Some(entry) = found {
                            let result = body.inst_results(inst)[0];
                            {
                                let v = repl.get(entry.value);
                                repl.set(result, v);
                            }
                            changed = true;
                            continue;
                        }
                        let loc_clean = !block_had_unknown
                            && !(block_had_call && memory.call_clobbers(loc))
                            && !st.block_writes.iter().any(|w| memory.may_alias(*w, loc));
                        if loc_clean && phis_added < PHI_PROMOTE_MAX && join_preds {
                            let preds = cfg.preds(block);
                            let mut pred_vals = [Value(0); MERGE_PREDS_MAX];
                            let mut missing_idx: Option<usize> = None;
                            let mut missing_count = 0usize;
                            for (pi, &p) in preds.iter().enumerate() {
                                if let Some(v) = st.exit_avail(p).and_then(|list| find_avail(list, loc, ty)) {
                                    pred_vals[pi] = repl.get(v);
                                } else {
                                    missing_idx = Some(pi);
                                    missing_count += 1;
                                }
                            }
                            let mut hoist_flags = flags;
                            let can_promote = if missing_count == 0 {
                                true
                            } else if missing_count == 1 && !block_had_trap {
                                let mi = missing_idx.expect("one missing pred");
                                let mp = preds[mi];
                                let safe_edge = match body.terminator(mp).map(|t| body.insts[t.index()]) {
                                    Some(InstData::Jump { dest }) if body.block_call(dest).block == block => Some(flags),
                                    Some(InstData::Brif { then_dest, else_dest, .. }) => {
                                        let tb = body.block_call(then_dest).block;
                                        let eb = body.block_call(else_dest).block;
                                        if tb == block && eb != block {
                                            block_anticipates_load(body, eb, ty, offset, addr)
                                                .map(|other| MemFlags::aligned(flags.align().min(other.align())))
                                        } else if eb == block && tb != block {
                                            block_anticipates_load(body, tb, ty, offset, addr)
                                                .map(|other| MemFlags::aligned(flags.align().min(other.align())))
                                        } else {
                                            None
                                        }
                                    }
                                    _ => None,
                                };
                                if let Some(hf) = safe_edge {
                                    hoist_flags = hf;
                                    if !st.inst_block_built {
                                        st.inst_block.clear();
                                        st.inst_block.resize(body.insts.len(), u32::MAX);
                                        for &b in &cfg.rpo {
                                            for &i in &body.blocks[b.index()].insts {
                                                st.inst_block[i.index()] = b.0;
                                            }
                                        }
                                        st.inst_block_built = true;
                                    }
                                    value_def_block(body, &st.inst_block, addr).is_some_and(|db| cfg.dominates(db, mp))
                                } else {
                                    false
                                }
                            } else {
                                false
                            };
                            if can_promote {
                                if let Some(mi) = missing_idx {
                                    let cold_p = preds[mi];
                                    let jmp = body.blocks[cold_p.index()].insts.pop().expect("cold jump");
                                    let load_inst = body.append_inst(
                                        cold_p,
                                        InstData::Load {
                                            ty,
                                            flags: hoist_flags,
                                            offset,
                                            addr,
                                        },
                                        &[ty],
                                    );
                                    let loaded = body.inst_results(load_inst)[0];
                                    if st.inst_block_built {
                                        if load_inst.index() >= st.inst_block.len() {
                                            st.inst_block.resize(load_inst.index() + 1, u32::MAX);
                                        }
                                        st.inst_block[load_inst.index()] = cold_p.0;
                                    }
                                    body.blocks[cold_p.index()].insts.push(jmp);
                                    pred_vals[mi] = loaded;
                                }
                                let phi = body.append_block_param(block, ty);
                                for (pi, &p) in preds.iter().enumerate() {
                                    append_edge_arg(body, p, block, pred_vals[pi]);
                                }
                                let result = body.inst_results(inst)[0];
                                repl.set(result, phi);
                                push_avail(
                                    &mut st.cur_avail,
                                    Avail {
                                        ty,
                                        value: phi,
                                        loc,
                                        store: None,
                                    },
                                );
                                phis_added += 1;
                                changed = true;
                                continue;
                            }
                        }
                        let cast_found = st
                            .cur_avail
                            .iter()
                            .rev()
                            .find(|entry| bitcast_forwardable(entry.ty, ty) && entry.loc.root == loc.root && entry.loc.offset == loc.offset)
                            .copied();
                        if let Some(entry) = cast_found {
                            let src = repl.get(entry.value);
                            if body.value_type(src) == entry.ty {
                                body.insts[inst.index()] = InstData::Cast {
                                    op: CastOp::Bitcast,
                                    to: ty,
                                    arg: src,
                                };
                                out.push(inst);
                                push_avail(
                                    &mut st.cur_avail,
                                    Avail {
                                        ty,
                                        value: body.inst_results(inst)[0],
                                        loc,
                                        store: None,
                                    },
                                );
                                changed = true;
                                continue;
                            }
                        }
                        if ty != Type::V128
                            && let Some(ms) = st.cur_memsets.iter().rev().find(|entry| {
                                entry.loc.root == loc.root
                                    && entry.loc.offset <= loc.offset
                                    && loc.offset + i64::from(ty.bytes()) <= entry.loc.offset + i64::from(entry.loc.size)
                            })
                        {
                            let mut val = 0u128;
                            for _ in 0..ty.bytes() {
                                val = (val << 8) | u128::from(ms.byte);
                            }
                            if ty.is_int() {
                                let imm = crate::util::iconst(body, &mut out, ty, val);
                                let result = body.inst_results(inst)[0];
                                repl.set(result, imm);
                                changed = true;
                                continue;
                            } else if ty.is_float() {
                                let nan = if ty == Type::F32 {
                                    f32::from_bits(val as u32).is_nan()
                                } else {
                                    f64::from_bits(val as u64).is_nan()
                                };
                                if !nan {
                                    let f = crate::util::new_value(body, &mut out, InstData::Fconst { ty, bits: val as u64 }, ty);
                                    let result = body.inst_results(inst)[0];
                                    repl.set(result, f);
                                    changed = true;
                                    continue;
                                }
                            }
                        }
                        let sub_int_ty = match ty {
                            Type::Ptr => Some(Type::I64),
                            Type::F64 => Some(Type::I64),
                            Type::F32 => Some(Type::I32),
                            _ if ty.is_int() => Some(ty),
                            _ => None,
                        };
                        if let Some(extract_ty) = sub_int_ty
                            && let Some(entry) = st
                                .cur_avail
                                .iter()
                                .rev()
                                .find(|entry| {
                                    entry.ty.is_int()
                                        && entry.ty != Type::Ptr
                                        && entry.loc.root == loc.root
                                        && entry.loc.offset <= loc.offset
                                        && loc.offset + i64::from(ty.bytes()) <= entry.loc.offset + i64::from(entry.loc.size)
                                        && ty.bytes() < entry.loc.size
                                })
                                .copied()
                        {
                            let src = repl.get(entry.value);
                            if body.value_type(src) == entry.ty {
                                let delta = (loc.offset - entry.loc.offset) as u32;
                                let raw_bits = if let Some(imm) = iconst_of(body, src) {
                                    crate::util::iconst(body, &mut out, extract_ty, (imm >> (delta * 8)) & extract_ty.mask())
                                } else {
                                    let shifted = if delta == 0 {
                                        src
                                    } else {
                                        let sh = crate::util::iconst(body, &mut out, entry.ty, u128::from(delta * 8));
                                        crate::util::new_value(
                                            body,
                                            &mut out,
                                            InstData::Binary {
                                                op: BinaryOp::Ushr,
                                                args: [src, sh],
                                            },
                                            entry.ty,
                                        )
                                    };
                                    crate::util::new_value(
                                        body,
                                        &mut out,
                                        InstData::Cast {
                                            op: CastOp::Trunc,
                                            to: extract_ty,
                                            arg: shifted,
                                        },
                                        extract_ty,
                                    )
                                };
                                let forwarded = if extract_ty == ty {
                                    raw_bits
                                } else {
                                    crate::util::new_value(
                                        body,
                                        &mut out,
                                        InstData::Cast {
                                            op: CastOp::Bitcast,
                                            to: ty,
                                            arg: raw_bits,
                                        },
                                        ty,
                                    )
                                };
                                let result = body.inst_results(inst)[0];
                                repl.set(result, forwarded);
                                push_avail(
                                    &mut st.cur_avail,
                                    Avail {
                                        ty,
                                        value: forwarded,
                                        loc,
                                        store: None,
                                    },
                                );
                                changed = true;
                                continue;
                            }
                        }
                        for entry in st.cur_avail.iter_mut() {
                            if entry.store.is_some() && memory.may_alias(entry.loc, loc) {
                                entry.store = None;
                            }
                        }
                        push_avail(
                            &mut st.cur_avail,
                            Avail {
                                ty,
                                value: body.inst_results(inst)[0],
                                loc,
                                store: None,
                            },
                        );
                        if !is_safe_slot_loc(body, loc) {
                            block_had_trap = true;
                        }
                    }
                    InstData::Store { flags, offset, args } if !flags.volatile => {
                        let ty = body.value_type(args[0]);
                        let (root, base) = root_of(body, args[1], i64::from(offset));
                        let loc = Loc {
                            root,
                            offset: base,
                            size: ty.bytes(),
                        };
                        if !is_safe_slot_loc(body, loc) {
                            block_had_trap = true;
                        }
                        if st.block_writes.len() < 128 {
                            st.block_writes.push(loc);
                        } else {
                            block_had_unknown = true;
                        }
                        st.cur_memsets.retain(|entry| !memory.may_alias(entry.loc, loc));
                        let redundant = st
                            .cur_avail
                            .iter()
                            .rev()
                            .find(|entry| entry.ty == ty && entry.loc.root == loc.root && entry.loc.offset == loc.offset)
                            .is_some_and(|entry| entry.value == args[0]);
                        if redundant {
                            changed = true;
                            continue;
                        }
                        let safe_cover = matches!(
                            loc.root,
                            crate::alias::Root::Slot(s)
                                if loc.offset >= 0
                                    && (loc.offset as u64)
                                        .checked_add(u64::from(loc.size))
                                        .is_some_and(|end| end <= u64::from(body.slots[s as usize].size))
                        );
                        let loc_end = loc.offset.checked_add(i64::from(loc.size));
                        let mut killed: [Option<Inst>; 8] = [None; 8];
                        let mut killed_len = 0usize;
                        st.cur_avail.retain(|entry| {
                            let exact = entry.ty == ty && entry.loc.root == loc.root && entry.loc.offset == loc.offset;
                            let covered = safe_cover
                                && entry.loc.root == loc.root
                                && entry.loc.offset >= loc.offset
                                && loc_end
                                    .is_some_and(|le| entry.loc.offset.checked_add(i64::from(entry.loc.size)).is_some_and(|ee| ee <= le));
                            if (exact || covered)
                                && let Some(s) = entry.store
                            {
                                if killed_len < killed.len() {
                                    killed[killed_len] = Some(s);
                                    killed_len += 1;
                                }
                                return false;
                            }
                            memory.is_readonly_data(entry.loc) || !memory.may_alias(entry.loc, loc)
                        });
                        for dead in killed.into_iter().take(killed_len).flatten() {
                            st.dead_stores.push(dead);
                            changed = true;
                        }
                        push_avail(
                            &mut st.cur_avail,
                            Avail {
                                ty,
                                value: args[0],
                                loc,
                                store: Some(inst),
                            },
                        );
                    }
                    InstData::Load { .. } => {
                        block_had_unknown = true;
                        block_had_trap = true;
                        st.cur_avail.clear();
                        st.cur_memsets.clear();
                    }
                    InstData::Store { args, offset, .. } => {
                        block_had_unknown = true;
                        block_had_trap = true;
                        let ty = body.value_type(args[0]);
                        let (root, base) = root_of(body, args[1], i64::from(offset));
                        let loc = Loc {
                            root,
                            offset: base,
                            size: ty.bytes(),
                        };
                        st.cur_avail
                            .retain(|entry| memory.is_readonly_data(entry.loc) || !memory.may_alias(entry.loc, loc));
                        st.cur_memsets.retain(|entry| !memory.may_alias(entry.loc, loc));
                        for entry in st.cur_avail.iter_mut() {
                            entry.store = None;
                        }
                    }
                    InstData::Memcpy { args } | InstData::Memmove { args } | InstData::Memset { args } => {
                        block_had_trap = true;
                        let is_set = matches!(data, InstData::Memset { .. });
                        match iconst_of(body, args[2]) {
                            Some(len) if len <= u128::from(u32::MAX) => {
                                let (root, base) = root_of(body, args[0], 0);
                                let dst = Loc {
                                    root,
                                    offset: base,
                                    size: len as u32,
                                };
                                if st.block_writes.len() < 128 {
                                    st.block_writes.push(dst);
                                } else {
                                    block_had_unknown = true;
                                }
                                let mut fwd_avail: [Option<Avail>; 16] = [None; 16];
                                let mut fwd_avail_len = 0usize;
                                let mut fwd_memset: [Option<MemsetAvail>; 4] = [None; 4];
                                let mut fwd_memset_len = 0usize;
                                let src_loc = if !is_set {
                                    let (sroot, sbase) = root_of(body, args[1], 0);
                                    let src = Loc {
                                        root: sroot,
                                        offset: sbase,
                                        size: len as u32,
                                    };
                                    if len > 0
                                        && let Some(src_end) = src.offset.checked_add(i64::from(src.size))
                                    {
                                        for entry in &st.cur_avail {
                                            if entry.loc.root == src.root
                                                && entry.loc.offset >= src.offset
                                                && entry
                                                    .loc
                                                    .offset
                                                    .checked_add(i64::from(entry.loc.size))
                                                    .is_some_and(|e_end| e_end <= src_end)
                                                && let Some(new_off) = dst.offset.checked_add(entry.loc.offset - src.offset)
                                                && fwd_avail_len < fwd_avail.len()
                                            {
                                                fwd_avail[fwd_avail_len] = Some(Avail {
                                                    ty: entry.ty,
                                                    value: entry.value,
                                                    loc: Loc {
                                                        root: dst.root,
                                                        offset: new_off,
                                                        size: entry.loc.size,
                                                    },
                                                    store: None,
                                                });
                                                fwd_avail_len += 1;
                                            }
                                        }
                                        for ms in &st.cur_memsets {
                                            if ms.loc.root == src.root
                                                && let Some(ms_end) = ms.loc.offset.checked_add(i64::from(ms.loc.size))
                                            {
                                                let lo = ms.loc.offset.max(src.offset);
                                                let hi = ms_end.min(src_end);
                                                if lo < hi
                                                    && let Some(new_off) = dst.offset.checked_add(lo - src.offset)
                                                    && fwd_memset_len < fwd_memset.len()
                                                {
                                                    fwd_memset[fwd_memset_len] = Some(MemsetAvail {
                                                        loc: Loc {
                                                            root: dst.root,
                                                            offset: new_off,
                                                            size: (hi - lo) as u32,
                                                        },
                                                        byte: ms.byte,
                                                    });
                                                    fwd_memset_len += 1;
                                                }
                                            }
                                        }
                                    }
                                    Some(src)
                                } else {
                                    None
                                };
                                st.cur_avail
                                    .retain(|entry| memory.is_readonly_data(entry.loc) || !memory.may_alias(entry.loc, dst));
                                st.cur_memsets.retain(|entry| !memory.may_alias(entry.loc, dst));
                                if is_set
                                    && len > 0
                                    && let Some(byte) = iconst_of(body, args[1])
                                {
                                    if st.cur_memsets.len() >= MEMSET_AVAIL_MAX {
                                        st.cur_memsets.remove(0);
                                    }
                                    st.cur_memsets.push(MemsetAvail {
                                        loc: dst,
                                        byte: byte as u8,
                                    });
                                }
                                if let Some(src) = src_loc {
                                    for entry in st.cur_avail.iter_mut() {
                                        if memory.may_alias(entry.loc, src) {
                                            entry.store = None;
                                        }
                                    }
                                    for entry in fwd_avail.into_iter().take(fwd_avail_len).flatten() {
                                        push_avail(&mut st.cur_avail, entry);
                                    }
                                    for ms in fwd_memset.into_iter().take(fwd_memset_len).flatten() {
                                        if st.cur_memsets.len() >= MEMSET_AVAIL_MAX {
                                            st.cur_memsets.remove(0);
                                        }
                                        st.cur_memsets.push(ms);
                                    }
                                }
                            }
                            _ => {
                                block_had_unknown = true;
                                st.cur_avail.clear();
                                st.cur_memsets.clear();
                            }
                        }
                    }
                    InstData::Call { .. } | InstData::TailCall { .. } | InstData::Invoke { .. } => {
                        block_had_trap = true;
                        if !is_readonly_call(module, readonly, data) {
                            block_had_call = true;
                            for arg in body.inst_args(inst) {
                                let s = memory.slot_of_value(arg);
                                if s != crate::alias::NO_OWNER && !memory.escaped[s as usize] {
                                    if st.block_writes.len() < 128 {
                                        st.block_writes.push(Loc {
                                            root: crate::alias::Root::Slot(s),
                                            offset: 0,
                                            size: u32::MAX,
                                        });
                                    } else {
                                        block_had_unknown = true;
                                    }
                                }
                            }
                            st.cur_avail.retain(|entry| {
                                if memory.call_clobbers(entry.loc) {
                                    return false;
                                }
                                let s = memory.slot_of(entry.loc);
                                s == crate::alias::NO_OWNER || !call_touches_slot(body, &memory, inst, s)
                            });
                            st.cur_memsets.retain(|entry| {
                                if memory.call_clobbers(entry.loc) {
                                    return false;
                                }
                                let s = memory.slot_of(entry.loc);
                                s == crate::alias::NO_OWNER || !call_touches_slot(body, &memory, inst, s)
                            });
                        }
                        for entry in st.cur_avail.iter_mut() {
                            if entry.store.is_some() {
                                let s = memory.slot_of(entry.loc);
                                let keep = s != crate::alias::NO_OWNER
                                    && !memory.call_clobbers(entry.loc)
                                    && !call_touches_slot(body, &memory, inst, s);
                                if !keep {
                                    entry.store = None;
                                }
                            }
                        }
                    }
                    InstData::AtomicLoad { .. }
                    | InstData::AtomicStore { .. }
                    | InstData::AtomicRmw { .. }
                    | InstData::AtomicCas { .. }
                    | InstData::Fence { .. } => {
                        block_had_unknown = true;
                        block_had_trap = true;
                        st.cur_avail.clear();
                        st.cur_memsets.clear();
                    }
                    InstData::Return { .. } => {}
                    _ => {
                        if can_trap(body, &data) {
                            block_had_trap = true;
                        }
                        for entry in st.cur_avail.iter_mut() {
                            entry.store = None;
                        }
                    }
                }
                out.push(inst);
            }
            if !st.dead_stores.is_empty() {
                let dead = &st.dead_stores;
                out.retain(|inst| !dead.contains(inst));
            }
            body.blocks[block.index()].insts = out;
            let a_start = st.avail_pool.len() as u32;
            let a_len = st.cur_avail.len() as u32;
            for i in 0..st.cur_avail.len() {
                let mut entry = st.cur_avail[i];
                entry.store = None;
                st.avail_pool.push(entry);
            }
            st.exit_avail_start[block.index()] = a_start;
            st.exit_avail_len[block.index()] = a_len;
            let m_start = st.memset_pool.len() as u32;
            let m_len = st.cur_memsets.len() as u32;
            for i in 0..st.cur_memsets.len() {
                let entry = st.cur_memsets[i];
                st.memset_pool.push(entry);
            }
            st.exit_memset_start[block.index()] = m_start;
            st.exit_memset_len[block.index()] = m_len;
            st.stack.push((block, true));
            st.children.clear();
            st.children.extend_from_slice(cfg.children(block));
            st.children.sort_unstable_by_key(|child| cfg.order[child.index()]);
            for i in (0..st.children.len()).rev() {
                let child = st.children[i];
                st.stack.push((child, false));
            }
        }
    });
    repl.apply(body);
    changed
}

fn push_avail(avail: &mut Vec<Avail>, entry: Avail) {
    if avail.len() >= AVAILABLE_MAX {
        avail.remove(0);
    }
    avail.push(entry);
}

fn is_hoistable_const(data: &InstData) -> bool {
    matches!(data, InstData::Iconst { ty, .. } if *ty != Type::V128) || matches!(data, InstData::Fconst { .. })
}

fn hoist_constants(body: &mut Body, constants: &mut Vec<Inst>) {
    let entry = body.entry();
    constants.clear();
    for li in 0..body.layout.len() {
        let block = body.layout[li];
        if block == entry {
            continue;
        }
        let insts = &mut body.blocks[block.index()].insts;
        let before = constants.len();
        for inst in insts.iter() {
            if is_hoistable_const(&body.insts[inst.index()]) {
                constants.push(*inst);
            }
        }
        if constants.len() != before {
            insts.retain(|inst| !is_hoistable_const(&body.insts[inst.index()]));
        }
    }
    if constants.is_empty() {
        return;
    }
    let insts = &mut body.blocks[entry.index()].insts;
    let add = constants.len();
    insts.reserve(add);
    insts.extend_from_slice(constants);
    insts.rotate_right(add);
}
