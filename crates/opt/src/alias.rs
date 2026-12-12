use crate::cfg::Cfg;
use crate::util::{def_data, iconst_of};
use nanorust_ir::{BinaryOp, Block, Body, Callee, CastOp, FuncId, InstData, Linkage, Module, Type, Value};
use nanorust_sim_core::{Canary, armed};

pub const ROOT_CHAIN_MAX: u32 = 16;
pub const NO_OWNER: u32 = u32::MAX;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Root {
    Slot(u32),
    Data(u32),
    Value(Value),
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub struct Loc {
    pub root: Root,
    pub offset: i64,
    pub size: u32,
}

pub fn root_of(body: &Body, mut value: Value, mut offset: i64) -> (Root, i64) {
    for _ in 0..ROOT_CHAIN_MAX {
        match def_data(body, value) {
            Some(InstData::StackAddr { slot, offset: base }) => {
                return (Root::Slot(slot.0), offset.wrapping_add(i64::from(base)));
            }
            Some(InstData::DataAddr { data, offset: base }) => {
                return (Root::Data(data.0), offset.wrapping_add(i64::from(base)));
            }
            Some(InstData::Binary { op: BinaryOp::Iadd, args }) => {
                if let Some(imm) = iconst_of(body, args[1]) {
                    offset = offset.wrapping_add(Type::Ptr.sign_extend(imm) as i64);
                    value = args[0];
                } else if let Some(imm) = iconst_of(body, args[0]) {
                    offset = offset.wrapping_add(Type::Ptr.sign_extend(imm) as i64);
                    value = args[1];
                } else {
                    break;
                }
            }
            Some(InstData::Cast {
                op: nanorust_ir::CastOp::Bitcast,
                arg,
                ..
            }) => {
                value = arg;
            }
            _ => break,
        }
    }
    (Root::Value(value), offset)
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum AllocKind {
    RustAlloc,
    RustAllocZeroed,
    Malloc,
    Calloc,
}

pub(crate) fn is_alloc_shim_marker(name: &str) -> bool {
    matches!(name, "__rust_no_alloc_shim_is_unstable_v2" | "___rust_no_alloc_shim_is_unstable_v2")
        || name.ends_with("___rust_no_alloc_shim_is_unstable_v2")
}

fn is_rust_alloc_name(name: &str) -> bool {
    matches!(name, "__rust_alloc" | "__rdl_alloc" | "___rust_alloc" | "___rdl_alloc")
        || name.ends_with("___rust_alloc")
        || name.ends_with("___rdl_alloc")
}

fn is_rust_alloc_zeroed_name(name: &str) -> bool {
    matches!(
        name,
        "__rust_alloc_zeroed" | "__rdl_alloc_zeroed" | "___rust_alloc_zeroed" | "___rdl_alloc_zeroed"
    ) || name.ends_with("___rust_alloc_zeroed")
        || name.ends_with("___rdl_alloc_zeroed")
}

fn is_rust_dealloc_name(name: &str) -> bool {
    matches!(name, "__rust_dealloc" | "__rdl_dealloc" | "___rust_dealloc" | "___rdl_dealloc")
        || name.ends_with("___rust_dealloc")
        || name.ends_with("___rdl_dealloc")
}

fn is_realloc_name(name: &str) -> bool {
    matches!(
        name,
        "__rust_realloc" | "__rdl_realloc" | "___rust_realloc" | "___rdl_realloc" | "realloc"
    ) || name.ends_with("___rust_realloc")
        || name.ends_with("___rdl_realloc")
}

pub(crate) fn alloc_kind(module: &Module, func: FuncId) -> Option<AllocKind> {
    let f = module.func(func);
    if f.body.is_some() || f.linkage != Linkage::Import {
        return None;
    }
    if f.sig.returns.len() != 1 || f.sig.returns[0].ty != Type::Ptr {
        return None;
    }
    let name = f.name.as_str();
    if f.sig.params.len() == 2 && f.sig.params[0].ty.is_int() && f.sig.params[1].ty.is_int() {
        if is_rust_alloc_name(name) {
            return Some(AllocKind::RustAlloc);
        }
        if is_rust_alloc_zeroed_name(name) {
            return Some(AllocKind::RustAllocZeroed);
        }
        if name == "calloc" {
            return Some(AllocKind::Calloc);
        }
    }
    if f.sig.params.len() == 1 && f.sig.params[0].ty.is_int() && name == "malloc" {
        return Some(AllocKind::Malloc);
    }
    None
}

pub(crate) fn is_rust_dealloc_func(module: &Module, func: FuncId) -> bool {
    let f = module.func(func);
    f.body.is_none()
        && f.linkage == Linkage::Import
        && f.sig.returns.is_empty()
        && f.sig.params.len() == 3
        && f.sig.params[0].ty == Type::Ptr
        && is_rust_dealloc_name(&f.name)
}

pub(crate) fn is_c_free_func(module: &Module, func: FuncId) -> bool {
    let f = module.func(func);
    f.body.is_none()
        && f.linkage == Linkage::Import
        && f.sig.returns.is_empty()
        && f.sig.params.len() == 1
        && f.sig.params[0].ty == Type::Ptr
        && f.name == "free"
}

pub(crate) fn is_dealloc_func(module: &Module, func: FuncId) -> bool {
    is_rust_dealloc_func(module, func) || is_c_free_func(module, func)
}

pub(crate) fn is_realloc_func(module: &Module, func: FuncId) -> bool {
    let f = module.func(func);
    f.body.is_none() && f.linkage == Linkage::Import && is_realloc_name(&f.name)
}

pub(crate) fn is_safe_escape_nocapture_import(name: &str) -> bool {
    is_nocapture_import(name) || name == "write"
}

pub struct Memory {
    pub escaped: Vec<bool>,
    pub slot_owner: Vec<u32>,
    pub owner: Vec<u32>,
    alloc_owner: Vec<u32>,
    alloc_escaped: Vec<bool>,
    entry_param: Vec<u32>,
    entry_noalias: Vec<bool>,
    data_entries: Vec<(u32, u32, bool)>,
}

fn resolve_body_datas(module: &Module, body: &Body, cfg: &Cfg) -> Vec<(u32, u32, bool)> {
    let mut entries: Vec<(u32, u32, bool)> = Vec::new();
    for &block in &cfg.rpo {
        for &inst in &body.blocks[block.index()].insts {
            if let InstData::DataAddr { data, .. } = body.insts[inst.index()] {
                let id = data.0;
                if entries.len() <= 8 {
                    if entries.iter().any(|&(k, _, _)| k == id) {
                        continue;
                    }
                    let resolved = module.resolve_data_alias(data);
                    entries.push((id, resolved.0, !module.datas[resolved.index()].mutable));
                } else {
                    entries.push((id, 0, false));
                }
            }
        }
    }
    if entries.len() > 8 {
        entries.sort_unstable_by_key(|&(id, _, _)| id);
        entries.dedup_by_key(|e| e.0);
        for entry in &mut entries {
            if entry.1 == 0 && !entry.2 {
                let resolved = module.resolve_data_alias(nanorust_ir::DataId(entry.0));
                entry.1 = resolved.0;
                entry.2 = !module.datas[resolved.index()].mutable;
            }
        }
    }
    entries
}

pub(crate) struct LoopMemoryBase {
    slot_owner: Vec<u32>,
    alloc_owner: Vec<u32>,
    alloc_escaped: Vec<bool>,
    entry_param: Vec<u32>,
    entry_noalias: Vec<bool>,
    data_entries: Vec<(u32, u32, bool)>,
    noalias_owner_base: Vec<u32>,
    noalias_base_captured: u64,
    noalias_block_captured: Vec<u64>,
    noalias_block_call_arg: Vec<u64>,
    noalias_wide: bool,
}

impl LoopMemoryBase {
    pub(crate) fn new(
        module: &Module,
        body: &Body,
        cfg: &Cfg,
        noalias: &[Option<u32>],
        nocapture: &[u64],
        slot_owner: Vec<u32>,
        has_any_escape: bool,
    ) -> LoopMemoryBase {
        let (alloc_owner, alloc_escaped) = alloc_owners(module, body, cfg);
        let has_allocs = !alloc_owner.is_empty();
        let has_noalias = noalias.iter().any(|x| x.is_some());
        let (entry_param, entry_noalias) = if has_noalias || has_any_escape || has_allocs {
            entry_param_owners(body, cfg, noalias, has_allocs)
        } else {
            (Vec::new(), Vec::new())
        };
        let data_entries = resolve_body_datas(module, body, cfg);
        let entry = body.entry();
        let param_count = body.blocks[entry.index()].params.len();
        let (noalias_owner_base, noalias_base_captured, noalias_block_captured, noalias_block_call_arg, noalias_wide) = if !has_noalias {
            (Vec::new(), 0, Vec::new(), Vec::new(), false)
        } else if param_count > 64 {
            (Vec::new(), 0, Vec::new(), Vec::new(), true)
        } else {
            let (base, base_cap, block_cap, block_call) = noalias_owners_precomputed(body, cfg, noalias, nocapture);
            (base, base_cap, block_cap, block_call, false)
        };
        LoopMemoryBase {
            slot_owner,
            alloc_owner,
            alloc_escaped,
            entry_param,
            entry_noalias,
            data_entries,
            noalias_owner_base,
            noalias_base_captured,
            noalias_block_captured,
            noalias_block_call_arg,
            noalias_wide,
        }
    }

    #[allow(clippy::too_many_arguments)]
    pub(crate) fn for_loop(
        &self,
        escaped: Vec<bool>,
        reaches: &[bool],
        in_loop: &[bool],
        body: &Body,
        cfg: &Cfg,
        noalias: &[Option<u32>],
        nocapture: &[u64],
    ) -> Memory {
        let owner = if self.noalias_wide {
            noalias_owners_scoped(body, cfg, noalias, Some(reaches), Some(in_loop), nocapture)
        } else if self.noalias_owner_base.is_empty() {
            Vec::new()
        } else {
            let mut captured = self.noalias_base_captured;
            if !armed(Canary::OptNoAlias) {
                for &block in &cfg.rpo {
                    let bi = block.index();
                    if reaches[bi] {
                        captured |= self.noalias_block_captured[bi];
                    }
                    if in_loop[bi] {
                        captured |= self.noalias_block_call_arg[bi];
                    }
                }
            } else {
                captured = 0;
            }
            if captured == 0 {
                self.noalias_owner_base.clone()
            } else {
                self.noalias_owner_base
                    .iter()
                    .map(|&idx| {
                        if idx != NO_OWNER && ((captured >> idx) & 1) != 0 {
                            NO_OWNER
                        } else {
                            idx
                        }
                    })
                    .collect()
            }
        };
        Memory {
            escaped,
            slot_owner: self.slot_owner.clone(),
            owner,
            alloc_owner: self.alloc_owner.clone(),
            alloc_escaped: self.alloc_escaped.clone(),
            entry_param: self.entry_param.clone(),
            entry_noalias: self.entry_noalias.clone(),
            data_entries: self.data_entries.clone(),
        }
    }
}

impl Memory {
    pub fn new_nc(module: &Module, body: &Body, cfg: &Cfg, noalias: &[Option<u32>], nocapture: &[u64]) -> Memory {
        let (slot_owner, escaped) = escapes_with_owners_nc(body, cfg, nocapture, &mut |_, _| {}, &mut |_, _| {});
        let (alloc_owner, alloc_escaped) = alloc_owners(module, body, cfg);
        let has_allocs = !alloc_owner.is_empty();
        let has_noalias = noalias.iter().any(|x| x.is_some());
        let has_escaped = escaped.iter().any(|&e| e);
        let (entry_param, entry_noalias) = if has_noalias || has_escaped || has_allocs {
            entry_param_owners(body, cfg, noalias, has_allocs)
        } else {
            (Vec::new(), Vec::new())
        };
        let data_entries = resolve_body_datas(module, body, cfg);
        let owner = if has_noalias {
            noalias_owners(body, cfg, noalias)
        } else {
            Vec::new()
        };
        Memory {
            escaped,
            slot_owner,
            owner,
            alloc_owner,
            alloc_escaped,
            entry_param,
            entry_noalias,
            data_entries,
        }
    }

    #[allow(dead_code)]
    pub fn with_loop_scope(
        escaped: Vec<bool>,
        reaches: &[bool],
        module: &Module,
        body: &Body,
        cfg: &Cfg,
        noalias: &[Option<u32>],
    ) -> Memory {
        let (slot_owner, _) = slot_owners(body, cfg);
        let (alloc_owner, alloc_escaped) = alloc_owners(module, body, cfg);
        let has_allocs = !alloc_owner.is_empty();
        let has_noalias = noalias.iter().any(|x| x.is_some());
        let has_escaped = escaped.iter().any(|&e| e);
        let (entry_param, entry_noalias) = if has_noalias || has_escaped || has_allocs {
            entry_param_owners(body, cfg, noalias, has_allocs)
        } else {
            (Vec::new(), Vec::new())
        };
        let data_entries = resolve_body_datas(module, body, cfg);
        let owner = if has_noalias {
            noalias_owners_scoped(body, cfg, noalias, Some(reaches), None, &[])
        } else {
            Vec::new()
        };
        Memory {
            escaped,
            slot_owner,
            owner,
            alloc_owner,
            alloc_escaped,
            entry_param,
            entry_noalias,
            data_entries,
        }
    }

    #[inline]
    fn lookup_data(&self, data: u32) -> Option<(u32, bool)> {
        if self.data_entries.len() <= 8 {
            for &(id, target, ro) in &self.data_entries {
                if id == data {
                    return Some((target, ro));
                }
            }
            None
        } else {
            self.data_entries.binary_search_by_key(&data, |&(id, _, _)| id).ok().map(|i| {
                let (_, target, ro) = self.data_entries[i];
                (target, ro)
            })
        }
    }

    pub fn is_readonly_data(&self, loc: Loc) -> bool {
        match loc.root {
            Root::Data(data) => self.lookup_data(data).is_some_and(|(_, ro)| ro),
            _ => false,
        }
    }

    pub fn slot_of(&self, loc: Loc) -> u32 {
        match loc.root {
            Root::Slot(slot) => slot,
            Root::Value(value) => self.slot_owner.get(value.index()).copied().unwrap_or(NO_OWNER),
            _ => NO_OWNER,
        }
    }

    pub fn noalias_param_bytes(&self, value: Value, noalias: &[Option<u32>]) -> Option<u32> {
        let owner = self.owner.get(value.index()).copied().unwrap_or(NO_OWNER);
        if owner == NO_OWNER {
            return None;
        }
        let bytes = noalias.get(owner as usize).copied().flatten()?;
        if bytes > 0 { Some(bytes) } else { None }
    }

    pub fn slot_of_value(&self, value: Value) -> u32 {
        self.slot_owner.get(value.index()).copied().unwrap_or(NO_OWNER)
    }

    fn owner_of(&self, loc: Loc) -> u32 {
        match loc.root {
            Root::Value(value) => self.owner.get(value.index()).copied().unwrap_or(NO_OWNER),
            _ => NO_OWNER,
        }
    }

    fn entry_param_of(&self, loc: Loc) -> u32 {
        match loc.root {
            Root::Value(value) => self.entry_param.get(value.index()).copied().unwrap_or(NO_OWNER),
            _ => NO_OWNER,
        }
    }

    fn alloc_of(&self, loc: Loc) -> u32 {
        match loc.root {
            Root::Value(value) => self.alloc_owner.get(value.index()).copied().unwrap_or(NO_OWNER),
            _ => NO_OWNER,
        }
    }

    pub fn may_alias(&self, a: Loc, b: Loc) -> bool {
        let (owner_a, owner_b) = (self.owner_of(a), self.owner_of(b));
        if owner_a != owner_b && (owner_a != NO_OWNER || owner_b != NO_OWNER) {
            return false;
        }
        let (pa, pb) = (self.entry_param_of(a), self.entry_param_of(b));
        if pa != NO_OWNER && pb != NO_OWNER && pa != pb && (self.entry_noalias[pa as usize] || self.entry_noalias[pb as usize]) {
            return false;
        }
        let (sa, sb) = (self.slot_of(a), self.slot_of(b));
        let (aa, ab) = (self.alloc_of(a), self.alloc_of(b));
        if aa != NO_OWNER || ab != NO_OWNER {
            if aa != NO_OWNER && ab != NO_OWNER {
                if aa != ab {
                    return false;
                }
                if a.size == u32::MAX || b.size == u32::MAX {
                    return true;
                }
                if a.root == b.root {
                    return a.offset < b.offset.saturating_add(i64::from(b.size)) && b.offset < a.offset.saturating_add(i64::from(a.size));
                }
                return true;
            }
            if aa != NO_OWNER {
                return !(sb != NO_OWNER || matches!(b.root, Root::Data(_)) || pb != NO_OWNER || !self.alloc_escaped[aa as usize]);
            }
            return !(sa != NO_OWNER || matches!(a.root, Root::Data(_)) || pa != NO_OWNER || !self.alloc_escaped[ab as usize]);
        }
        if sa != NO_OWNER && sb != NO_OWNER {
            if sa != sb {
                return false;
            }
            if a.size == u32::MAX || b.size == u32::MAX {
                return true;
            }
            if a.root == b.root {
                return a.offset < b.offset + i64::from(b.size) && b.offset < a.offset + i64::from(a.size);
            }
            return true;
        }
        if sa != NO_OWNER && !self.escaped[sa as usize] && sb == NO_OWNER {
            return false;
        }
        if sb != NO_OWNER && !self.escaped[sb as usize] && sa == NO_OWNER {
            return false;
        }
        let overlap = a.offset < b.offset + i64::from(b.size) && b.offset < a.offset + i64::from(a.size);
        match (a.root, b.root) {
            (x, y) if x == y => overlap,
            (Root::Data(da), Root::Data(db)) => {
                let ta = self.lookup_data(da).map_or(da, |(t, _)| t);
                let tb = self.lookup_data(db).map_or(db, |(t, _)| t);
                ta == tb && overlap
            }
            (Root::Slot(_), Root::Slot(_)) | (Root::Slot(_), Root::Data(_)) | (Root::Data(_), Root::Slot(_)) => false,
            (Root::Slot(slot), Root::Value(_)) => self.escaped[slot as usize] && pb == NO_OWNER,
            (Root::Value(_), Root::Slot(slot)) => self.escaped[slot as usize] && pa == NO_OWNER,
            _ => true,
        }
    }

    pub fn call_clobbers(&self, loc: Loc) -> bool {
        if self.is_readonly_data(loc) {
            return false;
        }
        if self.owner_of(loc) != NO_OWNER {
            return false;
        }
        let slot = self.slot_of(loc);
        if slot != NO_OWNER {
            return self.escaped[slot as usize];
        }
        let alloc = self.alloc_of(loc);
        if alloc != NO_OWNER {
            return self.alloc_escaped[alloc as usize];
        }
        true
    }

    pub fn call_observes(&self, loc: Loc, may_unwind: bool) -> bool {
        if may_unwind {
            let slot = self.slot_of(loc);
            if slot != NO_OWNER {
                return self.escaped[slot as usize];
            }
            let alloc = self.alloc_of(loc);
            if alloc != NO_OWNER {
                return self.alloc_escaped[alloc as usize];
            }
            return true;
        }
        self.call_clobbers(loc)
    }
}

const MIXED: u32 = u32::MAX - 1;
const NONE: u32 = u32::MAX - 2;
const UNSET: u32 = u32::MAX;

#[inline]
fn join_owner(dst: u32, src: u32) -> u32 {
    if src == UNSET {
        dst
    } else if dst == UNSET || dst == src {
        src
    } else {
        MIXED
    }
}

#[inline]
fn add_sub_owner(a: u32, b: u32, is_add: bool) -> u32 {
    match (a, b) {
        (NONE, NONE) => NONE,
        (x, NONE) if x < NONE => x,
        (NONE, x) if is_add && x < NONE => x,
        (UNSET, NONE) | (UNSET, UNSET) => UNSET,
        (NONE, UNSET) if is_add => UNSET,
        _ => MIXED,
    }
}

fn init_owner_lattice(body: &Body, cfg: &Cfg) -> Vec<u32> {
    let mut owner = vec![NONE; body.values.len()];
    let entry = body.entry();
    for &block in &cfg.rpo {
        if block == entry {
            continue;
        }
        for &param in &body.blocks[block.index()].params {
            owner[param.index()] = UNSET;
        }
    }
    owner
}

fn slot_owners(body: &Body, cfg: &Cfg) -> (Vec<u32>, Vec<bool>) {
    if body.slots.is_empty() {
        return (Vec::new(), Vec::new());
    }
    let mut owner = init_owner_lattice(body, cfg);
    let mut escaped = vec![false; body.slots.len()];
    let mut converged = false;
    for _ in 0..16 {
        let mut need_rerun = false;
        for &block in &cfg.rpo {
            let block_ord = cfg.order[block.index()];
            for &inst in &body.blocks[block.index()].insts {
                let data = body.insts[inst.index()];
                match data {
                    InstData::StackAddr { slot, .. } => {
                        owner[body.inst_results(inst)[0].index()] = slot.0;
                    }
                    InstData::Binary {
                        op: BinaryOp::Iadd | BinaryOp::Isub,
                        args,
                    } => {
                        let a = owner[args[0].index()];
                        let b = owner[args[1].index()];
                        let r = body.inst_results(inst)[0].index();
                        let next = add_sub_owner(a, b, matches!(data, InstData::Binary { op: BinaryOp::Iadd, .. }));
                        if next == MIXED {
                            if a < NONE {
                                escaped[a as usize] = true;
                            }
                            if b < NONE {
                                escaped[b as usize] = true;
                            }
                        }
                        owner[r] = next;
                    }
                    InstData::Cast {
                        op: CastOp::Bitcast,
                        to: Type::Ptr,
                        arg,
                    } if body.value_type(arg) == Type::Ptr => {
                        owner[body.inst_results(inst)[0].index()] = owner[arg.index()];
                    }
                    InstData::Select { args } => {
                        let a = owner[args[1].index()];
                        let b = owner[args[2].index()];
                        let r = body.inst_results(inst)[0].index();
                        let next = join_owner(a, b);
                        if next == MIXED {
                            if a < NONE {
                                escaped[a as usize] = true;
                            }
                            if b < NONE {
                                escaped[b as usize] = true;
                            }
                        }
                        owner[r] = next;
                    }
                    _ => {}
                }
                if data.is_terminator() {
                    crate::cfg::for_each_successor(body, inst, |call| {
                        let target = body.block_call(call).block;
                        let params = &body.blocks[target.index()].params;
                        if params.is_empty() {
                            return;
                        }
                        let is_back = cfg.order[target.index()] <= block_ord;
                        for (&arg, &param) in body.block_call_args(call).iter().zip(params) {
                            let src = owner[arg.index()];
                            let dst = owner[param.index()];
                            let next = join_owner(dst, src);
                            if next == MIXED {
                                if src < NONE {
                                    escaped[src as usize] = true;
                                }
                                if dst < NONE {
                                    escaped[dst as usize] = true;
                                }
                            }
                            if owner[param.index()] != next {
                                owner[param.index()] = next;
                                if is_back {
                                    need_rerun = true;
                                }
                            }
                        }
                    });
                }
            }
        }
        if !need_rerun {
            converged = true;
            break;
        }
    }
    if !converged {
        escaped.fill(true);
        owner.fill(NO_OWNER);
        return (owner, escaped);
    }
    for slot in owner.iter_mut() {
        if *slot >= NONE {
            *slot = NO_OWNER;
        }
    }
    (owner, escaped)
}

fn alloc_owners(module: &Module, body: &Body, cfg: &Cfg) -> (Vec<u32>, Vec<bool>) {
    let mut alloc_count = 0u32;
    let mut alloc_vals: Vec<(Value, u32)> = Vec::new();
    for &block in &cfg.rpo {
        for &inst in &body.blocks[block.index()].insts {
            let callee = match body.insts[inst.index()] {
                InstData::Call {
                    callee: Callee::Direct(f), ..
                }
                | InstData::Invoke {
                    callee: Callee::Direct(f), ..
                } => f,
                _ => continue,
            };
            if alloc_kind(module, callee).is_none() {
                continue;
            }
            let results = body.inst_results(inst);
            if results.len() == 1 && body.value_type(results[0]) == Type::Ptr {
                alloc_vals.push((results[0], alloc_count));
                alloc_count += 1;
            }
        }
    }
    if alloc_count == 0 {
        return (Vec::new(), Vec::new());
    }
    let mut owner = init_owner_lattice(body, cfg);
    for &(val, id) in &alloc_vals {
        owner[val.index()] = id;
    }
    let mut escaped = vec![false; alloc_count as usize];
    let mut converged = false;
    for _ in 0..16 {
        let mut need_rerun = false;
        for &block in &cfg.rpo {
            let block_ord = cfg.order[block.index()];
            for &inst in &body.blocks[block.index()].insts {
                let data = body.insts[inst.index()];
                match data {
                    InstData::Binary {
                        op: BinaryOp::Iadd | BinaryOp::Isub,
                        args,
                    } => {
                        let res = body.inst_results(inst)[0];
                        if body.value_type(res) != Type::Ptr {
                            continue;
                        }
                        let a = owner[args[0].index()];
                        let b = owner[args[1].index()];
                        let next = add_sub_owner(a, b, matches!(data, InstData::Binary { op: BinaryOp::Iadd, .. }));
                        if next == MIXED {
                            if a < NONE {
                                escaped[a as usize] = true;
                            }
                            if b < NONE {
                                escaped[b as usize] = true;
                            }
                        }
                        owner[res.index()] = next;
                    }
                    InstData::Cast {
                        op: CastOp::Bitcast,
                        to: Type::Ptr,
                        arg,
                    } if body.value_type(arg) == Type::Ptr => {
                        owner[body.inst_results(inst)[0].index()] = owner[arg.index()];
                    }
                    InstData::Select { args } => {
                        let res = body.inst_results(inst)[0];
                        if body.value_type(res) != Type::Ptr {
                            continue;
                        }
                        let a = owner[args[1].index()];
                        let b = owner[args[2].index()];
                        let next = join_owner(a, b);
                        if next == MIXED {
                            if a < NONE {
                                escaped[a as usize] = true;
                            }
                            if b < NONE {
                                escaped[b as usize] = true;
                            }
                        }
                        owner[res.index()] = next;
                    }
                    _ => {}
                }
                if data.is_terminator() {
                    crate::cfg::for_each_successor(body, inst, |call| {
                        let target = body.block_call(call).block;
                        let params = &body.blocks[target.index()].params;
                        if params.is_empty() {
                            return;
                        }
                        let is_back = cfg.order[target.index()] <= block_ord;
                        for (&arg, &param) in body.block_call_args(call).iter().zip(params) {
                            if body.value_type(param) != Type::Ptr {
                                continue;
                            }
                            let src = owner[arg.index()];
                            let dst = owner[param.index()];
                            let next = join_owner(dst, src);
                            if next == MIXED {
                                if src < NONE {
                                    escaped[src as usize] = true;
                                }
                                if dst < NONE {
                                    escaped[dst as usize] = true;
                                }
                            }
                            if owner[param.index()] != next {
                                owner[param.index()] = next;
                                if is_back {
                                    need_rerun = true;
                                }
                            }
                        }
                    });
                }
            }
        }
        if !need_rerun {
            converged = true;
            break;
        }
    }
    if !converged {
        escaped.fill(true);
        owner.fill(NO_OWNER);
        return (owner, escaped);
    }
    for entry in owner.iter_mut() {
        if *entry >= NONE {
            *entry = NO_OWNER;
        }
    }
    for &block in &cfg.rpo {
        for &inst in &body.blocks[block.index()].insts {
            let data = body.insts[inst.index()];
            match data {
                InstData::Load { .. } | InstData::Icmp { .. } => {}
                InstData::Binary {
                    op: BinaryOp::Iadd | BinaryOp::Isub,
                    args,
                } => {
                    let a = owner[args[0].index()];
                    let b = owner[args[1].index()];
                    if body.value_type(body.inst_results(inst)[0]) != Type::Ptr {
                        if a != NO_OWNER {
                            escaped[a as usize] = true;
                        }
                        if b != NO_OWNER {
                            escaped[b as usize] = true;
                        }
                    } else if a != NO_OWNER && b != NO_OWNER {
                        escaped[a as usize] = true;
                        escaped[b as usize] = true;
                    } else if matches!(data, InstData::Binary { op: BinaryOp::Isub, .. }) && b != NO_OWNER {
                        escaped[b as usize] = true;
                    }
                }
                InstData::Cast {
                    op: CastOp::Bitcast,
                    to: Type::Ptr,
                    arg,
                } if body.value_type(arg) == Type::Ptr => {}
                InstData::Select { args } => {
                    let c = owner[args[0].index()];
                    if c != NO_OWNER {
                        escaped[c as usize] = true;
                    }
                    let a = owner[args[1].index()];
                    let b = owner[args[2].index()];
                    if body.value_type(body.inst_results(inst)[0]) != Type::Ptr || a != b {
                        if a != NO_OWNER {
                            escaped[a as usize] = true;
                        }
                        if b != NO_OWNER {
                            escaped[b as usize] = true;
                        }
                    }
                }
                InstData::Store { args, .. } => {
                    let s = owner[args[0].index()];
                    if s != NO_OWNER {
                        escaped[s as usize] = true;
                    }
                }
                InstData::Memcpy { args } | InstData::Memmove { args } => {
                    let s = owner[args[2].index()];
                    if s != NO_OWNER {
                        escaped[s as usize] = true;
                    }
                }
                InstData::Memset { args } => {
                    for &v in &args[1..] {
                        let s = owner[v.index()];
                        if s != NO_OWNER {
                            escaped[s as usize] = true;
                        }
                    }
                }
                InstData::Jump { .. } | InstData::Brif { .. } | InstData::Switch { .. } => {
                    if let InstData::Switch { arg, .. } = data {
                        let s = owner[arg.index()];
                        if s != NO_OWNER {
                            escaped[s as usize] = true;
                        }
                    }
                    crate::cfg::for_each_successor(body, inst, |call| {
                        let target = body.block_call(call).block;
                        let params = &body.blocks[target.index()].params;
                        for (&arg, &param) in body.block_call_args(call).iter().zip(params) {
                            let s = owner[arg.index()];
                            if s != NO_OWNER && owner[param.index()] != s {
                                escaped[s as usize] = true;
                            }
                        }
                    });
                }
                _ => {
                    body.for_each_arg(inst, |value| {
                        let s = owner[value.index()];
                        if s != NO_OWNER {
                            escaped[s as usize] = true;
                        }
                    });
                    if data.is_terminator() {
                        crate::cfg::for_each_successor(body, inst, |call| {
                            let target = body.block_call(call).block;
                            let params = &body.blocks[target.index()].params;
                            for (&arg, &param) in body.block_call_args(call).iter().zip(params) {
                                let s = owner[arg.index()];
                                if s != NO_OWNER && owner[param.index()] != s {
                                    escaped[s as usize] = true;
                                }
                            }
                        });
                    }
                }
            }
        }
    }
    (owner, escaped)
}

fn entry_param_owners(body: &Body, cfg: &Cfg, noalias: &[Option<u32>], has_allocs: bool) -> (Vec<u32>, Vec<bool>) {
    let entry = body.entry();
    let params = &body.blocks[entry.index()].params;
    let mut entry_noalias = vec![false; params.len()];
    let mut has_any = false;
    let mut has_ptr = false;
    for (index, param) in params.iter().enumerate() {
        if body.value_type(*param) == Type::Ptr {
            has_ptr = true;
            if noalias.get(index).copied().flatten().is_some() {
                entry_noalias[index] = true;
                has_any = true;
            }
        }
    }
    if !has_ptr || (!has_any && body.slots.is_empty() && !has_allocs) {
        return (Vec::new(), entry_noalias);
    }
    let mut entry_param = init_owner_lattice(body, cfg);
    for (index, param) in params.iter().enumerate() {
        if body.value_type(*param) == Type::Ptr {
            entry_param[param.index()] = index as u32;
        }
    }
    let mut converged = false;
    for _ in 0..16 {
        let mut need_rerun = false;
        for &block in &cfg.rpo {
            let block_ord = cfg.order[block.index()];
            for &inst in &body.blocks[block.index()].insts {
                let data = body.insts[inst.index()];
                match data {
                    InstData::Binary {
                        op: BinaryOp::Iadd | BinaryOp::Isub,
                        args,
                    } => {
                        let r = body.inst_results(inst)[0].index();
                        if body.value_type(body.inst_results(inst)[0]) != Type::Ptr {
                            continue;
                        }
                        let a = entry_param[args[0].index()];
                        let b = entry_param[args[1].index()];
                        entry_param[r] = add_sub_owner(a, b, matches!(data, InstData::Binary { op: BinaryOp::Iadd, .. }));
                    }
                    InstData::Cast {
                        op: CastOp::Bitcast,
                        to: Type::Ptr,
                        arg,
                    } if body.value_type(arg) == Type::Ptr => {
                        entry_param[body.inst_results(inst)[0].index()] = entry_param[arg.index()];
                    }
                    InstData::Select { args } => {
                        let r = body.inst_results(inst)[0].index();
                        if body.value_type(body.inst_results(inst)[0]) != Type::Ptr {
                            continue;
                        }
                        entry_param[r] = join_owner(entry_param[args[1].index()], entry_param[args[2].index()]);
                    }
                    _ => {}
                }
                if data.is_terminator() {
                    crate::cfg::for_each_successor(body, inst, |call| {
                        let target = body.block_call(call).block;
                        let target_params = &body.blocks[target.index()].params;
                        if target_params.is_empty() {
                            return;
                        }
                        let is_back = cfg.order[target.index()] <= block_ord;
                        for (&arg, &param) in body.block_call_args(call).iter().zip(target_params) {
                            if body.value_type(param) != Type::Ptr {
                                continue;
                            }
                            let src = entry_param[arg.index()];
                            let dst = entry_param[param.index()];
                            let next = join_owner(dst, src);
                            if entry_param[param.index()] != next {
                                entry_param[param.index()] = next;
                                if is_back {
                                    need_rerun = true;
                                }
                            }
                        }
                    });
                }
            }
        }
        if !need_rerun {
            converged = true;
            break;
        }
    }
    if !converged {
        entry_param.fill(NO_OWNER);
        return (entry_param, entry_noalias);
    }
    for slot in entry_param.iter_mut() {
        if *slot >= NONE {
            *slot = NO_OWNER;
        }
    }
    (entry_param, entry_noalias)
}

pub fn escaped_slots(body: &Body, cfg: &Cfg) -> Vec<bool> {
    escapes(body, cfg, &mut |_, _| {})
}

pub fn escapes(body: &Body, cfg: &Cfg, seen: &mut dyn FnMut(u32, Block)) -> Vec<bool> {
    escapes_with_owners(body, cfg, seen).1
}

#[allow(dead_code)]
pub fn escapes_nc(
    body: &Body,
    cfg: &Cfg,
    nocapture: &[u64],
    seen: &mut dyn FnMut(u32, Block),
    call_arg: &mut dyn FnMut(u32, Block),
) -> Vec<bool> {
    escapes_with_owners_nc(body, cfg, nocapture, seen, call_arg).1
}

fn escapes_with_owners(body: &Body, cfg: &Cfg, seen: &mut dyn FnMut(u32, Block)) -> (Vec<u32>, Vec<bool>) {
    escapes_with_owners_nc(body, cfg, &[], seen, &mut |_, _| {})
}

pub(crate) fn escapes_with_owners_nc(
    body: &Body,
    cfg: &Cfg,
    nocapture: &[u64],
    seen: &mut dyn FnMut(u32, Block),
    call_arg: &mut dyn FnMut(u32, Block),
) -> (Vec<u32>, Vec<bool>) {
    if body.slots.is_empty() {
        return (Vec::new(), Vec::new());
    }
    let (addr, mut escaped) = slot_owners(body, cfg);
    for (slot, &esc) in escaped.iter().enumerate() {
        if esc {
            seen(slot as u32, body.entry());
        }
    }
    for &block in &cfg.rpo {
        for &inst in &body.blocks[block.index()].insts {
            let data = body.insts[inst.index()];
            match data {
                InstData::StackAddr { .. } | InstData::Load { .. } | InstData::Icmp { .. } => {}
                InstData::Binary {
                    op: BinaryOp::Iadd | BinaryOp::Isub,
                    args,
                } => {
                    let a = addr[args[0].index()];
                    let b = addr[args[1].index()];
                    if a != NO_OWNER && b != NO_OWNER {
                        escaped[a as usize] = true;
                        seen(a, block);
                        escaped[b as usize] = true;
                        seen(b, block);
                    } else if matches!(data, InstData::Binary { op: BinaryOp::Isub, .. }) && b != NO_OWNER {
                        escaped[b as usize] = true;
                        seen(b, block);
                    }
                }
                InstData::Cast {
                    op: CastOp::Bitcast,
                    to: Type::Ptr,
                    arg,
                } if body.value_type(arg) == Type::Ptr => {}
                InstData::Select { args } => {
                    let c = addr[args[0].index()];
                    if c != NO_OWNER {
                        escaped[c as usize] = true;
                        seen(c, block);
                    }
                    let a = addr[args[1].index()];
                    let b = addr[args[2].index()];
                    if a != b {
                        if a != NO_OWNER {
                            escaped[a as usize] = true;
                            seen(a, block);
                        }
                        if b != NO_OWNER {
                            escaped[b as usize] = true;
                            seen(b, block);
                        }
                    }
                }
                InstData::Store { args, .. } => {
                    let s = addr[args[0].index()];
                    if s != NO_OWNER {
                        escaped[s as usize] = true;
                        seen(s, block);
                    }
                }
                InstData::Memcpy { args } | InstData::Memmove { args } => {
                    let s = addr[args[2].index()];
                    if s != NO_OWNER {
                        escaped[s as usize] = true;
                        seen(s, block);
                    }
                }
                InstData::Memset { args } => {
                    for &v in &args[1..] {
                        let s = addr[v.index()];
                        if s != NO_OWNER {
                            escaped[s as usize] = true;
                            seen(s, block);
                        }
                    }
                }
                InstData::Jump { .. } | InstData::Brif { .. } | InstData::Switch { .. } => {
                    match data {
                        InstData::Brif { cond, .. } => {
                            let s = addr[cond.index()];
                            if s != NO_OWNER {
                                escaped[s as usize] = true;
                                seen(s, block);
                            }
                        }
                        InstData::Switch { arg, .. } => {
                            let s = addr[arg.index()];
                            if s != NO_OWNER {
                                escaped[s as usize] = true;
                                seen(s, block);
                            }
                        }
                        _ => {}
                    }
                    crate::cfg::for_each_successor(body, inst, |call| {
                        let target = body.block_call(call).block;
                        let params = &body.blocks[target.index()].params;
                        for (&arg, &param) in body.block_call_args(call).iter().zip(params) {
                            let s = addr[arg.index()];
                            if s != NO_OWNER && addr[param.index()] != s {
                                escaped[s as usize] = true;
                                seen(s, block);
                            }
                        }
                    });
                }
                InstData::Call {
                    callee: nanorust_ir::Callee::Direct(func),
                    args,
                }
                | InstData::TailCall {
                    callee: nanorust_ir::Callee::Direct(func),
                    args,
                } => {
                    let mask = nocapture.get(func.index()).copied().unwrap_or(0);
                    for (arg_idx, &arg) in body.list(args).iter().enumerate() {
                        let s = addr[arg.index()];
                        if s != NO_OWNER {
                            if arg_idx < 64 && ((mask >> arg_idx) & 1) != 0 {
                                call_arg(s, block);
                            } else {
                                escaped[s as usize] = true;
                                seen(s, block);
                            }
                        }
                    }
                }
                InstData::Invoke { callee, args, .. } => {
                    let mask = match callee {
                        nanorust_ir::Callee::Direct(func) => nocapture.get(func.index()).copied().unwrap_or(0),
                        _ => 0,
                    };
                    for (arg_idx, &arg) in body.list(args).iter().enumerate() {
                        let s = addr[arg.index()];
                        if s != NO_OWNER {
                            if arg_idx < 64 && ((mask >> arg_idx) & 1) != 0 {
                                call_arg(s, block);
                            } else {
                                escaped[s as usize] = true;
                                seen(s, block);
                            }
                        }
                    }
                    crate::cfg::for_each_successor(body, inst, |call| {
                        let target = body.block_call(call).block;
                        let params = &body.blocks[target.index()].params;
                        for (&arg, &param) in body.block_call_args(call).iter().zip(params) {
                            let s = addr[arg.index()];
                            if s != NO_OWNER && addr[param.index()] != s {
                                escaped[s as usize] = true;
                                seen(s, block);
                            }
                        }
                    });
                }
                _ => {
                    body.for_each_arg(inst, |value| {
                        let s = addr[value.index()];
                        if s != NO_OWNER {
                            escaped[s as usize] = true;
                            seen(s, block);
                        }
                    });
                    if data.is_terminator() {
                        crate::cfg::for_each_successor(body, inst, |call| {
                            let target = body.block_call(call).block;
                            let params = &body.blocks[target.index()].params;
                            for (&arg, &param) in body.block_call_args(call).iter().zip(params) {
                                let s = addr[arg.index()];
                                if s != NO_OWNER && addr[param.index()] != s {
                                    escaped[s as usize] = true;
                                    seen(s, block);
                                }
                            }
                        });
                    }
                }
            }
        }
    }
    (addr, escaped)
}

fn noalias_owners(body: &Body, cfg: &Cfg, noalias: &[Option<u32>]) -> Vec<u32> {
    noalias_owners_scoped(body, cfg, noalias, None, None, &[])
}

fn noalias_owners_scoped(
    body: &Body,
    cfg: &Cfg,
    noalias: &[Option<u32>],
    reaches: Option<&[bool]>,
    in_loop: Option<&[bool]>,
    nocapture: &[u64],
) -> Vec<u32> {
    let entry = body.entry();
    let params = &body.blocks[entry.index()].params;
    if !(0..params.len()).any(|index| noalias.get(index).copied().flatten().is_some()) {
        return Vec::new();
    }
    let planted = armed(Canary::OptNoAlias);
    let mut owner = init_owner_lattice(body, cfg);
    for (index, param) in params.iter().enumerate() {
        if body.value_type(*param) == Type::Ptr && noalias.get(index).copied().flatten().is_some() {
            owner[param.index()] = index as u32;
        }
    }
    let mut captured = vec![false; params.len()];
    let mut converged = false;
    for _ in 0..16 {
        let mut need_rerun = false;
        for &block in &cfg.rpo {
            let block_ord = cfg.order[block.index()];
            for &inst in &body.blocks[block.index()].insts {
                let data = body.insts[inst.index()];
                match data {
                    InstData::Binary {
                        op: BinaryOp::Iadd | BinaryOp::Isub,
                        args,
                    } => {
                        let (a, b) = (owner[args[0].index()], owner[args[1].index()]);
                        owner[body.inst_results(inst)[0].index()] =
                            add_sub_owner(a, b, matches!(data, InstData::Binary { op: BinaryOp::Iadd, .. }));
                    }
                    InstData::Cast {
                        op: CastOp::Bitcast,
                        to: Type::Ptr,
                        arg,
                    } if body.value_type(arg) == Type::Ptr => {
                        owner[body.inst_results(inst)[0].index()] = owner[arg.index()];
                    }
                    InstData::Select { args } => {
                        owner[body.inst_results(inst)[0].index()] = join_owner(owner[args[1].index()], owner[args[2].index()]);
                    }
                    _ => {}
                }
                if data.is_terminator() {
                    crate::cfg::for_each_successor(body, inst, |call| {
                        let target = body.block_call(call).block;
                        let target_params = &body.blocks[target.index()].params;
                        if target_params.is_empty() {
                            return;
                        }
                        let is_back = cfg.order[target.index()] <= block_ord;
                        for (&arg, &param) in body.block_call_args(call).iter().zip(target_params) {
                            let src = owner[arg.index()];
                            let dst = owner[param.index()];
                            let next = join_owner(dst, src);
                            if next == MIXED {
                                if src < NONE {
                                    captured[src as usize] = true;
                                }
                                if dst < NONE {
                                    captured[dst as usize] = true;
                                }
                            }
                            if owner[param.index()] != next {
                                owner[param.index()] = next;
                                if is_back {
                                    need_rerun = true;
                                }
                            }
                        }
                    });
                }
            }
        }
        if !need_rerun {
            converged = true;
            break;
        }
    }
    if !converged {
        return Vec::new();
    }
    for slot in owner.iter_mut() {
        if *slot >= NONE {
            *slot = NO_OWNER;
        }
    }
    let capture = |owner: &[u32], value: Value, captured: &mut [bool]| {
        let index = owner[value.index()];
        if index < NONE {
            captured[index as usize] = true;
        }
    };
    for &block in &cfg.rpo {
        if reaches.is_some_and(|r| !r[block.index()]) {
            continue;
        }
        for &inst in &body.blocks[block.index()].insts {
            let data = body.insts[inst.index()];
            match data {
                InstData::Binary {
                    op: BinaryOp::Iadd | BinaryOp::Isub,
                    args,
                } => {
                    let (a, b) = (owner[args[0].index()], owner[args[1].index()]);
                    if a != NO_OWNER && b != NO_OWNER {
                        capture(&owner, args[0], &mut captured);
                        capture(&owner, args[1], &mut captured);
                    } else if matches!(data, InstData::Binary { op: BinaryOp::Isub, .. }) && b != NO_OWNER {
                        capture(&owner, args[1], &mut captured);
                    }
                }
                InstData::Cast {
                    op: CastOp::Bitcast,
                    to: Type::Ptr,
                    arg,
                } if body.value_type(arg) == Type::Ptr => {}
                InstData::Load { .. } | InstData::Icmp { .. } => {}
                InstData::Memcpy { args } | InstData::Memmove { args } => capture(&owner, args[2], &mut captured),
                InstData::Memset { args } => {
                    capture(&owner, args[1], &mut captured);
                    capture(&owner, args[2], &mut captured);
                }
                InstData::Store { args, .. } => capture(&owner, args[0], &mut captured),
                InstData::Select { args } => {
                    capture(&owner, args[0], &mut captured);
                    if owner[args[1].index()] != owner[args[2].index()] {
                        capture(&owner, args[1], &mut captured);
                        capture(&owner, args[2], &mut captured);
                    }
                }
                InstData::Return { .. } => {}
                InstData::Jump { .. } | InstData::Brif { .. } | InstData::Switch { .. } => {
                    match data {
                        InstData::Brif { cond, .. } => capture(&owner, cond, &mut captured),
                        InstData::Switch { arg, .. } => capture(&owner, arg, &mut captured),
                        _ => {}
                    }
                    crate::cfg::for_each_successor(body, inst, |call| {
                        let target = body.block_call(call).block;
                        let target_params = &body.blocks[target.index()].params;
                        for (&arg, &param) in body.block_call_args(call).iter().zip(target_params) {
                            let src = owner[arg.index()];
                            if src < MIXED && owner[param.index()] != src {
                                captured[src as usize] = true;
                            }
                        }
                    });
                }
                InstData::Call { callee, args } | InstData::TailCall { callee, args } => {
                    let nc_mask = match callee {
                        nanorust_ir::Callee::Direct(func) => nocapture.get(func.index()).copied().unwrap_or(0),
                        nanorust_ir::Callee::Indirect(_) => 0,
                    };
                    let block_in_loop = in_loop.is_none_or(|il| il[block.index()]);
                    for (arg_idx, &arg) in body.list(args).iter().enumerate() {
                        let is_nc = arg_idx < 64 && ((nc_mask >> arg_idx) & 1) != 0;
                        if !is_nc || block_in_loop {
                            capture(&owner, arg, &mut captured);
                        }
                    }
                }
                InstData::Invoke { callee, args, .. } => {
                    let nc_mask = match callee {
                        nanorust_ir::Callee::Direct(func) => nocapture.get(func.index()).copied().unwrap_or(0),
                        nanorust_ir::Callee::Indirect(_) => 0,
                    };
                    let block_in_loop = in_loop.is_none_or(|il| il[block.index()]);
                    for (arg_idx, &arg) in body.list(args).iter().enumerate() {
                        let is_nc = arg_idx < 64 && ((nc_mask >> arg_idx) & 1) != 0;
                        if !is_nc || block_in_loop {
                            capture(&owner, arg, &mut captured);
                        }
                    }
                    crate::cfg::for_each_successor(body, inst, |call| {
                        let target = body.block_call(call).block;
                        let target_params = &body.blocks[target.index()].params;
                        for (&arg, &param) in body.block_call_args(call).iter().zip(target_params) {
                            let src = owner[arg.index()];
                            if src < MIXED && owner[param.index()] != src {
                                captured[src as usize] = true;
                            }
                        }
                    });
                }
                _ => {
                    body.for_each_arg(inst, |value| capture(&owner, value, &mut captured));
                    if data.is_terminator() {
                        crate::cfg::for_each_successor(body, inst, |call| {
                            for value in body.block_call_args(call) {
                                capture(&owner, *value, &mut captured);
                            }
                        });
                    }
                }
            }
        }
    }
    if planted {
        captured.iter_mut().for_each(|flag| *flag = false);
    }
    for index in owner.iter_mut() {
        if *index == MIXED || (*index != NO_OWNER && captured[*index as usize]) {
            *index = NO_OWNER;
        }
    }
    owner
}

fn noalias_owners_precomputed(body: &Body, cfg: &Cfg, noalias: &[Option<u32>], nocapture: &[u64]) -> (Vec<u32>, u64, Vec<u64>, Vec<u64>) {
    let entry = body.entry();
    let params = &body.blocks[entry.index()].params;
    if !(0..params.len()).any(|index| noalias.get(index).copied().flatten().is_some()) {
        return (Vec::new(), 0, Vec::new(), Vec::new());
    }
    let mut owner = init_owner_lattice(body, cfg);
    for (index, param) in params.iter().enumerate() {
        if body.value_type(*param) == Type::Ptr && noalias.get(index).copied().flatten().is_some() {
            owner[param.index()] = index as u32;
        }
    }
    let mut base_captured = 0u64;
    let mut converged = false;
    for _ in 0..16 {
        let mut need_rerun = false;
        for &block in &cfg.rpo {
            let block_ord = cfg.order[block.index()];
            for &inst in &body.blocks[block.index()].insts {
                let data = body.insts[inst.index()];
                match data {
                    InstData::Binary {
                        op: BinaryOp::Iadd | BinaryOp::Isub,
                        args,
                    } => {
                        let (a, b) = (owner[args[0].index()], owner[args[1].index()]);
                        owner[body.inst_results(inst)[0].index()] =
                            add_sub_owner(a, b, matches!(data, InstData::Binary { op: BinaryOp::Iadd, .. }));
                    }
                    InstData::Cast {
                        op: CastOp::Bitcast,
                        to: Type::Ptr,
                        arg,
                    } if body.value_type(arg) == Type::Ptr => {
                        owner[body.inst_results(inst)[0].index()] = owner[arg.index()];
                    }
                    InstData::Select { args } => {
                        owner[body.inst_results(inst)[0].index()] = join_owner(owner[args[1].index()], owner[args[2].index()]);
                    }
                    _ => {}
                }
                if data.is_terminator() {
                    crate::cfg::for_each_successor(body, inst, |call| {
                        let target = body.block_call(call).block;
                        let target_params = &body.blocks[target.index()].params;
                        if target_params.is_empty() {
                            return;
                        }
                        let is_back = cfg.order[target.index()] <= block_ord;
                        for (&arg, &param) in body.block_call_args(call).iter().zip(target_params) {
                            let src = owner[arg.index()];
                            let dst = owner[param.index()];
                            let next = join_owner(dst, src);
                            if next == MIXED {
                                if src < NONE {
                                    base_captured |= 1u64 << src;
                                }
                                if dst < NONE {
                                    base_captured |= 1u64 << dst;
                                }
                            }
                            if owner[param.index()] != next {
                                owner[param.index()] = next;
                                if is_back {
                                    need_rerun = true;
                                }
                            }
                        }
                    });
                }
            }
        }
        if !need_rerun {
            converged = true;
            break;
        }
    }
    if !converged {
        return (Vec::new(), 0, Vec::new(), Vec::new());
    }
    for slot in owner.iter_mut() {
        if *slot >= NONE {
            *slot = NO_OWNER;
        }
    }
    let mut block_captured = vec![0u64; body.blocks.len()];
    let mut block_call_arg = vec![0u64; body.blocks.len()];
    let capture_bit = |owner: &[u32], value: Value, mask: &mut u64| {
        let index = owner[value.index()];
        if index < NONE {
            *mask |= 1u64 << index;
        }
    };
    for &block in &cfg.rpo {
        let mut mask = 0u64;
        let mut call_arg_mask = 0u64;
        for &inst in &body.blocks[block.index()].insts {
            let data = body.insts[inst.index()];
            match data {
                InstData::Binary {
                    op: BinaryOp::Iadd | BinaryOp::Isub,
                    args,
                } => {
                    let (a, b) = (owner[args[0].index()], owner[args[1].index()]);
                    if a != NO_OWNER && b != NO_OWNER {
                        capture_bit(&owner, args[0], &mut mask);
                        capture_bit(&owner, args[1], &mut mask);
                    } else if matches!(data, InstData::Binary { op: BinaryOp::Isub, .. }) && b != NO_OWNER {
                        capture_bit(&owner, args[1], &mut mask);
                    }
                }
                InstData::Cast {
                    op: CastOp::Bitcast,
                    to: Type::Ptr,
                    arg,
                } if body.value_type(arg) == Type::Ptr => {}
                InstData::Load { .. } | InstData::Icmp { .. } => {}
                InstData::Memcpy { args } | InstData::Memmove { args } => capture_bit(&owner, args[2], &mut mask),
                InstData::Memset { args } => {
                    capture_bit(&owner, args[1], &mut mask);
                    capture_bit(&owner, args[2], &mut mask);
                }
                InstData::Store { args, .. } => capture_bit(&owner, args[0], &mut mask),
                InstData::Select { args } => {
                    capture_bit(&owner, args[0], &mut mask);
                    if owner[args[1].index()] != owner[args[2].index()] {
                        capture_bit(&owner, args[1], &mut mask);
                        capture_bit(&owner, args[2], &mut mask);
                    }
                }
                InstData::Return { .. } => {}
                InstData::Jump { .. } | InstData::Brif { .. } | InstData::Switch { .. } => {
                    match data {
                        InstData::Brif { cond, .. } => capture_bit(&owner, cond, &mut mask),
                        InstData::Switch { arg, .. } => capture_bit(&owner, arg, &mut mask),
                        _ => {}
                    }
                    crate::cfg::for_each_successor(body, inst, |call| {
                        let target = body.block_call(call).block;
                        let target_params = &body.blocks[target.index()].params;
                        for (&arg, &param) in body.block_call_args(call).iter().zip(target_params) {
                            let src = owner[arg.index()];
                            if src < MIXED && owner[param.index()] != src {
                                mask |= 1u64 << src;
                            }
                        }
                    });
                }
                InstData::Call { callee, args } | InstData::TailCall { callee, args } => {
                    let nc_mask = match callee {
                        nanorust_ir::Callee::Direct(func) => nocapture.get(func.index()).copied().unwrap_or(0),
                        nanorust_ir::Callee::Indirect(_) => 0,
                    };
                    for (arg_idx, &arg) in body.list(args).iter().enumerate() {
                        if arg_idx < 64 && ((nc_mask >> arg_idx) & 1) != 0 {
                            capture_bit(&owner, arg, &mut call_arg_mask);
                        } else {
                            capture_bit(&owner, arg, &mut mask);
                        }
                    }
                }
                InstData::Invoke { callee, args, .. } => {
                    let nc_mask = match callee {
                        nanorust_ir::Callee::Direct(func) => nocapture.get(func.index()).copied().unwrap_or(0),
                        nanorust_ir::Callee::Indirect(_) => 0,
                    };
                    for (arg_idx, &arg) in body.list(args).iter().enumerate() {
                        if arg_idx < 64 && ((nc_mask >> arg_idx) & 1) != 0 {
                            capture_bit(&owner, arg, &mut call_arg_mask);
                        } else {
                            capture_bit(&owner, arg, &mut mask);
                        }
                    }
                    crate::cfg::for_each_successor(body, inst, |call| {
                        let target = body.block_call(call).block;
                        let target_params = &body.blocks[target.index()].params;
                        for (&arg, &param) in body.block_call_args(call).iter().zip(target_params) {
                            let src = owner[arg.index()];
                            if src < MIXED && owner[param.index()] != src {
                                mask |= 1u64 << src;
                            }
                        }
                    });
                }
                _ => {
                    body.for_each_arg(inst, |value| capture_bit(&owner, value, &mut mask));
                    if data.is_terminator() {
                        crate::cfg::for_each_successor(body, inst, |call| {
                            for value in body.block_call_args(call) {
                                capture_bit(&owner, *value, &mut mask);
                            }
                        });
                    }
                }
            }
        }
        block_captured[block.index()] = mask;
        block_call_arg[block.index()] = call_arg_mask;
    }
    (owner, base_captured, block_captured, block_call_arg)
}

pub fn is_readonly_import(name: &str) -> bool {
    if is_alloc_shim_marker(name) {
        return true;
    }
    matches!(
        name,
        "memcmp"
            | "bcmp"
            | "strlen"
            | "memchr"
            | "memrchr"
            | "strnlen"
            | "strcmp"
            | "strncmp"
            | "__rust_no_alloc_shim_is_unstable_v2"
            | "sqrt"
            | "sqrtf"
            | "fabs"
            | "fabsf"
            | "floor"
            | "floorf"
            | "ceil"
            | "ceilf"
            | "trunc"
            | "truncf"
            | "round"
            | "roundf"
            | "fma"
            | "fmaf"
            | "sin"
            | "cos"
            | "tan"
            | "exp"
            | "exp2"
            | "log"
            | "log2"
            | "log10"
            | "pow"
            | "sinf"
            | "cosf"
            | "tanf"
            | "expf"
            | "exp2f"
            | "logf"
            | "log2f"
            | "log10f"
            | "powf"
            | "copysign"
            | "copysignf"
            | "cbrt"
            | "cbrtf"
            | "hypot"
            | "hypotf"
            | "expm1"
            | "expm1f"
            | "log1p"
            | "log1pf"
            | "asin"
            | "asinf"
            | "acos"
            | "acosf"
            | "atan"
            | "atanf"
            | "atan2"
            | "atan2f"
            | "sinh"
            | "sinhf"
            | "cosh"
            | "coshf"
            | "tanh"
            | "tanhf"
            | "fmod"
            | "fmodf"
            | "fmin"
            | "fminf"
            | "fmax"
            | "fmaxf"
            | "rint"
            | "rintf"
            | "nearbyint"
            | "nearbyintf"
    )
}

pub fn call_may_unwind(callee: Callee, nounwind: &[bool]) -> bool {
    !matches!(callee, Callee::Direct(func) if nounwind.get(func.index()).copied().unwrap_or(false))
}

pub fn is_readonly_call(module: &Module, readonly: &[bool], data: InstData) -> bool {
    match data {
        InstData::Call {
            callee: nanorust_ir::Callee::Direct(f),
            ..
        }
        | InstData::TailCall {
            callee: nanorust_ir::Callee::Direct(f),
            ..
        }
        | InstData::Invoke {
            callee: nanorust_ir::Callee::Direct(f),
            ..
        } => {
            if let Some(&flag) = readonly.get(f.index()) {
                return flag;
            }
            let func = module.func(f);
            func.linkage == nanorust_ir::Linkage::Import && is_readonly_import(&func.name)
        }
        _ => false,
    }
}

fn local_slot_of(body: &Body, mut value: Value) -> Option<u32> {
    for _ in 0..ROOT_CHAIN_MAX {
        match def_data(body, value) {
            Some(InstData::StackAddr { slot, .. }) => return Some(slot.0),
            Some(InstData::Binary {
                op: BinaryOp::Iadd | BinaryOp::Isub,
                args,
            }) => {
                if iconst_of(body, args[1]).is_some() {
                    value = args[0];
                } else if matches!(def_data(body, value), Some(InstData::Binary { op: BinaryOp::Iadd, .. }))
                    && iconst_of(body, args[0]).is_some()
                {
                    value = args[1];
                } else {
                    return None;
                }
            }
            Some(InstData::Cast {
                op: CastOp::Bitcast,
                to: Type::Ptr,
                arg,
            }) if body.value_type(arg) == Type::Ptr => {
                value = arg;
            }
            _ => return None,
        }
    }
    None
}

fn compute_local_slot_escaped(body: &Body, slot_escaped: &mut Vec<bool>) {
    slot_escaped.clear();
    slot_escaped.resize(body.slots.len(), false);
    if body.slots.is_empty() {
        return;
    }
    for &block in &body.layout {
        for &inst in &body.blocks[block.index()].insts {
            let data = body.insts[inst.index()];
            match data {
                InstData::Load { .. } | InstData::Icmp { .. } => {}
                InstData::Cast {
                    op: CastOp::Bitcast,
                    to: Type::Ptr,
                    arg,
                } if body.value_type(arg) == Type::Ptr => {}
                InstData::Binary {
                    op: BinaryOp::Iadd | BinaryOp::Isub,
                    args,
                } => {
                    let c0 = iconst_of(body, args[0]).is_some();
                    let c1 = iconst_of(body, args[1]).is_some();
                    if !c1 {
                        if let Some(s) = local_slot_of(body, args[1]) {
                            slot_escaped[s as usize] = true;
                        }
                        if (!c0 || matches!(data, InstData::Binary { op: BinaryOp::Isub, .. }))
                            && let Some(s) = local_slot_of(body, args[0])
                        {
                            slot_escaped[s as usize] = true;
                        }
                    }
                }
                InstData::Store { args, .. } => {
                    if let Some(s) = local_slot_of(body, args[0]) {
                        slot_escaped[s as usize] = true;
                    }
                }
                InstData::Memcpy { args } | InstData::Memmove { args } => {
                    if let Some(s) = local_slot_of(body, args[2]) {
                        slot_escaped[s as usize] = true;
                    }
                }
                InstData::Memset { args } => {
                    if let Some(s) = local_slot_of(body, args[1]) {
                        slot_escaped[s as usize] = true;
                    }
                    if let Some(s) = local_slot_of(body, args[2]) {
                        slot_escaped[s as usize] = true;
                    }
                }
                _ => {
                    body.for_each_arg(inst, |v| {
                        if let Some(s) = local_slot_of(body, v) {
                            slot_escaped[s as usize] = true;
                        }
                    });
                    if data.is_terminator() {
                        crate::cfg::for_each_successor(body, inst, |call| {
                            for &v in body.block_call_args(call) {
                                if let Some(s) = local_slot_of(body, v) {
                                    slot_escaped[s as usize] = true;
                                }
                            }
                        });
                    }
                }
            }
        }
    }
}

pub fn compute_readonly(module: &Module) -> Vec<bool> {
    compute_readonly_with_external(module, &[])
}

pub fn compute_readonly_with_external(module: &Module, ext_readonly: &[bool]) -> Vec<bool> {
    let count = module.funcs.len();
    let mut readonly = vec![false; count];
    let mut edge_start = vec![0u32; count + 1];
    let mut edges: Vec<u32> = Vec::new();
    let mut slot_escaped: Vec<bool> = Vec::new();
    for (idx, func) in module.funcs.iter().enumerate() {
        edge_start[idx] = edges.len() as u32;
        let Some(body) = func.body.as_ref() else {
            readonly[idx] = ext_readonly.get(idx).copied().unwrap_or(false)
                || (func.linkage == nanorust_ir::Linkage::Import && is_readonly_import(&func.name));
            continue;
        };
        if body.blocks.is_empty() {
            readonly[idx] = true;
            continue;
        }
        compute_local_slot_escaped(body, &mut slot_escaped);
        let mut ok = true;
        let start = edges.len();
        'blocks: for &block in &body.layout {
            for &inst in &body.blocks[block.index()].insts {
                let data = body.insts[inst.index()];
                match data {
                    InstData::Store { flags, args, .. } => {
                        if flags.volatile || !local_slot_of(body, args[1]).is_some_and(|s| !slot_escaped[s as usize]) {
                            ok = false;
                            break 'blocks;
                        }
                    }
                    InstData::Memcpy { args } | InstData::Memmove { args } | InstData::Memset { args } => {
                        if !local_slot_of(body, args[0]).is_some_and(|s| !slot_escaped[s as usize]) {
                            ok = false;
                            break 'blocks;
                        }
                    }
                    InstData::Load { flags, .. } => {
                        if flags.volatile {
                            ok = false;
                            break 'blocks;
                        }
                    }
                    InstData::Call { callee, .. } | InstData::TailCall { callee, .. } | InstData::Invoke { callee, .. } => match callee {
                        nanorust_ir::Callee::Direct(cid) => {
                            if cid.index() != idx {
                                edges.push(cid.0);
                            }
                        }
                        nanorust_ir::Callee::Indirect { .. } => {
                            ok = false;
                            break 'blocks;
                        }
                    },
                    InstData::AtomicLoad { .. }
                    | InstData::AtomicStore { .. }
                    | InstData::AtomicRmw { .. }
                    | InstData::AtomicCas { .. }
                    | InstData::Fence { .. }
                    | InstData::X86 { .. }
                    | InstData::Arm { .. } => {
                        ok = false;
                        break 'blocks;
                    }
                    _ => {}
                }
            }
        }
        if !ok {
            edges.truncate(start);
        }
        readonly[idx] = ok;
    }
    edge_start[count] = edges.len() as u32;
    loop {
        let mut changed = false;
        for idx in 0..count {
            if !readonly[idx] {
                continue;
            }
            let s = edge_start[idx] as usize;
            let e = edge_start[idx + 1] as usize;
            for &callee in &edges[s..e] {
                if !readonly[callee as usize] {
                    readonly[idx] = false;
                    changed = true;
                    break;
                }
            }
        }
        if !changed {
            break;
        }
    }
    readonly
}

fn is_nocapture_import(name: &str) -> bool {
    matches!(
        name,
        "memcpy" | "memmove" | "memset" | "memcmp" | "bcmp" | "strlen" | "strnlen" | "strcmp" | "strncmp" | "memchr" | "memrchr"
    )
}

pub fn compute_nocapture(module: &Module) -> Vec<u64> {
    compute_nocapture_with_external(module, &[])
}

pub fn compute_nocapture_with_external(module: &Module, ext_nocapture: &[u64]) -> Vec<u64> {
    let count = module.funcs.len();
    let mut nc: Vec<u64> = vec![0; count];
    let mut deps: Vec<(u32, u64, u32, u8)> = Vec::new();
    let mut derived: Vec<u64> = Vec::new();
    let mut slot_escaped: Vec<bool> = Vec::new();
    let mut slot_derived: Vec<u64> = Vec::new();
    for (idx, func) in module.funcs.iter().enumerate() {
        let Some(body) = &func.body else {
            let libc = func.linkage == nanorust_ir::Linkage::Import && is_nocapture_import(&func.name);
            let ext = ext_nocapture.get(idx).copied().unwrap_or(0);
            let mut mask = 0u64;
            for (p, param) in func.sig.params.iter().enumerate() {
                let sret = matches!(param.kind, nanorust_ir::ParamKind::Sret);
                if p < 64 && param.ty == Type::Ptr && (libc || sret || ((ext >> p) & 1) != 0) {
                    mask |= 1u64 << p;
                }
            }
            nc[idx] = mask;
            continue;
        };
        let entry = body.entry();
        let mut init_mask = 0u64;
        derived.clear();
        derived.resize(body.values.len(), 0);
        for (p, &val) in body.blocks[entry.index()].params.iter().enumerate() {
            if p < 64 && body.value_type(val) == Type::Ptr {
                let bit = 1u64 << p;
                derived[val.index()] = bit;
                init_mask |= bit;
            }
        }
        if init_mask == 0 {
            continue;
        }
        compute_local_slot_escaped(body, &mut slot_escaped);
        slot_derived.clear();
        slot_derived.resize(body.slots.len(), 0);
        let mut converged = false;
        for iter in 0..8 {
            let mut grew_inst = false;
            let mut grew_param = false;
            for &block in &body.layout {
                for &inst in &body.blocks[block.index()].insts {
                    let data = body.insts[inst.index()];
                    match data {
                        InstData::Binary {
                            op: BinaryOp::Iadd | BinaryOp::Isub,
                            args,
                        } => {
                            let res = body.inst_results(inst)[0];
                            if body.value_type(res) == Type::Ptr {
                                let m = derived[args[0].index()] | derived[args[1].index()];
                                if (derived[res.index()] | m) != derived[res.index()] {
                                    derived[res.index()] |= m;
                                    grew_inst = true;
                                }
                            }
                        }
                        InstData::Cast {
                            op: CastOp::Bitcast,
                            to: Type::Ptr,
                            arg,
                        } if body.value_type(arg) == Type::Ptr => {
                            let res = body.inst_results(inst)[0];
                            let m = derived[arg.index()];
                            if (derived[res.index()] | m) != derived[res.index()] {
                                derived[res.index()] |= m;
                                grew_inst = true;
                            }
                        }
                        InstData::Select { args } => {
                            let res = body.inst_results(inst)[0];
                            if body.value_type(res) == Type::Ptr {
                                let m = derived[args[1].index()] | derived[args[2].index()];
                                if (derived[res.index()] | m) != derived[res.index()] {
                                    derived[res.index()] |= m;
                                    grew_inst = true;
                                }
                            }
                        }
                        InstData::Store { args, .. } => {
                            let m = derived[args[0].index()];
                            if m != 0
                                && let Some(s) = local_slot_of(body, args[1])
                                && !slot_escaped[s as usize]
                                && (slot_derived[s as usize] | m) != slot_derived[s as usize]
                            {
                                slot_derived[s as usize] |= m;
                                grew_param = true;
                            }
                        }
                        InstData::Load { addr, .. } => {
                            if let Some(s) = local_slot_of(body, addr)
                                && !slot_escaped[s as usize]
                            {
                                let m = slot_derived[s as usize];
                                if m != 0 {
                                    let res = body.inst_results(inst)[0];
                                    if (derived[res.index()] | m) != derived[res.index()] {
                                        derived[res.index()] |= m;
                                        grew_inst = true;
                                    }
                                }
                            }
                        }
                        InstData::Memcpy { args } | InstData::Memmove { args } => {
                            if let Some(src_s) = local_slot_of(body, args[1])
                                && !slot_escaped[src_s as usize]
                            {
                                let m = slot_derived[src_s as usize];
                                if m != 0
                                    && let Some(dst_s) = local_slot_of(body, args[0])
                                    && !slot_escaped[dst_s as usize]
                                    && (slot_derived[dst_s as usize] | m) != slot_derived[dst_s as usize]
                                {
                                    slot_derived[dst_s as usize] |= m;
                                    grew_param = true;
                                }
                            }
                        }
                        InstData::Jump { .. } | InstData::Brif { .. } | InstData::Switch { .. } | InstData::Invoke { .. } => {
                            crate::cfg::for_each_successor(body, inst, |call| {
                                let target = body.block_call(call).block;
                                let params = &body.blocks[target.index()].params;
                                let cargs = body.block_call_args(call);
                                for (&arg, &param) in cargs.iter().zip(params.iter()) {
                                    if body.value_type(param) == Type::Ptr {
                                        let m = derived[arg.index()];
                                        if (derived[param.index()] | m) != derived[param.index()] {
                                            derived[param.index()] |= m;
                                            grew_param = true;
                                        }
                                    }
                                }
                            });
                        }
                        _ => {}
                    }
                }
            }
            if !grew_param && (iter > 0 || body.layout.len() <= 1 || !grew_inst) {
                converged = true;
                break;
            }
        }
        if !converged {
            nc[idx] = 0;
            continue;
        }
        let mut bad = 0u64;
        for &block in &body.layout {
            for &inst in &body.blocks[block.index()].insts {
                let data = body.insts[inst.index()];
                match data {
                    InstData::Load { .. } | InstData::AtomicLoad { .. } | InstData::Icmp { .. } | InstData::Jump { .. } => {}
                    InstData::Brif { cond, .. } => {
                        bad |= derived[cond.index()];
                    }
                    InstData::Switch { arg, .. } => {
                        bad |= derived[arg.index()];
                    }
                    InstData::Store { args, .. } => {
                        let m = derived[args[0].index()];
                        if m != 0 && !local_slot_of(body, args[1]).is_some_and(|s| !slot_escaped[s as usize]) {
                            bad |= m;
                        }
                    }
                    InstData::AtomicStore { args, .. } => {
                        bad |= derived[args[0].index()];
                    }
                    InstData::AtomicRmw { args, .. } => {
                        bad |= derived[args[1].index()];
                    }
                    InstData::AtomicCas { args, .. } => {
                        bad |= derived[args[2].index()];
                    }
                    InstData::Memcpy { args } | InstData::Memmove { args } => {
                        bad |= derived[args[2].index()];
                        if let Some(src_s) = local_slot_of(body, args[1])
                            && !slot_escaped[src_s as usize]
                        {
                            let m = slot_derived[src_s as usize];
                            if m != 0 && !local_slot_of(body, args[0]).is_some_and(|s| !slot_escaped[s as usize]) {
                                bad |= m;
                            }
                        }
                    }
                    InstData::Memset { args } => {
                        bad |= derived[args[1].index()] | derived[args[2].index()];
                    }
                    InstData::Binary {
                        op: BinaryOp::Iadd | BinaryOp::Isub,
                        args,
                    } => {
                        let res = body.inst_results(inst)[0];
                        if body.value_type(res) != Type::Ptr {
                            bad |= derived[args[0].index()] | derived[args[1].index()];
                        } else {
                            let m0 = derived[args[0].index()];
                            let m1 = derived[args[1].index()];
                            if (m0 != 0 && m1 != 0) || (matches!(data, InstData::Binary { op: BinaryOp::Isub, .. }) && m1 != 0) {
                                bad |= m0 | m1;
                            }
                        }
                    }
                    InstData::Cast {
                        op: CastOp::Bitcast,
                        to: Type::Ptr,
                        arg,
                    } if body.value_type(arg) == Type::Ptr => {}
                    InstData::Select { args } => {
                        let res = body.inst_results(inst)[0];
                        bad |= derived[args[0].index()];
                        if body.value_type(res) != Type::Ptr {
                            bad |= derived[args[1].index()] | derived[args[2].index()];
                        }
                    }
                    InstData::Call {
                        callee: nanorust_ir::Callee::Direct(cid),
                        args,
                    }
                    | InstData::TailCall {
                        callee: nanorust_ir::Callee::Direct(cid),
                        args,
                    }
                    | InstData::Invoke {
                        callee: nanorust_ir::Callee::Direct(cid),
                        args,
                        ..
                    } => {
                        for (arg_idx, &arg) in body.list(args).iter().enumerate() {
                            let m = derived[arg.index()];
                            if m != 0 {
                                if arg_idx < 64 {
                                    deps.push((idx as u32, m, cid.index() as u32, arg_idx as u8));
                                } else {
                                    bad |= m;
                                }
                            }
                        }
                    }
                    _ => {
                        body.for_each_arg(inst, |value| {
                            bad |= derived[value.index()];
                        });
                    }
                }
            }
        }
        nc[idx] = init_mask & !bad;
    }
    loop {
        let mut changed = false;
        for &(caller, caller_mask, callee, callee_param) in &deps {
            let cur = nc[caller as usize];
            if (cur & caller_mask) == 0 {
                continue;
            }
            if ((nc[callee as usize] >> callee_param) & 1) == 0 {
                nc[caller as usize] = cur & !caller_mask;
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
    nc
}
