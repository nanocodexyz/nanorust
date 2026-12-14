use nanorust_index::{DenseBitSet, IndexSlice, IndexVec};
use nanorust_ir::{
    Block, BlockCall, Body, Callee, DataId, DataInit, FuncId, Function, InlineHint, InstData, Linkage, Module, ParamKind, Signature,
    SymbolRef, Value, ValueDef, ValueList,
};
use std::collections::HashMap;
use std::hash::BuildHasherDefault;

const MIN_FUNCS_FOR_DEDUP: usize = 16;
const MIN_INSTS_FOR_DEDUP: usize = 4;
const INLINE_COLD_MAX_INSTS: usize = 8;

#[derive(Default)]
struct FxHasher(u64);

impl std::hash::Hasher for FxHasher {
    #[inline(always)]
    fn write(&mut self, bytes: &[u8]) {
        for &b in bytes {
            self.0 = (self.0.rotate_left(5) ^ u64::from(b)).wrapping_mul(0x517c_c1b7_2722_0a95);
        }
    }

    #[inline(always)]
    fn write_u64(&mut self, i: u64) {
        self.0 = (self.0.rotate_left(5) ^ i).wrapping_mul(0x517c_c1b7_2722_0a95);
    }

    #[inline(always)]
    fn finish(&self) -> u64 {
        self.0
    }
}

#[inline(always)]
fn mix(h: &mut u64, v: u64) {
    *h = (h.rotate_left(5) ^ v).wrapping_mul(0x517c_c1b7_2722_0a95);
}

#[inline]
fn hash_sig(h: &mut u64, sig: &Signature) {
    mix(
        h,
        (sig.call_conv as u64)
            | ((sig.params.len() as u64) << 8)
            | ((sig.returns.len() as u64) << 20)
            | (u64::from(sig.variadic.unwrap_or(u32::MAX)) << 32),
    );
    for p in &sig.params {
        hash_param(h, p.ty as u64, p.kind);
    }
    for r in &sig.returns {
        hash_param(h, r.ty as u64, r.kind);
    }
}

#[inline]
fn hash_param(h: &mut u64, ty: u64, kind: ParamKind) {
    match kind {
        ParamKind::Plain => mix(h, ty),
        ParamKind::Zext => mix(h, ty | (1 << 8)),
        ParamKind::Sext => mix(h, ty | (2 << 8)),
        ParamKind::Sret => mix(h, ty | (3 << 8)),
        ParamKind::NoAlias { bytes } => mix(h, ty | (4 << 8) | (u64::from(bytes) << 16)),
        ParamKind::Vector => mix(h, ty | (5 << 8)),
        ParamKind::ByVal { size, align } => {
            mix(h, ty | (6 << 8) | (u64::from(size) << 16));
            mix(h, u64::from(align));
        }
    }
}

#[inline]
fn caller_name_flags(name: &str) -> u8 {
    let mut flags = nanorust_opt::preopt_name_flags(name);
    if name.contains("Dying") || name.contains("Drop") {
        flags |= 1 << 5;
    }
    flags
}

#[inline]
fn ext_name_class(name: &str) -> u16 {
    let mut flags = u16::from(nanorust_opt::preopt_name_flags(name));
    if name.contains("Dying") || name.contains("Drop") {
        flags |= 1 << 5;
    }
    if name.contains("small_sort")
        || name.contains("smallsort")
        || name.contains("driftsort")
        || name.contains("do_reserve_and_handle")
        || name.contains("grow_one")
        || name.contains("grow_amortized")
        || name.contains("invalid_type")
        || name.contains("invalid_length")
        || name.contains("peek_error")
        || name.contains("parse_escape")
    {
        flags |= 1 << 6;
    }
    if matches!(
        name,
        "memcpy"
            | "memmove"
            | "memset"
            | "memcmp"
            | "bcmp"
            | "strlen"
            | "malloc"
            | "free"
            | "calloc"
            | "realloc"
            | "__rust_alloc"
            | "__rust_dealloc"
            | "__rust_realloc"
            | "__rust_alloc_zeroed"
            | "__rust_no_alloc_shim_is_unstable"
            | "__rust_no_alloc_shim_is_unstable_v2"
    ) || name.contains("panicking")
        || name.contains("panic_")
        || name.contains("begin_unwind")
        || name.contains("alloc")
    {
        flags |= 1 << 7;
    }
    flags
}

#[inline]
fn ext_func_compat(a: &Function, b: &Function) -> bool {
    a.sig == b.sig
        && a.linkage == b.linkage
        && a.visibility == b.visibility
        && a.cold == b.cold
        && a.target_features == b.target_features
        && ext_name_class(&a.name) == ext_name_class(&b.name)
        && ((ext_name_class(&a.name) & (1 << 7)) == 0 || a.name == b.name)
}

fn is_already_impure_and_may_unwind(module: &Module, body: &Body) -> bool {
    let mut has_write = false;
    let mut may_unwind = false;
    for &block in &body.layout {
        for &inst in &body.blocks[block].insts {
            match body.insts[inst] {
                InstData::Store { .. }
                | InstData::Memcpy { .. }
                | InstData::Memmove { .. }
                | InstData::Memset { .. }
                | InstData::AtomicStore { .. }
                | InstData::AtomicRmw { .. }
                | InstData::AtomicCas { .. } => {
                    has_write = true;
                }
                InstData::Call { callee, .. } | InstData::TailCall { callee, .. } => match callee {
                    Callee::Indirect(_) => {
                        has_write = true;
                        may_unwind = true;
                    }
                    Callee::Direct(target) => {
                        let f = &module.funcs[target];
                        if f.body.is_none() {
                            let flags = nanorust_opt::preopt_name_flags(&f.name);
                            if (flags & (1 << 1)) == 0 {
                                may_unwind = true;
                            }
                            if (flags & (1 << 2)) == 0 {
                                has_write = true;
                            }
                        }
                    }
                },
                InstData::Invoke { .. } => {
                    has_write = true;
                    may_unwind = true;
                }
                _ => {}
            }
            if has_write && may_unwind {
                return true;
            }
        }
    }
    false
}

struct SkippedDup {
    dup: FuncId,
    rep: FuncId,
    remap_start: u32,
    remap_end: u32,
}

pub(crate) struct PreOptDedupPlan {
    skipped: Vec<SkippedDup>,
    remaps: Vec<(SymbolRef, SymbolRef)>,
}

impl PreOptDedupPlan {
    fn empty() -> PreOptDedupPlan {
        PreOptDedupPlan {
            skipped: Vec::new(),
            remaps: Vec::new(),
        }
    }
}

struct CanonScratch {
    block_map: IndexVec<Block, u64>,
    val_map: IndexVec<Value, u64>,
    stamp: u32,
    data_addr_safe: IndexVec<Value, u8>,
    sym_slots: Vec<u32>,
    sym_stamps: Vec<u32>,
    sym_stamp: u32,
    sym_list: Vec<SymbolRef>,
}

impl CanonScratch {
    fn new() -> CanonScratch {
        CanonScratch {
            block_map: IndexVec::new(),
            val_map: IndexVec::new(),
            stamp: 0,
            data_addr_safe: IndexVec::new(),
            sym_slots: Vec::new(),
            sym_stamps: Vec::new(),
            sym_stamp: 0,
            sym_list: Vec::new(),
        }
    }

    fn prepare(&mut self, body: &Body, n_funcs: usize, n_datas: usize) -> bool {
        if self.stamp == u32::MAX {
            self.block_map.raw.fill(0);
            self.val_map.raw.fill(0);
            self.stamp = 1;
        } else {
            self.stamp += 1;
        }
        if self.block_map.len() < body.blocks.len() {
            self.block_map.resize(body.blocks.len(), 0);
        }
        if self.val_map.len() < body.values.len() {
            self.val_map.resize(body.values.len(), 0);
        }
        let hi = u64::from(self.stamp) << 32;
        let mut next_val = 0u32;
        for (ord, &block) in body.layout.iter().enumerate() {
            self.block_map[block] = hi | (ord as u64);
            let data = &body.blocks[block];
            for &p in &data.params {
                self.val_map[p] = hi | u64::from(next_val);
                next_val += 1;
            }
            for &inst in &data.insts {
                for &r in body.inst_results(inst) {
                    self.val_map[r] = hi | u64::from(next_val);
                    next_val += 1;
                }
            }
        }
        let no_aliases = next_val as usize == body.values.len();

        let total_syms = n_funcs + n_datas;
        if self.sym_stamps.len() < total_syms {
            self.sym_stamps.resize(total_syms, 0);
            self.sym_slots.resize(total_syms, 0);
        }
        if self.sym_stamp == u32::MAX {
            self.sym_stamps.fill(0);
            self.sym_stamp = 1;
        } else {
            self.sym_stamp += 1;
        }
        self.sym_list.clear();

        self.data_addr_safe.clear();
        self.data_addr_safe.resize(body.values.len(), 1);
        for &block in &body.layout {
            for &inst in &body.blocks[block].insts {
                match body.insts[inst] {
                    InstData::Call { .. } | InstData::TailCall { .. } | InstData::Invoke { .. } | InstData::Return { .. } => {}
                    InstData::Store { args, .. } => {
                        let addr = resolve_val(body, args[1], no_aliases);
                        self.data_addr_safe[addr] = 0;
                    }
                    other => {
                        mark_unsafe_uses(body, other, no_aliases, &mut self.data_addr_safe);
                    }
                }
            }
        }
        no_aliases
    }

    #[inline(always)]
    fn canon_val(&self, body: &Body, v: Value, no_aliases: bool) -> u32 {
        let entry = self.val_map[resolve_val(body, v, no_aliases)];
        if (entry >> 32) as u32 == self.stamp {
            entry as u32
        } else {
            u32::MAX
        }
    }

    #[inline(always)]
    fn canon_block(&self, b: Block) -> u32 {
        let entry = self.block_map[b];
        if (entry >> 32) as u32 == self.stamp {
            entry as u32
        } else {
            u32::MAX
        }
    }

    #[inline(always)]
    fn sym_slot(&mut self, sym: SymbolRef, n_funcs: usize) -> u32 {
        let raw = match sym {
            SymbolRef::Func(f) => f.index(),
            SymbolRef::Data(d) => n_funcs + d.index(),
        };
        if self.sym_stamps[raw] == self.sym_stamp {
            return self.sym_slots[raw];
        }
        let slot = self.sym_list.len() as u32;
        self.sym_stamps[raw] = self.sym_stamp;
        self.sym_slots[raw] = slot;
        self.sym_list.push(sym);
        slot
    }
}

#[inline(always)]
fn resolve_val(body: &Body, value: Value, no_aliases: bool) -> Value {
    if no_aliases || !matches!(body.values[value].def, ValueDef::Alias(_)) {
        value
    } else {
        body.resolve(value)
    }
}

fn mark_unsafe_uses(body: &Body, inst: InstData, no_aliases: bool, safe: &mut IndexSlice<Value, u8>) {
    let mut mark = |v: Value| {
        safe[resolve_val(body, v, no_aliases)] = 0;
    };
    match inst {
        InstData::Iconst { .. }
        | InstData::Fconst { .. }
        | InstData::StackAddr { .. }
        | InstData::FuncAddr { .. }
        | InstData::DataAddr { .. }
        | InstData::TlsAddr { .. }
        | InstData::Fence { .. }
        | InstData::Unreachable
        | InstData::Trap => {}
        InstData::Unary { arg, .. }
        | InstData::Cast { arg, .. }
        | InstData::Load { addr: arg, .. }
        | InstData::AtomicLoad { addr: arg, .. }
        | InstData::Splat { arg, .. }
        | InstData::ExtractLane { arg, .. }
        | InstData::Movemask { arg, .. }
        | InstData::VectorReduce { arg, .. } => mark(arg),
        InstData::Binary { args, .. }
        | InstData::Overflow { args, .. }
        | InstData::Icmp { args, .. }
        | InstData::Fcmp { args, .. }
        | InstData::Store { args, .. }
        | InstData::AtomicStore { args, .. }
        | InstData::AtomicRmw { args, .. }
        | InstData::Vector { args, .. }
        | InstData::VectorShift { args, .. }
        | InstData::InsertLane { args, .. }
        | InstData::Shuffle { args, .. } => {
            mark(args[0]);
            mark(args[1]);
        }
        InstData::Select { args }
        | InstData::Memcpy { args }
        | InstData::Memmove { args }
        | InstData::Memset { args }
        | InstData::AtomicCas { args, .. } => {
            mark(args[0]);
            mark(args[1]);
            mark(args[2]);
        }
        InstData::Jump { dest } => {
            for &v in body.list(body.block_call(dest).args) {
                mark(v);
            }
        }
        InstData::Brif {
            cond,
            then_dest,
            else_dest,
        } => {
            mark(cond);
            for &v in body.list(body.block_call(then_dest).args) {
                mark(v);
            }
            for &v in body.list(body.block_call(else_dest).args) {
                mark(v);
            }
        }
        InstData::Switch { arg, table } => {
            mark(arg);
            let jt = &body.jump_tables[table];
            for &(_, dest) in &jt.cases {
                for &v in body.list(body.block_call(dest).args) {
                    mark(v);
                }
            }
            for &v in body.list(body.block_call(jt.default).args) {
                mark(v);
            }
        }
        InstData::Call { args, .. }
        | InstData::TailCall { args, .. }
        | InstData::Return { args }
        | InstData::X86 { args, .. }
        | InstData::Arm { args, .. }
        | InstData::Kernel { args, .. } => {
            for &v in body.list(args) {
                mark(v);
            }
        }
        InstData::Invoke { args, normal, cleanup, .. } => {
            for &v in body.list(args) {
                mark(v);
            }
            for &v in body.list(body.block_call(normal).args) {
                mark(v);
            }
            for &v in body.list(body.block_call(cleanup).args) {
                mark(v);
            }
        }
    }
}

struct ModuleScan {
    direct_calls: IndexVec<FuncId, u32>,
    self_calls: IndexVec<FuncId, u32>,
    code_addr_taken: DenseBitSet<FuncId>,
    data_addr_taken: DenseBitSet<FuncId>,
    devirt_reachable: DenseBitSet<FuncId>,
    calls_defined: DenseBitSet<FuncId>,
    refs_local_defined: DenseBitSet<FuncId>,
    ext_func_refs: IndexVec<FuncId, u32>,
    data_refs: IndexVec<DataId, u32>,
}

fn scan_module(module: &Module) -> ModuleScan {
    let n_funcs = module.funcs.len();
    let n_datas = module.datas.len();
    let mut direct_calls = IndexVec::from_elem_n(0u32, n_funcs);
    let mut self_calls = IndexVec::from_elem_n(0u32, n_funcs);
    let mut code_addr_taken = DenseBitSet::new_empty(n_funcs);
    let mut data_addr_taken = DenseBitSet::new_empty(n_funcs);
    let mut devirt_reachable = DenseBitSet::new_empty(n_funcs);
    let mut calls_defined = DenseBitSet::new_empty(n_funcs);
    let mut refs_local_defined = DenseBitSet::new_empty(n_funcs);
    let mut ext_func_refs = IndexVec::from_elem_n(0u32, n_funcs);
    let mut data_refs = IndexVec::from_elem_n(0u32, n_datas);
    let mut data_used_in_code = DenseBitSet::new_empty(n_datas);
    let mut seen_ext_stamp = IndexVec::from_elem_n(0u32, n_funcs);
    let mut seen_data_stamp = IndexVec::from_elem_n(0u32, n_datas);

    for (fidx, func) in module.funcs.iter_enumerated() {
        let Some(body) = func.body.as_ref() else {
            continue;
        };
        let stamp = (fidx.index() + 1) as u32;
        for &block in &body.layout {
            for &inst in &body.blocks[block].insts {
                match body.insts[inst] {
                    InstData::Call {
                        callee: Callee::Direct(target),
                        ..
                    }
                    | InstData::TailCall {
                        callee: Callee::Direct(target),
                        ..
                    }
                    | InstData::Invoke {
                        callee: Callee::Direct(target),
                        ..
                    } => {
                        direct_calls[target] = direct_calls[target].saturating_add(1);
                        if target == fidx {
                            self_calls[fidx] = self_calls[fidx].saturating_add(1);
                        } else if module.funcs[target].body.is_some() {
                            calls_defined.insert(fidx);
                            if module.funcs[target].linkage == Linkage::Local {
                                refs_local_defined.insert(fidx);
                            }
                        } else if seen_ext_stamp[target] != stamp {
                            seen_ext_stamp[target] = stamp;
                            ext_func_refs[target] = ext_func_refs[target].saturating_add(1);
                        }
                    }
                    InstData::FuncAddr { func: target } => {
                        code_addr_taken.insert(target);
                        if target != fidx {
                            if module.funcs[target].body.is_some() {
                                if module.funcs[target].linkage == Linkage::Local {
                                    refs_local_defined.insert(fidx);
                                }
                            } else if seen_ext_stamp[target] != stamp {
                                seen_ext_stamp[target] = stamp;
                                ext_func_refs[target] = ext_func_refs[target].saturating_add(1);
                            }
                        }
                    }
                    InstData::DataAddr { data, .. } | InstData::TlsAddr { data } => {
                        data_used_in_code.insert(data);
                        if seen_data_stamp[data] != stamp {
                            seen_data_stamp[data] = stamp;
                            data_refs[data] = data_refs[data].saturating_add(1);
                        }
                    }
                    _ => {}
                }
            }
        }
    }

    for (didx, data) in module.datas.iter_enumerated() {
        if matches!(data.init, Some(DataInit::Alias(_))) && data_used_in_code.contains(didx) {
            let target = module.resolve_data_alias(didx);
            data_used_in_code.insert(target);
        }
    }
    for (didx, data) in module.datas.iter_enumerated() {
        if let Some(DataInit::Bytes { relocs, .. }) = data.init.as_ref() {
            let in_code = data_used_in_code.contains(didx);
            for reloc in relocs {
                if let SymbolRef::Func(f) = reloc.target {
                    data_addr_taken.insert(f);
                    if in_code {
                        devirt_reachable.insert(f);
                    }
                }
            }
        }
    }

    ModuleScan {
        direct_calls,
        self_calls,
        code_addr_taken,
        data_addr_taken,
        devirt_reachable,
        calls_defined,
        refs_local_defined,
        ext_func_refs,
        data_refs,
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum SymKind {
    SelfFunc,
    ExactFunc(FuncId),
    RemapExtFunc(u32),
    ExactData(DataId),
    RemapData(u32),
}

fn classify_func_sym(module: &Module, scan: &ModuleScan, owner: FuncId, target: FuncId, scratch: &mut CanonScratch) -> SymKind {
    if target == owner {
        if !scan.calls_defined.contains(owner) || scan.direct_calls[owner] == scan.self_calls[owner] {
            return SymKind::SelfFunc;
        }
        return SymKind::ExactFunc(target);
    }
    if module.funcs[target].body.is_some() {
        return SymKind::ExactFunc(target);
    }
    if !scan.calls_defined.contains(owner) || scan.ext_func_refs[target] == 1 {
        let slot = scratch.sym_slot(SymbolRef::Func(target), module.funcs.len());
        SymKind::RemapExtFunc(slot)
    } else {
        SymKind::ExactFunc(target)
    }
}

fn classify_data_sym(
    module: &Module,
    scan: &ModuleScan,
    owner: FuncId,
    data: DataId,
    addr_only: bool,
    scratch: &mut CanonScratch,
) -> SymKind {
    let dd = &module.datas[data];
    let remap_ok = (dd.init.is_none() || dd.mutable || (addr_only && !scan.calls_defined.contains(owner)))
        && (!scan.calls_defined.contains(owner) || scan.data_refs[data] == 1);
    if remap_ok {
        let slot = scratch.sym_slot(SymbolRef::Data(data), module.funcs.len());
        SymKind::RemapData(slot)
    } else {
        SymKind::ExactData(data)
    }
}

fn hash_sym_kind(h: &mut u64, module: &Module, kind: SymKind, sym: SymbolRef) {
    match kind {
        SymKind::SelfFunc => mix(h, 0x101),
        SymKind::ExactFunc(f) => {
            mix(h, 0x202);
            mix(h, u64::from(f.0));
        }
        SymKind::RemapExtFunc(slot) => {
            mix(h, 0x303 | (u64::from(slot) << 16));
            if let SymbolRef::Func(f) = sym {
                let func = &module.funcs[f];
                hash_sig(h, &func.sig);
                mix(
                    h,
                    (func.linkage as u64)
                        | ((func.visibility as u64) << 4)
                        | (u64::from(func.cold) << 8)
                        | (u64::from(ext_name_class(&func.name)) << 16),
                );
                mix(h, func.target_features);
            }
        }
        SymKind::ExactData(d) => {
            mix(h, 0x404);
            mix(h, u64::from(d.0));
        }
        SymKind::RemapData(slot) => {
            mix(h, 0x505 | (u64::from(slot) << 16));
            if let SymbolRef::Data(d) = sym {
                let dd = &module.datas[d];
                mix(
                    h,
                    u64::from(dd.init.is_some()) | (u64::from(dd.mutable) << 1) | (u64::from(dd.tls) << 2) | (u64::from(dd.align) << 32),
                );
            }
        }
    }
}

fn hash_val_list(h: &mut u64, body: &Body, list: ValueList, scratch: &CanonScratch, no_aliases: bool) {
    let vals = body.list(list);
    mix(h, vals.len() as u64);
    for &v in vals {
        mix(h, u64::from(scratch.canon_val(body, v, no_aliases)));
    }
}

fn hash_block_call(h: &mut u64, body: &Body, call: BlockCall, scratch: &CanonScratch, no_aliases: bool) {
    let bc = body.block_call(call);
    mix(h, u64::from(scratch.canon_block(bc.block)));
    hash_val_list(h, body, bc.args, scratch, no_aliases);
}

fn hash_func_canon(module: &Module, scan: &ModuleScan, fidx: FuncId, scratch: &mut CanonScratch) -> u64 {
    let func = &module.funcs[fidx];
    let body = func.body.as_ref().expect("defined function");
    let no_aliases = scratch.prepare(body, module.funcs.len(), module.datas.len());
    let mut h = 0x9e37_79b9_7f4a_7c15u64;
    hash_sig(&mut h, &func.sig);
    mix(
        &mut h,
        u64::from(func.cold)
            | ((func.inline as u64) << 4)
            | (u64::from(caller_name_flags(&func.name)) << 8)
            | ((body.slots.len() as u64) << 16)
            | ((body.layout.len() as u64) << 36),
    );
    mix(&mut h, func.target_features);
    for slot in &body.slots {
        mix(&mut h, u64::from(slot.size) | (u64::from(slot.align) << 32));
    }
    for &block in &body.layout {
        let bd = &body.blocks[block];
        mix(
            &mut h,
            u64::from(bd.cold) | (u64::from(bd.catch) << 1) | ((bd.params.len() as u64) << 8) | ((bd.insts.len() as u64) << 32),
        );
        for &p in &bd.params {
            mix(&mut h, body.values[p].ty as u64);
        }
        for &inst in &bd.insts {
            let results = body.inst_results(inst);
            mix(&mut h, results.len() as u64);
            for &r in results {
                mix(&mut h, body.values[r].ty as u64);
            }
            match body.insts[inst] {
                InstData::Iconst { ty, imm } => {
                    mix(&mut h, 1 | ((ty as u64) << 8));
                    mix(&mut h, imm as u64);
                    mix(&mut h, (imm >> 64) as u64);
                }
                InstData::Fconst { ty, bits } => {
                    mix(&mut h, 2 | ((ty as u64) << 8));
                    mix(&mut h, bits);
                }
                InstData::Unary { op, arg } => {
                    mix(
                        &mut h,
                        3 | ((op as u64) << 8) | (u64::from(scratch.canon_val(body, arg, no_aliases)) << 32),
                    );
                }
                InstData::Binary { op, args } => {
                    mix(&mut h, 4 | ((op as u64) << 8));
                    mix(
                        &mut h,
                        u64::from(scratch.canon_val(body, args[0], no_aliases))
                            | (u64::from(scratch.canon_val(body, args[1], no_aliases)) << 32),
                    );
                }
                InstData::Overflow { op, args } => {
                    mix(&mut h, 5 | ((op as u64) << 8));
                    mix(
                        &mut h,
                        u64::from(scratch.canon_val(body, args[0], no_aliases))
                            | (u64::from(scratch.canon_val(body, args[1], no_aliases)) << 32),
                    );
                }
                InstData::Icmp { cond, args } => {
                    mix(&mut h, 6 | ((cond as u64) << 8));
                    mix(
                        &mut h,
                        u64::from(scratch.canon_val(body, args[0], no_aliases))
                            | (u64::from(scratch.canon_val(body, args[1], no_aliases)) << 32),
                    );
                }
                InstData::Fcmp { cond, args } => {
                    mix(&mut h, 7 | ((cond as u64) << 8));
                    mix(
                        &mut h,
                        u64::from(scratch.canon_val(body, args[0], no_aliases))
                            | (u64::from(scratch.canon_val(body, args[1], no_aliases)) << 32),
                    );
                }
                InstData::Select { args } => {
                    mix(&mut h, 8 | (u64::from(scratch.canon_val(body, args[0], no_aliases)) << 32));
                    mix(
                        &mut h,
                        u64::from(scratch.canon_val(body, args[1], no_aliases))
                            | (u64::from(scratch.canon_val(body, args[2], no_aliases)) << 32),
                    );
                }
                InstData::Cast { op, to, arg } => {
                    mix(
                        &mut h,
                        9 | ((op as u64) << 8) | ((to as u64) << 16) | (u64::from(scratch.canon_val(body, arg, no_aliases)) << 32),
                    );
                }
                InstData::Load { ty, flags, offset, addr } => {
                    mix(
                        &mut h,
                        10 | ((ty as u64) << 8)
                            | (u64::from(flags.align_log2) << 16)
                            | (u64::from(flags.volatile) << 24)
                            | (u64::from(offset as u32) << 32),
                    );
                    mix(&mut h, u64::from(scratch.canon_val(body, addr, no_aliases)));
                }
                InstData::Store { flags, offset, args } => {
                    mix(
                        &mut h,
                        11 | (u64::from(flags.align_log2) << 8) | (u64::from(flags.volatile) << 16) | (u64::from(offset as u32) << 32),
                    );
                    mix(
                        &mut h,
                        u64::from(scratch.canon_val(body, args[0], no_aliases))
                            | (u64::from(scratch.canon_val(body, args[1], no_aliases)) << 32),
                    );
                }
                InstData::StackAddr { slot, offset } => {
                    mix(&mut h, 12 | (u64::from(slot.0) << 16) | (u64::from(offset as u32) << 32));
                }
                InstData::FuncAddr { func: target } => {
                    mix(&mut h, 13);
                    let k = classify_func_sym(module, scan, fidx, target, scratch);
                    hash_sym_kind(&mut h, module, k, SymbolRef::Func(target));
                }
                InstData::DataAddr { data, offset } => {
                    mix(&mut h, 14 | (u64::from(offset as u32) << 32));
                    let addr_only = results.len() == 1 && scratch.data_addr_safe[results[0]] != 0;
                    let k = classify_data_sym(module, scan, fidx, data, addr_only, scratch);
                    hash_sym_kind(&mut h, module, k, SymbolRef::Data(data));
                }
                InstData::TlsAddr { data } => {
                    mix(&mut h, 15);
                    let addr_only = results.len() == 1 && scratch.data_addr_safe[results[0]] != 0;
                    let k = classify_data_sym(module, scan, fidx, data, addr_only, scratch);
                    hash_sym_kind(&mut h, module, k, SymbolRef::Data(data));
                }
                inst_data @ (InstData::Call { callee, args } | InstData::TailCall { callee, args }) => {
                    let tag = if matches!(inst_data, InstData::TailCall { .. }) { 41 } else { 16 };
                    mix(&mut h, tag);
                    match callee {
                        Callee::Direct(target) => {
                            let k = classify_func_sym(module, scan, fidx, target, scratch);
                            hash_sym_kind(&mut h, module, k, SymbolRef::Func(target));
                        }
                        Callee::Indirect(sig) => {
                            mix(&mut h, 0x99);
                            hash_sig(&mut h, &module.sigs[sig]);
                        }
                    }
                    hash_val_list(&mut h, body, args, scratch, no_aliases);
                }
                InstData::Memcpy { args } => {
                    mix(&mut h, 17 | (u64::from(scratch.canon_val(body, args[0], no_aliases)) << 32));
                    mix(
                        &mut h,
                        u64::from(scratch.canon_val(body, args[1], no_aliases))
                            | (u64::from(scratch.canon_val(body, args[2], no_aliases)) << 32),
                    );
                }
                InstData::Memmove { args } => {
                    mix(&mut h, 18 | (u64::from(scratch.canon_val(body, args[0], no_aliases)) << 32));
                    mix(
                        &mut h,
                        u64::from(scratch.canon_val(body, args[1], no_aliases))
                            | (u64::from(scratch.canon_val(body, args[2], no_aliases)) << 32),
                    );
                }
                InstData::Memset { args } => {
                    mix(&mut h, 19 | (u64::from(scratch.canon_val(body, args[0], no_aliases)) << 32));
                    mix(
                        &mut h,
                        u64::from(scratch.canon_val(body, args[1], no_aliases))
                            | (u64::from(scratch.canon_val(body, args[2], no_aliases)) << 32),
                    );
                }
                InstData::AtomicLoad { ty, order, addr } => {
                    mix(
                        &mut h,
                        20 | ((ty as u64) << 8) | ((order as u64) << 16) | (u64::from(scratch.canon_val(body, addr, no_aliases)) << 32),
                    );
                }
                InstData::AtomicStore { order, args } => {
                    mix(&mut h, 21 | ((order as u64) << 8));
                    mix(
                        &mut h,
                        u64::from(scratch.canon_val(body, args[0], no_aliases))
                            | (u64::from(scratch.canon_val(body, args[1], no_aliases)) << 32),
                    );
                }
                InstData::AtomicRmw { ty, op, order, args } => {
                    mix(&mut h, 22 | ((ty as u64) << 8) | ((op as u64) << 16) | ((order as u64) << 24));
                    mix(
                        &mut h,
                        u64::from(scratch.canon_val(body, args[0], no_aliases))
                            | (u64::from(scratch.canon_val(body, args[1], no_aliases)) << 32),
                    );
                }
                InstData::AtomicCas {
                    ty,
                    success,
                    failure,
                    args,
                } => {
                    mix(
                        &mut h,
                        23 | ((ty as u64) << 8)
                            | ((success as u64) << 16)
                            | ((failure as u64) << 24)
                            | (u64::from(scratch.canon_val(body, args[0], no_aliases)) << 32),
                    );
                    mix(
                        &mut h,
                        u64::from(scratch.canon_val(body, args[1], no_aliases))
                            | (u64::from(scratch.canon_val(body, args[2], no_aliases)) << 32),
                    );
                }
                InstData::Fence { order } => {
                    mix(&mut h, 24 | ((order as u64) << 8));
                }
                InstData::Jump { dest } => {
                    mix(&mut h, 25);
                    hash_block_call(&mut h, body, dest, scratch, no_aliases);
                }
                InstData::Brif {
                    cond,
                    then_dest,
                    else_dest,
                } => {
                    mix(&mut h, 26 | (u64::from(scratch.canon_val(body, cond, no_aliases)) << 32));
                    hash_block_call(&mut h, body, then_dest, scratch, no_aliases);
                    hash_block_call(&mut h, body, else_dest, scratch, no_aliases);
                }
                InstData::Switch { arg, table } => {
                    mix(&mut h, 27 | (u64::from(scratch.canon_val(body, arg, no_aliases)) << 32));
                    let jt = &body.jump_tables[table];
                    mix(&mut h, jt.cases.len() as u64);
                    for &(val, dest) in &jt.cases {
                        mix(&mut h, val as u64);
                        mix(&mut h, (val >> 64) as u64);
                        hash_block_call(&mut h, body, dest, scratch, no_aliases);
                    }
                    hash_block_call(&mut h, body, jt.default, scratch, no_aliases);
                }
                InstData::Return { args } => {
                    mix(&mut h, 28);
                    hash_val_list(&mut h, body, args, scratch, no_aliases);
                }
                InstData::Unreachable => mix(&mut h, 29),
                InstData::Trap => mix(&mut h, 30),
                InstData::Invoke {
                    callee,
                    args,
                    normal,
                    cleanup,
                } => {
                    mix(&mut h, 31);
                    match callee {
                        Callee::Direct(target) => {
                            let k = classify_func_sym(module, scan, fidx, target, scratch);
                            hash_sym_kind(&mut h, module, k, SymbolRef::Func(target));
                        }
                        Callee::Indirect(sig) => {
                            mix(&mut h, 0x99);
                            hash_sig(&mut h, &module.sigs[sig]);
                        }
                    }
                    hash_val_list(&mut h, body, args, scratch, no_aliases);
                    hash_block_call(&mut h, body, normal, scratch, no_aliases);
                    hash_block_call(&mut h, body, cleanup, scratch, no_aliases);
                }
                InstData::Vector { op, lanes, args } => {
                    mix(&mut h, 32 | ((op as u64) << 8) | ((lanes as u64) << 16));
                    mix(
                        &mut h,
                        u64::from(scratch.canon_val(body, args[0], no_aliases))
                            | (u64::from(scratch.canon_val(body, args[1], no_aliases)) << 32),
                    );
                }
                InstData::VectorShift { op, lanes, args } => {
                    mix(&mut h, 33 | ((op as u64) << 8) | ((lanes as u64) << 16));
                    mix(
                        &mut h,
                        u64::from(scratch.canon_val(body, args[0], no_aliases))
                            | (u64::from(scratch.canon_val(body, args[1], no_aliases)) << 32),
                    );
                }
                InstData::Splat { lanes, arg } => {
                    mix(
                        &mut h,
                        34 | ((lanes as u64) << 8) | (u64::from(scratch.canon_val(body, arg, no_aliases)) << 32),
                    );
                }
                InstData::ExtractLane { lanes, lane, arg } => {
                    mix(
                        &mut h,
                        35 | ((lanes as u64) << 8) | (u64::from(lane) << 16) | (u64::from(scratch.canon_val(body, arg, no_aliases)) << 32),
                    );
                }
                InstData::InsertLane { lanes, lane, args } => {
                    mix(&mut h, 36 | ((lanes as u64) << 8) | (u64::from(lane) << 16));
                    mix(
                        &mut h,
                        u64::from(scratch.canon_val(body, args[0], no_aliases))
                            | (u64::from(scratch.canon_val(body, args[1], no_aliases)) << 32),
                    );
                }
                InstData::Shuffle { args, mask } => {
                    mix(&mut h, 37);
                    mix(
                        &mut h,
                        u64::from(scratch.canon_val(body, args[0], no_aliases))
                            | (u64::from(scratch.canon_val(body, args[1], no_aliases)) << 32),
                    );
                    let m = body.shuffles[mask as usize];
                    mix(&mut h, u64::from_le_bytes(m[0..8].try_into().expect("shuffle lo")));
                    mix(&mut h, u64::from_le_bytes(m[8..16].try_into().expect("shuffle hi")));
                }
                InstData::Movemask { lanes, arg } => {
                    mix(
                        &mut h,
                        38 | ((lanes as u64) << 8) | (u64::from(scratch.canon_val(body, arg, no_aliases)) << 32),
                    );
                }
                InstData::X86 { op, imm, args } => {
                    mix(&mut h, 39 | ((op as u64) << 8) | (u64::from(imm) << 16));
                    hash_val_list(&mut h, body, args, scratch, no_aliases);
                }
                InstData::Arm { op, args } => {
                    mix(&mut h, 40 | ((op as u64) << 8));
                    hash_val_list(&mut h, body, args, scratch, no_aliases);
                }
                InstData::Kernel { kernel, args } => {
                    mix(&mut h, 41 | ((kernel as u64) << 8));
                    hash_val_list(&mut h, body, args, scratch, no_aliases);
                }
                InstData::VectorReduce { op, lanes, arg } => {
                    mix(
                        &mut h,
                        42 | ((op as u64) << 8) | ((lanes as u64) << 16) | (u64::from(scratch.canon_val(body, arg, no_aliases)) << 32),
                    );
                }
            }
        }
    }
    h
}

#[allow(clippy::too_many_arguments)]
fn match_val_lists(b1: &Body, l1: ValueList, s1: &CanonScratch, na1: bool, b2: &Body, l2: ValueList, s2: &CanonScratch, na2: bool) -> bool {
    let v1 = b1.list(l1);
    let v2 = b2.list(l2);
    if v1.len() != v2.len() {
        return false;
    }
    for (&a, &b) in v1.iter().zip(v2.iter()) {
        if s1.canon_val(b1, a, na1) != s2.canon_val(b2, b, na2) {
            return false;
        }
    }
    true
}

#[allow(clippy::too_many_arguments)]
fn match_block_calls(
    b1: &Body,
    c1: BlockCall,
    s1: &CanonScratch,
    na1: bool,
    b2: &Body,
    c2: BlockCall,
    s2: &CanonScratch,
    na2: bool,
) -> bool {
    let d1 = b1.block_call(c1);
    let d2 = b2.block_call(c2);
    s1.canon_block(d1.block) == s2.canon_block(d2.block) && match_val_lists(b1, d1.args, s1, na1, b2, d2.args, s2, na2)
}

#[allow(clippy::too_many_arguments)]
fn bodies_canon_eq(
    module: &Module,
    scan: &ModuleScan,
    rep_idx: FuncId,
    dup_idx: FuncId,
    s1: &mut CanonScratch,
    s2: &mut CanonScratch,
    remap_out: &mut Vec<(SymbolRef, SymbolRef)>,
) -> bool {
    let f1 = &module.funcs[rep_idx];
    let f2 = &module.funcs[dup_idx];
    if f1.cold != f2.cold
        || f1.inline != f2.inline
        || f1.target_features != f2.target_features
        || caller_name_flags(&f1.name) != caller_name_flags(&f2.name)
        || f1.sig != f2.sig
    {
        return false;
    }
    let Some(b1) = f1.body.as_ref() else {
        return false;
    };
    let Some(b2) = f2.body.as_ref() else {
        return false;
    };
    if b1.slots != b2.slots || b1.layout.len() != b2.layout.len() {
        return false;
    }
    let na1 = s1.prepare(b1, module.funcs.len(), module.datas.len());
    let na2 = s2.prepare(b2, module.funcs.len(), module.datas.len());
    let mut self_used = false;

    for (&blk1, &blk2) in b1.layout.iter().zip(b2.layout.iter()) {
        let bd1 = &b1.blocks[blk1];
        let bd2 = &b2.blocks[blk2];
        if bd1.cold != bd2.cold || bd1.catch != bd2.catch || bd1.params.len() != bd2.params.len() || bd1.insts.len() != bd2.insts.len() {
            return false;
        }
        for (&p1, &p2) in bd1.params.iter().zip(bd2.params.iter()) {
            if b1.values[p1].ty != b2.values[p2].ty {
                return false;
            }
        }
        for (&i1, &i2) in bd1.insts.iter().zip(bd2.insts.iter()) {
            let r1 = b1.inst_results(i1);
            let r2 = b2.inst_results(i2);
            if r1.len() != r2.len() {
                return false;
            }
            for (&rv1, &rv2) in r1.iter().zip(r2.iter()) {
                if b1.values[rv1].ty != b2.values[rv2].ty {
                    return false;
                }
            }
            let eq = match (b1.insts[i1], b2.insts[i2]) {
                (InstData::Iconst { ty: t1, imm: v1 }, InstData::Iconst { ty: t2, imm: v2 }) => t1 == t2 && v1 == v2,
                (InstData::Fconst { ty: t1, bits: v1 }, InstData::Fconst { ty: t2, bits: v2 }) => t1 == t2 && v1 == v2,
                (InstData::Unary { op: o1, arg: a1 }, InstData::Unary { op: o2, arg: a2 }) => {
                    o1 == o2 && s1.canon_val(b1, a1, na1) == s2.canon_val(b2, a2, na2)
                }
                (InstData::Binary { op: o1, args: a1 }, InstData::Binary { op: o2, args: a2 }) => {
                    o1 == o2
                        && s1.canon_val(b1, a1[0], na1) == s2.canon_val(b2, a2[0], na2)
                        && s1.canon_val(b1, a1[1], na1) == s2.canon_val(b2, a2[1], na2)
                }
                (InstData::Overflow { op: o1, args: a1 }, InstData::Overflow { op: o2, args: a2 }) => {
                    o1 == o2
                        && s1.canon_val(b1, a1[0], na1) == s2.canon_val(b2, a2[0], na2)
                        && s1.canon_val(b1, a1[1], na1) == s2.canon_val(b2, a2[1], na2)
                }
                (InstData::Icmp { cond: c1, args: a1 }, InstData::Icmp { cond: c2, args: a2 }) => {
                    c1 == c2
                        && s1.canon_val(b1, a1[0], na1) == s2.canon_val(b2, a2[0], na2)
                        && s1.canon_val(b1, a1[1], na1) == s2.canon_val(b2, a2[1], na2)
                }
                (InstData::Fcmp { cond: c1, args: a1 }, InstData::Fcmp { cond: c2, args: a2 }) => {
                    c1 == c2
                        && s1.canon_val(b1, a1[0], na1) == s2.canon_val(b2, a2[0], na2)
                        && s1.canon_val(b1, a1[1], na1) == s2.canon_val(b2, a2[1], na2)
                }
                (InstData::Select { args: a1 }, InstData::Select { args: a2 }) => {
                    s1.canon_val(b1, a1[0], na1) == s2.canon_val(b2, a2[0], na2)
                        && s1.canon_val(b1, a1[1], na1) == s2.canon_val(b2, a2[1], na2)
                        && s1.canon_val(b1, a1[2], na1) == s2.canon_val(b2, a2[2], na2)
                }
                (InstData::Cast { op: o1, to: t1, arg: a1 }, InstData::Cast { op: o2, to: t2, arg: a2 }) => {
                    o1 == o2 && t1 == t2 && s1.canon_val(b1, a1, na1) == s2.canon_val(b2, a2, na2)
                }
                (
                    InstData::Load {
                        ty: t1,
                        flags: fl1,
                        offset: off1,
                        addr: a1,
                    },
                    InstData::Load {
                        ty: t2,
                        flags: fl2,
                        offset: off2,
                        addr: a2,
                    },
                ) => t1 == t2 && fl1 == fl2 && off1 == off2 && s1.canon_val(b1, a1, na1) == s2.canon_val(b2, a2, na2),
                (
                    InstData::Store {
                        flags: fl1,
                        offset: off1,
                        args: a1,
                    },
                    InstData::Store {
                        flags: fl2,
                        offset: off2,
                        args: a2,
                    },
                ) => {
                    fl1 == fl2
                        && off1 == off2
                        && s1.canon_val(b1, a1[0], na1) == s2.canon_val(b2, a2[0], na2)
                        && s1.canon_val(b1, a1[1], na1) == s2.canon_val(b2, a2[1], na2)
                }
                (InstData::StackAddr { slot: sl1, offset: o1 }, InstData::StackAddr { slot: sl2, offset: o2 }) => sl1 == sl2 && o1 == o2,
                (InstData::FuncAddr { func: fn1 }, InstData::FuncAddr { func: fn2 }) => {
                    let k1 = classify_func_sym(module, scan, rep_idx, fn1, s1);
                    let k2 = classify_func_sym(module, scan, dup_idx, fn2, s2);
                    if k1 == SymKind::SelfFunc && k2 == SymKind::SelfFunc {
                        self_used = true;
                        true
                    } else {
                        k1 == k2
                            && match k1 {
                                SymKind::RemapExtFunc(_) => ext_func_compat(&module.funcs[fn1], &module.funcs[fn2]),
                                _ => true,
                            }
                    }
                }
                (InstData::DataAddr { data: d1, offset: o1 }, InstData::DataAddr { data: d2, offset: o2 }) => {
                    if o1 != o2 {
                        false
                    } else {
                        let ao1 = r1.len() == 1 && s1.data_addr_safe[r1[0]] != 0;
                        let ao2 = r2.len() == 1 && s2.data_addr_safe[r2[0]] != 0;
                        let k1 = classify_data_sym(module, scan, rep_idx, d1, ao1, s1);
                        let k2 = classify_data_sym(module, scan, dup_idx, d2, ao2, s2);
                        k1 == k2
                            && match k1 {
                                SymKind::RemapData(_) => {
                                    let dd1 = &module.datas[d1];
                                    let dd2 = &module.datas[d2];
                                    dd1.init.is_some() == dd2.init.is_some()
                                        && dd1.mutable == dd2.mutable
                                        && dd1.tls == dd2.tls
                                        && dd1.align == dd2.align
                                }
                                _ => true,
                            }
                    }
                }
                (InstData::TlsAddr { data: d1 }, InstData::TlsAddr { data: d2 }) => {
                    let ao1 = r1.len() == 1 && s1.data_addr_safe[r1[0]] != 0;
                    let ao2 = r2.len() == 1 && s2.data_addr_safe[r2[0]] != 0;
                    let k1 = classify_data_sym(module, scan, rep_idx, d1, ao1, s1);
                    let k2 = classify_data_sym(module, scan, dup_idx, d2, ao2, s2);
                    k1 == k2
                        && match k1 {
                            SymKind::RemapData(_) => {
                                let dd1 = &module.datas[d1];
                                let dd2 = &module.datas[d2];
                                dd1.init.is_some() == dd2.init.is_some()
                                    && dd1.mutable == dd2.mutable
                                    && dd1.tls == dd2.tls
                                    && dd1.align == dd2.align
                            }
                            _ => true,
                        }
                }
                (InstData::Call { callee: c1, args: a1 }, InstData::Call { callee: c2, args: a2 })
                | (InstData::TailCall { callee: c1, args: a1 }, InstData::TailCall { callee: c2, args: a2 }) => {
                    let callee_eq = match (c1, c2) {
                        (Callee::Direct(fn1), Callee::Direct(fn2)) => {
                            let k1 = classify_func_sym(module, scan, rep_idx, fn1, s1);
                            let k2 = classify_func_sym(module, scan, dup_idx, fn2, s2);
                            if k1 == SymKind::SelfFunc && k2 == SymKind::SelfFunc {
                                self_used = true;
                                true
                            } else {
                                k1 == k2
                                    && match k1 {
                                        SymKind::RemapExtFunc(_) => ext_func_compat(&module.funcs[fn1], &module.funcs[fn2]),
                                        _ => true,
                                    }
                            }
                        }
                        (Callee::Indirect(sg1), Callee::Indirect(sg2)) => module.sigs[sg1] == module.sigs[sg2],
                        _ => false,
                    };
                    callee_eq && match_val_lists(b1, a1, s1, na1, b2, a2, s2, na2)
                }
                (InstData::Memcpy { args: a1 }, InstData::Memcpy { args: a2 })
                | (InstData::Memmove { args: a1 }, InstData::Memmove { args: a2 })
                | (InstData::Memset { args: a1 }, InstData::Memset { args: a2 }) => {
                    s1.canon_val(b1, a1[0], na1) == s2.canon_val(b2, a2[0], na2)
                        && s1.canon_val(b1, a1[1], na1) == s2.canon_val(b2, a2[1], na2)
                        && s1.canon_val(b1, a1[2], na1) == s2.canon_val(b2, a2[2], na2)
                }
                (
                    InstData::AtomicLoad {
                        ty: t1,
                        order: o1,
                        addr: a1,
                    },
                    InstData::AtomicLoad {
                        ty: t2,
                        order: o2,
                        addr: a2,
                    },
                ) => t1 == t2 && o1 == o2 && s1.canon_val(b1, a1, na1) == s2.canon_val(b2, a2, na2),
                (InstData::AtomicStore { order: o1, args: a1 }, InstData::AtomicStore { order: o2, args: a2 }) => {
                    o1 == o2
                        && s1.canon_val(b1, a1[0], na1) == s2.canon_val(b2, a2[0], na2)
                        && s1.canon_val(b1, a1[1], na1) == s2.canon_val(b2, a2[1], na2)
                }
                (
                    InstData::AtomicRmw {
                        ty: t1,
                        op: op1,
                        order: o1,
                        args: a1,
                    },
                    InstData::AtomicRmw {
                        ty: t2,
                        op: op2,
                        order: o2,
                        args: a2,
                    },
                ) => {
                    t1 == t2
                        && op1 == op2
                        && o1 == o2
                        && s1.canon_val(b1, a1[0], na1) == s2.canon_val(b2, a2[0], na2)
                        && s1.canon_val(b1, a1[1], na1) == s2.canon_val(b2, a2[1], na2)
                }
                (
                    InstData::AtomicCas {
                        ty: t1,
                        success: su1,
                        failure: fa1,
                        args: a1,
                    },
                    InstData::AtomicCas {
                        ty: t2,
                        success: su2,
                        failure: fa2,
                        args: a2,
                    },
                ) => {
                    t1 == t2
                        && su1 == su2
                        && fa1 == fa2
                        && s1.canon_val(b1, a1[0], na1) == s2.canon_val(b2, a2[0], na2)
                        && s1.canon_val(b1, a1[1], na1) == s2.canon_val(b2, a2[1], na2)
                        && s1.canon_val(b1, a1[2], na1) == s2.canon_val(b2, a2[2], na2)
                }
                (InstData::Fence { order: o1 }, InstData::Fence { order: o2 }) => o1 == o2,
                (InstData::Jump { dest: d1 }, InstData::Jump { dest: d2 }) => match_block_calls(b1, d1, s1, na1, b2, d2, s2, na2),
                (
                    InstData::Brif {
                        cond: c1,
                        then_dest: t1,
                        else_dest: e1,
                    },
                    InstData::Brif {
                        cond: c2,
                        then_dest: t2,
                        else_dest: e2,
                    },
                ) => {
                    s1.canon_val(b1, c1, na1) == s2.canon_val(b2, c2, na2)
                        && match_block_calls(b1, t1, s1, na1, b2, t2, s2, na2)
                        && match_block_calls(b1, e1, s1, na1, b2, e2, s2, na2)
                }
                (InstData::Switch { arg: a1, table: t1 }, InstData::Switch { arg: a2, table: t2 }) => {
                    if s1.canon_val(b1, a1, na1) != s2.canon_val(b2, a2, na2) {
                        false
                    } else {
                        let jt1 = &b1.jump_tables[t1];
                        let jt2 = &b2.jump_tables[t2];
                        jt1.cases.len() == jt2.cases.len()
                            && match_block_calls(b1, jt1.default, s1, na1, b2, jt2.default, s2, na2)
                            && jt1
                                .cases
                                .iter()
                                .zip(jt2.cases.iter())
                                .all(|(&(v1, d1), &(v2, d2))| v1 == v2 && match_block_calls(b1, d1, s1, na1, b2, d2, s2, na2))
                    }
                }
                (InstData::Return { args: a1 }, InstData::Return { args: a2 }) => match_val_lists(b1, a1, s1, na1, b2, a2, s2, na2),
                (InstData::Unreachable, InstData::Unreachable) | (InstData::Trap, InstData::Trap) => true,
                (
                    InstData::Invoke {
                        callee: c1,
                        args: a1,
                        normal: n1,
                        cleanup: cl1,
                    },
                    InstData::Invoke {
                        callee: c2,
                        args: a2,
                        normal: n2,
                        cleanup: cl2,
                    },
                ) => {
                    let callee_eq = match (c1, c2) {
                        (Callee::Direct(fn1), Callee::Direct(fn2)) => {
                            let k1 = classify_func_sym(module, scan, rep_idx, fn1, s1);
                            let k2 = classify_func_sym(module, scan, dup_idx, fn2, s2);
                            if k1 == SymKind::SelfFunc && k2 == SymKind::SelfFunc {
                                self_used = true;
                                true
                            } else {
                                k1 == k2
                                    && match k1 {
                                        SymKind::RemapExtFunc(_) => ext_func_compat(&module.funcs[fn1], &module.funcs[fn2]),
                                        _ => true,
                                    }
                            }
                        }
                        (Callee::Indirect(sg1), Callee::Indirect(sg2)) => module.sigs[sg1] == module.sigs[sg2],
                        _ => false,
                    };
                    callee_eq
                        && match_val_lists(b1, a1, s1, na1, b2, a2, s2, na2)
                        && match_block_calls(b1, n1, s1, na1, b2, n2, s2, na2)
                        && match_block_calls(b1, cl1, s1, na1, b2, cl2, s2, na2)
                }
                (
                    InstData::Vector {
                        op: o1,
                        lanes: l1,
                        args: a1,
                    },
                    InstData::Vector {
                        op: o2,
                        lanes: l2,
                        args: a2,
                    },
                ) => {
                    o1 == o2
                        && l1 == l2
                        && s1.canon_val(b1, a1[0], na1) == s2.canon_val(b2, a2[0], na2)
                        && s1.canon_val(b1, a1[1], na1) == s2.canon_val(b2, a2[1], na2)
                }
                (
                    InstData::VectorShift {
                        op: o1,
                        lanes: l1,
                        args: a1,
                    },
                    InstData::VectorShift {
                        op: o2,
                        lanes: l2,
                        args: a2,
                    },
                ) => {
                    o1 == o2
                        && l1 == l2
                        && s1.canon_val(b1, a1[0], na1) == s2.canon_val(b2, a2[0], na2)
                        && s1.canon_val(b1, a1[1], na1) == s2.canon_val(b2, a2[1], na2)
                }
                (InstData::Splat { lanes: l1, arg: a1 }, InstData::Splat { lanes: l2, arg: a2 }) => {
                    l1 == l2 && s1.canon_val(b1, a1, na1) == s2.canon_val(b2, a2, na2)
                }
                (
                    InstData::ExtractLane {
                        lanes: l1,
                        lane: ln1,
                        arg: a1,
                    },
                    InstData::ExtractLane {
                        lanes: l2,
                        lane: ln2,
                        arg: a2,
                    },
                ) => l1 == l2 && ln1 == ln2 && s1.canon_val(b1, a1, na1) == s2.canon_val(b2, a2, na2),
                (
                    InstData::InsertLane {
                        lanes: l1,
                        lane: ln1,
                        args: a1,
                    },
                    InstData::InsertLane {
                        lanes: l2,
                        lane: ln2,
                        args: a2,
                    },
                ) => {
                    l1 == l2
                        && ln1 == ln2
                        && s1.canon_val(b1, a1[0], na1) == s2.canon_val(b2, a2[0], na2)
                        && s1.canon_val(b1, a1[1], na1) == s2.canon_val(b2, a2[1], na2)
                }
                (InstData::Shuffle { args: a1, mask: m1 }, InstData::Shuffle { args: a2, mask: m2 }) => {
                    b1.shuffles[m1 as usize] == b2.shuffles[m2 as usize]
                        && s1.canon_val(b1, a1[0], na1) == s2.canon_val(b2, a2[0], na2)
                        && s1.canon_val(b1, a1[1], na1) == s2.canon_val(b2, a2[1], na2)
                }
                (InstData::Movemask { lanes: l1, arg: a1 }, InstData::Movemask { lanes: l2, arg: a2 }) => {
                    l1 == l2 && s1.canon_val(b1, a1, na1) == s2.canon_val(b2, a2, na2)
                }
                (
                    InstData::VectorReduce {
                        op: o1,
                        lanes: l1,
                        arg: a1,
                    },
                    InstData::VectorReduce {
                        op: o2,
                        lanes: l2,
                        arg: a2,
                    },
                ) => o1 == o2 && l1 == l2 && s1.canon_val(b1, a1, na1) == s2.canon_val(b2, a2, na2),
                (
                    InstData::X86 {
                        op: o1,
                        imm: im1,
                        args: a1,
                    },
                    InstData::X86 {
                        op: o2,
                        imm: im2,
                        args: a2,
                    },
                ) => o1 == o2 && im1 == im2 && match_val_lists(b1, a1, s1, na1, b2, a2, s2, na2),
                (InstData::Arm { op: o1, args: a1 }, InstData::Arm { op: o2, args: a2 }) => {
                    o1 == o2 && match_val_lists(b1, a1, s1, na1, b2, a2, s2, na2)
                }
                (InstData::Kernel { kernel: k1, args: a1 }, InstData::Kernel { kernel: k2, args: a2 }) => {
                    k1 == k2 && match_val_lists(b1, a1, s1, na1, b2, a2, s2, na2)
                }
                _ => false,
            };
            if !eq {
                return false;
            }
        }
    }

    if s1.sym_list.len() != s2.sym_list.len() {
        return false;
    }
    if self_used {
        remap_out.push((SymbolRef::Func(rep_idx), SymbolRef::Func(dup_idx)));
    }
    for (&from, &to) in s1.sym_list.iter().zip(s2.sym_list.iter()) {
        if from != to {
            remap_out.push((from, to));
        }
    }
    true
}

pub(crate) fn dedup_before_opt(module: &mut Module) -> PreOptDedupPlan {
    let n_funcs = module.funcs.len();
    if n_funcs < MIN_FUNCS_FOR_DEDUP {
        return PreOptDedupPlan::empty();
    }
    let defined = module.funcs.iter().filter(|f| f.body.is_some()).count();
    if defined < MIN_FUNCS_FOR_DEDUP {
        return PreOptDedupPlan::empty();
    }

    let scan = scan_module(module);
    let mut non_skippable_reps: Vec<FuncId> = Vec::new();
    let mut skippable: Vec<FuncId> = Vec::new();

    for (idx, func) in module.funcs.iter_enumerated() {
        let Some(body) = func.body.as_ref() else {
            continue;
        };
        if body.insts.len() < MIN_INSTS_FOR_DEDUP {
            continue;
        }
        let non_local = func.linkage != Linkage::Local;
        let ipcp_immune = non_local || scan.code_addr_taken.contains(idx) || scan.data_addr_taken.contains(idx);
        if !ipcp_immune {
            continue;
        }
        let dc = scan.direct_calls[idx];
        let never_inline = func.inline == InlineHint::Never || (func.cold && body.insts.len() > INLINE_COLD_MAX_INSTS);
        let can_skip = !scan.refs_local_defined.contains(idx)
            && ((dc == 0 && ((!scan.code_addr_taken.contains(idx) && !scan.devirt_reachable.contains(idx)) || never_inline))
                || (never_inline && is_already_impure_and_may_unwind(module, body)));
        if can_skip {
            skippable.push(idx);
        } else if non_local {
            non_skippable_reps.push(idx);
        }
    }

    if skippable.is_empty() {
        return PreOptDedupPlan::empty();
    }

    let mut table: HashMap<u64, Vec<FuncId>, BuildHasherDefault<FxHasher>> =
        HashMap::with_capacity_and_hasher(non_skippable_reps.len() + skippable.len(), BuildHasherDefault::default());
    let mut s1 = CanonScratch::new();
    let mut s2 = CanonScratch::new();

    for &idx in &non_skippable_reps {
        let h = hash_func_canon(module, &scan, idx, &mut s1);
        table.entry(h).or_default().push(idx);
    }

    let mut skipped: Vec<SkippedDup> = Vec::new();
    let mut remaps: Vec<(SymbolRef, SymbolRef)> = Vec::new();

    for &idx in &skippable {
        let h = hash_func_canon(module, &scan, idx, &mut s1);
        let mut matched_rep = None;
        let remap_start = remaps.len() as u32;
        if let Some(bucket) = table.get(&h) {
            for &rep in bucket {
                remaps.truncate(remap_start as usize);
                if bodies_canon_eq(module, &scan, rep, idx, &mut s1, &mut s2, &mut remaps) {
                    matched_rep = Some(rep);
                    break;
                }
            }
        }
        if let Some(rep) = matched_rep {
            let remap_end = remaps.len() as u32;
            skipped.push(SkippedDup {
                dup: idx,
                rep,
                remap_start,
                remap_end,
            });
        } else {
            remaps.truncate(remap_start as usize);
            if module.funcs[idx].linkage != Linkage::Local {
                table.entry(h).or_default().push(idx);
            }
        }
    }

    for entry in &skipped {
        module.funcs[entry.dup].body = None;
    }

    PreOptDedupPlan { skipped, remaps }
}

fn remap_body(body: &mut Body, remaps: &[(SymbolRef, SymbolRef)]) {
    if remaps.is_empty() {
        return;
    }
    let lookup_func = |f: FuncId| -> FuncId {
        for &(from, to) in remaps {
            if from == SymbolRef::Func(f)
                && let SymbolRef::Func(dst) = to
            {
                return dst;
            }
        }
        f
    };
    let lookup_data = |d: DataId| -> DataId {
        for &(from, to) in remaps {
            if from == SymbolRef::Data(d)
                && let SymbolRef::Data(dst) = to
            {
                return dst;
            }
        }
        d
    };
    for inst in &mut body.insts {
        match inst {
            InstData::FuncAddr { func } => *func = lookup_func(*func),
            InstData::DataAddr { data, .. } | InstData::TlsAddr { data } => *data = lookup_data(*data),
            InstData::Call {
                callee: Callee::Direct(func),
                ..
            }
            | InstData::TailCall {
                callee: Callee::Direct(func),
                ..
            }
            | InstData::Invoke {
                callee: Callee::Direct(func),
                ..
            } => *func = lookup_func(*func),
            _ => {}
        }
    }
}

pub(crate) fn restore_after_opt(module: &mut Module, plan: PreOptDedupPlan) {
    if plan.skipped.is_empty() {
        return;
    }
    for entry in &plan.skipped {
        let Some(rep_body) = module.funcs[entry.rep].body.as_ref() else {
            continue;
        };
        let mut cloned = rep_body.clone();
        let remaps = &plan.remaps[entry.remap_start as usize..entry.remap_end as usize];
        remap_body(&mut cloned, remaps);
        module.funcs[entry.dup].body = Some(cloned);
    }
}
