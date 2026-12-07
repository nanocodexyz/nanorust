use crate::FxBuild;
use nanorust_backend::{OptLevel, optimize_module_unchecked};
use nanorust_ir::{
    BinaryOp, Block, BlockCall, Body, Callee, Data, DataId, DataInit, FuncId, Function, InlineHint, Inst, InstData, Linkage, Module,
    ParamKind, SigId, Signature, StackSlot, SymbolRef, Type, Value, ValueDef, Visibility,
};
use std::collections::HashMap;
use std::sync::atomic::{AtomicUsize, Ordering};

pub const THIN_FLAG_HAS_CONST_BRANCH: u8 = 1 << 0;
pub const THIN_FLAG_HAS_INDIRECT_CALL: u8 = 1 << 1;
pub const THIN_FLAG_IS_NOUNWIND: u8 = 1 << 2;
pub const THIN_FLAG_HAS_UNWIND: u8 = 1 << 3;
pub const THIN_FLAG_UPSTREAM_REFERENCED: u8 = 1 << 4;

const THIN_COST_NORMAL_MAX: u32 = 64;
const THIN_COST_HINT_MAX: u32 = 104;
const THIN_COST_ALWAYS_MAX: u32 = 180;
const THIN_COST_SPEC_MAX: u32 = 140;
const THIN_COST_SINGLE_CALLER_MAX: u32 = 160;
const THIN_SLOTS_BYTES_MAX: u64 = 4096;
const THIN_CALLER_INSTS_MAX: usize = 1024;
const THIN_CALLER_GROWTH_FACTOR: usize = 3;
const THIN_CALLER_GROWTH_HEADROOM: usize = 160;
const THIN_COLD_INSTS_MAX: usize = 8;
const THIN_MAX_SPECIALIZATIONS: usize = 256;
const THIN_INLINE_ROUNDS: usize = 3;
const THIN_CHUNK_FUNCS: usize = 256;

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct ThinSummary {
    pub func: u32,
    pub cost: u32,
    pub flags: u8,
    pub const_param_mask: u64,
    pub body: Body,
}

#[derive(Clone, Copy, Default, Debug)]
pub struct ThinStats {
    pub inlined: u32,
    pub devirtualized: u32,
    pub specialized: u32,
}

pub struct CrossCguInput<'a> {
    pub funcs: &'a mut Vec<Function>,
    pub datas: &'a mut Vec<Data>,
    pub sigs: &'a mut Vec<Signature>,
    pub own_func_ids: &'a [FuncId],
    pub upstream_count: usize,
    pub summaries: &'a [ThinSummary],
    pub summary_sigs: &'a [Signature],
    pub upstream_active: &'a [bool],
    pub threads: usize,
}

pub fn extract_summaries(upstream: &Module, threads: usize) -> (Vec<Signature>, Vec<ThinSummary>) {
    let func_count = upstream.funcs.len();
    if func_count == 0 {
        return (Vec::new(), Vec::new());
    }
    let upstream_referenced = collect_upstream_referenced(upstream, threads);
    let chunks = func_count.div_ceil(THIN_CHUNK_FUNCS);
    let mut chunk_results: Vec<Vec<ThinSummary>> = vec![Vec::new(); chunks];
    if threads <= 1 || chunks <= 1 {
        for (chunk_idx, slot) in chunk_results.iter_mut().enumerate() {
            extract_chunk(upstream, &upstream_referenced, chunk_idx, slot);
        }
    } else {
        let next = AtomicUsize::new(0);
        let slots: Vec<std::sync::Mutex<Vec<ThinSummary>>> = (0..chunks).map(|_| std::sync::Mutex::new(Vec::new())).collect();
        std::thread::scope(|scope| {
            let workers = threads.min(chunks);
            for _ in 0..workers {
                scope.spawn(|| {
                    let mut scratch = ExtractScratch::default();
                    loop {
                        let chunk_idx = next.fetch_add(1, Ordering::Relaxed);
                        if chunk_idx >= chunks {
                            break;
                        }
                        let mut out = Vec::new();
                        extract_chunk_with(upstream, &upstream_referenced, chunk_idx, &mut scratch, &mut out);
                        *slots[chunk_idx].lock().expect("unique chunk slot") = out;
                    }
                });
            }
        });
        for (dst, slot) in chunk_results.iter_mut().zip(slots) {
            *dst = slot.into_inner().expect("unique chunk slot");
        }
    }
    let total: usize = chunk_results.iter().map(Vec::len).sum();
    let mut summaries = Vec::with_capacity(total);
    for mut chunk in chunk_results {
        summaries.append(&mut chunk);
    }
    let mut sig_map = vec![u32::MAX; upstream.sigs.len()];
    let mut inline_sigs = Vec::new();
    for summary in &mut summaries {
        for inst in &mut summary.body.insts {
            match inst {
                InstData::Call {
                    callee: Callee::Indirect(sig),
                    ..
                }
                | InstData::Invoke {
                    callee: Callee::Indirect(sig),
                    ..
                } => {
                    let mapped = sig_map[sig.index()];
                    let target = if mapped != u32::MAX {
                        SigId(mapped)
                    } else {
                        let next_id = inline_sigs.len() as u32;
                        sig_map[sig.index()] = next_id;
                        inline_sigs.push(upstream.sigs[sig.index()].clone());
                        SigId(next_id)
                    };
                    *sig = target;
                }
                _ => {}
            }
        }
    }
    (inline_sigs, summaries)
}

fn collect_upstream_referenced(upstream: &Module, threads: usize) -> Vec<bool> {
    let func_count = upstream.funcs.len();
    let mut referenced = vec![false; func_count];
    for data in &upstream.datas {
        if let Some(DataInit::Bytes { relocs, .. }) = &data.init {
            for reloc in relocs {
                if let SymbolRef::Func(func) = reloc.target {
                    referenced[func.index()] = true;
                }
            }
        }
    }
    let chunks = func_count.div_ceil(THIN_CHUNK_FUNCS);
    if threads <= 1 || chunks <= 1 {
        for (index, function) in upstream.funcs.iter().enumerate() {
            let Some(body) = &function.body else { continue };
            mark_body_func_refs(body, FuncId::new(index), &mut referenced);
        }
        return referenced;
    }
    let next = AtomicUsize::new(0);
    let slots: Vec<std::sync::Mutex<Vec<u32>>> = (0..chunks).map(|_| std::sync::Mutex::new(Vec::new())).collect();
    std::thread::scope(|scope| {
        let workers = threads.min(chunks);
        for _ in 0..workers {
            scope.spawn(|| {
                loop {
                    let chunk_idx = next.fetch_add(1, Ordering::Relaxed);
                    if chunk_idx >= chunks {
                        break;
                    }
                    let start = chunk_idx * THIN_CHUNK_FUNCS;
                    let end = (start + THIN_CHUNK_FUNCS).min(func_count);
                    let mut local = Vec::new();
                    for (offset, function) in upstream.funcs[start..end].iter().enumerate() {
                        let self_func = FuncId::new(start + offset);
                        let Some(body) = &function.body else { continue };
                        for &block in &body.layout {
                            for &inst in &body.blocks[block.index()].insts {
                                match body.insts[inst.index()] {
                                    InstData::Call {
                                        callee: Callee::Direct(func),
                                        ..
                                    }
                                    | InstData::Invoke {
                                        callee: Callee::Direct(func),
                                        ..
                                    }
                                    | InstData::FuncAddr { func }
                                        if func != self_func =>
                                    {
                                        local.push(func.0);
                                    }
                                    _ => {}
                                }
                            }
                        }
                    }
                    *slots[chunk_idx].lock().expect("unique chunk slot") = local;
                }
            });
        }
    });
    for slot in slots {
        for id in slot.into_inner().expect("unique chunk slot") {
            referenced[id as usize] = true;
        }
    }
    referenced
}

fn mark_body_func_refs(body: &Body, self_func: FuncId, referenced: &mut [bool]) {
    for &block in &body.layout {
        for &inst in &body.blocks[block.index()].insts {
            match body.insts[inst.index()] {
                InstData::Call {
                    callee: Callee::Direct(func),
                    ..
                }
                | InstData::Invoke {
                    callee: Callee::Direct(func),
                    ..
                }
                | InstData::FuncAddr { func }
                    if func != self_func =>
                {
                    referenced[func.index()] = true;
                }
                _ => {}
            }
        }
    }
}

#[derive(Default)]
struct ExtractScratch {
    taint: Vec<u64>,
    pred_counts: Vec<u32>,
}

fn extract_chunk(upstream: &Module, upstream_referenced: &[bool], chunk_idx: usize, out: &mut Vec<ThinSummary>) {
    let mut scratch = ExtractScratch::default();
    extract_chunk_with(upstream, upstream_referenced, chunk_idx, &mut scratch, out);
}

fn extract_chunk_with(
    upstream: &Module,
    upstream_referenced: &[bool],
    chunk_idx: usize,
    scratch: &mut ExtractScratch,
    out: &mut Vec<ThinSummary>,
) {
    let start = chunk_idx * THIN_CHUNK_FUNCS;
    let end = (start + THIN_CHUNK_FUNCS).min(upstream.funcs.len());
    for (offset, function) in upstream.funcs[start..end].iter().enumerate() {
        let index = start + offset;
        let Some(body) = &function.body else { continue };
        if !function_summary_eligible(function, body) {
            continue;
        }
        let (cost, mut flags, const_param_mask) = analyze_summary(upstream, body, &mut scratch.taint);
        let keep = match function.inline {
            InlineHint::Always => cost <= THIN_COST_ALWAYS_MAX,
            InlineHint::Hint => cost <= THIN_COST_HINT_MAX,
            InlineHint::None => {
                cost <= THIN_COST_NORMAL_MAX
                    || ((flags & (THIN_FLAG_HAS_INDIRECT_CALL | THIN_FLAG_HAS_CONST_BRANCH)) != 0
                        && const_param_mask != 0
                        && cost <= THIN_COST_SPEC_MAX)
            }
            InlineHint::Never => false,
        };
        if !keep {
            continue;
        }
        if !verify_no_invoke_normal_shared(body, &mut scratch.pred_counts) {
            continue;
        }
        if upstream_referenced[index] {
            flags |= THIN_FLAG_UPSTREAM_REFERENCED;
        }
        let mut cloned = body.clone();
        cloned.resolve_aliases();
        out.push(ThinSummary {
            func: index as u32,
            cost,
            flags,
            const_param_mask,
            body: cloned,
        });
    }
}

fn function_summary_eligible(function: &Function, body: &Body) -> bool {
    if function.inline == InlineHint::Never {
        return false;
    }
    if function.cold && function.inline != InlineHint::Always {
        return false;
    }
    if function.sig.variadic.is_some()
        || function
            .sig
            .params
            .iter()
            .any(|param| matches!(param.kind, ParamKind::ByVal { .. }))
    {
        return false;
    }
    if body.layout.is_empty() || is_stub(body) {
        return false;
    }
    let entry = body.entry();
    if body.block_params(entry).len() != function.sig.params.len() {
        return false;
    }
    let slot_bytes: u64 = body.slots.iter().map(|slot| u64::from(slot.size)).sum();
    slot_bytes <= THIN_SLOTS_BYTES_MAX
}

fn is_stub(body: &Body) -> bool {
    body.layout.len() == 1 && body.blocks[body.layout[0].index()].insts.len() == 1 && {
        let inst = body.blocks[body.layout[0].index()].insts[0];
        matches!(body.insts[inst.index()], InstData::Unreachable)
    }
}

fn is_known_nounwind_extern(name: &str) -> bool {
    matches!(
        name,
        "memcpy"
            | "memmove"
            | "memset"
            | "memcmp"
            | "bcmp"
            | "strlen"
            | "strnlen"
            | "memchr"
            | "memrchr"
            | "abort"
            | "malloc"
            | "calloc"
            | "realloc"
            | "free"
            | "posix_memalign"
            | "aligned_alloc"
            | "sqrt"
            | "sqrtf"
            | "floor"
            | "floorf"
            | "ceil"
            | "ceilf"
            | "trunc"
            | "truncf"
            | "round"
            | "roundf"
            | "fabs"
            | "fabsf"
            | "fma"
            | "fmaf"
            | "sin"
            | "sinf"
            | "cos"
            | "cosf"
            | "tan"
            | "tanf"
            | "exp"
            | "expf"
            | "exp2"
            | "exp2f"
            | "log"
            | "logf"
            | "log2"
            | "log2f"
            | "log10"
            | "log10f"
    )
}

fn analyze_summary(upstream: &Module, body: &Body, taint: &mut Vec<u64>) -> (u32, u8, u64) {
    taint.clear();
    taint.resize(body.values.len(), 0);
    let entry = body.entry();
    for (idx, &param) in body.block_params(entry).iter().enumerate() {
        if idx < 64 {
            taint[param.index()] = 1u64 << idx;
        }
    }
    let mut cost: u32 = body.layout.len().saturating_sub(1) as u32;
    let mut flags = THIN_FLAG_IS_NOUNWIND;
    let mut const_param_mask = 0u64;
    for &block in &body.layout {
        let block_data = &body.blocks[block.index()];
        if block_data.catch {
            flags |= THIN_FLAG_HAS_UNWIND;
            flags &= !THIN_FLAG_IS_NOUNWIND;
        }
        for &inst in &block_data.insts {
            let data = body.insts[inst.index()];
            let mut out_taint = 0u64;
            match data {
                InstData::Iconst { .. }
                | InstData::Fconst { .. }
                | InstData::Jump { .. }
                | InstData::Return { .. }
                | InstData::Unreachable
                | InstData::Trap => {}
                InstData::Unary { arg, .. } | InstData::Cast { arg, .. } => {
                    cost = cost.saturating_add(1);
                    out_taint = taint[body.resolve(arg).index()];
                }
                InstData::Binary { args, .. }
                | InstData::Overflow { args, .. }
                | InstData::Icmp { args, .. }
                | InstData::Fcmp { args, .. } => {
                    cost = cost.saturating_add(1);
                    out_taint = taint[body.resolve(args[0]).index()] | taint[body.resolve(args[1]).index()];
                }
                InstData::Select { args } => {
                    cost = cost.saturating_add(1);
                    let cond_t = taint[body.resolve(args[0]).index()];
                    const_param_mask |= cond_t;
                    out_taint = cond_t | taint[body.resolve(args[1]).index()] | taint[body.resolve(args[2]).index()];
                }
                InstData::Load { addr, .. } => {
                    cost = cost.saturating_add(1);
                    let addr_t = taint[body.resolve(addr).index()];
                    const_param_mask |= addr_t;
                    out_taint = addr_t;
                }
                InstData::Brif { cond, .. } => {
                    cost = cost.saturating_add(1);
                    flags |= THIN_FLAG_HAS_CONST_BRANCH;
                    const_param_mask |= taint[body.resolve(cond).index()];
                }
                InstData::Switch { arg, .. } => {
                    cost = cost.saturating_add(2);
                    flags |= THIN_FLAG_HAS_CONST_BRANCH;
                    const_param_mask |= taint[body.resolve(arg).index()];
                }
                InstData::Call { callee, args } => {
                    cost = cost.saturating_add(2);
                    match callee {
                        Callee::Direct(func) => {
                            let target = upstream.func(func);
                            if !(target.linkage == Linkage::Import && is_known_nounwind_extern(&target.name)) {
                                flags &= !THIN_FLAG_IS_NOUNWIND;
                            }
                        }
                        Callee::Indirect(_) => {
                            flags |= THIN_FLAG_HAS_INDIRECT_CALL;
                            flags &= !THIN_FLAG_IS_NOUNWIND;
                            if let Some(&first) = body.list(args).first() {
                                const_param_mask |= taint[body.resolve(first).index()];
                            }
                        }
                    }
                }
                InstData::Invoke { callee, args, .. } => {
                    cost = cost.saturating_add(3);
                    flags |= THIN_FLAG_HAS_UNWIND;
                    flags &= !THIN_FLAG_IS_NOUNWIND;
                    if let Callee::Indirect(_) = callee {
                        flags |= THIN_FLAG_HAS_INDIRECT_CALL;
                        if let Some(&first) = body.list(args).first() {
                            const_param_mask |= taint[body.resolve(first).index()];
                        }
                    }
                }
                _ => {
                    cost = cost.saturating_add(1);
                }
            }
            if out_taint != 0 {
                for &res in body.inst_results(inst) {
                    taint[res.index()] = out_taint;
                }
            }
        }
    }
    (cost, flags, const_param_mask)
}

pub fn verify_no_invoke_normal_shared(body: &Body, pred_counts: &mut Vec<u32>) -> bool {
    pred_counts.clear();
    pred_counts.resize(body.blocks.len(), 0);
    for &block in &body.layout {
        let Some(term) = body.terminator(block) else {
            continue;
        };
        match body.insts[term.index()] {
            InstData::Jump { dest } => {
                let target = body.block_calls[dest.index()].block;
                pred_counts[target.index()] = pred_counts[target.index()].saturating_add(1);
            }
            InstData::Brif { then_dest, else_dest, .. } => {
                let a = body.block_calls[then_dest.index()].block;
                let b = body.block_calls[else_dest.index()].block;
                pred_counts[a.index()] = pred_counts[a.index()].saturating_add(1);
                pred_counts[b.index()] = pred_counts[b.index()].saturating_add(1);
            }
            InstData::Switch { table, .. } => {
                let data = &body.jump_tables[table.index()];
                for &(_, call) in &data.cases {
                    let target = body.block_calls[call.index()].block;
                    pred_counts[target.index()] = pred_counts[target.index()].saturating_add(1);
                }
                let def = body.block_calls[data.default.index()].block;
                pred_counts[def.index()] = pred_counts[def.index()].saturating_add(1);
            }
            InstData::Invoke { normal, cleanup, .. } => {
                let n = body.block_calls[normal.index()].block;
                let c = body.block_calls[cleanup.index()].block;
                pred_counts[n.index()] = pred_counts[n.index()].saturating_add(1);
                pred_counts[c.index()] = pred_counts[c.index()].saturating_add(1);
            }
            _ => {}
        }
    }
    for &block in &body.layout {
        let Some(term) = body.terminator(block) else {
            continue;
        };
        if let InstData::Invoke { normal, cleanup, .. } = body.insts[term.index()] {
            let n = body.block_calls[normal.index()].block;
            let c = body.block_calls[cleanup.index()].block;
            if pred_counts[n.index()] != 1 || n == c {
                return false;
            }
        }
    }
    true
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
enum SpecArg {
    Int(Type, u128),
    Func(FuncId),
    Data(DataId, i32),
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum KnownVal {
    Unknown,
    Int(Type, u128),
    Func(FuncId),
    Data(DataId, i64),
}

#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
struct SpecKey {
    callee: FuncId,
    args: Vec<(u16, SpecArg)>,
}

struct SpecSite {
    caller: FuncId,
    inst: Inst,
    key: SpecKey,
}

#[derive(Default)]
struct InlineScratch {
    values: Vec<Value>,
    blocks: Vec<Block>,
    slots: Vec<StackSlot>,
    reachable: Vec<bool>,
    stack: Vec<Block>,
    pending: Vec<(Inst, Inst)>,
    new_blocks: Vec<Block>,
    tmp_vals: Vec<Value>,
    tmp_types: Vec<Type>,
    pred_counts: Vec<u32>,
    known: Vec<KnownVal>,
}

pub fn optimize_cross_cgu(input: CrossCguInput<'_>) -> (ThinStats, Vec<FuncId>) {
    let mut stats = ThinStats::default();
    if input.own_func_ids.is_empty() || input.summaries.is_empty() {
        return (stats, Vec::new());
    }
    let summary_sig_map: Vec<SigId> = input.summary_sigs.iter().map(|sig| intern_sig(input.sigs, sig)).collect();
    let mut summary_of = vec![u32::MAX; input.upstream_count];
    for (idx, summary) in input.summaries.iter().enumerate() {
        let u = summary.func as usize;
        if u < input.upstream_count && input.upstream_active[u] {
            summary_of[u] = idx as u32;
        }
    }
    let resume = find_resume_func(input.funcs);
    let mut own_sites = vec![0u32; input.upstream_count];
    let mut own_addr_taken = vec![false; input.upstream_count];
    for &caller in input.own_func_ids {
        let Some(body) = &input.funcs[caller.index()].body else {
            continue;
        };
        for &block in &body.layout {
            for &inst in &body.blocks[block.index()].insts {
                match body.insts[inst.index()] {
                    InstData::Call {
                        callee: Callee::Direct(func),
                        ..
                    }
                    | InstData::Invoke {
                        callee: Callee::Direct(func),
                        ..
                    } if func.index() < input.upstream_count => {
                        own_sites[func.index()] = own_sites[func.index()].saturating_add(1);
                    }
                    InstData::FuncAddr { func } if func.index() < input.upstream_count => {
                        own_addr_taken[func.index()] = true;
                    }
                    _ => {}
                }
            }
        }
    }
    for data in input.datas.iter() {
        if let Some(DataInit::Bytes { relocs, .. }) = &data.init {
            for reloc in relocs {
                if let SymbolRef::Func(func) = reloc.target
                    && func.index() < input.upstream_count
                {
                    own_addr_taken[func.index()] = true;
                }
            }
        }
    }

    let (own_summaries, own_summary_of) = extract_own_summaries(input.funcs, input.own_func_ids);
    let mut modified_flags = vec![false; input.own_func_ids.len()];
    let mut spec_sites: Vec<SpecSite> = Vec::new();
    let mut scratch = InlineScratch::default();
    let mut taken_bodies: Vec<Option<Body>> = input.own_func_ids.iter().map(|&f| input.funcs[f.index()].body.take()).collect();

    for (pos, &caller) in input.own_func_ids.iter().enumerate() {
        let Some(body) = taken_bodies[pos].as_mut() else {
            continue;
        };
        let mut changed = false;
        for _round in 0..THIN_INLINE_ROUNDS {
            let devirt = devirtualize_body(body, input.funcs, input.datas, input.sigs, &mut scratch.known);
            if devirt > 0 {
                stats.devirtualized += devirt;
                changed = true;
            }
            let inlined = inline_into_body(
                caller,
                body,
                input.funcs,
                input.datas,
                input.summaries,
                &summary_of,
                &summary_sig_map,
                &own_summaries,
                &own_summary_of,
                changed,
                &own_sites,
                &own_addr_taken,
                resume,
                &mut scratch,
            );
            if inlined > 0 {
                stats.inlined += inlined;
                changed = true;
            } else if devirt == 0 {
                break;
            }
        }
        let devirt_tail = devirtualize_body(body, input.funcs, input.datas, input.sigs, &mut scratch.known);
        if devirt_tail > 0 {
            stats.devirtualized += devirt_tail;
            changed = true;
            let extra = inline_into_body(
                caller,
                body,
                input.funcs,
                input.datas,
                input.summaries,
                &summary_of,
                &summary_sig_map,
                &own_summaries,
                &own_summary_of,
                true,
                &own_sites,
                &own_addr_taken,
                resume,
                &mut scratch,
            );
            stats.inlined += extra;
        }
        if changed {
            modified_flags[pos] = true;
        }
        collect_specialization_sites(
            caller,
            body,
            input.funcs,
            input.datas,
            input.summaries,
            &summary_of,
            &mut scratch.known,
            &mut spec_sites,
        );
    }

    for (pos, &caller) in input.own_func_ids.iter().enumerate() {
        input.funcs[caller.index()].body = taken_bodies[pos].take();
    }

    let mut specialized_ids: Vec<FuncId> = Vec::new();
    if !spec_sites.is_empty() {
        let mut unique_keys: Vec<SpecKey> = Vec::new();
        let mut key_to_slot: HashMap<SpecKey, usize, FxBuild> = HashMap::with_hasher(FxBuild);
        let mut site_slots: Vec<(FuncId, Inst, usize)> = Vec::with_capacity(spec_sites.len());
        for site in spec_sites {
            if let Some(&slot) = key_to_slot.get(&site.key) {
                site_slots.push((site.caller, site.inst, slot));
            } else if unique_keys.len() < THIN_MAX_SPECIALIZATIONS {
                let slot = unique_keys.len();
                key_to_slot.insert(site.key.clone(), slot);
                unique_keys.push(site.key);
                site_slots.push((site.caller, site.inst, slot));
            }
        }
        let mut existing_names: HashMap<String, (), FxBuild> =
            HashMap::with_capacity_and_hasher(input.funcs.len() + input.datas.len(), FxBuild);
        for f in input.funcs.iter() {
            existing_names.insert(f.name.clone(), ());
        }
        for d in input.datas.iter() {
            existing_names.insert(d.name.clone(), ());
        }
        let mut spec_func_ids: Vec<Option<FuncId>> = vec![None; unique_keys.len()];
        for (slot, key) in unique_keys.iter().enumerate() {
            let summary_idx = summary_of[key.callee.index()] as usize;
            let summary = &input.summaries[summary_idx];
            let base_func = &input.funcs[key.callee.index()];
            let Some((spec_sig, mut spec_body)) = build_specialized_body(base_func, summary, &summary_sig_map, &key.args) else {
                continue;
            };
            if !verify_no_invoke_normal_shared(&spec_body, &mut scratch.pred_counts) {
                continue;
            }
            let mut suffix = slot;
            let name = loop {
                let candidate = format!("{}.lto_spec.{suffix}s", base_func.name);
                if !existing_names.contains_key(&candidate) {
                    existing_names.insert(candidate.clone(), ());
                    break candidate;
                }
                suffix += 1;
            };
            let new_id = FuncId::new(input.funcs.len());
            let spec_func = Function {
                name,
                sig: spec_sig,
                linkage: Linkage::Local,
                visibility: Visibility::Default,
                target_features: base_func.target_features,
                inline: InlineHint::None,
                cold: base_func.cold,
                body: None,
            };
            input.funcs.push(spec_func);
            let devirt = devirtualize_body(&mut spec_body, input.funcs, input.datas, input.sigs, &mut scratch.known);
            stats.devirtualized += devirt;
            let inlined = inline_into_body(
                new_id,
                &mut spec_body,
                input.funcs,
                input.datas,
                input.summaries,
                &summary_of,
                &summary_sig_map,
                &own_summaries,
                &own_summary_of,
                true,
                &own_sites,
                &own_addr_taken,
                resume,
                &mut scratch,
            );
            stats.inlined += inlined;
            input.funcs[new_id.index()].body = Some(spec_body);
            spec_func_ids[slot] = Some(new_id);
            specialized_ids.push(new_id);
            stats.specialized += 1;
        }
        let mut caller_pos_map: HashMap<FuncId, usize, FxBuild> = HashMap::with_capacity_and_hasher(input.own_func_ids.len(), FxBuild);
        for (pos, &caller) in input.own_func_ids.iter().enumerate() {
            caller_pos_map.insert(caller, pos);
        }
        for (caller, inst, slot) in site_slots {
            let Some(spec_id) = spec_func_ids[slot] else {
                continue;
            };
            let key = &unique_keys[slot];
            let Some(body) = input.funcs[caller.index()].body.as_mut() else {
                continue;
            };
            if rewrite_call_to_specialized(body, inst, spec_id, &key.args)
                && let Some(&pos) = caller_pos_map.get(&caller)
            {
                modified_flags[pos] = true;
            }
        }
    }

    let mut to_optimize: Vec<FuncId> = Vec::new();
    for (pos, &caller) in input.own_func_ids.iter().enumerate() {
        if modified_flags[pos] {
            to_optimize.push(caller);
        }
    }
    to_optimize.extend_from_slice(&specialized_ids);

    if !to_optimize.is_empty() {
        optimize_modified_bodies(input.funcs, input.datas, input.sigs, &to_optimize, input.threads);
    }

    (stats, specialized_ids)
}

fn optimize_modified_bodies(
    funcs: &mut Vec<Function>,
    datas: &mut Vec<Data>,
    sigs: &mut Vec<Signature>,
    targets: &[FuncId],
    threads: usize,
) {
    let mut is_target = vec![false; funcs.len()];
    for &func in targets {
        is_target[func.index()] = true;
    }
    let mut saved: Vec<(usize, Body)> = Vec::new();
    for (index, function) in funcs.iter_mut().enumerate() {
        if !is_target[index]
            && let Some(body) = function.body.take()
        {
            saved.push((index, body));
        }
    }
    let mut module = Module {
        funcs: std::mem::take(funcs),
        datas: std::mem::take(datas),
        sigs: std::mem::take(sigs),
    };
    optimize_module_unchecked(&mut module, OptLevel::Speed, threads, &mut || {});
    let mut pred_counts = Vec::new();
    for &func in targets {
        if let Some(body) = &module.funcs[func.index()].body {
            assert!(
                verify_no_invoke_normal_shared(body, &mut pred_counts),
                "cross-CGU optimization produced InvokeNormalShared"
            );
        }
    }
    *funcs = module.funcs;
    *datas = module.datas;
    *sigs = module.sigs;
    for (index, body) in saved {
        funcs[index].body = Some(body);
    }
}

fn intern_sig(sigs: &mut Vec<Signature>, sig: &Signature) -> SigId {
    if let Some(pos) = sigs.iter().position(|existing| existing == sig) {
        return SigId(pos as u32);
    }
    let id = SigId(sigs.len() as u32);
    sigs.push(sig.clone());
    id
}

fn find_resume_func(funcs: &[Function]) -> Option<FuncId> {
    funcs
        .iter()
        .enumerate()
        .find(|(_, function)| {
            function.name == "_Unwind_Resume"
                && function.linkage == Linkage::Import
                && function.sig.params.len() == 1
                && function.sig.params[0].ty == Type::Ptr
                && function.sig.returns.is_empty()
        })
        .map(|(index, _)| FuncId::new(index))
}

fn analyze_known_values(body: &Body, datas: &[Data], known: &mut Vec<KnownVal>) {
    known.clear();
    known.resize(body.values.len(), KnownVal::Unknown);
    for &block in &body.layout {
        for &inst in &body.blocks[block.index()].insts {
            let results = body.inst_results(inst);
            if results.len() != 1 {
                continue;
            }
            let dst = results[0];
            let val = match body.insts[inst.index()] {
                InstData::Iconst { ty, imm } => KnownVal::Int(ty, imm),
                InstData::FuncAddr { func } => KnownVal::Func(func),
                InstData::DataAddr { data, offset } => {
                    let object = &datas[data.index()];
                    if !object.mutable && !object.tls {
                        KnownVal::Data(data, i64::from(offset))
                    } else {
                        KnownVal::Unknown
                    }
                }
                InstData::Binary { op: BinaryOp::Iadd, args } => {
                    let a = known[body.resolve(args[0]).index()];
                    let b = known[body.resolve(args[1]).index()];
                    match (a, b) {
                        (KnownVal::Data(data, off), KnownVal::Int(_, imm)) | (KnownVal::Int(_, imm), KnownVal::Data(data, off)) => {
                            if let Some(next) = off.checked_add(imm as i64) {
                                KnownVal::Data(data, next)
                            } else {
                                KnownVal::Unknown
                            }
                        }
                        _ => KnownVal::Unknown,
                    }
                }
                InstData::Load { ty, flags, offset, addr } if !flags.volatile => match known[body.resolve(addr).index()] {
                    KnownVal::Data(data, base_offset) => fold_const_data_load(datas, data, base_offset, ty, flags.align(), offset),
                    _ => KnownVal::Unknown,
                },
                _ => KnownVal::Unknown,
            };
            known[dst.index()] = val;
        }
    }
}

fn fold_const_data_load(datas: &[Data], data: DataId, base_offset: i64, ty: Type, align: u32, offset: i32) -> KnownVal {
    let object = &datas[data.index()];
    if object.mutable || object.tls || object.align < align {
        return KnownVal::Unknown;
    }
    let Some(start_i64) = base_offset.checked_add(i64::from(offset)) else {
        return KnownVal::Unknown;
    };
    let size = i64::from(ty.bytes());
    if start_i64 < 0 || size <= 0 || start_i64 % i64::from(align) != 0 {
        return KnownVal::Unknown;
    }
    let start = start_i64 as u64;
    let end = start + size as u64;
    match object.init.as_ref() {
        Some(DataInit::Zeros(len)) => {
            if end <= *len && ty.is_int() {
                KnownVal::Int(ty, 0)
            } else {
                KnownVal::Unknown
            }
        }
        Some(DataInit::Bytes { bytes, relocs }) => {
            if end > bytes.len() as u64 {
                return KnownVal::Unknown;
            }
            let mut hit: Option<&nanorust_ir::Reloc> = None;
            for reloc in relocs {
                let reloc_start = u64::from(reloc.offset);
                if reloc_start < end && start < reloc_start + 8 {
                    if hit.is_some() {
                        return KnownVal::Unknown;
                    }
                    hit = Some(reloc);
                }
            }
            if let Some(reloc) = hit {
                if ty != Type::Ptr || size != 8 || u64::from(reloc.offset) != start || bytes[start as usize..end as usize] != [0u8; 8] {
                    return KnownVal::Unknown;
                }
                return match reloc.target {
                    SymbolRef::Func(func) if reloc.addend == 0 => KnownVal::Func(func),
                    SymbolRef::Data(target) => {
                        let target_data = &datas[target.index()];
                        if !target_data.mutable && !target_data.tls {
                            KnownVal::Data(target, reloc.addend)
                        } else {
                            KnownVal::Unknown
                        }
                    }
                    _ => KnownVal::Unknown,
                };
            }
            if !ty.is_int() {
                return KnownVal::Unknown;
            }
            let mut buf = [0u8; 16];
            buf[..size as usize].copy_from_slice(&bytes[start as usize..end as usize]);
            KnownVal::Int(ty, u128::from_le_bytes(buf) & ty.mask())
        }
        None => KnownVal::Unknown,
    }
}

fn devirtualize_body(body: &mut Body, funcs: &[Function], datas: &[Data], sigs: &[Signature], known: &mut Vec<KnownVal>) -> u32 {
    body.resolve_aliases();
    analyze_known_values(body, datas, known);
    let mut count = 0u32;
    let mut tmp_args: Vec<Value> = Vec::new();
    for block_idx in 0..body.layout.len() {
        let block = body.layout[block_idx];
        let inst_len = body.blocks[block.index()].insts.len();
        for pos in 0..inst_len {
            let inst = body.blocks[block.index()].insts[pos];
            let (sig, args, invoke_dests) = match body.insts[inst.index()] {
                InstData::Call {
                    callee: Callee::Indirect(sig),
                    args,
                } => (sig, args, None),
                InstData::Invoke {
                    callee: Callee::Indirect(sig),
                    args,
                    normal,
                    cleanup,
                } => (sig, args, Some((normal, cleanup))),
                _ => continue,
            };
            let list = body.list(args);
            let Some(&callee_val) = list.first() else {
                continue;
            };
            let KnownVal::Func(target) = known[body.resolve(callee_val).index()] else {
                continue;
            };
            if funcs[target.index()].sig != sigs[sig.index()] {
                continue;
            }
            tmp_args.clear();
            tmp_args.extend_from_slice(&list[1..]);
            let new_args = body.make_list(&tmp_args);
            body.insts[inst.index()] = match invoke_dests {
                None => InstData::Call {
                    callee: Callee::Direct(target),
                    args: new_args,
                },
                Some((normal, cleanup)) => InstData::Invoke {
                    callee: Callee::Direct(target),
                    args: new_args,
                    normal,
                    cleanup,
                },
            };
            count += 1;
        }
    }
    count
}

fn extract_own_summaries(funcs: &[Function], own_func_ids: &[FuncId]) -> (Vec<ThinSummary>, Vec<u32>) {
    let mut own_summary_of = vec![u32::MAX; funcs.len()];
    let mut summaries = Vec::new();
    let mut taint = Vec::new();
    let mut pred_counts = Vec::new();
    for &func_id in own_func_ids {
        let function = &funcs[func_id.index()];
        let Some(body) = &function.body else { continue };
        if !function_summary_eligible(function, body) {
            continue;
        }
        let (cost, flags, const_param_mask) = analyze_summary_funcs(funcs, body, &mut taint);
        let keep = match function.inline {
            InlineHint::Always => cost <= THIN_COST_ALWAYS_MAX,
            InlineHint::Hint => cost <= THIN_COST_HINT_MAX,
            InlineHint::None => cost <= THIN_COST_NORMAL_MAX,
            InlineHint::Never => false,
        };
        if !keep || !verify_no_invoke_normal_shared(body, &mut pred_counts) {
            continue;
        }
        let mut cloned = body.clone();
        cloned.resolve_aliases();
        own_summary_of[func_id.index()] = summaries.len() as u32;
        summaries.push(ThinSummary {
            func: func_id.0,
            cost,
            flags,
            const_param_mask,
            body: cloned,
        });
    }
    (summaries, own_summary_of)
}

fn analyze_summary_funcs(funcs: &[Function], body: &Body, taint: &mut Vec<u64>) -> (u32, u8, u64) {
    taint.clear();
    taint.resize(body.values.len(), 0);
    let entry = body.entry();
    for (idx, &param) in body.block_params(entry).iter().enumerate() {
        if idx < 64 {
            taint[param.index()] = 1u64 << idx;
        }
    }
    let mut cost: u32 = body.layout.len().saturating_sub(1) as u32;
    let mut flags = THIN_FLAG_IS_NOUNWIND;
    let mut const_param_mask = 0u64;
    for &block in &body.layout {
        let block_data = &body.blocks[block.index()];
        if block_data.catch {
            flags |= THIN_FLAG_HAS_UNWIND;
            flags &= !THIN_FLAG_IS_NOUNWIND;
        }
        for &inst in &block_data.insts {
            let data = body.insts[inst.index()];
            let mut out_taint = 0u64;
            match data {
                InstData::Iconst { .. }
                | InstData::Fconst { .. }
                | InstData::Jump { .. }
                | InstData::Return { .. }
                | InstData::Unreachable
                | InstData::Trap => {}
                InstData::Unary { arg, .. } | InstData::Cast { arg, .. } => {
                    cost = cost.saturating_add(1);
                    out_taint = taint[body.resolve(arg).index()];
                }
                InstData::Binary { args, .. }
                | InstData::Overflow { args, .. }
                | InstData::Icmp { args, .. }
                | InstData::Fcmp { args, .. } => {
                    cost = cost.saturating_add(1);
                    out_taint = taint[body.resolve(args[0]).index()] | taint[body.resolve(args[1]).index()];
                }
                InstData::Select { args } => {
                    cost = cost.saturating_add(1);
                    let cond_t = taint[body.resolve(args[0]).index()];
                    const_param_mask |= cond_t;
                    out_taint = cond_t | taint[body.resolve(args[1]).index()] | taint[body.resolve(args[2]).index()];
                }
                InstData::Load { addr, .. } => {
                    cost = cost.saturating_add(1);
                    let addr_t = taint[body.resolve(addr).index()];
                    const_param_mask |= addr_t;
                    out_taint = addr_t;
                }
                InstData::Brif { cond, .. } => {
                    cost = cost.saturating_add(1);
                    flags |= THIN_FLAG_HAS_CONST_BRANCH;
                    const_param_mask |= taint[body.resolve(cond).index()];
                }
                InstData::Switch { arg, .. } => {
                    cost = cost.saturating_add(2);
                    flags |= THIN_FLAG_HAS_CONST_BRANCH;
                    const_param_mask |= taint[body.resolve(arg).index()];
                }
                InstData::Call { callee, args } => {
                    cost = cost.saturating_add(2);
                    match callee {
                        Callee::Direct(func) => {
                            let target = &funcs[func.index()];
                            if !(target.linkage == Linkage::Import && is_known_nounwind_extern(&target.name)) {
                                flags &= !THIN_FLAG_IS_NOUNWIND;
                            }
                        }
                        Callee::Indirect(_) => {
                            flags |= THIN_FLAG_HAS_INDIRECT_CALL;
                            flags &= !THIN_FLAG_IS_NOUNWIND;
                            if let Some(&first) = body.list(args).first() {
                                const_param_mask |= taint[body.resolve(first).index()];
                            }
                        }
                    }
                }
                InstData::Invoke { callee, args, .. } => {
                    cost = cost.saturating_add(3);
                    flags |= THIN_FLAG_HAS_UNWIND;
                    flags &= !THIN_FLAG_IS_NOUNWIND;
                    if let Callee::Indirect(_) = callee {
                        flags |= THIN_FLAG_HAS_INDIRECT_CALL;
                        if let Some(&first) = body.list(args).first() {
                            const_param_mask |= taint[body.resolve(first).index()];
                        }
                    }
                }
                _ => {
                    cost = cost.saturating_add(1);
                }
            }
            if out_taint != 0 {
                for &res in body.inst_results(inst) {
                    taint[res.index()] = out_taint;
                }
            }
        }
    }
    (cost, flags, const_param_mask)
}

#[allow(clippy::too_many_arguments)]
fn inline_into_body(
    caller: FuncId,
    body: &mut Body,
    funcs: &[Function],
    datas: &[Data],
    summaries: &[ThinSummary],
    summary_of: &[u32],
    summary_sig_map: &[SigId],
    own_summaries: &[ThinSummary],
    own_summary_of: &[u32],
    allow_own_callees: bool,
    own_sites: &[u32],
    own_addr_taken: &[bool],
    resume: Option<FuncId>,
    scratch: &mut InlineScratch,
) -> u32 {
    body.resolve_aliases();
    analyze_known_values(body, datas, &mut scratch.known);
    let original = placed_insts(body);
    let budget = (original.saturating_mul(THIN_CALLER_GROWTH_FACTOR))
        .max(original.saturating_add(THIN_CALLER_GROWTH_HEADROOM))
        .min(THIN_CALLER_INSTS_MAX);
    let mut size = original;
    let mut inlined_count = 0u32;
    let caller_features = funcs[caller.index()].target_features;
    let mut caller_slot_bytes: u64 = body.slots.iter().map(|slot| u64::from(slot.size)).sum();

    let mut work: Vec<Block> = body.layout.clone();
    work.reverse();
    let mut layout_after: Vec<Vec<Block>> = Vec::new();
    let mut did_inline = false;

    while let Some(block) = work.pop() {
        let mut position = 0;
        while position < body.blocks[block.index()].insts.len() {
            let inst = body.blocks[block.index()].insts[position];
            let (callee, is_invoke, args_list) = match body.insts[inst.index()] {
                InstData::Call {
                    callee: Callee::Direct(func),
                    args,
                } => (func, false, args),
                InstData::Invoke {
                    callee: Callee::Direct(func),
                    args,
                    ..
                } => (func, true, args),
                _ => {
                    position += 1;
                    continue;
                }
            };
            if callee == caller {
                position += 1;
                continue;
            }
            let (summary, sig_map_opt, is_upstream_summary) = if callee.index() < summary_of.len() && summary_of[callee.index()] != u32::MAX
            {
                (&summaries[summary_of[callee.index()] as usize], Some(summary_sig_map), true)
            } else if allow_own_callees && callee.index() < own_summary_of.len() && own_summary_of[callee.index()] != u32::MAX {
                (&own_summaries[own_summary_of[callee.index()] as usize], None, false)
            } else {
                position += 1;
                continue;
            };
            let callee_func = &funcs[callee.index()];
            if callee_func.target_features & !caller_features != 0 {
                position += 1;
                continue;
            }
            if is_invoke && (summary.flags & THIN_FLAG_HAS_UNWIND) != 0 {
                position += 1;
                continue;
            }
            if is_invoke {
                let cleanup_block = match body.insts[inst.index()] {
                    InstData::Invoke { cleanup, .. } => body.block_call(cleanup).block,
                    _ => unreachable!(),
                };
                if !can_inline_resume_cleanly(&summary.body, resume, body.blocks[cleanup_block.index()].catch) {
                    position += 1;
                    continue;
                }
            }
            let callee_slot_bytes: u64 = summary.body.slots.iter().map(|slot| u64::from(slot.size)).sum();
            if caller_slot_bytes.saturating_add(callee_slot_bytes) > THIN_SLOTS_BYTES_MAX * 2 {
                position += 1;
                continue;
            }
            let call_args = body.list(args_list);
            let entry = summary.body.entry();
            let entry_params = summary.body.block_params(entry);
            if call_args.len() != entry_params.len() || callee_func.sig.returns.len() != body.inst_results(inst).len() {
                position += 1;
                continue;
            }
            let types_ok = call_args
                .iter()
                .zip(entry_params)
                .all(|(&arg, &param)| body.value_type(arg) == summary.body.value_type(param));
            if !types_ok {
                position += 1;
                continue;
            }
            let added = placed_insts(&summary.body);
            if size.saturating_add(added) > budget {
                position += 1;
                continue;
            }
            let cold_block = body.blocks[block.index()].cold;
            if cold_block {
                if added > THIN_COLD_INSTS_MAX || (summary.flags & THIN_FLAG_IS_NOUNWIND) == 0 {
                    position += 1;
                    continue;
                }
            } else {
                let mut bonus = 0u32;
                let mut int_bonus = 0u32;
                for (arg_idx, &arg) in call_args.iter().enumerate() {
                    if arg_idx >= 64 || (summary.const_param_mask & (1u64 << arg_idx)) == 0 {
                        continue;
                    }
                    let resolved = body.resolve(arg);
                    let known = scratch.known.get(resolved.index()).copied().unwrap_or(KnownVal::Unknown);
                    match known {
                        KnownVal::Func(_) => bonus = bonus.saturating_add(28),
                        KnownVal::Data(_, _) => bonus = bonus.saturating_add(20),
                        KnownVal::Int(_, _) => int_bonus = int_bonus.saturating_add(12).min(36),
                        KnownVal::Unknown => {}
                    }
                }
                let effective_cost = summary.cost.saturating_sub(bonus.saturating_add(int_bonus));
                let single_caller = is_upstream_summary
                    && (summary.flags & THIN_FLAG_UPSTREAM_REFERENCED) == 0
                    && callee_func.linkage == Linkage::Local
                    && own_sites[callee.index()] == 1
                    && !own_addr_taken[callee.index()];
                let limit = match callee_func.inline {
                    InlineHint::Always => THIN_COST_ALWAYS_MAX,
                    InlineHint::Hint => THIN_COST_HINT_MAX,
                    InlineHint::None => {
                        if single_caller {
                            THIN_COST_SINGLE_CALLER_MAX
                        } else {
                            THIN_COST_NORMAL_MAX
                        }
                    }
                    InlineHint::Never => 0,
                };
                if effective_cost > limit {
                    position += 1;
                    continue;
                }
            }

            size = size.saturating_add(added);
            caller_slot_bytes = caller_slot_bytes.saturating_add(callee_slot_bytes);
            inlined_count += 1;
            did_inline = true;
            let (cont, has_return, inserted) = inline_site(
                body,
                block,
                position,
                &summary.body,
                funcs,
                summaries,
                summary_of,
                sig_map_opt,
                resume,
                scratch,
            );
            if block.index() >= layout_after.len() {
                layout_after.resize_with(block.index() + 1, Vec::new);
            }
            layout_after[block.index()] = inserted;
            if has_return {
                work.push(cont);
            }
            break;
        }
    }

    if did_inline {
        let old_layout = std::mem::take(&mut body.layout);
        body.layout.reserve(old_layout.len() + inlined_count as usize * 2);
        let mut stack: Vec<Block> = Vec::with_capacity(old_layout.len());
        for &b in old_layout.iter().rev() {
            stack.push(b);
        }
        while let Some(b) = stack.pop() {
            body.layout.push(b);
            if let Some(children) = layout_after.get(b.index()) {
                for &child in children.iter().rev() {
                    stack.push(child);
                }
            }
        }
        assert!(
            verify_no_invoke_normal_shared(body, &mut scratch.pred_counts),
            "cross-CGU inline violated InvokeNormalShared"
        );
    }

    inlined_count
}

fn can_inline_resume_cleanly(callee: &Body, resume: Option<FuncId>, caller_cleanup_catch: bool) -> bool {
    let Some(resume_id) = resume else {
        return true;
    };
    for &block in &callee.layout {
        let data = &callee.blocks[block.index()];
        for (pos, &inst) in data.insts.iter().enumerate() {
            if let InstData::Call {
                callee: Callee::Direct(func),
                args,
            } = callee.insts[inst.index()]
                && func == resume_id
            {
                if caller_cleanup_catch {
                    return false;
                }
                let list = callee.list(args);
                if list.len() != 1
                    || !callee.inst_results(inst).is_empty()
                    || callee.value_type(list[0]) != Type::Ptr
                    || pos + 2 != data.insts.len()
                    || !matches!(callee.insts[data.insts[pos + 1].index()], InstData::Trap | InstData::Unreachable)
                {
                    return false;
                }
            }
        }
    }
    true
}

fn callee_is_nounwind(func: FuncId, funcs: &[Function], summaries: &[ThinSummary], summary_of: &[u32]) -> bool {
    if func.index() < summary_of.len() {
        let idx = summary_of[func.index()];
        if idx != u32::MAX && (summaries[idx as usize].flags & THIN_FLAG_IS_NOUNWIND) != 0 {
            return true;
        }
    }
    let f = &funcs[func.index()];
    f.linkage == Linkage::Import && is_known_nounwind_extern(&f.name)
}

#[allow(clippy::too_many_arguments)]
fn inline_site(
    body: &mut Body,
    block: Block,
    position: usize,
    callee: &Body,
    funcs: &[Function],
    summaries: &[ThinSummary],
    summary_of: &[u32],
    summary_sig_map: Option<&[SigId]>,
    resume: Option<FuncId>,
    scratch: &mut InlineScratch,
) -> (Block, bool, Vec<Block>) {
    let call_inst = body.blocks[block.index()].insts[position];
    let call_data = body.insts[call_inst.index()];
    let (args, normal, cleanup_info) = match call_data {
        InstData::Call { args, .. } => (body.list(args).to_vec(), None, None),
        InstData::Invoke { args, normal, cleanup, .. } => {
            let target = body.block_call(cleanup).block;
            let cargs = body.block_call_args(cleanup).to_vec();
            (body.list(args).to_vec(), Some(normal), Some((target, cargs)))
        }
        _ => unreachable!("inline site must be Call or Invoke"),
    };
    let results = body.inst_results(call_inst).to_vec();
    let cont = body.make_block();
    body.blocks[cont.index()].cold = body.blocks[block.index()].cold;
    let tail: Vec<Inst> = body.blocks[block.index()].insts.split_off(position + 1);
    body.blocks[block.index()].insts.pop();
    for (index, result) in results.iter().enumerate() {
        body.values[result.index()].def = ValueDef::Param(cont, index as u32);
        body.blocks[cont.index()].params.push(*result);
    }
    match normal {
        None => body.blocks[cont.index()].insts = tail,
        Some(normal_call) => {
            assert!(tail.is_empty(), "invoke terminates its block");
            let jump = body.make_inst(InstData::Jump { dest: normal_call }, &[]);
            body.blocks[cont.index()].insts.push(jump);
        }
    }

    scratch.values.clear();
    scratch.values.resize(callee.values.len(), Value(u32::MAX));
    scratch.blocks.clear();
    scratch.blocks.resize(callee.blocks.len(), Block(u32::MAX));
    scratch.slots.clear();
    for slot in &callee.slots {
        scratch.slots.push(body.make_slot(slot.size, slot.align));
    }
    let entry = callee.entry();
    for (&param, &arg) in callee.block_params(entry).iter().zip(&args) {
        scratch.values[param.index()] = body.resolve(arg);
    }

    compute_reachable_blocks(callee, &mut scratch.reachable, &mut scratch.stack);
    scratch.new_blocks.clear();
    for &src_block in &callee.layout {
        if !scratch.reachable[src_block.index()] {
            continue;
        }
        let dst_block = body.make_block();
        body.blocks[dst_block.index()].cold = callee.blocks[src_block.index()].cold;
        body.blocks[dst_block.index()].catch = callee.blocks[src_block.index()].catch;
        scratch.blocks[src_block.index()] = dst_block;
        scratch.new_blocks.push(dst_block);
        if src_block != entry {
            for &param in callee.block_params(src_block) {
                let value = body.append_block_param(dst_block, callee.value_type(param));
                scratch.values[param.index()] = value;
            }
        }
    }

    scratch.pending.clear();
    for &src_block in &callee.layout {
        if !scratch.reachable[src_block.index()] {
            continue;
        }
        let dst_block = scratch.blocks[src_block.index()];
        for &src_inst in &callee.blocks[src_block.index()].insts {
            scratch.tmp_types.clear();
            for &v in callee.inst_results(src_inst) {
                scratch.tmp_types.push(callee.value_type(v));
            }
            let dst_inst = body.make_inst(InstData::Unreachable, &scratch.tmp_types);
            let src_res = callee.inst_results(src_inst);
            let dst_res = body.inst_results(dst_inst);
            for (idx, &src_v) in src_res.iter().enumerate() {
                scratch.values[src_v.index()] = dst_res[idx];
            }
            body.blocks[dst_block.index()].insts.push(dst_inst);
            scratch.pending.push((src_inst, dst_inst));
        }
    }

    let mut has_return = false;
    for &(src_inst, dst_inst) in &scratch.pending {
        let mut data = callee.insts[src_inst.index()];
        Body::map_direct_args(&mut data, |v| scratch.values[callee.resolve(v).index()]);
        let mapped = match data {
            InstData::StackAddr { slot, offset } => InstData::StackAddr {
                slot: scratch.slots[slot.index()],
                offset,
            },
            InstData::Call { callee: c, args } => {
                let mapped_callee = match c {
                    Callee::Direct(f) => Callee::Direct(f),
                    Callee::Indirect(s) => Callee::Indirect(summary_sig_map.map_or(s, |map| map[s.index()])),
                };
                InstData::Call {
                    callee: mapped_callee,
                    args: clone_list(callee, body, &scratch.values, args, &mut scratch.tmp_vals),
                }
            }
            InstData::Invoke {
                callee: c,
                args,
                normal,
                cleanup,
            } => {
                let mapped_callee = match c {
                    Callee::Direct(f) => Callee::Direct(f),
                    Callee::Indirect(s) => Callee::Indirect(summary_sig_map.map_or(s, |map| map[s.index()])),
                };
                InstData::Invoke {
                    callee: mapped_callee,
                    args: clone_list(callee, body, &scratch.values, args, &mut scratch.tmp_vals),
                    normal: clone_block_call(callee, body, &scratch.values, &scratch.blocks, normal, &mut scratch.tmp_vals),
                    cleanup: clone_block_call(callee, body, &scratch.values, &scratch.blocks, cleanup, &mut scratch.tmp_vals),
                }
            }
            InstData::Arm { op, args } => InstData::Arm {
                op,
                args: clone_list(callee, body, &scratch.values, args, &mut scratch.tmp_vals),
            },
            InstData::X86 { op, imm, args } => InstData::X86 {
                op,
                imm,
                args: clone_list(callee, body, &scratch.values, args, &mut scratch.tmp_vals),
            },
            InstData::Shuffle { args, mask } => InstData::Shuffle {
                args,
                mask: body.make_shuffle(callee.shuffles[mask as usize]),
            },
            InstData::Jump { dest } => InstData::Jump {
                dest: clone_block_call(callee, body, &scratch.values, &scratch.blocks, dest, &mut scratch.tmp_vals),
            },
            InstData::Brif {
                cond,
                then_dest,
                else_dest,
            } => InstData::Brif {
                cond,
                then_dest: clone_block_call(callee, body, &scratch.values, &scratch.blocks, then_dest, &mut scratch.tmp_vals),
                else_dest: clone_block_call(callee, body, &scratch.values, &scratch.blocks, else_dest, &mut scratch.tmp_vals),
            },
            InstData::Switch { arg, table } => {
                let src_table = &callee.jump_tables[table.index()];
                let mut cases = Vec::with_capacity(src_table.cases.len());
                for &(key, call) in &src_table.cases {
                    let mapped_call = clone_block_call(callee, body, &scratch.values, &scratch.blocks, call, &mut scratch.tmp_vals);
                    cases.push((key, mapped_call));
                }
                let default = clone_block_call(
                    callee,
                    body,
                    &scratch.values,
                    &scratch.blocks,
                    src_table.default,
                    &mut scratch.tmp_vals,
                );
                InstData::Switch {
                    arg,
                    table: body.make_jump_table(cases, default),
                }
            }
            InstData::Return { args } => {
                has_return = true;
                scratch.tmp_vals.clear();
                for &v in callee.list(args) {
                    scratch.tmp_vals.push(scratch.values[callee.resolve(v).index()]);
                }
                InstData::Jump {
                    dest: body.make_block_call(cont, &scratch.tmp_vals),
                }
            }
            other => other,
        };
        body.insts[dst_inst.index()] = mapped;
    }

    let inserted = if let Some((cleanup_target, cleanup_args)) = cleanup_info {
        let mut expanded = Vec::with_capacity(scratch.new_blocks.len() + 1);
        for &dst_block in &scratch.new_blocks {
            let has_call = body.blocks[dst_block.index()]
                .insts
                .iter()
                .any(|&inst| matches!(body.insts[inst.index()], InstData::Call { .. }));
            if !has_call {
                expanded.push(dst_block);
                continue;
            }
            let insts = std::mem::take(&mut body.blocks[dst_block.index()].insts);
            let cold = body.blocks[dst_block.index()].cold;
            let mut cur = dst_block;
            expanded.push(cur);
            for inst in insts {
                if let InstData::Call {
                    callee: inner_callee,
                    args,
                } = body.insts[inst.index()]
                {
                    if let Callee::Direct(func) = inner_callee {
                        if Some(func) == resume {
                            let exn = body.list(args)[0];
                            scratch.tmp_vals.clear();
                            scratch.tmp_vals.push(exn);
                            scratch.tmp_vals.extend_from_slice(&cleanup_args);
                            let dest = body.make_block_call(cleanup_target, &scratch.tmp_vals);
                            body.insts[inst.index()] = InstData::Jump { dest };
                            body.blocks[cur.index()].insts.push(inst);
                            break;
                        }
                        if callee_is_nounwind(func, funcs, summaries, summary_of) {
                            body.blocks[cur.index()].insts.push(inst);
                            continue;
                        }
                    }
                    let after = body.make_block();
                    body.blocks[after.index()].cold = cold;
                    let normal_call = body.make_block_call(after, &[]);
                    let cleanup_call = body.make_block_call(cleanup_target, &cleanup_args);
                    body.insts[inst.index()] = InstData::Invoke {
                        callee: inner_callee,
                        args,
                        normal: normal_call,
                        cleanup: cleanup_call,
                    };
                    body.blocks[cur.index()].insts.push(inst);
                    cur = after;
                    expanded.push(cur);
                } else {
                    body.blocks[cur.index()].insts.push(inst);
                }
            }
        }
        expanded.push(cont);
        expanded
    } else {
        let mut inserted = Vec::with_capacity(scratch.new_blocks.len() + 1);
        inserted.extend_from_slice(&scratch.new_blocks);
        inserted.push(cont);
        inserted
    };

    let entry_dest = body.make_block_call(scratch.blocks[entry.index()], &[]);
    let entry_jump = body.make_inst(InstData::Jump { dest: entry_dest }, &[]);
    body.blocks[block.index()].insts.push(entry_jump);
    (cont, has_return, inserted)
}

fn clone_list(src: &Body, dst: &mut Body, val_map: &[Value], list: nanorust_ir::ValueList, tmp: &mut Vec<Value>) -> nanorust_ir::ValueList {
    tmp.clear();
    for &v in src.list(list) {
        tmp.push(val_map[src.resolve(v).index()]);
    }
    dst.make_list(tmp)
}

fn clone_block_call(
    src: &Body,
    dst: &mut Body,
    val_map: &[Value],
    block_map: &[Block],
    call: BlockCall,
    tmp: &mut Vec<Value>,
) -> BlockCall {
    let data = src.block_call(call);
    tmp.clear();
    for &v in src.list(data.args) {
        tmp.push(val_map[src.resolve(v).index()]);
    }
    dst.make_block_call(block_map[data.block.index()], tmp)
}

fn compute_reachable_blocks(body: &Body, reachable: &mut Vec<bool>, stack: &mut Vec<Block>) {
    reachable.clear();
    reachable.resize(body.blocks.len(), false);
    stack.clear();
    if body.layout.is_empty() {
        return;
    }
    let entry = body.entry();
    reachable[entry.index()] = true;
    stack.push(entry);
    while let Some(block) = stack.pop() {
        let Some(term) = body.terminator(block) else {
            continue;
        };
        let mut visit = |call: BlockCall| {
            let target = body.block_calls[call.index()].block;
            if !reachable[target.index()] {
                reachable[target.index()] = true;
                stack.push(target);
            }
        };
        match body.insts[term.index()] {
            InstData::Jump { dest } => visit(dest),
            InstData::Brif { then_dest, else_dest, .. } => {
                visit(then_dest);
                visit(else_dest);
            }
            InstData::Switch { table, .. } => {
                let data = &body.jump_tables[table.index()];
                for &(_, call) in &data.cases {
                    visit(call);
                }
                visit(data.default);
            }
            InstData::Invoke { normal, cleanup, .. } => {
                visit(normal);
                visit(cleanup);
            }
            _ => {}
        }
    }
}

fn placed_insts(body: &Body) -> usize {
    body.layout.iter().map(|block| body.blocks[block.index()].insts.len()).sum()
}

#[allow(clippy::too_many_arguments)]
fn collect_specialization_sites(
    caller: FuncId,
    body: &Body,
    funcs: &[Function],
    datas: &[Data],
    summaries: &[ThinSummary],
    summary_of: &[u32],
    known: &mut Vec<KnownVal>,
    out: &mut Vec<SpecSite>,
) {
    analyze_known_values(body, datas, known);
    for &block in &body.layout {
        if body.blocks[block.index()].cold {
            continue;
        }
        for &inst in &body.blocks[block.index()].insts {
            let (callee, args_list) = match body.insts[inst.index()] {
                InstData::Call {
                    callee: Callee::Direct(func),
                    args,
                }
                | InstData::Invoke {
                    callee: Callee::Direct(func),
                    args,
                    ..
                } => (func, args),
                _ => continue,
            };
            if callee == caller || callee.index() >= summary_of.len() {
                continue;
            }
            let summary_idx = summary_of[callee.index()];
            if summary_idx == u32::MAX {
                continue;
            }
            let summary = &summaries[summary_idx as usize];
            if summary.cost > THIN_COST_SPEC_MAX || summary.const_param_mask == 0 {
                continue;
            }
            let callee_func = &funcs[callee.index()];
            let call_args = body.list(args_list);
            if call_args.len() != callee_func.sig.params.len() {
                continue;
            }
            let mut spec_args: Vec<(u16, SpecArg)> = Vec::new();
            let mut has_callable_or_vtable = false;
            for (idx, (&arg, param)) in call_args.iter().zip(&callee_func.sig.params).enumerate() {
                if idx >= 64 || (summary.const_param_mask & (1u64 << idx)) == 0 || param.kind != ParamKind::Plain {
                    continue;
                }
                let val = known[body.resolve(arg).index()];
                match val {
                    KnownVal::Func(func) if param.ty == Type::Ptr => {
                        spec_args.push((idx as u16, SpecArg::Func(func)));
                        has_callable_or_vtable = true;
                    }
                    KnownVal::Data(data, off) if param.ty == Type::Ptr => {
                        if let Ok(off32) = i32::try_from(off) {
                            spec_args.push((idx as u16, SpecArg::Data(data, off32)));
                            has_callable_or_vtable = true;
                        }
                    }
                    KnownVal::Int(ty, imm) if ty == param.ty => {
                        spec_args.push((idx as u16, SpecArg::Int(ty, imm)));
                    }
                    _ => {}
                }
            }
            if spec_args.is_empty() {
                continue;
            }
            if !has_callable_or_vtable && (summary.flags & THIN_FLAG_HAS_CONST_BRANCH) == 0 {
                continue;
            }
            out.push(SpecSite {
                caller,
                inst,
                key: SpecKey { callee, args: spec_args },
            });
        }
    }
}

fn build_specialized_body(
    base_func: &Function,
    summary: &ThinSummary,
    summary_sig_map: &[SigId],
    spec_args: &[(u16, SpecArg)],
) -> Option<(Signature, Body)> {
    let mut body = summary.body.clone();
    for inst in &mut body.insts {
        match inst {
            InstData::Call {
                callee: Callee::Indirect(sig),
                ..
            }
            | InstData::Invoke {
                callee: Callee::Indirect(sig),
                ..
            } => {
                *sig = summary_sig_map[sig.index()];
            }
            _ => {}
        }
    }
    let entry = body.entry();
    let old_params = body.blocks[entry.index()].params.clone();
    if old_params.len() != base_func.sig.params.len() {
        return None;
    }
    let mut new_sig_params = Vec::with_capacity(base_func.sig.params.len().saturating_sub(spec_args.len()));
    let mut new_entry_params = Vec::with_capacity(new_sig_params.capacity());
    let mut prepended = Vec::with_capacity(spec_args.len());
    let mut spec_cursor = 0usize;
    for (idx, (&param_val, sig_param)) in old_params.iter().zip(&base_func.sig.params).enumerate() {
        if spec_cursor < spec_args.len() && spec_args[spec_cursor].0 as usize == idx {
            let arg = spec_args[spec_cursor].1;
            spec_cursor += 1;
            let (inst_data, ty) = match arg {
                SpecArg::Int(ty, imm) => (InstData::Iconst { ty, imm }, ty),
                SpecArg::Func(func) => (InstData::FuncAddr { func }, Type::Ptr),
                SpecArg::Data(data, offset) => (InstData::DataAddr { data, offset }, Type::Ptr),
            };
            let inst = body.make_inst(inst_data, &[ty]);
            let const_val = body.inst_results(inst)[0];
            body.values[param_val.index()].def = ValueDef::Alias(const_val);
            prepended.push(inst);
        } else {
            let new_idx = new_entry_params.len() as u32;
            body.values[param_val.index()].def = ValueDef::Param(entry, new_idx);
            new_entry_params.push(param_val);
            new_sig_params.push(*sig_param);
        }
    }
    body.blocks[entry.index()].params = new_entry_params;
    let old_insts = std::mem::take(&mut body.blocks[entry.index()].insts);
    prepended.extend(old_insts);
    body.blocks[entry.index()].insts = prepended;
    body.resolve_aliases();
    let new_sig = Signature {
        call_conv: base_func.sig.call_conv,
        params: new_sig_params,
        returns: base_func.sig.returns.clone(),
        variadic: base_func.sig.variadic,
    };
    Some((new_sig, body))
}

fn rewrite_call_to_specialized(body: &mut Body, inst: Inst, spec_id: FuncId, spec_args: &[(u16, SpecArg)]) -> bool {
    let (args, invoke_dests) = match body.insts[inst.index()] {
        InstData::Call {
            callee: Callee::Direct(_),
            args,
        } => (args, None),
        InstData::Invoke {
            callee: Callee::Direct(_),
            args,
            normal,
            cleanup,
        } => (args, Some((normal, cleanup))),
        _ => return false,
    };
    let old_args = body.list(args);
    let mut kept = Vec::with_capacity(old_args.len().saturating_sub(spec_args.len()));
    let mut cursor = 0usize;
    for (idx, &val) in old_args.iter().enumerate() {
        if cursor < spec_args.len() && spec_args[cursor].0 as usize == idx {
            cursor += 1;
        } else {
            kept.push(val);
        }
    }
    let new_list = body.make_list(&kept);
    body.insts[inst.index()] = match invoke_dests {
        None => InstData::Call {
            callee: Callee::Direct(spec_id),
            args: new_list,
        },
        Some((normal, cleanup)) => InstData::Invoke {
            callee: Callee::Direct(spec_id),
            args: new_list,
            normal,
            cleanup,
        },
    };
    true
}
