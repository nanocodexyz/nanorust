use crate::dedup::{FuncDedupInfo, build_tail_call_stub, deduplicate, rewrite_body_symbols};
use crate::fast::{FastStats, LtoError};
use crate::thin::{CrossCguInput, extract_summaries, optimize_cross_cgu};
use crate::{DataTable, FxBuild};
use nanorust_backend::{CompiledFunction, OptLevel, Precompiled};
use nanorust_fncache::{FNID_SECTION, FnId, Key, KeyContext, Keyer, RecordStore, Stats, encode_fnids, generate_functions_threads, link_id};
use nanorust_index::{DenseBitSet, IndexSlice, IndexVec};
use nanorust_ir::{Body, Callee, DataId, DataInit, FuncId, InstData, Linkage, Module, SymbolRef, link_modules_owned};
use std::collections::{BTreeMap, HashMap};
use std::sync::atomic::{AtomicUsize, Ordering};

const DEAD: u32 = u32::MAX;
const HASH_CHUNK_FUNCS: usize = 128;

pub struct ReferenceInput<'a> {
    pub upstream: Module,
    pub upstream_precompiled: &'a BTreeMap<String, Precompiled>,
    pub own: Module,
    pub own_precompiled: &'a BTreeMap<String, Precompiled>,
    pub keep: &'a (dyn Fn(&str) -> bool + Sync),
    pub context: &'a KeyContext,
    pub store: &'a (dyn RecordStore + Sync),
    pub threads: usize,
    pub identities: bool,
}

struct HashedBody {
    body_hash: Key,
    refs: Vec<SymbolRef>,
    addr_taken: DenseBitSet<usize>,
}

fn prefer_ref(existing: Linkage, incoming: Linkage) -> bool {
    match (existing, incoming) {
        (Linkage::Import, Linkage::Import) => false,
        (Linkage::Import, _) => true,
        (_, Linkage::Import) => false,
        (Linkage::Weak, Linkage::Weak) => false,
        (Linkage::Weak, _) => true,
        _ => false,
    }
}

fn body_refs(body: &Body, mut on_ref: impl FnMut(SymbolRef)) {
    for &block in &body.layout {
        for &inst in &body.blocks[block].insts {
            match body.insts[inst] {
                InstData::FuncAddr { func } => on_ref(SymbolRef::Func(func)),
                InstData::DataAddr { data, .. } | InstData::TlsAddr { data } => on_ref(SymbolRef::Data(data)),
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
                } => on_ref(SymbolRef::Func(func)),
                _ => {}
            }
        }
    }
}

fn remap_body_to_final(body: &mut Body, func_of_m: &IndexSlice<FuncId, u32>, data_of_m: &IndexSlice<DataId, u32>) {
    for &block in &body.layout {
        for &inst_id in &body.blocks[block].insts {
            match &mut body.insts[inst_id] {
                InstData::FuncAddr { func } => {
                    let id = func_of_m[*func];
                    assert!(id != DEAD, "live body refers only to live functions");
                    *func = FuncId(id);
                }
                InstData::DataAddr { data, .. } | InstData::TlsAddr { data } => {
                    let id = data_of_m[*data];
                    assert!(id != DEAD, "live body refers only to live datas");
                    *data = DataId(id);
                }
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
                } => {
                    let id = func_of_m[*func];
                    assert!(id != DEAD, "live body refers only to live functions");
                    *func = FuncId(id);
                }
                _ => {}
            }
        }
    }
}

fn hash_live_bodies(
    module: &Module,
    live_funcs: &DenseBitSet<usize>,
    context: &KeyContext,
    threads: usize,
) -> IndexVec<FuncId, Option<HashedBody>> {
    let targets: Vec<FuncId> = live_funcs
        .iter()
        .map(FuncId::new)
        .filter(|&f| module.funcs[f].body.is_some())
        .collect();
    let mut out: IndexVec<FuncId, Option<HashedBody>> = IndexVec::from_fn_n(|_| None, module.funcs.len());
    if targets.is_empty() {
        return out;
    }
    let chunk_count = targets.len().div_ceil(HASH_CHUNK_FUNCS);
    if threads <= 1 || chunk_count <= 1 {
        let mut keyer = Keyer::new();
        for &idx in &targets {
            let body_hash = keyer.body_hash(module, idx, context);
            out[idx] = Some(HashedBody {
                body_hash,
                refs: keyer.refs().to_vec(),
                addr_taken: keyer.addr_taken().clone(),
            });
        }
        return out;
    }
    let next = AtomicUsize::new(0);
    let slots: Vec<std::sync::Mutex<Vec<(FuncId, HashedBody)>>> = (0..chunk_count).map(|_| std::sync::Mutex::new(Vec::new())).collect();
    std::thread::scope(|scope| {
        let workers = threads.min(chunk_count);
        for _ in 0..workers {
            scope.spawn(|| {
                let mut keyer = Keyer::new();
                loop {
                    let chunk_idx = next.fetch_add(1, Ordering::Relaxed);
                    if chunk_idx >= chunk_count {
                        break;
                    }
                    let start = chunk_idx * HASH_CHUNK_FUNCS;
                    let end = (start + HASH_CHUNK_FUNCS).min(targets.len());
                    let mut local = Vec::with_capacity(end - start);
                    for &idx in &targets[start..end] {
                        let body_hash = keyer.body_hash(module, idx, context);
                        local.push((
                            idx,
                            HashedBody {
                                body_hash,
                                refs: keyer.refs().to_vec(),
                                addr_taken: keyer.addr_taken().clone(),
                            },
                        ));
                    }
                    *slots[chunk_idx].lock().expect("unique slot") = local;
                }
            });
        }
    });
    for slot in slots {
        for (idx, hashed) in slot.into_inner().expect("unique slot") {
            out[idx] = Some(hashed);
        }
    }
    out
}

pub fn reference_link_and_generate(input: ReferenceInput<'_>) -> Result<(Vec<u8>, FastStats), LtoError> {
    let threads = input.threads.max(1);
    let upstream_count = input.upstream.funcs.len();
    let (inline_sigs, inline_bodies, inline_body_bytes) = if input.context.opt == OptLevel::Speed {
        extract_summaries(&input.upstream, threads)
    } else {
        (Vec::new(), Vec::new(), Vec::new())
    };

    let mut upstream_active = DenseBitSet::new_empty(upstream_count);
    for (u, f) in input.upstream.funcs.iter_enumerated() {
        upstream_active.set(u.index(), f.body.is_some());
    }
    let mut is_own_func = DenseBitSet::new_empty(upstream_count + input.own.funcs.len());
    let mut own_end = upstream_count;
    {
        let mut upstream_nonlocal: HashMap<&str, FuncId, FxBuild> = HashMap::with_capacity_and_hasher(upstream_count, FxBuild);
        for (u, f) in input.upstream.funcs.iter_enumerated() {
            if f.linkage != Linkage::Local {
                upstream_nonlocal.insert(f.name.as_str(), u);
            }
        }
        for f in &input.own.funcs {
            let defined = f.body.is_some();
            if f.linkage == Linkage::Local {
                is_own_func.set(own_end, defined);
                own_end += 1;
            } else if let Some(&u) = upstream_nonlocal.get(f.name.as_str()) {
                if prefer_ref(input.upstream.funcs[u].linkage, f.linkage) {
                    upstream_active.remove(u.index());
                    is_own_func.set(u.index(), defined);
                }
            } else {
                is_own_func.set(own_end, defined);
                own_end += 1;
            }
        }
    }

    let mut linked = link_modules_owned(vec![input.upstream, input.own]).map_err(LtoError::Link)?;
    let own_func_ids: Vec<FuncId> = is_own_func.iter().map(FuncId::new).collect();

    let mut precompiled = input.upstream_precompiled.clone();
    precompiled.extend(input.own_precompiled.iter().map(|(name, helper)| (name.clone(), helper.clone())));
    let keep = input.keep;

    let mut internalized = 0usize;
    for function in &mut linked.funcs {
        if function.body.is_none() || function.linkage == Linkage::Local {
            continue;
        }
        if !keep(&function.name) {
            function.linkage = Linkage::Local;
            internalized += 1;
        }
    }
    for data in &mut linked.datas {
        if data.init.is_none() || data.linkage == Linkage::Local || data.section.is_some() {
            continue;
        }
        if !keep(&data.name) {
            data.linkage = Linkage::Local;
            internalized += 1;
        }
    }

    let mut thin_inlined = 0usize;
    let mut thin_devirtualized = 0usize;
    let mut thin_specialized = 0usize;
    if input.context.opt == OptLevel::Speed && !own_func_ids.is_empty() {
        let data_table = DataTable::from_slice(&linked.datas.raw);
        let (thin_stats, _specialized_ids) = optimize_cross_cgu(CrossCguInput {
            funcs: &mut linked.funcs,
            datas: &data_table,
            sigs: &mut linked.sigs,
            own_func_ids: &own_func_ids,
            upstream_count,
            upstream_funcs: None,
            summaries: &inline_bodies,
            summary_bodies: &inline_body_bytes,
            summary_sigs: &inline_sigs,
            upstream_active: &upstream_active,
            threads,
        });
        thin_inlined = thin_stats.inlined;
        thin_devirtualized = thin_stats.devirtualized;
        thin_specialized = thin_stats.specialized;
    }

    let mut by_name: HashMap<&str, SymbolRef, FxBuild> =
        HashMap::with_capacity_and_hasher(linked.funcs.len() + linked.datas.len(), FxBuild);
    for (i, f) in linked.funcs.iter_enumerated() {
        by_name.insert(f.name.as_str(), SymbolRef::Func(i));
    }
    for (i, d) in linked.datas.iter_enumerated() {
        by_name.insert(d.name.as_str(), SymbolRef::Data(i));
    }

    let mut live_funcs = DenseBitSet::new_empty(linked.funcs.len());
    let mut live_datas = DenseBitSet::new_empty(linked.datas.len());
    let mut pinned_funcs = DenseBitSet::new_empty(linked.funcs.len());
    let mut pinned_datas = DenseBitSet::new_empty(linked.datas.len());
    let mut work: Vec<SymbolRef> = Vec::with_capacity((linked.funcs.len() / 4).max(64));

    let visit = |target: SymbolRef, live_f: &mut DenseBitSet<usize>, live_d: &mut DenseBitSet<usize>, work: &mut Vec<SymbolRef>| {
        let newly = match target {
            SymbolRef::Func(func) => live_f.insert(func.index()),
            SymbolRef::Data(data) => live_d.insert(data.index()),
        };
        if newly {
            work.push(target);
        }
    };

    for (index, function) in linked.funcs.iter_enumerated() {
        if function.linkage != Linkage::Local && function.linkage != Linkage::Import {
            visit(SymbolRef::Func(index), &mut live_funcs, &mut live_datas, &mut work);
        }
    }
    for (index, data) in linked.datas.iter_enumerated() {
        if (data.linkage != Linkage::Local && data.linkage != Linkage::Import) || data.section.is_some() {
            visit(SymbolRef::Data(index), &mut live_funcs, &mut live_datas, &mut work);
        }
    }
    for (name, helper) in &precompiled {
        if (helper.linkage != Linkage::Local && keep(name) || !helper.symbols.is_empty())
            && let Some(&target) = by_name.get(name.as_str())
        {
            match target {
                SymbolRef::Func(f) => pinned_funcs.insert(f.index()),
                SymbolRef::Data(d) => pinned_datas.insert(d.index()),
            };
            visit(target, &mut live_funcs, &mut live_datas, &mut work);
        }
    }
    for helper in precompiled.values() {
        for reloc in &helper.relocs {
            if let Some(&target) = by_name.get(reloc.symbol.as_str()) {
                match target {
                    SymbolRef::Func(f) => pinned_funcs.insert(f.index()),
                    SymbolRef::Data(d) => pinned_datas.insert(d.index()),
                };
                visit(target, &mut live_funcs, &mut live_datas, &mut work);
            }
        }
    }
    drop(by_name);

    while let Some(item) = work.pop() {
        match item {
            SymbolRef::Func(func) => {
                if let Some(body) = &linked.funcs[func].body {
                    body_refs(body, |target| visit(target, &mut live_funcs, &mut live_datas, &mut work));
                }
            }
            SymbolRef::Data(data) => match &linked.datas[data].init {
                Some(DataInit::Bytes { relocs, .. }) => {
                    for reloc in relocs {
                        visit(reloc.target, &mut live_funcs, &mut live_datas, &mut work);
                    }
                }
                Some(DataInit::Alias(target)) => {
                    visit(SymbolRef::Data(*target), &mut live_funcs, &mut live_datas, &mut work);
                }
                _ => {}
            },
        }
    }

    let hashed = hash_live_bodies(&linked, &live_funcs, input.context, threads);
    let func_infos: Vec<Option<FuncDedupInfo<'_>>> = linked
        .funcs
        .indices()
        .map(|idx| {
            if !live_funcs.contains(idx.index()) {
                return None;
            }
            let h = hashed[idx].as_ref()?;
            let is_image = idx.index() < upstream_count && upstream_active.contains(idx.index());
            let body_insts = linked.funcs[idx]
                .body
                .as_ref()
                .map_or(0, |b| b.insts.len().min(usize::from(u16::MAX)) as u16);
            Some(FuncDedupInfo {
                body_insts,
                body_hash: h.body_hash,
                refs: &h.refs,
                addr_taken: &h.addr_taken,
                addr_taken_start: 0,
                is_image,
            })
        })
        .collect();

    let data_table = DataTable::from_slice(&linked.datas.raw);
    let dedup_res = deduplicate(
        &linked.funcs.raw,
        &data_table,
        &func_infos,
        &mut live_funcs,
        &pinned_funcs,
        &mut live_datas,
        &pinned_datas,
    );
    drop(func_infos);
    drop(hashed);

    for (cand, target) in dedup_res.stub_target.iter_enumerated() {
        if let Some(rep) = *target {
            linked.funcs[cand].body = Some(build_tail_call_stub(&linked.funcs[cand].sig, rep));
        }
    }

    let mut live_func_slot = vec![DEAD; linked.funcs.len()];
    let mut live_func_count = 0u32;
    for index in live_funcs.iter() {
        live_func_slot[index] = live_func_count;
        live_func_count += 1;
    }
    let removed_funcs = linked.funcs.len() - live_func_count as usize;
    let mut func_of_m = IndexVec::from_elem_n(DEAD, linked.funcs.len());
    for (index, canon) in dedup_res.func_alias.iter_enumerated() {
        let canon = canon.index();
        if live_funcs.contains(canon) {
            func_of_m[index] = live_func_slot[canon];
        }
    }

    let mut live_data_slot = vec![DEAD; linked.datas.len()];
    let mut live_data_count = 0u32;
    for index in live_datas.iter() {
        live_data_slot[index] = live_data_count;
        live_data_count += 1;
    }
    let removed_datas = linked.datas.len() - live_data_count as usize;
    let mut data_of_m = IndexVec::from_elem_n(DEAD, linked.datas.len());
    for (index, canon) in dedup_res.data_alias.iter_enumerated() {
        let canon = canon.index();
        if live_datas.contains(canon) {
            data_of_m[index] = live_data_slot[canon];
        }
    }

    let mut compacted_funcs = IndexVec::with_capacity(live_func_count as usize);
    for (index, mut function) in linked.funcs.raw.drain(..).enumerate() {
        if !live_funcs.contains(index) {
            continue;
        }
        if let Some(body) = &mut function.body {
            if dedup_res.stats.funcs_merged > 0 || dedup_res.stats.rodata_merged > 0 {
                rewrite_body_symbols(body, &dedup_res.func_alias, &dedup_res.data_alias);
            }
            remap_body_to_final(body, &func_of_m, &data_of_m);
        }
        compacted_funcs.push(function);
    }
    linked.funcs = compacted_funcs;

    let mut compacted_datas = IndexVec::with_capacity(live_data_count as usize);
    for (index, mut data) in linked.datas.raw.drain(..).enumerate() {
        if !live_datas.contains(index) {
            continue;
        }
        if let Some(DataInit::Alias(target)) = &mut data.init {
            let id = data_of_m[*target];
            assert!(id != DEAD, "live data alias references dead target");
            *target = DataId(id);
        }
        if let Some(DataInit::Bytes { relocs, .. }) = &mut data.init {
            for reloc in relocs.iter_mut() {
                let (id, target) = match reloc.target {
                    SymbolRef::Func(f) => {
                        let id = func_of_m[f];
                        (id, SymbolRef::Func(FuncId(id)))
                    }
                    SymbolRef::Data(d) => {
                        let id = data_of_m[d];
                        (id, SymbolRef::Data(DataId(id)))
                    }
                };
                assert!(id != DEAD, "live data refers only to live symbols");
                reloc.target = target;
            }
        }
        compacted_datas.push(data);
    }
    linked.datas = compacted_datas;

    let mut cache = Stats::default();
    let compiled: IndexVec<FuncId, Option<CompiledFunction>> =
        generate_functions_threads(&linked, input.context, input.store, threads, &mut cache).map_err(LtoError::Backend)?;
    let stats = FastStats {
        functions: linked.funcs.len(),
        datas: linked.datas.len(),
        internalized,
        removed_funcs,
        removed_datas,
        hits: cache.hits as usize,
        own_misses: cache.misses as usize,
        image_misses: 0,
        own_live: 0,
        pack_hits: 0,
        pack_misses: 0,
        thin_inlined,
        thin_devirtualized,
        thin_specialized,
        dedup_funcs: dedup_res.stats.funcs_merged as usize,
        dedup_datas: dedup_res.stats.rodata_merged as usize,
    };
    let target = input.context.target;
    let bytes = if input.identities && target.format() == nanorust_object::Format::Elf {
        let mut keyer = Keyer::new();
        let mut scratch = Vec::new();
        let mut ids: Vec<FnId> = Vec::new();
        for (index, function) in linked.funcs.iter_enumerated() {
            if function.body.is_none() {
                continue;
            }
            let key = keyer.key(&linked, index, input.context);
            let link = link_id(&linked, key, keyer.refs(), &mut scratch);
            ids.push(FnId {
                func: index,
                code: key,
                link,
            });
        }
        let mut table = Vec::new();
        encode_fnids(&linked, &mut ids, &mut table);
        nanorust_backend::write_object_extra(&linked, target, &compiled, &precompiled, true, &[(FNID_SECTION, &table)])
    } else {
        nanorust_backend::write_object_sections(&linked, target, &compiled, &precompiled, true)
    };
    bytes.map(|bytes| (bytes, stats)).map_err(LtoError::Backend)
}
