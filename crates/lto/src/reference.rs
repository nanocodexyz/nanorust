use crate::dedup::{FuncDedupInfo, build_tail_call_stub, deduplicate, rewrite_body_symbols};
use crate::fast::{FastStats, LtoError};
use crate::thin::{CrossCguInput, ThinProfile, extract_summaries, optimize_cross_cgu_with_profile};
use crate::{DataTable, FxBuild};
use nanorust_backend::{CompiledFunction, Precompiled};
use nanorust_fncache::{FNID_SECTION, FnId, Key, KeyContext, Keyer, RecordStore, Stats, encode_fnids, generate_functions_threads, link_id};
use nanorust_index::IndexVec;
use nanorust_ir::{Body, Callee, DataId, DataInit, FuncId, InstData, Linkage, Module, SymbolRef, link_linked_modules_owned};
use std::collections::{BTreeMap, HashMap};
use std::sync::atomic::{AtomicUsize, Ordering};

const DEAD: u32 = u32::MAX;
const HASH_BATCH_MAX: usize = 32;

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
    addr_taken: Vec<bool>,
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

fn remap_body_to_final(body: &mut Body, func_of_m: &[u32], data_of_m: &[u32]) {
    for &block in &body.layout {
        for &inst_id in &body.blocks[block].insts {
            match &mut body.insts[inst_id] {
                InstData::FuncAddr { func } => {
                    let id = func_of_m[func.index()];
                    assert!(id != DEAD, "live body refers only to live functions");
                    *func = FuncId(id);
                }
                InstData::DataAddr { data, .. } | InstData::TlsAddr { data } => {
                    let id = data_of_m[data.index()];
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
                    let id = func_of_m[func.index()];
                    assert!(id != DEAD, "live body refers only to live functions");
                    *func = FuncId(id);
                }
                _ => {}
            }
        }
    }
}

fn hash_live_bodies(module: &Module, live_funcs: &[bool], context: &KeyContext, threads: usize) -> Vec<Option<HashedBody>> {
    let targets: Vec<usize> = (0..module.funcs.len())
        .filter(|&i| live_funcs[i] && module.funcs[FuncId::new(i)].body.is_some())
        .collect();
    let mut out: Vec<Option<HashedBody>> = (0..module.funcs.len()).map(|_| None).collect();
    if targets.is_empty() {
        return out;
    }
    if threads <= 1 || targets.len() < 16 {
        let mut keyer = Keyer::new();
        for &idx in &targets {
            let body_hash = keyer.body_hash(module, FuncId::new(idx), context);
            out[idx] = Some(HashedBody {
                body_hash,
                refs: keyer.refs().to_vec(),
                addr_taken: keyer.addr_taken().to_vec(),
            });
        }
        return out;
    }
    let mut work: Vec<(usize, u32)> = targets
        .iter()
        .map(|&idx| {
            let weight = module.funcs[FuncId::new(idx)]
                .body
                .as_ref()
                .map_or(1, |body| (body.insts.len() + body.blocks.len()).max(1) as u32);
            (idx, weight)
        })
        .collect();
    work.sort_unstable_by(|a, b| b.1.cmp(&a.1).then_with(|| a.0.cmp(&b.0)));
    let heavy_end = work.partition_point(|&(_, w)| w >= 64);
    let workers = threads.min(work.len());
    let next_heavy = AtomicUsize::new(0);
    let next_light = AtomicUsize::new(heavy_end);
    let work_slice = work.as_slice();
    std::thread::scope(|scope| {
        let handles: Vec<_> = (0..workers)
            .map(|_| {
                scope.spawn(|| {
                    let mut keyer = Keyer::new();
                    let mut local: Vec<(usize, HashedBody)> = Vec::new();
                    loop {
                        let (start, stop) = {
                            let h = next_heavy.fetch_add(1, Ordering::Relaxed);
                            if h < heavy_end {
                                (h, h + 1)
                            } else {
                                let cur = next_light.load(Ordering::Relaxed);
                                if cur >= work_slice.len() {
                                    break;
                                }
                                let rem = work_slice.len() - cur;
                                let step = (rem / (workers * 2)).clamp(1, HASH_BATCH_MAX);
                                let s = next_light.fetch_add(step, Ordering::Relaxed);
                                if s >= work_slice.len() {
                                    break;
                                }
                                (s, (s + step).min(work_slice.len()))
                            }
                        };
                        for &(idx, _) in &work_slice[start..stop] {
                            let body_hash = keyer.body_hash(module, FuncId::new(idx), context);
                            local.push((
                                idx,
                                HashedBody {
                                    body_hash,
                                    refs: keyer.refs().to_vec(),
                                    addr_taken: keyer.addr_taken().to_vec(),
                                },
                            ));
                        }
                    }
                    local
                })
            })
            .collect();
        for h in handles {
            for (idx, hashed) in h.join().expect("reference hash worker panicked") {
                out[idx] = Some(hashed);
            }
        }
    });
    out
}

pub fn reference_link_and_generate(input: ReferenceInput<'_>) -> Result<(Vec<u8>, FastStats), LtoError> {
    let threads = input.threads.max(1);
    let upstream_count = input.upstream.funcs.len();
    let (inline_sigs, inline_bodies, inline_body_bytes) = if input.context.opt.is_optimized() {
        extract_summaries(&input.upstream, threads)
    } else {
        (Vec::new(), Vec::new(), Vec::new())
    };

    let mut upstream_active: Vec<bool> = input.upstream.funcs.iter().map(|f| f.body.is_some()).collect();
    let mut is_own_func: Vec<bool> = vec![false; upstream_count];
    {
        let mut upstream_nonlocal: HashMap<&str, usize, FxBuild> = HashMap::with_capacity_and_hasher(upstream_count, FxBuild);
        for (u, f) in input.upstream.funcs.iter().enumerate() {
            if f.linkage != Linkage::Local {
                upstream_nonlocal.insert(f.name.as_str(), u);
            }
        }
        for f in &input.own.funcs {
            let defined = f.body.is_some();
            if f.linkage == Linkage::Local {
                is_own_func.push(defined);
            } else if let Some(&u) = upstream_nonlocal.get(f.name.as_str()) {
                if prefer_ref(input.upstream.funcs[FuncId::new(u)].linkage, f.linkage) {
                    upstream_active[u] = false;
                    is_own_func[u] = defined;
                }
            } else {
                is_own_func.push(defined);
            }
        }
    }

    let mut linked = link_linked_modules_owned(vec![input.upstream, input.own]).map_err(LtoError::Link)?;
    let own_func_ids: Vec<FuncId> = is_own_func
        .iter()
        .enumerate()
        .filter_map(|(i, &own)| if own { Some(FuncId::new(i)) } else { None })
        .collect();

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
    if input.context.opt.is_optimized() && !own_func_ids.is_empty() {
        let data_table = DataTable::from_slice(&linked.datas.raw);
        let (thin_stats, _specialized_ids) = optimize_cross_cgu_with_profile(
            CrossCguInput {
                funcs: &mut linked.funcs.raw,
                datas: &data_table,
                sigs: &mut linked.sigs.raw,
                own_func_ids: &own_func_ids,
                upstream_count,
                upstream_funcs: None,
                summaries: &inline_bodies,
                summary_bodies: &inline_body_bytes,
                summary_sigs: &inline_sigs,
                upstream_active: &upstream_active,
                threads,
            },
            ThinProfile::from_opt(input.context.opt),
        );
        thin_inlined = thin_stats.inlined;
        thin_devirtualized = thin_stats.devirtualized;
        thin_specialized = thin_stats.specialized;
    }

    let mut by_name: HashMap<&str, SymbolRef, FxBuild> =
        HashMap::with_capacity_and_hasher(linked.funcs.len() + linked.datas.len(), FxBuild);
    for (i, f) in linked.funcs.iter().enumerate() {
        by_name.insert(f.name.as_str(), SymbolRef::Func(FuncId::new(i)));
    }
    for (i, d) in linked.datas.iter().enumerate() {
        by_name.insert(d.name.as_str(), SymbolRef::Data(DataId::new(i)));
    }

    let mut live_funcs = vec![false; linked.funcs.len()];
    let mut live_datas = vec![false; linked.datas.len()];
    let mut pinned_funcs = vec![false; linked.funcs.len()];
    let mut pinned_datas = vec![false; linked.datas.len()];
    let mut work: Vec<SymbolRef> = Vec::with_capacity((linked.funcs.len() / 4).max(64));

    let visit = |target: SymbolRef, live_f: &mut [bool], live_d: &mut [bool], work: &mut Vec<SymbolRef>| {
        let live = match target {
            SymbolRef::Func(func) => &mut live_f[func.index()],
            SymbolRef::Data(data) => &mut live_d[data.index()],
        };
        if !*live {
            *live = true;
            work.push(target);
        }
    };

    for (index, function) in linked.funcs.iter().enumerate() {
        if function.linkage != Linkage::Local && function.linkage != Linkage::Import {
            visit(SymbolRef::Func(FuncId::new(index)), &mut live_funcs, &mut live_datas, &mut work);
        }
    }
    for (index, data) in linked.datas.iter().enumerate() {
        if (data.linkage != Linkage::Local && data.linkage != Linkage::Import) || data.section.is_some() {
            visit(SymbolRef::Data(DataId::new(index)), &mut live_funcs, &mut live_datas, &mut work);
        }
    }
    for (name, helper) in &precompiled {
        if (helper.linkage != Linkage::Local && keep(name) || !helper.symbols.is_empty())
            && let Some(&target) = by_name.get(name.as_str())
        {
            match target {
                SymbolRef::Func(f) => pinned_funcs[f.index()] = true,
                SymbolRef::Data(d) => pinned_datas[d.index()] = true,
            }
            visit(target, &mut live_funcs, &mut live_datas, &mut work);
        }
    }
    for helper in precompiled.values() {
        for reloc in &helper.relocs {
            if let Some(&target) = by_name.get(reloc.symbol.as_str()) {
                match target {
                    SymbolRef::Func(f) => pinned_funcs[f.index()] = true,
                    SymbolRef::Data(d) => pinned_datas[d.index()] = true,
                }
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
    let func_infos: Vec<Option<FuncDedupInfo<'_>>> = (0..linked.funcs.len())
        .map(|idx| {
            if !live_funcs[idx] {
                return None;
            }
            let h = hashed[idx].as_ref()?;
            let is_image = idx < upstream_count && upstream_active[idx];
            let body_insts = linked.funcs[FuncId::new(idx)]
                .body
                .as_ref()
                .map_or(0, |b| b.insts.len().min(usize::from(u16::MAX)) as u16);
            Some(FuncDedupInfo {
                body_insts,
                body_hash: h.body_hash,
                refs: &h.refs,
                addr_taken: &h.addr_taken,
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

    for (cand, target) in dedup_res.stub_target.iter().enumerate() {
        if let Some(rep) = *target {
            linked.funcs[FuncId::new(cand)].body = Some(build_tail_call_stub(&linked.funcs[FuncId::new(cand)].sig, rep));
        }
    }

    let mut removed_funcs = 0usize;
    let mut live_func_slot = vec![DEAD; linked.funcs.len()];
    let mut live_func_count = 0u32;
    for (index, &live) in live_funcs.iter().enumerate() {
        if live {
            live_func_slot[index] = live_func_count;
            live_func_count += 1;
        } else {
            removed_funcs += 1;
        }
    }
    let mut func_of_m = vec![DEAD; linked.funcs.len()];
    for index in 0..linked.funcs.len() {
        let canon = dedup_res.func_alias[index].index();
        if live_funcs[canon] {
            func_of_m[index] = live_func_slot[canon];
        }
    }

    let mut removed_datas = 0usize;
    let mut live_data_slot = vec![DEAD; linked.datas.len()];
    let mut live_data_count = 0u32;
    for (index, &live) in live_datas.iter().enumerate() {
        if live {
            live_data_slot[index] = live_data_count;
            live_data_count += 1;
        } else {
            removed_datas += 1;
        }
    }
    let mut data_of_m = vec![DEAD; linked.datas.len()];
    for index in 0..linked.datas.len() {
        let canon = dedup_res.data_alias[index].index();
        if live_datas[canon] {
            data_of_m[index] = live_data_slot[canon];
        }
    }

    let mut compacted_funcs = Vec::with_capacity(live_func_count as usize);
    for (index, mut function) in linked.funcs.raw.drain(..).enumerate() {
        if !live_funcs[index] {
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
    linked.funcs = IndexVec::from_raw(compacted_funcs);

    let mut compacted_datas = Vec::with_capacity(live_data_count as usize);
    for (index, mut data) in linked.datas.raw.drain(..).enumerate() {
        if !live_datas[index] {
            continue;
        }
        if let Some(DataInit::Alias(target)) = &mut data.init {
            let id = data_of_m[target.index()];
            assert!(id != DEAD, "live data alias references dead target");
            *target = DataId(id);
        }
        if let Some(DataInit::Bytes { relocs, .. }) = &mut data.init {
            for reloc in relocs.iter_mut() {
                let (id, target) = match reloc.target {
                    SymbolRef::Func(f) => {
                        let id = func_of_m[f.index()];
                        (id, SymbolRef::Func(FuncId(id)))
                    }
                    SymbolRef::Data(d) => {
                        let id = data_of_m[d.index()];
                        (id, SymbolRef::Data(DataId(id)))
                    }
                };
                assert!(id != DEAD, "live data refers only to live symbols");
                reloc.target = target;
            }
        }
        compacted_datas.push(data);
    }
    linked.datas = IndexVec::from_raw(compacted_datas);

    let mut cache = Stats::default();
    let compiled: Vec<Option<CompiledFunction>> = generate_functions_threads(&linked, input.context, input.store, threads, &mut cache)
        .map_err(LtoError::Backend)?
        .raw;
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
        for (index, function) in linked.funcs.iter().enumerate() {
            if function.body.is_none() {
                continue;
            }
            let key = keyer.key(&linked, FuncId::new(index), input.context);
            let link = link_id(&linked, key, keyer.refs(), &mut scratch);
            ids.push(FnId {
                func: FuncId::new(index),
                code: key,
                link,
            });
        }
        let mut table = Vec::new();
        encode_fnids(&linked, &mut ids, &mut table);
        nanorust_backend::write_object_for_opt(
            &linked,
            target,
            &compiled,
            &precompiled,
            true,
            input.context.opt,
            &[(FNID_SECTION, &table)],
        )
    } else {
        nanorust_backend::write_object_for_opt(&linked, target, &compiled, &precompiled, true, input.context.opt, &[])
    };
    bytes.map(|bytes| (bytes, stats)).map_err(LtoError::Backend)
}
