use crate::fnid::{FNID_SECTION, FnId, encode_fnids, link_id};
use crate::key::{Key, KeyContext, Keyer};
use crate::record::{decode_view, encode, remap_compiled};
use nanorust_backend::{BackendError, CodeGenerator, CompiledFunction, FUNCTION_ALIGN_BYTES_MAX, OptLevel, Precompiled, Target};
use nanorust_index::IndexVec;
use nanorust_ir::{FuncId, Module, SymbolRef, verify_decls, verify_function, verify_module};
use nanorust_object::Format;
use std::collections::BTreeMap;

pub trait RecordStore {
    fn get(&self, key: Key, out: &mut Vec<u8>) -> bool;
    fn put(&self, key: Key, bytes: &[u8]);
    fn missed(&self, _key: Key, _symbol: &str) {}

    fn get_batch(&self, keys: &[Key], outputs: &mut [Vec<u8>]) -> Vec<bool> {
        assert_eq!(keys.len(), outputs.len());
        keys.iter().zip(outputs.iter_mut()).map(|(key, out)| self.get(*key, out)).collect()
    }

    fn put_batch(&self, items: &[(Key, &[u8])]) {
        for (key, bytes) in items {
            self.put(*key, bytes);
        }
    }
}

#[derive(Clone, Copy, Default, PartialEq, Eq, Debug)]
pub struct Stats {
    pub functions: u32,
    pub hits: u32,
    pub misses: u32,
    pub rejected: u32,
    pub unencodable: u32,
}

impl Stats {
    pub fn add(&mut self, other: Stats) {
        self.functions += other.functions;
        self.hits += other.hits;
        self.misses += other.misses;
        self.rejected += other.rejected;
        self.unencodable += other.unencodable;
    }
}

#[derive(Clone, Copy)]
struct RefBucket {
    stamp: u32,
    key: u64,
    index: u32,
}

const EMPTY_REF_BUCKET: RefBucket = RefBucket {
    stamp: 0,
    key: 0,
    index: 0,
};

struct RefLookup {
    buckets: Vec<RefBucket>,
    stamp: u32,
}

impl RefLookup {
    fn new() -> Self {
        Self {
            buckets: Vec::new(),
            stamp: 0,
        }
    }

    #[inline(always)]
    fn encode_sym(sym: SymbolRef) -> u64 {
        match sym {
            SymbolRef::Func(id) => u64::from(id.0) << 1,
            SymbolRef::Data(id) => (u64::from(id.0) << 1) | 1,
        }
    }

    #[inline(always)]
    fn hash_sym(key: u64) -> usize {
        (key.wrapping_mul(0x9e37_79b9_7f4a_7c15) >> 32) as usize
    }

    fn populate(&mut self, refs: &[SymbolRef]) {
        let needed = (refs.len().saturating_mul(2)).next_power_of_two().max(64);
        if self.buckets.len() < needed {
            self.buckets.resize(needed, EMPTY_REF_BUCKET);
        }
        self.stamp = self.stamp.wrapping_add(1);
        if self.stamp == 0 {
            self.stamp = 1;
            self.buckets.fill(EMPTY_REF_BUCKET);
        }
        let mask = self.buckets.len() - 1;
        let stamp = self.stamp;
        for (idx, &sym) in refs.iter().enumerate() {
            let key = Self::encode_sym(sym);
            let mut slot = Self::hash_sym(key) & mask;
            loop {
                let b = self.buckets[slot];
                if b.stamp != stamp {
                    self.buckets[slot] = RefBucket {
                        stamp,
                        key,
                        index: idx as u32,
                    };
                    break;
                }
                if b.key == key {
                    break;
                }
                slot = (slot + 1) & mask;
            }
        }
    }

    #[inline(always)]
    fn lookup(&self, sym: SymbolRef) -> Option<u32> {
        let key = Self::encode_sym(sym);
        let mask = self.buckets.len() - 1;
        let stamp = self.stamp;
        let mut slot = Self::hash_sym(key) & mask;
        loop {
            let b = self.buckets[slot];
            if b.stamp != stamp {
                return None;
            }
            if b.key == key {
                return Some(b.index);
            }
            slot = (slot + 1) & mask;
        }
    }
}

fn check(function_name: &str, code: &CompiledFunction) -> Result<(), BackendError> {
    if !code.align.is_power_of_two() || code.align > FUNCTION_ALIGN_BYTES_MAX {
        return Err(BackendError::BadCode {
            symbol: function_name.to_string(),
            what: format!("alignment {}", code.align),
        });
    }
    for reloc in &code.relocs {
        if reloc.offset >= code.code.len() as u64 {
            return Err(BackendError::BadCode {
                symbol: function_name.to_string(),
                what: format!("relocation at {}", reloc.offset),
            });
        }
    }
    Ok(())
}

struct KeyedEntry {
    func: FuncId,
    key: Key,
    refs_start: u32,
    refs_end: u32,
}

struct KeyGroup {
    key: Key,
    primary: usize,
    dups_start: u32,
    dups_end: u32,
}

struct KeyedBatch {
    entries: Vec<KeyedEntry>,
    refs_pool: Vec<SymbolRef>,
    groups: Vec<KeyGroup>,
    dups: Vec<usize>,
}

static WORKER_SCRATCH_POOL: std::sync::Mutex<Vec<(RefLookup, Vec<u8>)>> = std::sync::Mutex::new(Vec::new());

fn take_worker_scratch() -> (RefLookup, Vec<u8>) {
    if let Ok(mut pool) = WORKER_SCRATCH_POOL.lock()
        && let Some(mut s) = pool.pop()
    {
        s.1.clear();
        return s;
    }
    (RefLookup::new(), Vec::with_capacity(4096))
}

fn return_worker_scratch(mut s: (RefLookup, Vec<u8>)) {
    s.1.clear();
    if let Ok(mut pool) = WORKER_SCRATCH_POOL.lock()
        && pool.len() < 8
    {
        pool.push(s);
    }
}

std::thread_local! {
    static LOCAL_KEYER: std::cell::RefCell<Keyer> = std::cell::RefCell::new(Keyer::new());
    static LOCAL_WORKER_SCRATCH: std::cell::RefCell<(RefLookup, Vec<u8>)> = std::cell::RefCell::new((RefLookup::new(), Vec::new()));
}

fn with_thread_keyer<R>(keep_local: bool, f: impl FnOnce(&mut Keyer) -> R) -> R {
    if keep_local {
        LOCAL_KEYER.with(|cell| {
            let mut keyer = cell.borrow_mut();
            f(&mut keyer)
        })
    } else {
        crate::key::with_pooled_keyer(f)
    }
}

fn key_and_group(module: &Module, context: &KeyContext, threads: usize) -> KeyedBatch {
    let count = module.funcs.len();
    let mut entries: Vec<KeyedEntry>;
    let mut refs_pool: Vec<SymbolRef>;

    if threads <= 1 || count <= CHUNK_FUNCTIONS * 4 {
        entries = Vec::with_capacity(count);
        refs_pool = Vec::with_capacity(count * 4);
        with_thread_keyer(true, |keyer| {
            for (func, function) in module.funcs.iter_enumerated() {
                if function.body.is_none() {
                    continue;
                }
                let key = keyer.key(module, func, context);
                let refs = keyer.refs();
                let start = refs_pool.len() as u32;
                refs_pool.extend_from_slice(refs);
                let end = refs_pool.len() as u32;
                entries.push(KeyedEntry {
                    func,
                    key,
                    refs_start: start,
                    refs_end: end,
                });
            }
        });
    } else {
        let chunk_size = (count / (threads * 4)).max(32);
        let chunks = count.div_ceil(chunk_size);
        let next = std::sync::atomic::AtomicUsize::new(0);
        let worker_count = threads.min(chunks);
        type KeyWorkerPart = (Vec<(usize, usize, usize)>, Vec<KeyedEntry>, Vec<SymbolRef>);
        let worker_parts: Vec<std::sync::Mutex<KeyWorkerPart>> = (0..worker_count)
            .map(|_| std::sync::Mutex::new((Vec::new(), Vec::new(), Vec::new())))
            .collect();
        nanorust_backend::run_scoped_workers(worker_count, &|worker_id, keep_local| {
            let mut spans: Vec<(usize, usize, usize)> = Vec::new();
            let mut local_entries: Vec<KeyedEntry> = Vec::new();
            let mut local_refs: Vec<SymbolRef> = Vec::new();
            with_thread_keyer(keep_local, |keyer| {
                loop {
                    let cid = next.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                    if cid >= chunks {
                        break;
                    }
                    let start_idx = cid * chunk_size;
                    let end_idx = (start_idx + chunk_size).min(count);
                    let entry_start = local_entries.len();
                    for index in start_idx..end_idx {
                        let func = FuncId::new(index);
                        if module.funcs[func].body.is_none() {
                            continue;
                        }
                        let key = keyer.key(module, func, context);
                        let refs = keyer.refs();
                        let r_start = local_refs.len() as u32;
                        local_refs.extend_from_slice(refs);
                        let r_end = local_refs.len() as u32;
                        local_entries.push(KeyedEntry {
                            func,
                            key,
                            refs_start: r_start,
                            refs_end: r_end,
                        });
                    }
                    spans.push((cid, entry_start, local_entries.len()));
                }
            });
            *worker_parts[worker_id].lock().expect("key worker part lock") = (spans, local_entries, local_refs);
        });
        let owned: Vec<KeyWorkerPart> = worker_parts
            .into_iter()
            .map(|m| m.into_inner().expect("key worker part unlock"))
            .collect();
        let total_entries: usize = owned.iter().map(|(_, e, _)| e.len()).sum();
        let total_refs: usize = owned.iter().map(|(_, _, r)| r.len()).sum();
        entries = Vec::with_capacity(total_entries);
        refs_pool = Vec::with_capacity(total_refs);
        let mut all_spans: Vec<(usize, usize, usize, usize)> = Vec::with_capacity(chunks);
        let mut ref_bases: Vec<u32> = Vec::with_capacity(owned.len());
        for (wid, (spans, _, local_refs)) in owned.iter().enumerate() {
            let base = refs_pool.len() as u32;
            ref_bases.push(base);
            refs_pool.extend_from_slice(local_refs);
            for &(cid, es, ee) in spans {
                all_spans.push((cid, wid, es, ee));
            }
        }
        all_spans.sort_unstable_by_key(|&(cid, _, _, _)| cid);
        for (_, wid, es, ee) in all_spans {
            let base = ref_bases[wid];
            for e in &owned[wid].1[es..ee] {
                entries.push(KeyedEntry {
                    func: e.func,
                    key: e.key,
                    refs_start: e.refs_start + base,
                    refs_end: e.refs_end + base,
                });
            }
        }
    }

    let table_cap = (entries.len().saturating_mul(2)).next_power_of_two().max(64);
    let table_mask = table_cap - 1;
    let mut key_table: Vec<u32> = vec![u32::MAX; table_cap];
    let mut group_first: Vec<usize> = Vec::with_capacity(entries.len());
    let mut group_next: Vec<usize> = vec![usize::MAX; entries.len()];
    let mut group_tail: Vec<usize> = Vec::with_capacity(entries.len());
    for (entry_idx, entry) in entries.iter().enumerate() {
        let mut slot = (entry.key.0[0] as usize) & table_mask;
        let found = loop {
            let gid = key_table[slot];
            if gid == u32::MAX {
                break None;
            }
            if entries[group_first[gid as usize]].key == entry.key {
                break Some(gid as usize);
            }
            slot = (slot + 1) & table_mask;
        };
        if let Some(gid) = found {
            let prev = group_tail[gid];
            group_next[prev] = entry_idx;
            group_tail[gid] = entry_idx;
        } else {
            let gid = group_first.len();
            key_table[slot] = gid as u32;
            group_first.push(entry_idx);
            group_tail.push(entry_idx);
        }
    }

    let mut groups: Vec<KeyGroup> = Vec::with_capacity(group_first.len());
    let mut dups: Vec<usize> = Vec::with_capacity(entries.len().saturating_sub(group_first.len()));
    for &primary in &group_first {
        let d_start = dups.len() as u32;
        let mut cur = group_next[primary];
        while cur != usize::MAX {
            dups.push(cur);
            cur = group_next[cur];
        }
        let d_end = dups.len() as u32;
        groups.push(KeyGroup {
            key: entries[primary].key,
            primary,
            dups_start: d_start,
            dups_end: d_end,
        });
    }

    KeyedBatch {
        entries,
        refs_pool,
        groups,
        dups,
    }
}

pub fn compile_module(
    module: &Module,
    context: &KeyContext,
    precompiled: &BTreeMap<String, Precompiled>,
    store: &dyn RecordStore,
    identities: bool,
    stats: &mut Stats,
) -> Result<Vec<u8>, BackendError> {
    let optimized;
    let module = if context.opt.is_optimized() {
        verify_module(module).map_err(BackendError::Verify)?;
        let mut copy = module.clone();
        let profile = match context.opt {
            OptLevel::Size => nanorust_opt::OptProfile::Size,
            OptLevel::SizeMin => nanorust_opt::OptProfile::SizeMin,
            _ => nanorust_opt::OptProfile::Speed,
        };
        nanorust_opt::optimize_with_profile(&mut copy, profile);
        verify_module(&copy).map_err(BackendError::Verify)?;
        optimized = copy;
        &optimized
    } else {
        verify_decls(module).map_err(BackendError::Verify)?;
        module
    };
    let target: Target = context.target;
    let identities = identities && target.format() == Format::Elf;
    let batch = key_and_group(module, context, 1);
    let mut ids: Vec<FnId> = Vec::with_capacity(if identities { batch.entries.len() } else { 0 });
    let mut scratch: Vec<u8> = Vec::new();
    if identities {
        for entry in &batch.entries {
            let refs = &batch.refs_pool[entry.refs_start as usize..entry.refs_end as usize];
            ids.push(FnId {
                func: entry.func,
                code: entry.key,
                link: link_id(module, entry.key, refs, &mut scratch),
            });
        }
    }

    let mut compiled: Vec<Option<CompiledFunction>> = vec![None; module.funcs.len()];
    let group_keys: Vec<Key> = batch.groups.iter().map(|g| g.key).collect();
    let mut prefetch_bufs: Vec<Vec<u8>> = (0..group_keys.len()).map(|_| Vec::new()).collect();
    let prefetch_hits = store.get_batch(&group_keys, &mut prefetch_bufs);
    let mut pending_puts: Vec<(Key, Vec<u8>)> = Vec::new();
    nanorust_backend::with_pooled_generator(target, 0, true, |gen_ref| {
        LOCAL_WORKER_SCRATCH.with(|cell| -> Result<(), BackendError> {
            let mut scratch = cell.borrow_mut();
            let (ref_lookup, record) = &mut *scratch;
            for (gid, group) in batch.groups.iter().enumerate() {
                let primary = &batch.entries[group.primary];
                let primary_refs = &batch.refs_pool[primary.refs_start as usize..primary.refs_end as usize];
                let dups = &batch.dups[group.dups_start as usize..group.dups_end as usize];
                let group_len = 1 + dups.len() as u32;
                stats.functions += group_len;

                let cache_hit = if prefetch_hits[gid] {
                    record.clear();
                    record.extend_from_slice(&prefetch_bufs[gid]);
                    true
                } else {
                    false
                };
                if cache_hit {
                    match decode_view(group.key, record).and_then(|view| {
                        let code = view.materialize(primary_refs)?;
                        Ok((view, code))
                    }) {
                        Ok((view, code)) => {
                            check(&module.funcs[primary.func].name, &code)?;
                            for &dup_idx in dups {
                                let dup = &batch.entries[dup_idx];
                                let dup_refs = &batch.refs_pool[dup.refs_start as usize..dup.refs_end as usize];
                                let dup_code = view.materialize(dup_refs).expect("validated record decodes for dup");
                                check(&module.funcs[dup.func].name, &dup_code)?;
                                compiled[dup.func.index()] = Some(dup_code);
                            }
                            stats.hits += group_len;
                            compiled[primary.func.index()] = Some(code);
                            continue;
                        }
                        Err(_) => stats.rejected += 1,
                    }
                }

                stats.misses += group_len;
                store.missed(group.key, &module.funcs[primary.func].name);
                if context.opt == OptLevel::None {
                    verify_function(module, primary.func).map_err(BackendError::Verify)?;
                    for &dup_idx in dups {
                        verify_function(module, batch.entries[dup_idx].func).map_err(BackendError::Verify)?;
                    }
                }
                let code = gen_ref.compile_function(module, primary.func, context.opt)?;
                check(&module.funcs[primary.func].name, &code)?;
                let encoded_ok = if primary_refs.len() <= 24 {
                    encode(
                        group.key,
                        &code,
                        |symbol| primary_refs.iter().position(|&r| r == symbol).map(|i| i as u32),
                        record,
                    )
                } else {
                    ref_lookup.populate(primary_refs);
                    encode(group.key, &code, |symbol| ref_lookup.lookup(symbol), record)
                };
                if encoded_ok {
                    pending_puts.push((group.key, record.clone()));
                } else {
                    stats.unencodable += group_len;
                }
                for &dup_idx in dups {
                    let dup = &batch.entries[dup_idx];
                    let dup_refs = &batch.refs_pool[dup.refs_start as usize..dup.refs_end as usize];
                    let dup_code = if let Some(remapped) = remap_compiled(&code, primary_refs, dup_refs) {
                        remapped
                    } else {
                        gen_ref.compile_function(module, dup.func, context.opt)?
                    };
                    check(&module.funcs[dup.func].name, &dup_code)?;
                    compiled[dup.func.index()] = Some(dup_code);
                }
                compiled[primary.func.index()] = Some(code);
            }
            Ok(())
        })
    })?;
    if !pending_puts.is_empty() {
        let batch_items: Vec<(Key, &[u8])> = pending_puts.iter().map(|(k, v)| (*k, v.as_slice())).collect();
        store.put_batch(&batch_items);
    }

    if !identities {
        return nanorust_backend::write_object_owned_for_opt(module, target, compiled, precompiled, false, context.opt, &[]);
    }
    encode_fnids(module, &mut ids, &mut scratch);
    nanorust_backend::write_object_owned_for_opt(
        module,
        target,
        compiled,
        precompiled,
        false,
        context.opt,
        &[(FNID_SECTION, &scratch)],
    )
}

pub const CHUNK_FUNCTIONS: usize = 8;

type Generated = (FuncId, Result<CompiledFunction, BackendError>);

#[allow(clippy::too_many_arguments)]
fn generate_group(
    module: &Module,
    batch: &KeyedBatch,
    group: &KeyGroup,
    context: &KeyContext,
    store: &dyn RecordStore,
    gen_ref: &mut dyn CodeGenerator,
    ref_lookup: &mut RefLookup,
    record: &mut Vec<u8>,
    stats: &mut Stats,
    done: &mut Vec<Generated>,
) {
    let primary = &batch.entries[group.primary];
    let primary_refs = &batch.refs_pool[primary.refs_start as usize..primary.refs_end as usize];
    let dups = &batch.dups[group.dups_start as usize..group.dups_end as usize];
    let group_len = 1 + dups.len() as u32;
    stats.functions += group_len;

    if store.get(group.key, record) {
        match decode_view(group.key, record).and_then(|view| {
            let code = view.materialize(primary_refs)?;
            Ok((view, code))
        }) {
            Ok((view, code)) => {
                if let Err(err) = check(&module.funcs[primary.func].name, &code) {
                    done.push((primary.func, Err(err)));
                    return;
                }
                stats.hits += group_len;
                for &dup_idx in dups {
                    let dup = &batch.entries[dup_idx];
                    let dup_refs = &batch.refs_pool[dup.refs_start as usize..dup.refs_end as usize];
                    let dup_code = view.materialize(dup_refs).expect("validated record decodes for dup");
                    let res = check(&module.funcs[dup.func].name, &dup_code).map(|()| dup_code);
                    done.push((dup.func, res));
                }
                done.push((primary.func, Ok(code)));
                return;
            }
            Err(_) => stats.rejected += 1,
        }
    }

    stats.misses += group_len;
    store.missed(group.key, &module.funcs[primary.func].name);
    let code = match gen_ref.compile_function(module, primary.func, context.opt) {
        Ok(code) => code,
        Err(err) => {
            done.push((primary.func, Err(err)));
            return;
        }
    };
    if let Err(err) = check(&module.funcs[primary.func].name, &code) {
        done.push((primary.func, Err(err)));
        return;
    }
    let encoded_ok = if primary_refs.len() <= 24 {
        encode(
            group.key,
            &code,
            |symbol| primary_refs.iter().position(|&r| r == symbol).map(|i| i as u32),
            record,
        )
    } else {
        ref_lookup.populate(primary_refs);
        encode(group.key, &code, |symbol| ref_lookup.lookup(symbol), record)
    };
    if encoded_ok {
        store.put(group.key, record);
    } else {
        stats.unencodable += group_len;
    }
    for &dup_idx in dups {
        let dup = &batch.entries[dup_idx];
        let dup_refs = &batch.refs_pool[dup.refs_start as usize..dup.refs_end as usize];
        let dup_code = if let Some(remapped) = remap_compiled(&code, primary_refs, dup_refs) {
            remapped
        } else {
            match gen_ref.compile_function(module, dup.func, context.opt) {
                Ok(c) => c,
                Err(err) => {
                    done.push((dup.func, Err(err)));
                    continue;
                }
            }
        };
        let res = check(&module.funcs[dup.func].name, &dup_code).map(|()| dup_code);
        done.push((dup.func, res));
    }
    done.push((primary.func, Ok(code)));
}

pub fn generate_functions_threads(
    module: &Module,
    context: &KeyContext,
    store: &(dyn RecordStore + Sync),
    threads: usize,
    stats: &mut Stats,
) -> Result<IndexVec<FuncId, Option<CompiledFunction>>, BackendError> {
    assert!(threads >= 1);
    let count = module.funcs.len();
    let batch = key_and_group(module, context, threads);
    let group_count = batch.groups.len();
    let mut parts: Vec<(Vec<Generated>, Stats)> = Vec::new();
    if threads == 1 || group_count <= CHUNK_FUNCTIONS {
        let mut local_stats = Stats::default();
        let mut done: Vec<Generated> = Vec::with_capacity(batch.entries.len());
        nanorust_backend::with_pooled_generator(context.target, 0, true, |gen_ref| {
            LOCAL_WORKER_SCRATCH.with(|cell| {
                let mut scratch = cell.borrow_mut();
                let (ref_lookup, record) = &mut *scratch;
                for gid in 0..group_count {
                    generate_group(
                        module,
                        &batch,
                        &batch.groups[gid],
                        context,
                        store,
                        gen_ref,
                        ref_lookup,
                        record,
                        &mut local_stats,
                        &mut done,
                    );
                }
            });
        });
        parts.push((done, local_stats));
    } else {
        let mut order: Vec<usize> = (0..group_count).collect();
        order.sort_unstable_by(|&a, &b| {
            let fa = batch.entries[batch.groups[a].primary].func;
            let fb = batch.entries[batch.groups[b].primary].func;
            let wa = module.funcs[fa]
                .body
                .as_ref()
                .map_or(0, |body| body.insts.len() + body.blocks.len() * 4);
            let wb = module.funcs[fb]
                .body
                .as_ref()
                .map_or(0, |body| body.insts.len() + body.blocks.len() * 4);
            wb.cmp(&wa).then_with(|| a.cmp(&b))
        });
        let next = std::sync::atomic::AtomicUsize::new(0);
        let worker_count = threads.min(group_count);
        let worker_parts: Vec<std::sync::Mutex<(Vec<Generated>, Stats)>> = (0..worker_count)
            .map(|_| std::sync::Mutex::new((Vec::new(), Stats::default())))
            .collect();
        nanorust_backend::run_scoped_workers(worker_count, &|worker_id, keep_local| {
            let mut local_stats = Stats::default();
            let mut done: Vec<Generated> = Vec::new();
            nanorust_backend::with_pooled_generator(context.target, worker_id, keep_local, |gen_ref| {
                let mut run_loop = |ref_lookup: &mut RefLookup, record: &mut Vec<u8>| loop {
                    let pos = next.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                    if pos >= group_count {
                        break;
                    }
                    let gid = order[pos];
                    generate_group(
                        module,
                        &batch,
                        &batch.groups[gid],
                        context,
                        store,
                        gen_ref,
                        ref_lookup,
                        record,
                        &mut local_stats,
                        &mut done,
                    );
                };
                if keep_local {
                    LOCAL_WORKER_SCRATCH.with(|cell| {
                        let mut scratch = cell.borrow_mut();
                        let (ref_lookup, record) = &mut *scratch;
                        run_loop(ref_lookup, record);
                    });
                } else {
                    let mut sc = take_worker_scratch();
                    run_loop(&mut sc.0, &mut sc.1);
                    return_worker_scratch(sc);
                }
            });
            *worker_parts[worker_id].lock().expect("codegen worker result lock") = (done, local_stats);
        });
        for slot in worker_parts {
            parts.push(slot.into_inner().expect("codegen worker result unlock"));
        }
    }
    let mut compiled: IndexVec<FuncId, Option<CompiledFunction>> = IndexVec::from_elem_n(None, count);
    let mut first_error: Option<(FuncId, BackendError)> = None;
    for (done, local) in parts {
        stats.add(local);
        for (index, result) in done {
            match result {
                Ok(code) => compiled[index] = Some(code),
                Err(error) => {
                    if first_error.as_ref().is_none_or(|(at, _)| index < *at) {
                        first_error = Some((index, error));
                    }
                }
            }
        }
    }
    if let Some((_, error)) = first_error {
        return Err(error);
    }
    Ok(compiled)
}
