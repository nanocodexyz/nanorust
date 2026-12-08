use crate::fnid::{FNID_SECTION, FnId, encode_fnids, link_id};
use crate::key::{Key, KeyContext, Keyer};
use crate::record::{decode_view, encode, remap_compiled};
use nanorust_backend::{BackendError, CodeGenerator, CompiledFunction, FUNCTION_ALIGN_BYTES_MAX, OptLevel, Precompiled, Target};
use nanorust_ir::{FuncId, Module, SymbolRef, verify_decls, verify_function, verify_module};
use nanorust_object::Format;
use std::collections::BTreeMap;

pub trait RecordStore {
    fn get(&self, key: Key, out: &mut Vec<u8>) -> bool;
    fn put(&self, key: Key, bytes: &[u8]);
    fn missed(&self, _key: Key, _symbol: &str) {}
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
    func: usize,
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

fn key_and_group(module: &Module, context: &KeyContext, threads: usize) -> KeyedBatch {
    let count = module.funcs.len();
    let mut entries: Vec<KeyedEntry>;
    let mut refs_pool: Vec<SymbolRef>;

    if threads <= 1 || count <= CHUNK_FUNCTIONS * 4 {
        let mut keyer = Keyer::new();
        entries = Vec::with_capacity(count);
        refs_pool = Vec::with_capacity(count * 4);
        for (index, function) in module.funcs.iter().enumerate() {
            if function.body.is_none() {
                continue;
            }
            let key = keyer.key(module, FuncId::new(index), context);
            let refs = keyer.refs();
            let start = refs_pool.len() as u32;
            refs_pool.extend_from_slice(refs);
            let end = refs_pool.len() as u32;
            entries.push(KeyedEntry {
                func: index,
                key,
                refs_start: start,
                refs_end: end,
            });
        }
    } else {
        let chunk_size = (count / (threads * 4)).max(32);
        let chunks = count.div_ceil(chunk_size);
        let next = std::sync::atomic::AtomicUsize::new(0);
        let mut part_results: Vec<Option<(Vec<KeyedEntry>, Vec<SymbolRef>)>> = (0..chunks).map(|_| None).collect();
        std::thread::scope(|scope| {
            let workers: Vec<_> = (0..threads.min(chunks))
                .map(|_| {
                    scope.spawn(|| {
                        let mut keyer = Keyer::new();
                        let mut done: Vec<(usize, Vec<KeyedEntry>, Vec<SymbolRef>)> = Vec::new();
                        loop {
                            let cid = next.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                            if cid >= chunks {
                                break;
                            }
                            let start_idx = cid * chunk_size;
                            let end_idx = (start_idx + chunk_size).min(count);
                            let mut local_entries = Vec::with_capacity(end_idx - start_idx);
                            let mut local_refs = Vec::with_capacity((end_idx - start_idx) * 4);
                            for index in start_idx..end_idx {
                                if module.funcs[index].body.is_none() {
                                    continue;
                                }
                                let key = keyer.key(module, FuncId::new(index), context);
                                let refs = keyer.refs();
                                let r_start = local_refs.len() as u32;
                                local_refs.extend_from_slice(refs);
                                let r_end = local_refs.len() as u32;
                                local_entries.push(KeyedEntry {
                                    func: index,
                                    key,
                                    refs_start: r_start,
                                    refs_end: r_end,
                                });
                            }
                            done.push((cid, local_entries, local_refs));
                        }
                        done
                    })
                })
                .collect();
            for w in workers {
                for (cid, le, lr) in w.join().expect("key worker panicked") {
                    part_results[cid] = Some((le, lr));
                }
            }
        });
        let total_entries: usize = part_results.iter().filter_map(|p| p.as_ref()).map(|(e, _)| e.len()).sum();
        let total_refs: usize = part_results.iter().filter_map(|p| p.as_ref()).map(|(_, r)| r.len()).sum();
        entries = Vec::with_capacity(total_entries);
        refs_pool = Vec::with_capacity(total_refs);
        for part in part_results.into_iter().flatten() {
            let base = refs_pool.len() as u32;
            refs_pool.extend_from_slice(&part.1);
            for mut e in part.0 {
                e.refs_start += base;
                e.refs_end += base;
                entries.push(e);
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
    let module = if context.opt == OptLevel::Speed {
        verify_module(module).map_err(BackendError::Verify)?;
        let mut copy = module.clone();
        nanorust_opt::optimize(&mut copy);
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

    let mut generator: Option<Box<dyn CodeGenerator>> = None;
    let mut ref_lookup = RefLookup::new();
    let mut record: Vec<u8> = Vec::with_capacity(4096);
    let mut compiled: Vec<Option<CompiledFunction>> = vec![None; module.funcs.len()];

    for group in &batch.groups {
        let primary = &batch.entries[group.primary];
        let primary_refs = &batch.refs_pool[primary.refs_start as usize..primary.refs_end as usize];
        let dups = &batch.dups[group.dups_start as usize..group.dups_end as usize];
        let group_len = 1 + dups.len() as u32;
        stats.functions += group_len;

        if store.get(group.key, &mut record) {
            match decode_view(group.key, &record).and_then(|view| {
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
                        compiled[dup.func] = Some(dup_code);
                    }
                    stats.hits += group_len;
                    compiled[primary.func] = Some(code);
                    continue;
                }
                Err(_) => stats.rejected += 1,
            }
        }

        stats.misses += group_len;
        store.missed(group.key, &module.funcs[primary.func].name);
        if context.opt == OptLevel::None {
            verify_function(module, FuncId::new(primary.func)).map_err(BackendError::Verify)?;
            for &dup_idx in dups {
                verify_function(module, FuncId::new(batch.entries[dup_idx].func)).map_err(BackendError::Verify)?;
            }
        }
        let gen_ref = generator.get_or_insert_with(|| nanorust_backend::code_generator(target));
        let code = gen_ref.compile_function(module, FuncId::new(primary.func), context.opt)?;
        check(&module.funcs[primary.func].name, &code)?;
        let encoded_ok = if primary_refs.len() <= 24 {
            encode(
                group.key,
                &code,
                |symbol| primary_refs.iter().position(|&r| r == symbol).map(|i| i as u32),
                &mut record,
            )
        } else {
            ref_lookup.populate(primary_refs);
            encode(group.key, &code, |symbol| ref_lookup.lookup(symbol), &mut record)
        };
        if encoded_ok {
            store.put(group.key, &record);
        } else {
            stats.unencodable += group_len;
        }
        for &dup_idx in dups {
            let dup = &batch.entries[dup_idx];
            let dup_refs = &batch.refs_pool[dup.refs_start as usize..dup.refs_end as usize];
            let dup_code = if let Some(remapped) = remap_compiled(&code, primary_refs, dup_refs) {
                remapped
            } else {
                gen_ref.compile_function(module, FuncId::new(dup.func), context.opt)?
            };
            check(&module.funcs[dup.func].name, &dup_code)?;
            compiled[dup.func] = Some(dup_code);
        }
        compiled[primary.func] = Some(code);
    }

    if !identities {
        return nanorust_backend::write_object_with(module, target, &compiled, precompiled);
    }
    encode_fnids(module, &mut ids, &mut scratch);
    nanorust_backend::write_object_extra(module, target, &compiled, precompiled, false, &[(FNID_SECTION, &scratch)])
}

pub const CHUNK_FUNCTIONS: usize = 8;

type Generated = (usize, Result<CompiledFunction, BackendError>);

struct Worker {
    ref_lookup: RefLookup,
    record: Vec<u8>,
    generator: Option<Box<dyn CodeGenerator>>,
    stats: Stats,
}

impl Worker {
    fn new() -> Worker {
        Worker {
            ref_lookup: RefLookup::new(),
            record: Vec::with_capacity(4096),
            generator: None,
            stats: Stats::default(),
        }
    }

    fn generate_group(
        &mut self,
        module: &Module,
        batch: &KeyedBatch,
        group: &KeyGroup,
        context: &KeyContext,
        store: &dyn RecordStore,
        done: &mut Vec<Generated>,
    ) {
        let primary = &batch.entries[group.primary];
        let primary_refs = &batch.refs_pool[primary.refs_start as usize..primary.refs_end as usize];
        let dups = &batch.dups[group.dups_start as usize..group.dups_end as usize];
        let group_len = 1 + dups.len() as u32;
        self.stats.functions += group_len;

        if store.get(group.key, &mut self.record) {
            match decode_view(group.key, &self.record).and_then(|view| {
                let code = view.materialize(primary_refs)?;
                Ok((view, code))
            }) {
                Ok((view, code)) => {
                    if let Err(err) = check(&module.funcs[primary.func].name, &code) {
                        done.push((primary.func, Err(err)));
                        return;
                    }
                    self.stats.hits += group_len;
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
                Err(_) => self.stats.rejected += 1,
            }
        }

        self.stats.misses += group_len;
        store.missed(group.key, &module.funcs[primary.func].name);
        let gen_ref = self
            .generator
            .get_or_insert_with(|| nanorust_backend::code_generator(context.target));
        let code = match gen_ref.compile_function(module, FuncId::new(primary.func), context.opt) {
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
                &mut self.record,
            )
        } else {
            self.ref_lookup.populate(primary_refs);
            let ref_lookup = &self.ref_lookup;
            encode(group.key, &code, |symbol| ref_lookup.lookup(symbol), &mut self.record)
        };
        if encoded_ok {
            store.put(group.key, &self.record);
        } else {
            self.stats.unencodable += group_len;
        }
        for &dup_idx in dups {
            let dup = &batch.entries[dup_idx];
            let dup_refs = &batch.refs_pool[dup.refs_start as usize..dup.refs_end as usize];
            let dup_code = if let Some(remapped) = remap_compiled(&code, primary_refs, dup_refs) {
                remapped
            } else {
                match gen_ref.compile_function(module, FuncId::new(dup.func), context.opt) {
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
}

pub fn generate_functions_threads(
    module: &Module,
    context: &KeyContext,
    store: &(dyn RecordStore + Sync),
    threads: usize,
    stats: &mut Stats,
) -> Result<Vec<Option<CompiledFunction>>, BackendError> {
    assert!(threads >= 1);
    let count = module.funcs.len();
    let batch = key_and_group(module, context, threads);
    let group_count = batch.groups.len();
    let mut parts: Vec<(Vec<Generated>, Stats)> = Vec::new();
    if threads == 1 || group_count <= CHUNK_FUNCTIONS {
        let mut worker = Worker::new();
        let mut done: Vec<Generated> = Vec::with_capacity(batch.entries.len());
        for gid in 0..group_count {
            worker.generate_group(module, &batch, &batch.groups[gid], context, store, &mut done);
        }
        parts.push((done, worker.stats));
    } else {
        let next = std::sync::atomic::AtomicUsize::new(0);
        let worker_count = threads.min(group_count.div_ceil(CHUNK_FUNCTIONS));
        std::thread::scope(|scope| {
            let workers: Vec<_> = (0..worker_count)
                .map(|_| {
                    scope.spawn(|| {
                        let mut worker = Worker::new();
                        let mut done: Vec<Generated> = Vec::new();
                        loop {
                            let start = next.fetch_add(CHUNK_FUNCTIONS, std::sync::atomic::Ordering::Relaxed);
                            if start >= group_count {
                                break;
                            }
                            for gid in start..(start + CHUNK_FUNCTIONS).min(group_count) {
                                worker.generate_group(module, &batch, &batch.groups[gid], context, store, &mut done);
                            }
                        }
                        (done, worker.stats)
                    })
                })
                .collect();
            for worker in workers {
                parts.push(worker.join().expect("codegen worker panicked"));
            }
        });
    }
    let mut compiled: Vec<Option<CompiledFunction>> = vec![None; count];
    let mut first_error: Option<(usize, BackendError)> = None;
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
