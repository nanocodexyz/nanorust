use crate::fnid::{FNID_SECTION, FnId, encode_fnids, link_id};
use crate::key::{Key, KeyContext, Keyer};
use crate::record::{decode, encode, remap_compiled};
use nanorust_backend::{BackendError, CodeGenerator, CompiledFunction, FUNCTION_ALIGN_BYTES_MAX, OptLevel, Precompiled, Target};
use nanorust_ir::{FuncId, Module, SymbolRef, verify_decls, verify_function, verify_module};
use nanorust_object::Format;
use std::collections::{BTreeMap, HashMap};
use std::hash::{BuildHasher, Hasher};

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

#[derive(Clone, Copy, Default)]
struct KeyHashBuilder;

#[derive(Default)]
struct KeyHasher(u64);

impl Hasher for KeyHasher {
    #[inline(always)]
    fn finish(&self) -> u64 {
        self.0
    }

    #[inline(always)]
    fn write(&mut self, bytes: &[u8]) {
        if bytes.len() >= 8 {
            self.0 ^= u64::from_le_bytes([bytes[0], bytes[1], bytes[2], bytes[3], bytes[4], bytes[5], bytes[6], bytes[7]]);
        } else {
            for &b in bytes {
                self.0 = self.0.wrapping_mul(0x517cc1b727220a95).wrapping_add(u64::from(b));
            }
        }
    }

    #[inline(always)]
    fn write_u64(&mut self, i: u64) {
        self.0 ^= i;
    }
}

impl BuildHasher for KeyHashBuilder {
    type Hasher = KeyHasher;

    fn build_hasher(&self) -> KeyHasher {
        KeyHasher(0)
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

    let mut key_to_group: HashMap<Key, usize, KeyHashBuilder> = HashMap::with_capacity_and_hasher(entries.len(), KeyHashBuilder);
    let mut group_first: Vec<usize> = Vec::with_capacity(entries.len());
    let mut group_next: Vec<usize> = vec![usize::MAX; entries.len()];
    let mut group_tail: Vec<usize> = Vec::with_capacity(entries.len());
    for (entry_idx, entry) in entries.iter().enumerate() {
        if let Some(&gid) = key_to_group.get(&entry.key) {
            let prev = group_tail[gid];
            group_next[prev] = entry_idx;
            group_tail[gid] = entry_idx;
        } else {
            let gid = group_first.len();
            key_to_group.insert(entry.key, gid);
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
    let mut keyer = Keyer::new();
    let mut record: Vec<u8> = Vec::new();
    let mut compiled: Vec<Option<CompiledFunction>> = vec![None; module.funcs.len()];

    for group in &batch.groups {
        let primary = &batch.entries[group.primary];
        let primary_refs = &batch.refs_pool[primary.refs_start as usize..primary.refs_end as usize];
        let dups = &batch.dups[group.dups_start as usize..group.dups_end as usize];
        let group_len = 1 + dups.len() as u32;
        stats.functions += group_len;

        if store.get(group.key, &mut record) {
            match decode(group.key, &record, primary_refs) {
                Ok(code) => {
                    check(&module.funcs[primary.func].name, &code)?;
                    for &dup_idx in dups {
                        let dup = &batch.entries[dup_idx];
                        let dup_refs = &batch.refs_pool[dup.refs_start as usize..dup.refs_end as usize];
                        let dup_code = decode(group.key, &record, dup_refs).expect("validated record decodes for dup");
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
            let _ = keyer.key(module, FuncId::new(primary.func), context);
            encode(group.key, &code, |symbol| keyer.ref_index(symbol), &mut record)
        };
        if encoded_ok {
            store.put(group.key, &record);
        } else {
            stats.unencodable += group_len;
        }
        for &dup_idx in dups {
            let dup = &batch.entries[dup_idx];
            let dup_refs = &batch.refs_pool[dup.refs_start as usize..dup.refs_end as usize];
            let dup_code = if encoded_ok {
                decode(group.key, &record, dup_refs).expect("fresh record decodes for dup")
            } else if let Some(remapped) = remap_compiled(&code, primary_refs, dup_refs) {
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
    keyer: Keyer,
    record: Vec<u8>,
    generator: Option<Box<dyn CodeGenerator>>,
    stats: Stats,
}

impl Worker {
    fn new() -> Worker {
        Worker {
            keyer: Keyer::new(),
            record: Vec::new(),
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
            match decode(group.key, &self.record, primary_refs) {
                Ok(code) => {
                    if let Err(err) = check(&module.funcs[primary.func].name, &code) {
                        done.push((primary.func, Err(err)));
                        return;
                    }
                    self.stats.hits += group_len;
                    for &dup_idx in dups {
                        let dup = &batch.entries[dup_idx];
                        let dup_refs = &batch.refs_pool[dup.refs_start as usize..dup.refs_end as usize];
                        let dup_code = decode(group.key, &self.record, dup_refs).expect("validated record decodes for dup");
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
            let _ = self.keyer.key(module, FuncId::new(primary.func), context);
            let keyer = &self.keyer;
            encode(group.key, &code, |symbol| keyer.ref_index(symbol), &mut self.record)
        };
        if encoded_ok {
            store.put(group.key, &self.record);
        } else {
            self.stats.unencodable += group_len;
        }
        for &dup_idx in dups {
            let dup = &batch.entries[dup_idx];
            let dup_refs = &batch.refs_pool[dup.refs_start as usize..dup.refs_end as usize];
            let dup_code = if encoded_ok {
                decode(group.key, &self.record, dup_refs).expect("fresh record decodes for dup")
            } else if let Some(remapped) = remap_compiled(&code, primary_refs, dup_refs) {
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
    let next = std::sync::atomic::AtomicUsize::new(0);
    let mut parts: Vec<(Vec<Generated>, Stats)> = Vec::new();
    std::thread::scope(|scope| {
        let workers: Vec<_> = (0..threads.min(group_count.max(1)))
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
