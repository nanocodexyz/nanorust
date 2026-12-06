use crate::fnid::{FNID_SECTION, FnId, encode_fnids, link_id};
use crate::key::{Key, KeyContext, Keyer};
use crate::record::{decode, encode};
use nanorust_backend::{BackendError, CodeGenerator, CompiledFunction, FUNCTION_ALIGN_BYTES_MAX, OptLevel, Precompiled, Target};
use nanorust_ir::{FuncId, Module, verify_decls, verify_function, verify_module};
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
    let mut generator: Option<Box<dyn CodeGenerator>> = None;
    let mut keyer = Keyer::new();
    let mut record: Vec<u8> = Vec::new();
    let identities = identities && target.format() == Format::Elf;
    let mut ids: Vec<FnId> = Vec::new();
    let mut scratch: Vec<u8> = Vec::new();
    let mut compiled: Vec<Option<CompiledFunction>> = Vec::with_capacity(module.funcs.len());
    for (index, function) in module.funcs.iter().enumerate() {
        if function.body.is_none() {
            compiled.push(None);
            continue;
        }
        stats.functions += 1;
        let func = FuncId::new(index);
        let key = keyer.key(module, func, context);
        if identities {
            ids.push(FnId {
                func: index,
                code: key,
                link: link_id(module, key, keyer.refs(), &mut scratch),
            });
        }
        if store.get(key, &mut record) {
            match decode(key, &record, keyer.refs()) {
                Ok(code) => {
                    check(&function.name, &code)?;
                    stats.hits += 1;
                    compiled.push(Some(code));
                    continue;
                }
                Err(_) => stats.rejected += 1,
            }
        }
        stats.misses += 1;
        store.missed(key, &function.name);
        if context.opt == OptLevel::None {
            verify_function(module, func).map_err(BackendError::Verify)?;
        }
        let generator = generator.get_or_insert_with(|| nanorust_backend::code_generator(target));
        let code = generator.compile_function(module, func, context.opt)?;
        check(&function.name, &code)?;
        if encode(key, &code, |symbol| keyer.ref_index(symbol), &mut record) {
            store.put(key, &record);
        } else {
            stats.unencodable += 1;
        }
        compiled.push(Some(code));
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

    fn generate(
        &mut self,
        module: &Module,
        index: usize,
        context: &KeyContext,
        store: &dyn RecordStore,
    ) -> Result<CompiledFunction, BackendError> {
        let function = &module.funcs[index];
        let func = FuncId::new(index);
        self.stats.functions += 1;
        let key = self.keyer.key(module, func, context);
        if store.get(key, &mut self.record) {
            match decode(key, &self.record, self.keyer.refs()) {
                Ok(code) => {
                    check(&function.name, &code)?;
                    self.stats.hits += 1;
                    return Ok(code);
                }
                Err(_) => self.stats.rejected += 1,
            }
        }
        self.stats.misses += 1;
        store.missed(key, &function.name);
        let generator = self
            .generator
            .get_or_insert_with(|| nanorust_backend::code_generator(context.target));
        let code = generator.compile_function(module, func, context.opt)?;
        check(&function.name, &code)?;
        let keyer = &self.keyer;
        if encode(key, &code, |symbol| keyer.ref_index(symbol), &mut self.record) {
            store.put(key, &self.record);
        } else {
            self.stats.unencodable += 1;
        }
        Ok(code)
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
    let next = std::sync::atomic::AtomicUsize::new(0);
    let mut parts: Vec<(Vec<Generated>, Stats)> = Vec::new();
    std::thread::scope(|scope| {
        let workers: Vec<_> = (0..threads.min(count.max(1)))
            .map(|_| {
                scope.spawn(|| {
                    let mut worker = Worker::new();
                    let mut done: Vec<Generated> = Vec::new();
                    loop {
                        let start = next.fetch_add(CHUNK_FUNCTIONS, std::sync::atomic::Ordering::Relaxed);
                        if start >= count {
                            break;
                        }
                        for index in start..(start + CHUNK_FUNCTIONS).min(count) {
                            if module.funcs[index].body.is_none() {
                                continue;
                            }
                            done.push((index, worker.generate(module, index, context, store)));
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
