use super::generate::generate;
use crate::{Stats, Violation};
use nanorust_backend::{BackendError, OptLevel, Target};
use nanorust_fncache::{
    FNID_SECTION, Key, KeyContext, RecordStore, SALT_BYTES, Stats as CacheStats, compile_module, decode_fnids, generate_functions_threads,
};
use nanorust_ir::{InstData, Linkage, Module, Visibility, print_module};
use nanorust_sim_core::{Check, Prng};
use std::collections::BTreeMap;
use std::sync::Mutex;

const TARGETS: [Target; 2] = [Target::X86_64Linux, Target::Aarch64Linux];
const OPTS: [OptLevel; 2] = [OptLevel::None, OptLevel::Speed];

#[derive(Default)]
struct MemoryStore {
    records: Mutex<BTreeMap<Key, Vec<u8>>>,
}

impl RecordStore for MemoryStore {
    fn get(&self, key: Key, out: &mut Vec<u8>) -> bool {
        match self.records.lock().expect("store lock").get(&key) {
            Some(bytes) => {
                out.clear();
                out.extend_from_slice(bytes);
                true
            }
            None => false,
        }
    }

    fn put(&self, key: Key, bytes: &[u8]) {
        self.records
            .lock()
            .expect("store lock")
            .entry(key)
            .or_insert_with(|| bytes.to_vec());
    }
}

fn violation(kind: &str, seed: u64, detail: String, module: &Module) -> Violation {
    Violation {
        check: Check::FunctionCache,
        kind: kind.to_string(),
        seed,
        detail,
        reproducer: Some(print_module(module)),
    }
}

#[derive(Clone, Copy, Debug)]
enum Mutation {
    FlipLinkage,
    EditConstant,
    Rename,
}

fn mutate(module: &Module, prng: &mut Prng) -> Option<(Module, Mutation)> {
    let mut mutated = module.clone();
    let mutation = *prng.pick(&[Mutation::FlipLinkage, Mutation::EditConstant, Mutation::Rename]);
    match mutation {
        Mutation::FlipLinkage => {
            let symbols = mutated.funcs.len() + mutated.datas.len();
            if symbols == 0 {
                return None;
            }
            let index = prng.index(symbols);
            let flip = |linkage: &mut Linkage, visibility: &mut Visibility| {
                *linkage = match *linkage {
                    Linkage::Local => Linkage::Export,
                    _ => Linkage::Local,
                };
                *visibility = Visibility::Default;
            };
            if index < mutated.funcs.len() {
                let function = &mut mutated.funcs[index];
                function.body.as_ref()?;
                flip(&mut function.linkage, &mut function.visibility);
            } else {
                let data = &mut mutated.datas[index - mutated.funcs.len()];
                data.init.as_ref()?;
                flip(&mut data.linkage, &mut data.visibility);
            }
        }
        Mutation::EditConstant => {
            let candidates: Vec<(usize, usize)> = mutated
                .funcs
                .iter()
                .enumerate()
                .filter_map(|(index, function)| function.body.as_ref().map(|body| (index, body)))
                .flat_map(|(index, body)| {
                    body.insts
                        .iter()
                        .enumerate()
                        .filter(|(_, inst)| matches!(inst, InstData::Iconst { .. }))
                        .map(move |(inst, _)| (index, inst))
                })
                .collect();
            if candidates.is_empty() {
                return None;
            }
            let (func, inst) = *prng.pick(&candidates);
            let body = mutated.funcs[func].body.as_mut().expect("candidate has a body");
            if let InstData::Iconst { imm, .. } = &mut body.insts[inst] {
                *imm ^= 1;
            }
        }
        Mutation::Rename => {
            for function in &mut mutated.funcs {
                function.name.push_str("_moved");
            }
            for data in &mut mutated.datas {
                data.name.push_str("_moved");
            }
        }
    }
    Some((mutated, mutation))
}

fn compare(
    seed: u64,
    what: &str,
    module: &Module,
    context: &KeyContext,
    store: &MemoryStore,
    plain: &[u8],
) -> Result<CacheStats, Violation> {
    let mut cache = CacheStats::default();
    match compile_module(module, context, &BTreeMap::new(), store, false, &mut cache) {
        Ok(bytes) if bytes == plain => Ok(cache),
        Ok(bytes) => Err(violation(
            "FncacheMismatch",
            seed,
            format!(
                "{what} {:?} {:?}: object from function records ({} bytes, {cache:?}) differs from a plain compile ({} bytes)",
                context.target,
                context.opt,
                bytes.len(),
                plain.len()
            ),
            module,
        )),
        Err(error) => Err(violation(
            "FncacheError",
            seed,
            format!(
                "{what} {:?} {:?}: {error} after a plain compile succeeded",
                context.target, context.opt
            ),
            module,
        )),
    }
}

const THREADS: usize = 3;

fn check_threads(seed: u64, module: &Module, context: &KeyContext) -> Result<(), Violation> {
    let Ok(single) = nanorust_backend::generate_functions_threads(module, context.target, context.opt, 1) else {
        return Ok(());
    };
    let plain = nanorust_backend::generate_functions_threads(module, context.target, context.opt, THREADS).map_err(|error| {
        violation(
            "BackendParallelThreadsError",
            seed,
            format!("{:?}: {error}", context.target),
            module,
        )
    })?;
    if plain != single {
        return Err(violation(
            "BackendParallelOrder",
            seed,
            format!("{:?} {:?}: {THREADS} threads differs from 1 thread", context.target, context.opt),
            module,
        ));
    }
    let wide = nanorust_backend::generate_functions_threads(module, context.target, context.opt, THREADS * 2)
        .map_err(|error| violation("BackendParallelWideError", seed, format!("{:?}: {error}", context.target), module))?;
    if wide != single {
        return Err(violation(
            "BackendParallelOrder",
            seed,
            format!(
                "{:?} {:?}: {} threads differs from 1 thread",
                context.target,
                context.opt,
                THREADS * 2
            ),
            module,
        ));
    }
    let store = MemoryStore::default();
    for round in ["cold", "warm"] {
        let mut cache = CacheStats::default();
        let compiled = generate_functions_threads(module, context, &store, THREADS, &mut cache).map_err(|error| {
            violation(
                "FncacheThreadsError",
                seed,
                format!("{round} {:?}: {error}", context.target),
                module,
            )
        })?;
        if compiled != plain || (round == "warm" && cache.hits + cache.unencodable != cache.functions) {
            return Err(violation(
                "FncacheThreads",
                seed,
                format!(
                    "{round} {:?} {:?}: {cache:?}, equal {}",
                    context.target,
                    context.opt,
                    compiled == plain
                ),
                module,
            ));
        }
    }
    Ok(())
}

type Ids = BTreeMap<String, (Key, Key)>;

fn identities(seed: u64, module: &Module, context: &KeyContext, store: &MemoryStore) -> Result<Ids, Violation> {
    let mut cache = CacheStats::default();
    let bytes = compile_module(module, context, &BTreeMap::new(), store, true, &mut cache)
        .map_err(|error| violation("FnidError", seed, format!("{:?}: {error}", context.target), module))?;
    let summary = nanorust_object::read::read(&bytes)
        .map_err(|error| violation("FnidRead", seed, format!("{:?}: {error:?}", context.target), module))?;
    let Some(section) = summary.sections.iter().find(|section| section.name == FNID_SECTION) else {
        return Err(violation(
            "FnidMissing",
            seed,
            format!("{:?}: no {FNID_SECTION}", context.target),
            module,
        ));
    };
    let entries = decode_fnids(&section.bytes).map_err(|error| violation("FnidDecode", seed, error.to_string(), module))?;
    let bodies = module.funcs.iter().filter(|function| function.body.is_some()).count();
    let sorted = entries.windows(2).all(|pair| pair[0].0 < pair[1].0);
    if entries.len() != bodies || !sorted {
        return Err(violation(
            "FnidTable",
            seed,
            format!("{} entries for {bodies} bodies, sorted {sorted}", entries.len()),
            module,
        ));
    }
    Ok(entries.into_iter().map(|(name, code, link)| (name, (code, link))).collect())
}

fn references(module: &Module, name: &str) -> bool {
    let Some(function) = module.funcs.iter().find(|function| function.name == name) else {
        return false;
    };
    function.body.as_ref().is_some_and(|body| {
        body.insts.iter().any(|inst| {
            matches!(
                inst,
                InstData::FuncAddr { .. }
                    | InstData::DataAddr { .. }
                    | InstData::TlsAddr { .. }
                    | InstData::Call {
                        callee: nanorust_ir::Callee::Direct(_),
                        ..
                    }
                    | InstData::Invoke {
                        callee: nanorust_ir::Callee::Direct(_),
                        ..
                    }
            )
        })
    })
}

fn check_renamed_ids(seed: u64, module: &Module, before: &Ids, after: &Ids) -> Result<(), Violation> {
    for (name, (code, link)) in before {
        let Some((moved_code, moved_link)) = after.get(&format!("{name}_moved")) else {
            return Err(violation("FnidRename", seed, format!("{name} has no entry after renaming"), module));
        };
        let referencing = references(module, name);
        if moved_code != code || (moved_link == link) == referencing {
            return Err(violation(
                "FnidRename",
                seed,
                format!(
                    "{name}: code key kept {}, link id kept {}, references symbols {referencing}",
                    moved_code == code,
                    moved_link == link
                ),
                module,
            ));
        }
    }
    Ok(())
}

pub fn check(seed: u64, stats: &mut Stats) -> Result<(), Violation> {
    let generated = generate(seed);
    let module = &generated.module;
    let mut prng = Prng::new(seed ^ 0x666e_6361_6368_6531);
    let mutated = mutate(module, &mut prng);
    for target in TARGETS {
        for opt in OPTS {
            let plain = match nanorust_backend::compile_module(module, target, opt) {
                Ok(bytes) => bytes,
                Err(BackendError::Unsupported { what, .. }) => {
                    *stats.unsupported.entry(format!("fncache: {what}")).or_insert(0) += 1;
                    continue;
                }
                Err(error) => return Err(violation("FncachePlain", seed, format!("{target:?} {opt:?}: {error}"), module)),
            };
            let context = KeyContext {
                target,
                opt,
                salt: [seed as u8; SALT_BYTES],
            };
            let store = MemoryStore::default();
            let cold = compare(seed, "cold", module, &context, &store, &plain)?;
            let warm = compare(seed, "warm", module, &context, &store, &plain)?;
            if cold.hits != 0 || warm.hits + warm.unencodable != warm.functions || warm.rejected != 0 {
                return Err(violation(
                    "FncacheReuse",
                    seed,
                    format!("{target:?} {opt:?}: cold {cold:?}, warm {warm:?}"),
                    module,
                ));
            }
            stats.keys += u64::from(cold.functions + warm.functions);
            check_threads(seed, module, &context)?;
            let ids = if opt == OptLevel::None {
                Some(identities(seed, module, &context, &store)?)
            } else {
                None
            };
            let Some((mutated, mutation)) = &mutated else {
                continue;
            };
            let plain = match nanorust_backend::compile_module(mutated, target, opt) {
                Ok(bytes) => bytes,
                Err(_) => continue,
            };
            let what = format!("after {mutation:?}");
            let after = compare(seed, &what, mutated, &context, &store, &plain)?;
            if matches!(mutation, Mutation::Rename) && opt == OptLevel::None && after.hits + after.unencodable != after.functions {
                return Err(violation(
                    "FncacheRename",
                    seed,
                    format!("{target:?} {opt:?}: renaming every symbol missed records: {after:?}"),
                    mutated,
                ));
            }
            stats.keys += u64::from(after.functions);
            if let (Some(before), Mutation::Rename) = (&ids, mutation) {
                let moved = identities(seed, mutated, &context, &store)?;
                check_renamed_ids(seed, module, before, &moved)?;
            }
        }
    }
    Ok(())
}
