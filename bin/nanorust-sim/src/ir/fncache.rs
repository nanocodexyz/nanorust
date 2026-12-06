use super::generate::generate;
use crate::{Stats, Violation};
use nanorust_backend::{BackendError, OptLevel, Target};
use nanorust_fncache::{Key, KeyContext, RecordStore, SALT_BYTES, Stats as CacheStats, compile_module};
use nanorust_ir::{InstData, Linkage, Module, Visibility, print_module};
use nanorust_sim_core::{Check, Prng};
use std::cell::RefCell;
use std::collections::BTreeMap;

const TARGETS: [Target; 2] = [Target::X86_64Linux, Target::Aarch64Linux];
const OPTS: [OptLevel; 2] = [OptLevel::None, OptLevel::Speed];

#[derive(Default)]
struct MemoryStore {
    records: RefCell<BTreeMap<Key, Vec<u8>>>,
}

impl RecordStore for MemoryStore {
    fn get(&self, key: Key, out: &mut Vec<u8>) -> bool {
        match self.records.borrow().get(&key) {
            Some(bytes) => {
                out.clear();
                out.extend_from_slice(bytes);
                true
            }
            None => false,
        }
    }

    fn put(&self, key: Key, bytes: &[u8]) {
        self.records.borrow_mut().entry(key).or_insert_with(|| bytes.to_vec());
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
    match compile_module(module, context, &BTreeMap::new(), store, &mut cache) {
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
        }
    }
    Ok(())
}
