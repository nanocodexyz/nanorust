use super::generate::generate;
use crate::{Stats, Violation};
use nanorust_backend::{BackendError, ObjectRelocKind, OptLevel, Precompiled, PrecompiledReloc, Target};
use nanorust_fncache::{Key, KeyContext, RecordStore, SALT_BYTES};
use nanorust_ir::{
    Body, Data, DataInit, FuncId, InstData, Linkage, Module, Reloc, SymbolRef, Visibility, link_modules_owned, print_module,
};
use nanorust_lto::{
    LtoError, LtoInput, Pack, ReferenceInput, build_pack, decode_image, encode_image, link_and_generate, reference_link_and_generate,
    summarize,
};
use nanorust_sim_core::{Check, Prng};
use std::collections::{BTreeMap, BTreeSet};
use std::sync::Mutex;

const UNITS_MAX: u64 = 3;
const THREADS: usize = 3;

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

fn part(module: &Module, owner_of_func: &[u64], owner_of_data: &[u64], part: u64) -> Module {
    let mut out = module.clone();
    for (index, function) in out.funcs.iter_mut().enumerate() {
        if function.body.is_some() && owner_of_func[index] != part {
            function.body = None;
            function.linkage = Linkage::Import;
            function.visibility = Visibility::Default;
        }
    }
    for (index, data) in out.datas.iter_mut().enumerate() {
        if data.init.is_some() && owner_of_data[index] != part {
            data.init = None;
            data.linkage = Linkage::Import;
            data.visibility = Visibility::Default;
            data.section = None;
        }
    }
    out
}

fn add_anchored_local(module: &mut Module, prng: &mut Prng) {
    let defined: Vec<usize> = (0..module.funcs.len())
        .filter(|index| module.funcs[*index].body.is_some())
        .collect();
    if defined.is_empty() {
        return;
    }
    let source = *prng.pick(&defined);
    let mut local = module.funcs[source].clone();
    local.name = "lto_local".to_string();
    local.linkage = Linkage::Local;
    local.visibility = Visibility::Default;
    module.funcs.push(local);
    let target = SymbolRef::Func(FuncId::new(module.funcs.len() - 1));
    module.datas.push(Data {
        name: "lto_anchor".to_string(),
        linkage: Linkage::Local,
        visibility: Visibility::Default,
        align: 8,
        mutable: false,
        tls: false,
        section: Some(".init_array.65535".to_string()),
        init: Some(DataInit::Bytes {
            bytes: vec![0; 8],
            relocs: vec![Reloc {
                offset: 0,
                target,
                addend: 0,
            }],
        }),
    });
}

struct Scenario {
    units: Vec<Module>,
    own: Module,
    keep: BTreeSet<String>,
    helper_target: Option<String>,
}

const HELPER: &str = "lto_asm_helper";

fn helper_for(target: Target, callee: &str) -> Precompiled {
    let (code, kind, offset, addend) = match target {
        Target::X86_64Linux => (vec![0xe9, 0, 0, 0, 0, 0xcc, 0xcc, 0xcc], ObjectRelocKind::Pc32, 1, -4),
        _ => (vec![0, 0, 0, 0x14], ObjectRelocKind::A64Jump26, 0, 0),
    };
    Precompiled {
        code,
        relocs: vec![PrecompiledReloc {
            offset,
            symbol: callee.to_string(),
            addend,
            kind,
        }],
        linkage: Linkage::Export,
        visibility: Visibility::Default,
    }
}

fn defines(object: &[u8], name: &str) -> bool {
    nanorust_object::read::read(object).is_ok_and(|summary| {
        summary
            .symbols
            .iter()
            .any(|symbol| symbol.name == name && symbol.definition != "undefined")
    })
}

fn scenario(module: &Module, exports: &[FuncId], prng: &mut Prng) -> Scenario {
    let mut base = module.clone();
    for function in base.funcs.iter_mut() {
        if function.body.is_some() && function.linkage == Linkage::Local {
            function.linkage = Linkage::Export;
        }
    }
    for data in base.datas.iter_mut() {
        if data.init.is_some() && data.linkage == Linkage::Local {
            data.linkage = Linkage::Export;
        }
    }
    let units = prng.between(1, UNITS_MAX);
    let owner_of_func: Vec<u64> = base.funcs.iter().map(|_| prng.below(units + 1)).collect();
    let owner_of_data: Vec<u64> = base.datas.iter().map(|_| prng.below(units + 1)).collect();
    let mut parts: Vec<Module> = (0..=units)
        .map(|index| part(&base, &owner_of_func, &owner_of_data, index))
        .collect();
    for module in parts.iter_mut() {
        if prng.chance(600) {
            add_anchored_local(module, prng);
        }
    }
    let own_index = units as usize;
    let defined_upstream: Vec<usize> = (0..base.funcs.len())
        .filter(|index| base.funcs[*index].body.is_some() && owner_of_func[*index] != units)
        .collect();
    if !defined_upstream.is_empty() && prng.chance(500) {
        let index = *prng.pick(&defined_upstream);
        let unit = owner_of_func[index] as usize;
        parts[unit].funcs[index].linkage = Linkage::Weak;
        let body: Option<Body> = parts[unit].funcs[index].body.clone();
        let own = &mut parts[own_index].funcs[index];
        own.body = body;
        own.linkage = Linkage::Export;
    }
    let mut keep: BTreeSet<String> = exports.iter().map(|func| base.funcs[func.index()].name.clone()).collect();
    if let Some(data) = base.datas.first()
        && prng.chance(500)
    {
        keep.insert(data.name.clone());
    }
    let mut own = parts.pop().expect("own part");
    let mut helper_target = None;
    if !defined_upstream.is_empty() && prng.chance(500) {
        let index = *prng.pick(&defined_upstream);
        if !keep.contains(&base.funcs[index].name) {
            helper_target = Some(base.funcs[index].name.clone());
            own.declare_func(HELPER, nanorust_ir::Signature::new(&[], &[]), Linkage::Import, Visibility::Default);
            keep.insert(HELPER.to_string());
        }
    }
    Scenario {
        units: parts,
        own,
        keep,
        helper_target,
    }
}

fn edit_constant(module: &mut Module, prng: &mut Prng) {
    let candidates: Vec<(usize, usize)> = module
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
        return;
    }
    let (func, inst) = *prng.pick(&candidates);
    if let Some(InstData::Iconst { imm, .. }) = module.funcs[func].body.as_mut().map(|body| &mut body.insts[inst]) {
        *imm ^= 1;
    }
}

pub fn check(seed: u64, stats: &mut Stats) -> Result<(), Violation> {
    let generated = generate(seed);
    let mut prng = Prng::new(seed ^ 0x6c74_6f66_6173_7431);
    let scenario = scenario(&generated.module, &generated.exports, &mut prng);
    let Ok(upstream) = link_modules_owned(scenario.units.clone()) else {
        return Ok(());
    };
    let exported: BTreeSet<&str> = scenario.keep.iter().map(String::as_str).collect();
    let always = |name: &str| name.ends_with('3');
    let keep = |name: &str| exported.contains(name) || always(name);
    let none = BTreeMap::new();
    for target in [Target::X86_64Linux, Target::Aarch64Linux] {
        let context = KeyContext {
            target,
            opt: OptLevel::Speed,
            salt: [seed as u8 ^ 0x5a; SALT_BYTES],
        };
        let image = summarize(&upstream, &context, &none, &always, THREADS);
        if encode_image(&image, 2, 1) != encode_image(&image, 2, THREADS) {
            return Err(violation(
                "LtoImageThreads",
                seed,
                "the image encodes differently on 1 and 3 threads".to_string(),
                &upstream,
            ));
        }
        let decoded = decode_image(&encode_image(&image, 2, THREADS), THREADS)
            .map_err(|error| violation("LtoImageDecode", seed, error, &upstream))?;
        if decoded != image {
            return Err(violation(
                "LtoImageRoundTrip",
                seed,
                "decode(encode(image)) differs".to_string(),
                &upstream,
            ));
        }
        let helpers: BTreeMap<String, Precompiled> = scenario
            .helper_target
            .iter()
            .map(|callee| (HELPER.to_string(), helper_for(target, callee)))
            .collect();
        let store = MemoryStore::default();
        let mut own = scenario.own.clone();
        for round in 0..2 {
            let identities = round == 1;
            let reference = reference_link_and_generate(ReferenceInput {
                upstream: upstream.clone(),
                upstream_precompiled: &none,
                own: own.clone(),
                own_precompiled: &helpers,
                keep: &keep,
                context: &context,
                store: &store,
                threads: THREADS,
                identities,
            });
            let reference = match reference {
                Ok((bytes, _)) => bytes,
                Err(LtoError::Backend(BackendError::Unsupported { what, .. })) => {
                    *stats.unsupported.entry(format!("lto: {what}")).or_insert(0) += 1;
                    break;
                }
                Err(LtoError::Link(_)) => break,
                Err(error) => return Err(violation("LtoReference", seed, format!("{target:?}: {error}"), &own)),
            };
            let fast = link_and_generate(&LtoInput {
                image: &decoded,
                own: &own,
                own_precompiled: &helpers,
                exported: &exported,
                always_kept: &always,
                context: &context,
                store: &store,
                threads: THREADS,
                identities,
                pack: None,
                upstream: None,
            });
            match fast {
                Ok((bytes, fast_stats)) if bytes == reference => {
                    stats.keys += fast_stats.functions as u64;
                    if let Some(callee) = &scenario.helper_target
                        && !defines(&bytes, callee)
                    {
                        return Err(violation(
                            "LtoHelperTargetPruned",
                            seed,
                            format!("{target:?} round {round}: {callee}, referenced only by a precompiled helper, is not defined"),
                            &own,
                        ));
                    }
                    let mut entries: Vec<(Key, Vec<u8>)> = store
                        .records
                        .lock()
                        .expect("store lock")
                        .iter()
                        .map(|(key, bytes)| (*key, bytes.clone()))
                        .collect();
                    let packed = build_pack(&mut entries);
                    let pack = Pack::parse(&packed).map_err(|error| violation("LtoPackParse", seed, error, &own))?;
                    let empty = MemoryStore::default();
                    let from_pack = link_and_generate(&LtoInput {
                        image: &decoded,
                        own: &own,
                        own_precompiled: &helpers,
                        exported: &exported,
                        always_kept: &always,
                        context: &context,
                        store: &empty,
                        threads: THREADS,
                        identities,
                        pack: Some(&pack),
                        upstream: None,
                    });
                    let cold_store = MemoryStore::default();
                    let from_upstream = link_and_generate(&LtoInput {
                        image: &decoded,
                        own: &own,
                        own_precompiled: &helpers,
                        exported: &exported,
                        always_kept: &always,
                        context: &context,
                        store: &cold_store,
                        threads: THREADS,
                        identities,
                        pack: None,
                        upstream: Some(&upstream),
                    });
                    match from_upstream {
                        Ok((bytes, _)) if bytes == reference => {}
                        Ok(_) => {
                            return Err(violation(
                                "LtoUpstreamMismatch",
                                seed,
                                format!(
                                    "{target:?} round {round}: compiling upstream misses from the upstream module differs from the reference"
                                ),
                                &own,
                            ));
                        }
                        Err(error) => {
                            return Err(violation(
                                "LtoUpstreamError",
                                seed,
                                format!("{target:?} round {round}: {error}"),
                                &own,
                            ));
                        }
                    }
                    match from_pack {
                        Ok((bytes, _)) if bytes == reference => {}
                        Ok(_) => {
                            return Err(violation(
                                "LtoPackMismatch",
                                seed,
                                format!("{target:?} round {round}: the object built from the record pack differs from the reference"),
                                &own,
                            ));
                        }
                        Err(error) => return Err(violation("LtoPackError", seed, format!("{target:?} round {round}: {error}"), &own)),
                    }
                }
                Ok((bytes, fast_stats)) => {
                    return Err(violation(
                        "LtoFastMismatch",
                        seed,
                        format!(
                            "{target:?} round {round}: incremental LTO object ({} bytes, {fast_stats:?}) differs from the reference ({} bytes)",
                            bytes.len(),
                            reference.len()
                        ),
                        &own,
                    ));
                }
                Err(error) => return Err(violation("LtoFastError", seed, format!("{target:?} round {round}: {error}"), &own)),
            }
            edit_constant(&mut own, &mut prng);
        }
    }
    Ok(())
}
