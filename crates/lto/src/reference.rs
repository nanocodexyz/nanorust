use crate::fast::{FastStats, LtoError};
use nanorust_backend::{CompiledFunction, Precompiled};
use nanorust_fncache::{FNID_SECTION, FnId, KeyContext, Keyer, RecordStore, Stats, encode_fnids, generate_functions_threads, link_id};
use nanorust_ir::{FuncId, Linkage, Module, internalize_and_prune, link_modules_owned};
use std::collections::BTreeMap;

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

pub fn reference_link_and_generate(input: ReferenceInput<'_>) -> Result<(Vec<u8>, FastStats), LtoError> {
    let mut linked = link_modules_owned(vec![input.upstream, input.own]).map_err(LtoError::Link)?;
    let mut precompiled = input.upstream_precompiled.clone();
    precompiled.extend(input.own_precompiled.iter().map(|(name, helper)| (name.clone(), helper.clone())));
    let keep = input.keep;
    let mut roots: Vec<String> = precompiled
        .iter()
        .filter(|(name, helper)| helper.linkage != Linkage::Local && keep(name))
        .map(|(name, _)| name.clone())
        .collect();
    roots.extend(
        precompiled
            .values()
            .flat_map(|helper| helper.relocs.iter().map(|reloc| reloc.symbol.clone())),
    );
    let pruned = internalize_and_prune(&mut linked, &keep, &roots);
    let mut cache = Stats::default();
    let compiled: Vec<Option<CompiledFunction>> =
        generate_functions_threads(&linked, input.context, input.store, input.threads, &mut cache).map_err(LtoError::Backend)?;
    let stats = FastStats {
        functions: linked.funcs.len(),
        datas: linked.datas.len(),
        internalized: pruned.internalized,
        removed_funcs: pruned.removed_funcs,
        removed_datas: pruned.removed_datas,
        hits: cache.hits as usize,
        own_misses: cache.misses as usize,
        image_misses: 0,
        own_live: 0,
        pack_hits: 0,
        pack_misses: 0,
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
