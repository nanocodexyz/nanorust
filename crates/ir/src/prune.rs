use crate::entity::{DataId, FuncId};
use crate::hash::FastSet;
use crate::inst::{Callee, InstData};
use crate::kernel::Kernel;
use crate::module::{Linkage, Module, SymbolRef};
use nanorust_index::{DenseBitSet, IndexVec};
use std::cell::RefCell;

thread_local! {
    static PRUNE_SCRATCH: RefCell<PruneScratch> = RefCell::new(PruneScratch::default());
}

pub struct PruneStats {
    pub internalized: usize,
    pub removed_funcs: usize,
    pub removed_datas: usize,
}

#[derive(Default)]
pub struct PruneScratch {
    live_funcs: DenseBitSet<FuncId>,
    live_datas: DenseBitSet<DataId>,
    work: Vec<SymbolRef>,
    func_map: IndexVec<FuncId, u32>,
    data_map: IndexVec<DataId, u32>,
}

pub fn internalize_and_prune(module: &mut Module, keep: &dyn Fn(&str) -> bool, extra_roots: &[String]) -> PruneStats {
    PRUNE_SCRATCH.with(|cell| {
        let mut scratch = cell.borrow_mut();
        internalize_and_prune_with(module, keep, extra_roots, &mut scratch)
    })
}

pub fn internalize_and_prune_with(
    module: &mut Module,
    keep: &dyn Fn(&str) -> bool,
    extra_roots: &[String],
    scratch: &mut PruneScratch,
) -> PruneStats {
    let mut stats = PruneStats {
        internalized: 0,
        removed_funcs: 0,
        removed_datas: 0,
    };
    let forget_keep = nanorust_sim_core::armed(nanorust_sim_core::Canary::LtoPruneIgnoresKeep);
    for function in module.funcs.iter_mut() {
        if function.body.is_some() && function.linkage != Linkage::Local && (forget_keep || !keep(&function.name)) {
            function.linkage = Linkage::Local;
            stats.internalized += 1;
        }
    }
    for data in module.datas.iter_mut() {
        if data.init.is_some() && data.linkage != Linkage::Local && data.section.is_none() && !keep(&data.name) {
            data.linkage = Linkage::Local;
            stats.internalized += 1;
        }
    }
    let func_count = module.funcs.len();
    let data_count = module.datas.len();
    scratch.live_funcs.clear_to(func_count);
    scratch.live_datas.clear_to(data_count);
    scratch.work.clear();
    let mut live_func_count = 0usize;
    let mut live_data_count = 0usize;
    for (id, function) in module.funcs.iter_enumerated() {
        if function.linkage != Linkage::Local && function.linkage != Linkage::Import {
            scratch.live_funcs.insert(id);
            live_func_count += 1;
            scratch.work.push(SymbolRef::Func(id));
        }
    }
    for (id, data) in module.datas.iter_enumerated() {
        if (data.linkage != Linkage::Local && data.linkage != Linkage::Import) || data.section.is_some() {
            scratch.live_datas.insert(id);
            live_data_count += 1;
            scratch.work.push(SymbolRef::Data(id));
        }
    }
    if !extra_roots.is_empty() {
        let mut wanted: FastSet<&str> = FastSet::with_capacity_and_hasher(extra_roots.len(), Default::default());
        for root in extra_roots {
            wanted.insert(root.as_str());
        }
        for (id, function) in module.funcs.iter_enumerated() {
            if !scratch.live_funcs.contains(id) && wanted.contains(function.name.as_str()) {
                scratch.live_funcs.insert(id);
                live_func_count += 1;
                scratch.work.push(SymbolRef::Func(id));
            }
        }
        for (id, data) in module.datas.iter_enumerated() {
            if !scratch.live_datas.contains(id) && wanted.contains(data.name.as_str()) {
                scratch.live_datas.insert(id);
                live_data_count += 1;
                scratch.work.push(SymbolRef::Data(id));
            }
        }
    }
    let bodies: Vec<(Kernel, FuncId)> = Kernel::ALL
        .iter()
        .filter_map(|kernel| Some((*kernel, module.func_by_name(kernel.info().body?)?)))
        .collect();
    while let Some(item) = scratch.work.pop() {
        match item {
            SymbolRef::Func(func) => {
                let Some(body) = &module.funcs[func].body else {
                    continue;
                };
                for inst in body.insts.iter() {
                    match inst {
                        InstData::FuncAddr { func } => {
                            if scratch.live_funcs.insert(*func) {
                                live_func_count += 1;
                                scratch.work.push(SymbolRef::Func(*func));
                            }
                        }
                        InstData::DataAddr { data, .. } | InstData::TlsAddr { data } => {
                            if scratch.live_datas.insert(*data) {
                                live_data_count += 1;
                                scratch.work.push(SymbolRef::Data(*data));
                            }
                        }
                        InstData::Call { callee, .. } | InstData::TailCall { callee, .. } | InstData::Invoke { callee, .. } => {
                            if let Callee::Direct(func) = callee
                                && scratch.live_funcs.insert(*func)
                            {
                                live_func_count += 1;
                                scratch.work.push(SymbolRef::Func(*func));
                            }
                        }
                        InstData::Kernel { kernel, .. } => {
                            if let Some(&(_, func)) = bodies.iter().find(|(used, _)| used == kernel)
                                && scratch.live_funcs.insert(func)
                            {
                                live_func_count += 1;
                                scratch.work.push(SymbolRef::Func(func));
                            }
                        }
                        _ => {}
                    }
                }
            }
            SymbolRef::Data(data) => match &module.datas[data].init {
                Some(crate::module::DataInit::Bytes { relocs, .. }) => {
                    for reloc in relocs {
                        match reloc.target {
                            SymbolRef::Func(target) => {
                                if scratch.live_funcs.insert(target) {
                                    live_func_count += 1;
                                    scratch.work.push(SymbolRef::Func(target));
                                }
                            }
                            SymbolRef::Data(target) => {
                                if scratch.live_datas.insert(target) {
                                    live_data_count += 1;
                                    scratch.work.push(SymbolRef::Data(target));
                                }
                            }
                        }
                    }
                }
                Some(crate::module::DataInit::Alias(target)) => {
                    if scratch.live_datas.insert(*target) {
                        live_data_count += 1;
                        scratch.work.push(SymbolRef::Data(*target));
                    }
                }
                _ => {}
            },
        }
    }
    if live_func_count == func_count && live_data_count == data_count {
        return stats;
    }
    scratch.func_map.clear();
    scratch.func_map.resize(func_count, u32::MAX);
    scratch.data_map.clear();
    scratch.data_map.resize(data_count, u32::MAX);
    let mut write_func = 0usize;
    for read in scratch.live_funcs.iter() {
        scratch.func_map[read] = write_func as u32;
        let read = read.index();
        if write_func != read {
            module.funcs.raw.swap(write_func, read);
        }
        write_func += 1;
    }
    stats.removed_funcs = func_count - write_func;
    module.funcs.truncate(write_func);
    let mut write_data = 0usize;
    for read in scratch.live_datas.iter() {
        scratch.data_map[read] = write_data as u32;
        let read = read.index();
        if write_data != read {
            module.datas.raw.swap(write_data, read);
        }
        write_data += 1;
    }
    stats.removed_datas = data_count - write_data;
    module.datas.truncate(write_data);
    let func_map = &scratch.func_map;
    let data_map = &scratch.data_map;
    let map_func = |id: FuncId| {
        let mapped = func_map[id];
        assert!(mapped != u32::MAX, "live code refers only to live functions");
        FuncId(mapped)
    };
    let map_data = |id: DataId| {
        let mapped = data_map[id];
        assert!(mapped != u32::MAX, "live code refers only to live data");
        DataId(mapped)
    };
    for function in module.funcs.iter_mut() {
        let Some(body) = &mut function.body else {
            continue;
        };
        for inst in body.insts.iter_mut() {
            match inst {
                InstData::FuncAddr { func: target } => *target = map_func(*target),
                InstData::DataAddr { data: target, .. } | InstData::TlsAddr { data: target } => *target = map_data(*target),
                InstData::Call { callee, .. } | InstData::TailCall { callee, .. } | InstData::Invoke { callee, .. } => {
                    if let Callee::Direct(target) = callee {
                        *target = map_func(*target);
                    }
                }
                _ => {}
            }
        }
    }
    for item in module.datas.iter_mut() {
        match &mut item.init {
            Some(crate::module::DataInit::Bytes { relocs, .. }) => {
                for reloc in relocs.iter_mut() {
                    reloc.target = match reloc.target {
                        SymbolRef::Func(target) => SymbolRef::Func(map_func(target)),
                        SymbolRef::Data(target) => SymbolRef::Data(map_data(target)),
                    };
                }
            }
            Some(crate::module::DataInit::Alias(target)) => {
                *target = map_data(*target);
            }
            _ => {}
        }
    }
    stats
}
