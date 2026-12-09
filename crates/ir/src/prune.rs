use crate::entity::{DataId, FuncId};
use crate::hash::FastSet;
use crate::inst::{Callee, InstData};
use crate::module::{Linkage, Module, SymbolRef};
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
    live_funcs: Vec<bool>,
    live_datas: Vec<bool>,
    work: Vec<SymbolRef>,
    func_map: Vec<u32>,
    data_map: Vec<u32>,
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
    scratch.live_funcs.clear();
    scratch.live_funcs.resize(func_count, false);
    scratch.live_datas.clear();
    scratch.live_datas.resize(data_count, false);
    scratch.work.clear();
    let mut live_func_count = 0usize;
    let mut live_data_count = 0usize;
    for (index, function) in module.funcs.iter().enumerate() {
        if function.linkage != Linkage::Local && function.linkage != Linkage::Import {
            scratch.live_funcs[index] = true;
            live_func_count += 1;
            scratch.work.push(SymbolRef::Func(FuncId::new(index)));
        }
    }
    for (index, data) in module.datas.iter().enumerate() {
        if (data.linkage != Linkage::Local && data.linkage != Linkage::Import) || data.section.is_some() {
            scratch.live_datas[index] = true;
            live_data_count += 1;
            scratch.work.push(SymbolRef::Data(DataId::new(index)));
        }
    }
    if !extra_roots.is_empty() {
        let mut wanted: FastSet<&str> = FastSet::with_capacity_and_hasher(extra_roots.len(), Default::default());
        for root in extra_roots {
            wanted.insert(root.as_str());
        }
        for (index, function) in module.funcs.iter().enumerate() {
            if !scratch.live_funcs[index] && wanted.contains(function.name.as_str()) {
                scratch.live_funcs[index] = true;
                live_func_count += 1;
                scratch.work.push(SymbolRef::Func(FuncId::new(index)));
            }
        }
        for (index, data) in module.datas.iter().enumerate() {
            if !scratch.live_datas[index] && wanted.contains(data.name.as_str()) {
                scratch.live_datas[index] = true;
                live_data_count += 1;
                scratch.work.push(SymbolRef::Data(DataId::new(index)));
            }
        }
    }
    while let Some(item) = scratch.work.pop() {
        match item {
            SymbolRef::Func(func) => {
                let Some(body) = &module.funcs[func.index()].body else {
                    continue;
                };
                for inst in body.insts.iter() {
                    match inst {
                        InstData::FuncAddr { func } => {
                            let idx = func.index();
                            if !scratch.live_funcs[idx] {
                                scratch.live_funcs[idx] = true;
                                live_func_count += 1;
                                scratch.work.push(SymbolRef::Func(*func));
                            }
                        }
                        InstData::DataAddr { data, .. } | InstData::TlsAddr { data } => {
                            let idx = data.index();
                            if !scratch.live_datas[idx] {
                                scratch.live_datas[idx] = true;
                                live_data_count += 1;
                                scratch.work.push(SymbolRef::Data(*data));
                            }
                        }
                        InstData::Call { callee, .. } | InstData::TailCall { callee, .. } | InstData::Invoke { callee, .. } => {
                            if let Callee::Direct(func) = callee {
                                let idx = func.index();
                                if !scratch.live_funcs[idx] {
                                    scratch.live_funcs[idx] = true;
                                    live_func_count += 1;
                                    scratch.work.push(SymbolRef::Func(*func));
                                }
                            }
                        }
                        _ => {}
                    }
                }
            }
            SymbolRef::Data(data) => match &module.datas[data.index()].init {
                Some(crate::module::DataInit::Bytes { relocs, .. }) => {
                    for reloc in relocs {
                        match reloc.target {
                            SymbolRef::Func(target) => {
                                let idx = target.index();
                                if !scratch.live_funcs[idx] {
                                    scratch.live_funcs[idx] = true;
                                    live_func_count += 1;
                                    scratch.work.push(SymbolRef::Func(target));
                                }
                            }
                            SymbolRef::Data(target) => {
                                let idx = target.index();
                                if !scratch.live_datas[idx] {
                                    scratch.live_datas[idx] = true;
                                    live_data_count += 1;
                                    scratch.work.push(SymbolRef::Data(target));
                                }
                            }
                        }
                    }
                }
                Some(crate::module::DataInit::Alias(target)) => {
                    let idx = target.index();
                    if !scratch.live_datas[idx] {
                        scratch.live_datas[idx] = true;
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
    for read in 0..func_count {
        if !scratch.live_funcs[read] {
            stats.removed_funcs += 1;
            continue;
        }
        scratch.func_map[read] = write_func as u32;
        if write_func != read {
            module.funcs.swap(write_func, read);
        }
        write_func += 1;
    }
    module.funcs.truncate(write_func);
    let mut write_data = 0usize;
    for read in 0..data_count {
        if !scratch.live_datas[read] {
            stats.removed_datas += 1;
            continue;
        }
        scratch.data_map[read] = write_data as u32;
        if write_data != read {
            module.datas.swap(write_data, read);
        }
        write_data += 1;
    }
    module.datas.truncate(write_data);
    let func_map = &scratch.func_map;
    let data_map = &scratch.data_map;
    let map_func = |id: FuncId| {
        let mapped = func_map[id.index()];
        assert!(mapped != u32::MAX, "live code refers only to live functions");
        FuncId(mapped)
    };
    let map_data = |id: DataId| {
        let mapped = data_map[id.index()];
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
