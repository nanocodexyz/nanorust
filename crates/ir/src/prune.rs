use crate::entity::{DataId, FuncId};
use crate::inst::{Callee, InstData};
use crate::module::{Linkage, Module, SymbolRef};

pub struct PruneStats {
    pub internalized: usize,
    pub removed_funcs: usize,
    pub removed_datas: usize,
}

pub fn internalize_and_prune(module: &mut Module, keep: &dyn Fn(&str) -> bool, extra_roots: &[String]) -> PruneStats {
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
    let mut live_funcs = vec![false; module.funcs.len()];
    let mut live_datas = vec![false; module.datas.len()];
    let mut work: Vec<SymbolRef> = Vec::new();
    for (index, function) in module.funcs.iter().enumerate() {
        if function.linkage != Linkage::Local && function.linkage != Linkage::Import {
            work.push(SymbolRef::Func(FuncId::new(index)));
        }
    }
    for (index, data) in module.datas.iter().enumerate() {
        if (data.linkage != Linkage::Local && data.linkage != Linkage::Import) || data.section.is_some() {
            work.push(SymbolRef::Data(DataId::new(index)));
        }
    }
    if !extra_roots.is_empty() {
        let wanted: std::collections::BTreeSet<&str> = extra_roots.iter().map(String::as_str).collect();
        for (index, function) in module.funcs.iter().enumerate() {
            if wanted.contains(function.name.as_str()) {
                work.push(SymbolRef::Func(FuncId::new(index)));
            }
        }
        for (index, data) in module.datas.iter().enumerate() {
            if wanted.contains(data.name.as_str()) {
                work.push(SymbolRef::Data(DataId::new(index)));
            }
        }
    }
    while let Some(item) = work.pop() {
        match item {
            SymbolRef::Func(func) => {
                if live_funcs[func.index()] {
                    continue;
                }
                live_funcs[func.index()] = true;
                let Some(body) = &module.funcs[func.index()].body else {
                    continue;
                };
                for inst in body.insts.iter() {
                    match inst {
                        InstData::FuncAddr { func } => work.push(SymbolRef::Func(*func)),
                        InstData::DataAddr { data, .. } | InstData::TlsAddr { data } => work.push(SymbolRef::Data(*data)),
                        InstData::Call { callee, .. } | InstData::Invoke { callee, .. } => {
                            if let Callee::Direct(func) = callee {
                                work.push(SymbolRef::Func(*func));
                            }
                        }
                        _ => {}
                    }
                }
            }
            SymbolRef::Data(data) => {
                if live_datas[data.index()] {
                    continue;
                }
                live_datas[data.index()] = true;
                if let Some(crate::module::DataInit::Bytes { relocs, .. }) = &module.datas[data.index()].init {
                    for reloc in relocs {
                        work.push(reloc.target);
                    }
                }
            }
        }
    }
    if live_funcs.iter().all(|&live| live) && live_datas.iter().all(|&live| live) {
        return stats;
    }
    let mut func_map: Vec<Option<FuncId>> = vec![None; module.funcs.len()];
    let mut data_map: Vec<Option<DataId>> = vec![None; module.datas.len()];
    let funcs = std::mem::take(&mut module.funcs);
    let datas = std::mem::take(&mut module.datas);
    for (index, function) in funcs.into_iter().enumerate() {
        if !live_funcs[index] {
            stats.removed_funcs += 1;
            continue;
        }
        func_map[index] = Some(FuncId::new(module.funcs.len()));
        module.funcs.push(function);
    }
    for (index, data) in datas.into_iter().enumerate() {
        if !live_datas[index] {
            stats.removed_datas += 1;
            continue;
        }
        data_map[index] = Some(DataId::new(module.datas.len()));
        module.datas.push(data);
    }
    let func = |id: FuncId| func_map[id.index()].expect("live code refers only to live functions");
    let data = |id: DataId| data_map[id.index()].expect("live code refers only to live data");
    for function in module.funcs.iter_mut() {
        let Some(body) = &mut function.body else {
            continue;
        };
        for inst in body.insts.iter_mut() {
            match inst {
                InstData::FuncAddr { func: target } => *target = func(*target),
                InstData::DataAddr { data: target, .. } | InstData::TlsAddr { data: target } => *target = data(*target),
                InstData::Call { callee, .. } | InstData::Invoke { callee, .. } => {
                    if let Callee::Direct(target) = callee {
                        *target = func(*target);
                    }
                }
                _ => {}
            }
        }
    }
    for item in module.datas.iter_mut() {
        if let Some(crate::module::DataInit::Bytes { relocs, .. }) = &mut item.init {
            for reloc in relocs.iter_mut() {
                reloc.target = match reloc.target {
                    SymbolRef::Func(target) => SymbolRef::Func(func(target)),
                    SymbolRef::Data(target) => SymbolRef::Data(data(target)),
                };
            }
        }
    }
    stats
}
