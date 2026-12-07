use crate::FxHasher;
use nanorust_fncache::Key;
use nanorust_ir::{Body, Callee, Data, DataId, DataInit, FuncId, InstData, Linkage, SymbolRef};
use std::hash::Hasher;

pub const ALLOC_NAME_PREFIX: &str = "__nanorust_alloc.";
const RODATA_DEDUP_ROUNDS_MAX: usize = 4;
const FUNC_DEDUP_ROUNDS_MAX: usize = 8;

#[derive(Clone, Copy, Default, Debug)]
pub struct DedupStats {
    pub rodata_merged: u32,
    pub funcs_merged: u32,
}

pub struct FuncDedupInfo<'a> {
    pub body_hash: Key,
    pub refs: &'a [SymbolRef],
    pub addr_taken: &'a [bool],
    pub linkage: Linkage,
    pub is_image: bool,
    pub defined: bool,
}

pub struct DedupResult {
    pub data_alias: Vec<DataId>,
    pub func_alias: Vec<FuncId>,
    pub stats: DedupStats,
}

pub fn deduplicate(
    func_infos: &[Option<FuncDedupInfo<'_>>],
    datas: &mut [Data],
    live_funcs: &mut [bool],
    live_datas: &mut [bool],
    pinned_funcs: &[bool],
    pinned_datas: &[bool],
) -> DedupResult {
    let func_count = func_infos.len();
    let data_count = datas.len();
    let mut data_alias: Vec<DataId> = (0..data_count).map(DataId::new).collect();
    let mut func_alias: Vec<FuncId> = (0..func_count).map(FuncId::new).collect();
    let rodata_merged = dedup_rodata(func_infos, datas, live_funcs, live_datas, pinned_datas, &mut data_alias);
    let mut stats = DedupStats {
        rodata_merged,
        funcs_merged: 0,
    };

    if stats.rodata_merged > 0 {
        for (index, data) in datas.iter_mut().enumerate() {
            if !live_datas[index] {
                continue;
            }
            if let Some(DataInit::Bytes { relocs, .. }) = &mut data.init {
                for reloc in relocs {
                    if let SymbolRef::Data(d) = reloc.target {
                        reloc.target = SymbolRef::Data(resolve_data(&data_alias, d));
                    }
                }
            }
        }
    }

    stats.funcs_merged = dedup_funcs(
        func_infos,
        datas,
        live_funcs,
        live_datas,
        pinned_funcs,
        &data_alias,
        &mut func_alias,
    );

    for d in 0..data_count {
        data_alias[d] = resolve_data(&data_alias, DataId::new(d));
    }
    for f in 0..func_count {
        func_alias[f] = resolve_func(&func_alias, FuncId::new(f));
    }

    DedupResult {
        data_alias,
        func_alias,
        stats,
    }
}

#[inline(always)]
fn resolve_data(alias: &[DataId], mut d: DataId) -> DataId {
    while alias[d.index()] != d {
        d = alias[d.index()];
    }
    d
}

#[inline(always)]
fn resolve_func(alias: &[FuncId], mut f: FuncId) -> FuncId {
    while alias[f.index()] != f {
        f = alias[f.index()];
    }
    f
}

#[inline(always)]
fn resolve_sym(data_alias: &[DataId], func_alias: &[FuncId], sym: SymbolRef) -> SymbolRef {
    match sym {
        SymbolRef::Func(f) => SymbolRef::Func(resolve_func(func_alias, f)),
        SymbolRef::Data(d) => SymbolRef::Data(resolve_data(data_alias, d)),
    }
}

fn dedup_rodata(
    func_infos: &[Option<FuncDedupInfo<'_>>],
    datas: &mut [Data],
    live_funcs: &[bool],
    live_datas: &mut [bool],
    pinned_datas: &[bool],
    data_alias: &mut [DataId],
) -> u32 {
    let data_count = datas.len();
    let mut candidates: Vec<(u64, u32)> = Vec::new();
    let mut image_callers: Vec<Vec<u32>> = Vec::new();
    let mut callers_built = false;
    let mut seen_stamp = vec![0u32; func_infos.len()];
    let mut stamp = 0u32;
    let mut total_merged = 0u32;

    for _round in 0..RODATA_DEDUP_ROUNDS_MAX {
        candidates.clear();
        for (index, data) in datas.iter().enumerate() {
            if !live_datas[index] || pinned_datas[index] {
                continue;
            }
            if data.init.is_none()
                || data.mutable
                || data.tls
                || data.section.is_some()
                || data.linkage != Linkage::Local
                || !data.name.starts_with(ALLOC_NAME_PREFIX)
            {
                continue;
            }
            let hash = hash_data_canonical(data, data_alias);
            candidates.push((hash, index as u32));
        }
        if candidates.len() < 2 {
            break;
        }
        candidates.sort_unstable();
        let mut round_merged = 0u32;
        let mut run_start = 0usize;
        while run_start < candidates.len() {
            let run_hash = candidates[run_start].0;
            let mut run_end = run_start + 1;
            while run_end < candidates.len() && candidates[run_end].0 == run_hash {
                run_end += 1;
            }
            if run_end - run_start >= 2 {
                if !callers_built {
                    image_callers = build_image_data_callers(func_infos, live_funcs, data_count);
                    callers_built = true;
                }
                let mut reps: Vec<u32> = Vec::new();
                for &(_, cand) in &candidates[run_start..run_end] {
                    let mut merged_into = None;
                    for &rep in &reps {
                        if data_equal_canonical(&datas[rep as usize], &datas[cand as usize], data_alias)
                            && !callers_intersect(
                                &image_callers[rep as usize],
                                &image_callers[cand as usize],
                                live_funcs,
                                &mut seen_stamp,
                                &mut stamp,
                            )
                        {
                            merged_into = Some(rep);
                            break;
                        }
                    }
                    if let Some(rep) = merged_into {
                        datas[rep as usize].align = datas[rep as usize].align.max(datas[cand as usize].align);
                        data_alias[cand as usize] = DataId(rep);
                        live_datas[cand as usize] = false;
                        let moved = std::mem::take(&mut image_callers[cand as usize]);
                        image_callers[rep as usize].extend(moved);
                        round_merged += 1;
                    } else {
                        reps.push(cand);
                    }
                }
            }
            run_start = run_end;
        }
        total_merged += round_merged;
        if round_merged == 0 {
            break;
        }
    }
    total_merged
}

fn build_image_data_callers(func_infos: &[Option<FuncDedupInfo<'_>>], live_funcs: &[bool], data_count: usize) -> Vec<Vec<u32>> {
    let mut callers = vec![Vec::new(); data_count];
    for (func_idx, info) in func_infos.iter().enumerate() {
        if !live_funcs[func_idx] {
            continue;
        }
        let Some(info) = info else { continue };
        if !info.is_image {
            continue;
        }
        for &sym in info.refs {
            if let SymbolRef::Data(d) = sym {
                callers[d.index()].push(func_idx as u32);
            }
        }
    }
    callers
}

fn build_image_func_callers(func_infos: &[Option<FuncDedupInfo<'_>>], live_funcs: &[bool]) -> Vec<Vec<u32>> {
    let mut callers = vec![Vec::new(); func_infos.len()];
    for (func_idx, info) in func_infos.iter().enumerate() {
        if !live_funcs[func_idx] {
            continue;
        }
        let Some(info) = info else { continue };
        if !info.is_image {
            continue;
        }
        for &sym in info.refs {
            if let SymbolRef::Func(f) = sym {
                callers[f.index()].push(func_idx as u32);
            }
        }
    }
    callers
}

fn callers_intersect(a: &[u32], b: &[u32], live_funcs: &[bool], seen: &mut [u32], stamp: &mut u32) -> bool {
    if a.is_empty() || b.is_empty() {
        return false;
    }
    *stamp = stamp.wrapping_add(1);
    if *stamp == 0 {
        seen.fill(0);
        *stamp = 1;
    }
    let cur = *stamp;
    let (small, large) = if a.len() <= b.len() { (a, b) } else { (b, a) };
    for &id in small {
        if live_funcs[id as usize] {
            seen[id as usize] = cur;
        }
    }
    large.iter().any(|&id| live_funcs[id as usize] && seen[id as usize] == cur)
}

fn hash_data_canonical(data: &Data, data_alias: &[DataId]) -> u64 {
    let mut hasher = FxHasher::default();
    match data.init.as_ref() {
        Some(DataInit::Zeros(len)) => {
            hasher.write(&[1]);
            hasher.write(&len.to_le_bytes());
        }
        Some(DataInit::Bytes { bytes, relocs }) => {
            hasher.write(&[2]);
            hasher.write(&(bytes.len() as u64).to_le_bytes());
            hasher.write(bytes);
            hasher.write(&(relocs.len() as u64).to_le_bytes());
            for reloc in relocs {
                hasher.write(&reloc.offset.to_le_bytes());
                hasher.write(&reloc.addend.to_le_bytes());
                match reloc.target {
                    SymbolRef::Func(f) => {
                        hasher.write(&[0]);
                        hasher.write(&f.0.to_le_bytes());
                    }
                    SymbolRef::Data(d) => {
                        let resolved = resolve_data(data_alias, d);
                        hasher.write(&[1]);
                        hasher.write(&resolved.0.to_le_bytes());
                    }
                }
            }
        }
        None => hasher.write(&[0]),
    }
    hasher.finish()
}

fn data_equal_canonical(a: &Data, b: &Data, data_alias: &[DataId]) -> bool {
    match (&a.init, &b.init) {
        (Some(DataInit::Zeros(la)), Some(DataInit::Zeros(lb))) => la == lb,
        (Some(DataInit::Bytes { bytes: ba, relocs: ra }), Some(DataInit::Bytes { bytes: bb, relocs: rb })) => {
            if ba != bb || ra.len() != rb.len() {
                return false;
            }
            for (x, y) in ra.iter().zip(rb) {
                if x.offset != y.offset || x.addend != y.addend {
                    return false;
                }
                let tx = match x.target {
                    SymbolRef::Data(d) => SymbolRef::Data(resolve_data(data_alias, d)),
                    other => other,
                };
                let ty = match y.target {
                    SymbolRef::Data(d) => SymbolRef::Data(resolve_data(data_alias, d)),
                    other => other,
                };
                if tx != ty {
                    return false;
                }
            }
            true
        }
        _ => false,
    }
}

fn dedup_funcs(
    func_infos: &[Option<FuncDedupInfo<'_>>],
    datas: &[Data],
    live_funcs: &mut [bool],
    live_datas: &[bool],
    pinned_funcs: &[bool],
    data_alias: &[DataId],
    func_alias: &mut [FuncId],
) -> u32 {
    let func_count = func_infos.len();
    let mut addr_taken = vec![false; func_count];
    for (idx, pinned) in pinned_funcs.iter().enumerate() {
        if *pinned {
            addr_taken[idx] = true;
        }
    }
    for (idx, info) in func_infos.iter().enumerate() {
        if !live_funcs[idx] {
            continue;
        }
        let Some(info) = info else { continue };
        if info.linkage != Linkage::Local || !info.defined {
            addr_taken[idx] = true;
        }
        for (&sym, &taken) in info.refs.iter().zip(info.addr_taken) {
            if taken && let SymbolRef::Func(f) = sym {
                addr_taken[f.index()] = true;
            }
        }
    }
    for (idx, data) in datas.iter().enumerate() {
        if !live_datas[idx] {
            continue;
        }
        if let Some(DataInit::Bytes { relocs, .. }) = &data.init {
            for reloc in relocs {
                if let SymbolRef::Func(f) = reloc.target {
                    addr_taken[f.index()] = true;
                }
            }
        }
    }

    let mut entries: Vec<(u64, u32)> = Vec::new();
    let mut image_callers: Vec<Vec<u32>> = Vec::new();
    let mut callers_built = false;
    let mut seen_stamp = vec![0u32; func_count];
    let mut stamp = 0u32;
    let mut total_merged = 0u32;

    for _round in 0..FUNC_DEDUP_ROUNDS_MAX {
        entries.clear();
        for (idx, info) in func_infos.iter().enumerate() {
            if !live_funcs[idx] {
                continue;
            }
            let Some(info) = info else { continue };
            if !info.defined {
                continue;
            }
            let hash = hash_func_canonical(FuncId::new(idx), info, data_alias, func_alias);
            entries.push((hash, idx as u32));
        }
        if entries.len() < 2 {
            break;
        }
        entries.sort_unstable();
        let mut round_merged = 0u32;
        let mut run_start = 0usize;
        while run_start < entries.len() {
            let run_hash = entries[run_start].0;
            let mut run_end = run_start + 1;
            while run_end < entries.len() && entries[run_end].0 == run_hash {
                run_end += 1;
            }
            if run_end - run_start >= 2 {
                let mut any_foldable = false;
                for &(_, cand) in &entries[run_start..run_end] {
                    if !addr_taken[cand as usize] {
                        any_foldable = true;
                        break;
                    }
                }
                if any_foldable {
                    if !callers_built {
                        image_callers = build_image_func_callers(func_infos, live_funcs);
                        callers_built = true;
                    }
                    let mut groups: Vec<Vec<u32>> = Vec::new();
                    for &(_, cand) in &entries[run_start..run_end] {
                        let cand_info = func_infos[cand as usize].as_ref().expect("defined");
                        let mut placed = false;
                        for group in &mut groups {
                            let rep = group[0];
                            let rep_info = func_infos[rep as usize].as_ref().expect("defined");
                            if funcs_equal_canonical(FuncId(rep), rep_info, FuncId(cand), cand_info, data_alias, func_alias) {
                                group.push(cand);
                                placed = true;
                                break;
                            }
                        }
                        if !placed {
                            groups.push(vec![cand]);
                        }
                    }
                    for group in groups {
                        if group.len() < 2 {
                            continue;
                        }
                        let mut reps: Vec<u32> = Vec::new();
                        for &member in &group {
                            if addr_taken[member as usize] {
                                reps.push(member);
                            }
                        }
                        for &member in &group {
                            if addr_taken[member as usize] {
                                continue;
                            }
                            let mut folded_into = None;
                            for &rep in &reps {
                                if !callers_intersect(
                                    &image_callers[rep as usize],
                                    &image_callers[member as usize],
                                    live_funcs,
                                    &mut seen_stamp,
                                    &mut stamp,
                                ) {
                                    folded_into = Some(rep);
                                    break;
                                }
                            }
                            if let Some(rep) = folded_into {
                                func_alias[member as usize] = FuncId(rep);
                                live_funcs[member as usize] = false;
                                let moved = std::mem::take(&mut image_callers[member as usize]);
                                image_callers[rep as usize].extend(moved);
                                round_merged += 1;
                            } else {
                                reps.push(member);
                            }
                        }
                    }
                }
            }
            run_start = run_end;
        }
        total_merged += round_merged;
        if round_merged == 0 {
            break;
        }
    }
    total_merged
}

fn hash_func_canonical(self_id: FuncId, info: &FuncDedupInfo<'_>, data_alias: &[DataId], func_alias: &[FuncId]) -> u64 {
    let mut hasher = FxHasher::default();
    hasher.write(&info.body_hash.to_bytes());
    hasher.write(&(info.refs.len() as u64).to_le_bytes());
    for &sym in info.refs {
        let resolved = resolve_sym(data_alias, func_alias, sym);
        match resolved {
            SymbolRef::Func(f) if f == self_id => {
                hasher.write(&[2]);
            }
            SymbolRef::Func(f) => {
                hasher.write(&[0]);
                hasher.write(&f.0.to_le_bytes());
            }
            SymbolRef::Data(d) => {
                hasher.write(&[1]);
                hasher.write(&d.0.to_le_bytes());
            }
        }
    }
    hasher.finish()
}

fn funcs_equal_canonical(
    a_id: FuncId,
    a: &FuncDedupInfo<'_>,
    b_id: FuncId,
    b: &FuncDedupInfo<'_>,
    data_alias: &[DataId],
    func_alias: &[FuncId],
) -> bool {
    if a.body_hash != b.body_hash || a.refs.len() != b.refs.len() {
        return false;
    }
    for (&ra, &rb) in a.refs.iter().zip(b.refs) {
        let sa = resolve_sym(data_alias, func_alias, ra);
        let sb = resolve_sym(data_alias, func_alias, rb);
        let self_a = sa == SymbolRef::Func(a_id);
        let self_b = sb == SymbolRef::Func(b_id);
        if self_a || self_b {
            if !(self_a && self_b) {
                return false;
            }
        } else if sa != sb {
            return false;
        }
    }
    true
}

pub fn rewrite_body_symbols(body: &mut Body, func_alias: &[FuncId], data_alias: &[DataId]) {
    for inst in &mut body.insts {
        match inst {
            InstData::FuncAddr { func } => *func = func_alias[func.index()],
            InstData::DataAddr { data, .. } | InstData::TlsAddr { data } => *data = data_alias[data.index()],
            InstData::Call {
                callee: Callee::Direct(func),
                ..
            }
            | InstData::Invoke {
                callee: Callee::Direct(func),
                ..
            } => *func = func_alias[func.index()],
            _ => {}
        }
    }
}
