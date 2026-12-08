use crate::{DataTable, FxBuild};
use nanorust_fncache::{Key, StreamDigest};
use nanorust_ir::{Body, Callee, Data, DataId, DataInit, FuncId, Function, InstData, Linkage, SymbolRef, Visibility};
use std::hash::{Hash, Hasher};

const ALLOC_NAME_PREFIX: &str = "__nanorust_alloc.";
const RODATA_ROUNDS_MAX: usize = 4;
const FUNC_ROUNDS_MAX: usize = 8;
const OUTER_ROUNDS_MAX: usize = 3;
const NONE_U32: u32 = u32::MAX;

#[derive(Clone, Copy, Default, PartialEq, Eq, Debug)]
pub struct DedupStats {
    pub rodata_merged: u32,
    pub funcs_merged: u32,
}

pub(crate) struct FuncDedupInfo<'a> {
    pub is_image: bool,
    pub body_hash: Key,
    pub refs: &'a [SymbolRef],
    pub addr_taken: &'a [bool],
}

pub(crate) struct DedupResult {
    pub func_alias: Vec<FuncId>,
    pub data_alias: Vec<DataId>,
    pub stats: DedupStats,
}

struct CallerLists {
    head: Vec<u32>,
    tail: Vec<u32>,
    caller: Vec<u32>,
    next: Vec<u32>,
    stamps: Vec<u32>,
    cur_stamp: u32,
}

impl CallerLists {
    fn new(node_count: usize, edge_cap: usize, caller_count: usize) -> CallerLists {
        CallerLists {
            head: vec![NONE_U32; node_count],
            tail: vec![NONE_U32; node_count],
            caller: Vec::with_capacity(edge_cap),
            next: Vec::with_capacity(edge_cap),
            stamps: vec![0; caller_count],
            cur_stamp: 0,
        }
    }

    #[inline(always)]
    fn push(&mut self, node: usize, caller_id: u32) {
        let edge = self.caller.len() as u32;
        self.caller.push(caller_id);
        self.next.push(NONE_U32);
        let t = self.tail[node];
        if t == NONE_U32 {
            self.head[node] = edge;
        } else {
            self.next[t as usize] = edge;
        }
        self.tail[node] = edge;
    }

    #[inline(always)]
    fn is_empty(&self, node: usize) -> bool {
        self.head[node] == NONE_U32
    }

    fn intersects(&mut self, a: usize, b: usize) -> bool {
        if self.head[a] == NONE_U32 || self.head[b] == NONE_U32 {
            return false;
        }
        if self.cur_stamp == u32::MAX {
            self.stamps.fill(0);
            self.cur_stamp = 1;
        } else {
            self.cur_stamp += 1;
        }
        let stamp = self.cur_stamp;
        let mut cur = self.head[a];
        while cur != NONE_U32 {
            self.stamps[self.caller[cur as usize] as usize] = stamp;
            cur = self.next[cur as usize];
        }
        let mut cur = self.head[b];
        while cur != NONE_U32 {
            if self.stamps[self.caller[cur as usize] as usize] == stamp {
                return true;
            }
            cur = self.next[cur as usize];
        }
        false
    }

    #[inline(always)]
    fn splice(&mut self, dst: usize, src: usize) {
        let sh = self.head[src];
        if sh == NONE_U32 {
            return;
        }
        let st = self.tail[src];
        let dt = self.tail[dst];
        if dt == NONE_U32 {
            self.head[dst] = sh;
        } else {
            self.next[dt as usize] = sh;
        }
        self.tail[dst] = st;
        self.head[src] = NONE_U32;
        self.tail[src] = NONE_U32;
    }
}

#[inline(always)]
fn resolve_func(alias: &mut [FuncId], mut id: FuncId) -> FuncId {
    let mut cur = id;
    while alias[cur.index()] != cur {
        cur = alias[cur.index()];
    }
    while alias[id.index()] != cur {
        let next = alias[id.index()];
        alias[id.index()] = cur;
        id = next;
    }
    cur
}

#[inline(always)]
fn resolve_data(alias: &mut [DataId], mut id: DataId) -> DataId {
    let mut cur = id;
    while alias[cur.index()] != cur {
        cur = alias[cur.index()];
    }
    while alias[id.index()] != cur {
        let next = alias[id.index()];
        alias[id.index()] = cur;
        id = next;
    }
    cur
}

#[inline(always)]
fn peek_func(alias: &[FuncId], mut id: FuncId) -> FuncId {
    while alias[id.index()] != id {
        id = alias[id.index()];
    }
    id
}

#[inline(always)]
fn peek_data(alias: &[DataId], mut id: DataId) -> DataId {
    while alias[id.index()] != id {
        id = alias[id.index()];
    }
    id
}

#[inline(always)]
fn resolve_sym(target: SymbolRef, func_alias: &[FuncId], data_alias: &[DataId]) -> SymbolRef {
    match target {
        SymbolRef::Func(f) => SymbolRef::Func(peek_func(func_alias, f)),
        SymbolRef::Data(d) => SymbolRef::Data(peek_data(data_alias, d)),
    }
}

fn is_dedupable_rodata(data: &Data, linkage: Linkage, live: bool, pinned: bool) -> bool {
    if !live || pinned {
        return false;
    }
    if data.mutable || data.tls || data.section.is_some() {
        return false;
    }
    if linkage != Linkage::Local || data.visibility != Visibility::Hidden && data.visibility != Visibility::Default {
        return false;
    }
    if !data.name.starts_with(ALLOC_NAME_PREFIX) {
        return false;
    }
    data.init.is_some()
}

fn hash_data_base(data: &Data, linkage: Linkage) -> (Key, bool) {
    let mut sink = StreamDigest::new();
    sink.u8(linkage as u8);
    sink.u8(data.visibility as u8);
    sink.u32(data.align);
    let mut has_relocs = false;
    match &data.init {
        None => sink.u8(0),
        Some(DataInit::Zeros(len)) => {
            sink.u8(1);
            sink.u64(*len);
        }
        Some(DataInit::Bytes { bytes, relocs }) => {
            sink.u8(2);
            sink.u64(bytes.len() as u64);
            sink.write(bytes);
            sink.u64(relocs.len() as u64);
            has_relocs = !relocs.is_empty();
        }
    }
    (sink.finish_key(), has_relocs)
}

fn hash_data_with_base(base: Key, data: &Data, func_alias: &[FuncId], data_alias: &[DataId]) -> Key {
    let Some(DataInit::Bytes { relocs, .. }) = &data.init else {
        return base;
    };
    if relocs.is_empty() {
        return base;
    }
    let mut sink = StreamDigest::new();
    sink.write(&base.to_bytes());
    for reloc in relocs {
        sink.u32(reloc.offset);
        sink.u64(reloc.addend as u64);
        match resolve_sym(reloc.target, func_alias, data_alias) {
            SymbolRef::Func(f) => {
                sink.u8(0);
                sink.u32(f.0);
            }
            SymbolRef::Data(d) => {
                sink.u8(1);
                sink.u32(d.0);
            }
        }
    }
    sink.finish_key()
}

fn data_equal_canonical(a: &Data, a_linkage: Linkage, b: &Data, b_linkage: Linkage, func_alias: &[FuncId], data_alias: &[DataId]) -> bool {
    if a_linkage != b_linkage || a.visibility != b.visibility || a.align != b.align {
        return false;
    }
    match (&a.init, &b.init) {
        (Some(DataInit::Zeros(la)), Some(DataInit::Zeros(lb))) => la == lb,
        (Some(DataInit::Bytes { bytes: ba, relocs: ra }), Some(DataInit::Bytes { bytes: bb, relocs: rb })) => {
            if ba != bb || ra.len() != rb.len() {
                return false;
            }
            for (x, y) in ra.iter().zip(rb.iter()) {
                if x.offset != y.offset || x.addend != y.addend {
                    return false;
                }
                if resolve_sym(x.target, func_alias, data_alias) != resolve_sym(y.target, func_alias, data_alias) {
                    return false;
                }
            }
            true
        }
        _ => false,
    }
}

fn build_data_image_callers(func_infos: &[Option<FuncDedupInfo<'_>>], live_funcs: &[bool], data_count: usize) -> CallerLists {
    let mut edge_count = 0usize;
    for (idx, info) in func_infos.iter().enumerate() {
        if !live_funcs[idx] {
            continue;
        }
        if let Some(info) = info
            && info.is_image
        {
            for sym in info.refs {
                if matches!(sym, SymbolRef::Data(_)) {
                    edge_count += 1;
                }
            }
        }
    }
    let mut callers = CallerLists::new(data_count, edge_count, func_infos.len());
    for (idx, info) in func_infos.iter().enumerate() {
        if !live_funcs[idx] {
            continue;
        }
        if let Some(info) = info
            && info.is_image
        {
            for &sym in info.refs {
                if let SymbolRef::Data(d) = sym {
                    callers.push(d.index(), idx as u32);
                }
            }
        }
    }
    callers
}

fn build_func_image_callers(func_infos: &[Option<FuncDedupInfo<'_>>], live_funcs: &[bool]) -> CallerLists {
    let mut edge_count = 0usize;
    for (idx, info) in func_infos.iter().enumerate() {
        if !live_funcs[idx] {
            continue;
        }
        if let Some(info) = info
            && info.is_image
        {
            for sym in info.refs {
                if matches!(sym, SymbolRef::Func(_)) {
                    edge_count += 1;
                }
            }
        }
    }
    let mut callers = CallerLists::new(func_infos.len(), edge_count, func_infos.len());
    for (idx, info) in func_infos.iter().enumerate() {
        if !live_funcs[idx] {
            continue;
        }
        if let Some(info) = info
            && info.is_image
        {
            for &sym in info.refs {
                if let SymbolRef::Func(f) = sym {
                    callers.push(f.index(), idx as u32);
                }
            }
        }
    }
    callers
}

#[allow(clippy::too_many_arguments)]
fn dedup_rodata(
    datas: &DataTable<'_>,
    base_hashes: &[Option<(Key, bool)>],
    only_relocs: bool,
    live_datas: &mut [bool],
    pinned_datas: &[bool],
    func_alias: &[FuncId],
    data_alias: &mut [DataId],
    image_callers: &mut CallerLists,
    entries: &mut Vec<(Key, u32)>,
    reps: &mut Vec<u32>,
) -> u32 {
    let mut total_merged = 0u32;
    for round in 0..RODATA_ROUNDS_MAX {
        let skip_plain = only_relocs || round > 0;
        entries.clear();
        for idx in 0..datas.len() {
            if !live_datas[idx] || pinned_datas[idx] {
                continue;
            }
            let Some((base, has_relocs)) = base_hashes[idx] else {
                continue;
            };
            if skip_plain && !has_relocs {
                continue;
            }
            let key = if has_relocs {
                hash_data_with_base(base, datas.get(idx), func_alias, data_alias)
            } else {
                base
            };
            entries.push((key, idx as u32));
        }
        if entries.len() < 2 {
            break;
        }
        entries.sort_unstable_by_key(|&(k, idx)| (k, idx));
        let mut round_merged = 0u32;
        let mut run_start = 0usize;
        while run_start < entries.len() {
            let key = entries[run_start].0;
            let mut run_end = run_start + 1;
            while run_end < entries.len() && entries[run_end].0 == key {
                run_end += 1;
            }
            if run_end - run_start > 1 {
                reps.clear();
                for &(_, cand_u32) in &entries[run_start..run_end] {
                    let cand = cand_u32 as usize;
                    let mut merged_into = None;
                    for &rep_u32 in reps.iter() {
                        let rep = rep_u32 as usize;
                        if data_equal_canonical(
                            datas.get(rep),
                            datas.linkage(rep),
                            datas.get(cand),
                            datas.linkage(cand),
                            func_alias,
                            data_alias,
                        ) && !image_callers.intersects(rep, cand)
                        {
                            merged_into = Some(rep);
                            break;
                        }
                    }
                    if let Some(rep) = merged_into {
                        data_alias[cand] = DataId(rep as u32);
                        live_datas[cand] = false;
                        image_callers.splice(rep, cand);
                        round_merged += 1;
                    } else {
                        reps.push(cand as u32);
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
    for idx in 0..data_alias.len() {
        let _ = resolve_data(data_alias, DataId(idx as u32));
    }
    total_merged
}

fn compute_func_addr_taken(
    funcs_len: usize,
    datas: &DataTable<'_>,
    live_datas: &[bool],
    func_infos: &[Option<FuncDedupInfo<'_>>],
    live_funcs: &[bool],
) -> Vec<bool> {
    let mut addr_taken = vec![false; funcs_len];
    for (idx, info) in func_infos.iter().enumerate() {
        if !live_funcs[idx] {
            continue;
        }
        if let Some(info) = info {
            for (&sym, &taken) in info.refs.iter().zip(info.addr_taken.iter()) {
                if taken && let SymbolRef::Func(f) = sym {
                    addr_taken[f.index()] = true;
                }
            }
        }
    }
    for (idx, &live) in live_datas.iter().enumerate().take(datas.len()) {
        if !live {
            continue;
        }
        if let Some(DataInit::Bytes { relocs, .. }) = &datas.get(idx).init {
            for reloc in relocs {
                if let SymbolRef::Func(f) = reloc.target {
                    addr_taken[f.index()] = true;
                }
            }
        }
    }
    addr_taken
}

fn hash_func_canonical(self_idx: u32, func: &Function, info: &FuncDedupInfo<'_>, func_alias: &[FuncId], data_alias: &[DataId]) -> Key {
    let mut sink = StreamDigest::new();
    sink.write(&info.body_hash.to_bytes());
    sink.u8(func.linkage as u8);
    sink.u8(func.visibility as u8);
    sink.u64(func.target_features);
    sink.u8(u8::from(func.cold));
    func.sig.hash(&mut sink);
    sink.u64(info.refs.len() as u64);
    for (&sym, &taken) in info.refs.iter().zip(info.addr_taken.iter()) {
        sink.u8(u8::from(taken));
        match resolve_sym(sym, func_alias, data_alias) {
            SymbolRef::Func(f) if f.0 == self_idx => {
                sink.u8(2);
            }
            SymbolRef::Func(f) => {
                sink.u8(0);
                sink.u32(f.0);
            }
            SymbolRef::Data(d) => {
                sink.u8(1);
                sink.u32(d.0);
            }
        }
    }
    sink.finish_key()
}

#[allow(clippy::too_many_arguments)]
fn funcs_equal_canonical(
    a_self: u32,
    a_fn: &Function,
    a_info: &FuncDedupInfo<'_>,
    b_self: u32,
    b_fn: &Function,
    b_info: &FuncDedupInfo<'_>,
    func_alias: &[FuncId],
    data_alias: &[DataId],
) -> bool {
    if a_info.body_hash != b_info.body_hash {
        return false;
    }
    if a_fn.linkage != b_fn.linkage
        || a_fn.visibility != b_fn.visibility
        || a_fn.target_features != b_fn.target_features
        || a_fn.cold != b_fn.cold
        || a_fn.sig != b_fn.sig
    {
        return false;
    }
    if a_info.refs.len() != b_info.refs.len() {
        return false;
    }
    for i in 0..a_info.refs.len() {
        if a_info.addr_taken[i] != b_info.addr_taken[i] {
            return false;
        }
        let ra = resolve_sym(a_info.refs[i], func_alias, data_alias);
        let rb = resolve_sym(b_info.refs[i], func_alias, data_alias);
        match (ra, rb) {
            (SymbolRef::Func(fa), SymbolRef::Func(fb)) => {
                let a_is_self = fa.0 == a_self;
                let b_is_self = fb.0 == b_self;
                if a_is_self != b_is_self || (!a_is_self && fa != fb) {
                    return false;
                }
            }
            _ if ra != rb => return false,
            _ => {}
        }
    }
    true
}

#[allow(clippy::too_many_arguments)]
fn dedup_funcs(
    funcs: &[Function],
    func_infos: &[Option<FuncDedupInfo<'_>>],
    live_funcs: &mut [bool],
    pinned_funcs: &[bool],
    addr_taken: &[bool],
    func_alias: &mut [FuncId],
    data_alias: &[DataId],
    image_callers: &mut CallerLists,
    entries: &mut Vec<(Key, u32)>,
    reps: &mut Vec<u32>,
    bucket: &mut Vec<u32>,
) -> u32 {
    let mut total_merged = 0u32;
    for _ in 0..FUNC_ROUNDS_MAX {
        entries.clear();
        for (idx, info) in func_infos.iter().enumerate() {
            if !live_funcs[idx] || pinned_funcs[idx] {
                continue;
            }
            if funcs[idx].linkage != Linkage::Local {
                continue;
            }
            let Some(info) = info.as_ref() else {
                continue;
            };
            let key = hash_func_canonical(idx as u32, &funcs[idx], info, func_alias, data_alias);
            entries.push((key, idx as u32));
        }
        if entries.len() < 2 {
            break;
        }
        entries.sort_unstable_by_key(|&(k, idx)| (k, idx));
        let mut round_merged = 0u32;
        let mut run_start = 0usize;
        while run_start < entries.len() {
            let key = entries[run_start].0;
            let mut run_end = run_start + 1;
            while run_end < entries.len() && entries[run_end].0 == key {
                run_end += 1;
            }
            if run_end - run_start > 1 {
                bucket.clear();
                for &(_, idx) in &entries[run_start..run_end] {
                    bucket.push(idx);
                }
                bucket.sort_unstable_by_key(|&idx| {
                    let i = idx as usize;
                    let is_img = func_infos[i].as_ref().is_some_and(|info| info.is_image);
                    (!addr_taken[i], !is_img, idx)
                });
                reps.clear();
                for &cand_u32 in bucket.iter() {
                    let cand = cand_u32 as usize;
                    let cand_info = func_infos[cand].as_ref().expect("dedup candidate has info");
                    if addr_taken[cand] {
                        reps.push(cand_u32);
                        continue;
                    }
                    let mut merged_into = None;
                    for &rep_u32 in reps.iter() {
                        let rep = rep_u32 as usize;
                        let rep_info = func_infos[rep].as_ref().expect("dedup rep has info");
                        if !funcs_equal_canonical(
                            rep_u32,
                            &funcs[rep],
                            rep_info,
                            cand_u32,
                            &funcs[cand],
                            cand_info,
                            func_alias,
                            data_alias,
                        ) {
                            continue;
                        }
                        if image_callers.intersects(rep, cand) {
                            continue;
                        }
                        if !image_callers.is_empty(cand) && !image_callers.is_empty(rep) && rep_info.is_image != cand_info.is_image {
                            continue;
                        }
                        merged_into = Some(rep);
                        break;
                    }
                    if let Some(rep) = merged_into {
                        func_alias[cand] = FuncId(rep as u32);
                        live_funcs[cand] = false;
                        image_callers.splice(rep, cand);
                        round_merged += 1;
                    } else {
                        reps.push(cand_u32);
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
    for idx in 0..func_alias.len() {
        let _ = resolve_func(func_alias, FuncId(idx as u32));
    }
    total_merged
}

pub(crate) fn rewrite_body_symbols(body: &mut Body, func_alias: &[FuncId], data_alias: &[DataId]) {
    for &block in &body.layout {
        for &inst in &body.blocks[block.index()].insts {
            match &mut body.insts[inst.index()] {
                InstData::FuncAddr { func } => *func = peek_func(func_alias, *func),
                InstData::DataAddr { data, .. } | InstData::TlsAddr { data } => *data = peek_data(data_alias, *data),
                InstData::Call {
                    callee: Callee::Direct(func),
                    ..
                }
                | InstData::Invoke {
                    callee: Callee::Direct(func),
                    ..
                } => *func = peek_func(func_alias, *func),
                _ => {}
            }
        }
    }
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn deduplicate(
    funcs: &[Function],
    datas: &DataTable<'_>,
    func_infos: &[Option<FuncDedupInfo<'_>>],
    live_funcs: &mut [bool],
    pinned_funcs: &[bool],
    live_datas: &mut [bool],
    pinned_datas: &[bool],
) -> DedupResult {
    let mut func_alias: Vec<FuncId> = (0..funcs.len()).map(|i| FuncId(i as u32)).collect();
    let mut data_alias: Vec<DataId> = (0..datas.len()).map(|i| DataId(i as u32)).collect();
    let mut stats = DedupStats::default();

    let mut data_callers = build_data_image_callers(func_infos, live_funcs, datas.len());
    let mut func_callers = build_func_image_callers(func_infos, live_funcs);
    let addr_taken = compute_func_addr_taken(funcs.len(), datas, live_datas, func_infos, live_funcs);

    let data_base_hashes: Vec<Option<(Key, bool)>> = (0..datas.len())
        .map(|idx| {
            let data = datas.get(idx);
            let linkage = datas.linkage(idx);
            if is_dedupable_rodata(data, linkage, live_datas[idx], pinned_datas[idx]) {
                Some(hash_data_base(data, linkage))
            } else {
                None
            }
        })
        .collect();

    let mut entries: Vec<(Key, u32)> = Vec::new();
    let mut reps: Vec<u32> = Vec::new();
    let mut bucket: Vec<u32> = Vec::new();

    for outer in 0..OUTER_ROUNDS_MAX {
        let r = dedup_rodata(
            datas,
            &data_base_hashes,
            outer > 0,
            live_datas,
            pinned_datas,
            &func_alias,
            &mut data_alias,
            &mut data_callers,
            &mut entries,
            &mut reps,
        );
        let f = dedup_funcs(
            funcs,
            func_infos,
            live_funcs,
            pinned_funcs,
            &addr_taken,
            &mut func_alias,
            &data_alias,
            &mut func_callers,
            &mut entries,
            &mut reps,
            &mut bucket,
        );
        stats.rodata_merged += r;
        stats.funcs_merged += f;
        if r == 0 && f == 0 {
            break;
        }
    }

    let _ = FxBuild;
    DedupResult {
        func_alias,
        data_alias,
        stats,
    }
}
