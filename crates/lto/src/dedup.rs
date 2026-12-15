use crate::{DataTable, FxBuild};
use nanorust_fncache::{Key, StreamDigest};
use nanorust_ir::{
    Body, Callee, Data, DataId, DataInit, FuncId, Function, FunctionBuilder, InstData, Linkage, ParamKind, Signature, SymbolRef, Type,
    Value, Visibility,
};
use std::hash::{Hash, Hasher};

const ALLOC_NAME_PREFIX: &str = "__nanorust_alloc.";
const RODATA_ROUNDS_MAX: usize = 4;
const FUNC_ROUNDS_MAX: usize = 8;
const OUTER_ROUNDS_MAX: usize = 3;
const STUB_MIN_INSTS: u16 = 6;
const NONE_U32: u32 = u32::MAX;

#[derive(Clone, Copy, Default, PartialEq, Eq, Debug)]
pub struct DedupStats {
    pub rodata_merged: u32,
    pub funcs_merged: u32,
}

pub(crate) struct FuncDedupInfo<'a> {
    pub is_image: bool,
    pub body_insts: u16,
    pub body_hash: Key,
    pub refs: &'a [SymbolRef],
    pub addr_taken: &'a [bool],
}

pub(crate) struct DedupResult {
    pub func_alias: Vec<FuncId>,
    pub data_alias: Vec<DataId>,
    pub stub_target: Vec<Option<FuncId>>,
    pub stats: DedupStats,
}

type DedupBufs = (Vec<(Key, u32)>, Vec<u32>, Vec<u32>);
thread_local! {
    static STUB_SCRATCH: std::cell::RefCell<(Vec<Value>, Vec<Type>, Vec<Value>)> =
        const { std::cell::RefCell::new((Vec::new(), Vec::new(), Vec::new())) };
    static DEDUP_SCRATCH: std::cell::RefCell<DedupBufs> =
        const { std::cell::RefCell::new((Vec::new(), Vec::new(), Vec::new())) };
}

pub(crate) fn build_tail_call_stub(sig: &Signature, target: FuncId) -> Body {
    STUB_SCRATCH.with(|cell| {
        let mut guard = cell.borrow_mut();
        let (params, ret_types, results) = &mut *guard;
        let mut builder = FunctionBuilder::new(sig);
        let entry = builder.entry_block();
        params.clear();
        params.extend_from_slice(builder.block_params(entry));
        ret_types.clear();
        ret_types.extend(sig.returns.iter().map(|r| r.ty));
        builder.call_with_into(Callee::Direct(target), params, ret_types, results);
        builder.ret(results);
        builder.finish()
    })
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

#[inline]
fn is_rodata_participant(data: &Data, linkage: Linkage, live: bool) -> bool {
    if !live || data.mutable || data.tls || data.section.is_some() || data.init.is_none() {
        return false;
    }
    matches!(linkage, Linkage::Local | Linkage::Export)
}

#[inline]
fn can_eliminate_rodata(data: &Data, linkage: Linkage, pinned: bool) -> bool {
    !pinned && linkage == Linkage::Local && data.name.starts_with(ALLOC_NAME_PREFIX)
}

#[inline]
fn is_func_participant(func: &Function, live: bool) -> bool {
    if !live {
        return false;
    }
    matches!(func.linkage, Linkage::Local | Linkage::Export)
}

#[inline]
fn can_eliminate_func(func: &Function, pinned: bool, addr_taken: bool) -> bool {
    !pinned && !addr_taken && func.linkage == Linkage::Local
}

#[inline]
fn is_all_zeros(bytes: &[u8]) -> bool {
    let (chunks, rest) = bytes.as_chunks::<8>();
    chunks.iter().all(|c| *c == [0u8; 8]) && rest.iter().all(|&b| b == 0)
}

fn hash_data_base(data: &Data) -> (Key, bool) {
    let mut sink = StreamDigest::new();
    sink.push_u64(u64::from(data.align));
    let mut has_relocs = false;
    match &data.init {
        None => sink.push_u64(0),
        Some(DataInit::Zeros(len)) => {
            sink.push_u64(1);
            sink.push_u64(*len);
        }
        Some(DataInit::Alias(target)) => {
            sink.push_u64(3);
            sink.push_u64(u64::from(target.0));
        }
        Some(DataInit::Bytes { bytes, relocs }) => {
            if relocs.is_empty() && is_all_zeros(bytes) {
                sink.push_u64(1);
                sink.push_u64(bytes.len() as u64);
            } else {
                sink.push_u64(2 | ((relocs.len() as u64) << 8));
                sink.push_u64(bytes.len() as u64);
                sink.write(bytes);
                has_relocs = !relocs.is_empty();
            }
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
    sink.push_u64(base.0[0]);
    sink.push_u64(base.0[1]);
    for reloc in relocs {
        let (tag, id) = match resolve_sym(reloc.target, func_alias, data_alias) {
            SymbolRef::Func(f) => (0u64, f.0),
            SymbolRef::Data(d) => (1u64, d.0),
        };
        sink.push_u64(u64::from(reloc.offset) | (tag << 32) | (u64::from(id) << 33));
        sink.push_u64(reloc.addend as u64);
    }
    sink.finish_key()
}

fn data_equal_canonical(a: &Data, b: &Data, func_alias: &[FuncId], data_alias: &[DataId]) -> bool {
    if a.align != b.align {
        return false;
    }
    match (&a.init, &b.init) {
        (Some(DataInit::Zeros(la)), Some(DataInit::Zeros(lb))) => la == lb,
        (Some(DataInit::Zeros(la)), Some(DataInit::Bytes { bytes: bb, relocs: rb }))
        | (Some(DataInit::Bytes { bytes: bb, relocs: rb }), Some(DataInit::Zeros(la))) => {
            rb.is_empty() && *la == bb.len() as u64 && is_all_zeros(bb)
        }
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

fn build_image_callers(func_infos: &[Option<FuncDedupInfo<'_>>], live_funcs: &[bool], data_count: usize) -> (CallerLists, CallerLists) {
    let mut data_edges = 0usize;
    let mut func_edges = 0usize;
    for (idx, info) in func_infos.iter().enumerate() {
        if !live_funcs[idx] {
            continue;
        }
        if let Some(info) = info
            && info.is_image
        {
            for sym in info.refs {
                match sym {
                    SymbolRef::Data(_) => data_edges += 1,
                    SymbolRef::Func(_) => func_edges += 1,
                }
            }
        }
    }
    let mut data_callers = CallerLists::new(data_count, data_edges, func_infos.len());
    let mut func_callers = CallerLists::new(func_infos.len(), func_edges, func_infos.len());
    for (idx, info) in func_infos.iter().enumerate() {
        if !live_funcs[idx] {
            continue;
        }
        if let Some(info) = info
            && info.is_image
        {
            for &sym in info.refs {
                match sym {
                    SymbolRef::Data(d) => data_callers.push(d.index(), idx as u32),
                    SymbolRef::Func(f) => func_callers.push(f.index(), idx as u32),
                }
            }
        }
    }
    (data_callers, func_callers)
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
    bucket: &mut Vec<u32>,
) -> u32 {
    let mut total_merged = 0u32;
    for round in 0..RODATA_ROUNDS_MAX {
        let skip_plain = only_relocs || round > 0;
        entries.clear();
        for idx in 0..datas.len() {
            if !live_datas[idx] {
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
                bucket.clear();
                for &(_, idx) in &entries[run_start..run_end] {
                    bucket.push(idx);
                }
                bucket.sort_unstable_by_key(|&idx| {
                    let i = idx as usize;
                    let keep_alive = !can_eliminate_rodata(datas.get(i), datas.linkage(i), pinned_datas[i]);
                    (!keep_alive, idx)
                });
                reps.clear();
                for &cand_u32 in bucket.iter() {
                    let cand = cand_u32 as usize;
                    if !can_eliminate_rodata(datas.get(cand), datas.linkage(cand), pinned_datas[cand]) {
                        reps.push(cand_u32);
                        continue;
                    }
                    let mut merged_into = None;
                    for &rep_u32 in reps.iter() {
                        let rep = rep_u32 as usize;
                        let rep_local = datas.linkage(rep) == Linkage::Local || datas.get(rep).visibility == Visibility::Hidden;
                        let cand_local = datas.linkage(cand) == Linkage::Local || datas.get(cand).visibility == Visibility::Hidden;
                        if (!image_callers.is_empty(cand) && rep_local != cand_local) || image_callers.intersects(rep, cand) {
                            continue;
                        }
                        if data_equal_canonical(datas.get(rep), datas.get(cand), func_alias, data_alias) {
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

fn hash_func_base(func: &Function, info: &FuncDedupInfo<'_>) -> (Key, bool) {
    let mut sink = StreamDigest::new();
    sink.push_u64(info.body_hash.0[0]);
    sink.push_u64(info.body_hash.0[1]);
    sink.push_u64(func.target_features);
    sink.push_u64(u64::from(func.cold) | ((info.refs.len() as u64) << 8));
    func.sig.hash(&mut sink);
    (sink.finish_key(), !info.refs.is_empty())
}

fn hash_func_with_base(base: Key, self_idx: u32, info: &FuncDedupInfo<'_>, func_alias: &[FuncId], data_alias: &[DataId]) -> Key {
    if info.refs.is_empty() {
        return base;
    }
    let mut sink = StreamDigest::new();
    sink.push_u64(base.0[0]);
    sink.push_u64(base.0[1]);
    for (&sym, &taken) in info.refs.iter().zip(info.addr_taken.iter()) {
        let t = u64::from(taken);
        match resolve_sym(sym, func_alias, data_alias) {
            SymbolRef::Func(f) if f.0 == self_idx => {
                sink.push_u64(t | (2 << 1));
            }
            SymbolRef::Func(f) => {
                sink.push_u64(t | (u64::from(f.0) << 32));
            }
            SymbolRef::Data(d) => {
                sink.push_u64(t | (1 << 1) | (u64::from(d.0) << 32));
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
    if a_fn.target_features != b_fn.target_features || a_fn.cold != b_fn.cold || a_fn.sig != b_fn.sig {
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
                if a_is_self != b_is_self || (a_is_self && a_info.addr_taken[i]) || (!a_is_self && fa != fb) {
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
    base_hashes: &[Option<(Key, bool)>],
    only_refs: bool,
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
    for round in 0..FUNC_ROUNDS_MAX {
        let skip_plain = only_refs || round > 0;
        entries.clear();
        for (idx, info) in func_infos.iter().enumerate() {
            if !live_funcs[idx] {
                continue;
            }
            let Some((base, has_refs)) = base_hashes[idx] else {
                continue;
            };
            if skip_plain && !has_refs {
                continue;
            }
            let Some(info) = info.as_ref() else {
                continue;
            };
            let key = if has_refs {
                hash_func_with_base(base, idx as u32, info, func_alias, data_alias)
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
                bucket.clear();
                for &(_, idx) in &entries[run_start..run_end] {
                    bucket.push(idx);
                }
                bucket.sort_unstable_by_key(|&idx| {
                    let i = idx as usize;
                    let keep_alive = !can_eliminate_func(&funcs[i], pinned_funcs[i], addr_taken[i]);
                    let is_img = func_infos[i].as_ref().is_some_and(|info| info.is_image);
                    (!keep_alive, !is_img, idx)
                });
                reps.clear();
                for &cand_u32 in bucket.iter() {
                    let cand = cand_u32 as usize;
                    let cand_info = func_infos[cand].as_ref().expect("dedup candidate has info");
                    if !can_eliminate_func(&funcs[cand], pinned_funcs[cand], addr_taken[cand]) {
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
                        let rep_local = funcs[rep].linkage == Linkage::Local || funcs[rep].visibility == Visibility::Hidden;
                        let cand_local = funcs[cand].linkage == Linkage::Local || funcs[cand].visibility == Visibility::Hidden;
                        if !image_callers.is_empty(cand) && rep_local != cand_local {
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
        for &inst in &body.blocks[block].insts {
            match &mut body.insts[inst] {
                InstData::FuncAddr { func } => *func = peek_func(func_alias, *func),
                InstData::DataAddr { data, .. } | InstData::TlsAddr { data } => *data = peek_data(data_alias, *data),
                InstData::Call {
                    callee: Callee::Direct(func),
                    ..
                }
                | InstData::TailCall {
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

    let (mut data_callers, mut func_callers) = build_image_callers(func_infos, live_funcs, datas.len());
    let addr_taken = compute_func_addr_taken(funcs.len(), datas, live_datas, func_infos, live_funcs);

    let data_base_hashes: Vec<Option<(Key, bool)>> = (0..datas.len())
        .map(|idx| {
            let data = datas.get(idx);
            let linkage = datas.linkage(idx);
            if is_rodata_participant(data, linkage, live_datas[idx]) {
                Some(hash_data_base(data))
            } else {
                None
            }
        })
        .collect();

    let func_base_hashes: Vec<Option<(Key, bool)>> = func_infos
        .iter()
        .enumerate()
        .map(|(idx, info)| {
            if !is_func_participant(&funcs[idx], live_funcs[idx]) {
                return None;
            }
            info.as_ref().map(|info| hash_func_base(&funcs[idx], info))
        })
        .collect();

    let (mut entries, mut reps, mut bucket) = DEDUP_SCRATCH.with(|cell| {
        let mut guard = cell.borrow_mut();
        guard.0.clear();
        guard.1.clear();
        guard.2.clear();
        (
            std::mem::take(&mut guard.0),
            std::mem::take(&mut guard.1),
            std::mem::take(&mut guard.2),
        )
    });
    entries.reserve(funcs.len().max(datas.len()));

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
            &mut bucket,
        );
        let f = dedup_funcs(
            funcs,
            func_infos,
            &func_base_hashes,
            outer > 0,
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

    let (stub_target, funcs_stubbed) = stub_duplicate_funcs(
        funcs,
        func_infos,
        &func_base_hashes,
        live_funcs,
        &func_alias,
        &data_alias,
        &mut entries,
        &mut reps,
        &mut bucket,
    );
    stats.funcs_merged += funcs_stubbed;

    let _ = FxBuild;
    DEDUP_SCRATCH.with(|cell| {
        let mut guard = cell.borrow_mut();
        entries.clear();
        reps.clear();
        bucket.clear();
        guard.0 = entries;
        guard.1 = reps;
        guard.2 = bucket;
    });
    DedupResult {
        func_alias,
        data_alias,
        stub_target,
        stats,
    }
}

fn can_stub_func(func: &Function, info: &FuncDedupInfo<'_>) -> bool {
    let min_insts = if func.cold { STUB_MIN_INSTS } else { STUB_MIN_INSTS * 2 };
    if info.body_insts < min_insts
        || func.sig.variadic.is_some()
        || func.sig.call_conv != nanorust_ir::CallConv::C
        || func.sig.returns.len() > 2
        || func
            .sig
            .returns
            .iter()
            .any(|r| matches!(r.kind, ParamKind::ByVal { .. } | ParamKind::Sret))
    {
        return false;
    }
    let mut gpr = 0usize;
    let mut fp = 0usize;
    for p in &func.sig.params {
        if matches!(p.kind, ParamKind::ByVal { .. } | ParamKind::Sret) {
            return false;
        }
        match p.ty {
            nanorust_ir::Type::F32 | nanorust_ir::Type::F64 | nanorust_ir::Type::V128 => fp += 1,
            nanorust_ir::Type::I128 => gpr += 2,
            _ => gpr += 1,
        }
    }
    gpr <= 6 && fp <= 8
}

#[allow(clippy::too_many_arguments)]
fn stub_duplicate_funcs(
    funcs: &[Function],
    func_infos: &[Option<FuncDedupInfo<'_>>],
    base_hashes: &[Option<(Key, bool)>],
    live_funcs: &[bool],
    func_alias: &[FuncId],
    data_alias: &[DataId],
    entries: &mut Vec<(Key, u32)>,
    reps: &mut Vec<u32>,
    bucket: &mut Vec<u32>,
) -> (Vec<Option<FuncId>>, u32) {
    let mut stub_target = vec![None; funcs.len()];
    entries.clear();
    for idx in 0..funcs.len() {
        if !live_funcs[idx] {
            continue;
        }
        let Some((base, has_refs)) = base_hashes[idx] else {
            continue;
        };
        let Some(info) = func_infos[idx].as_ref() else {
            continue;
        };
        if !can_stub_func(&funcs[idx], info) {
            continue;
        }
        let hash = if has_refs {
            hash_func_with_base(base, idx as u32, info, func_alias, data_alias)
        } else {
            base
        };
        entries.push((hash, idx as u32));
    }
    if entries.len() < 2 {
        return (stub_target, 0);
    }
    entries.sort_unstable_by_key(|&(h, _)| h);

    let mut stubbed = 0u32;
    let mut i = 0;
    while i < entries.len() {
        let h = entries[i].0;
        let mut j = i + 1;
        while j < entries.len() && entries[j].0 == h {
            j += 1;
        }
        if j - i >= 2 {
            bucket.clear();
            for &(_, idx) in &entries[i..j] {
                bucket.push(idx);
            }
            bucket.sort_unstable();
            reps.clear();
            for &cand_u32 in bucket.iter() {
                let cand = cand_u32 as usize;
                let cand_info = func_infos[cand].as_ref().expect("bucket func has info");
                let mut matched_rep = None;
                for &rep_u32 in reps.iter() {
                    let rep = rep_u32 as usize;
                    if funcs[rep].linkage == Linkage::Weak {
                        continue;
                    }
                    let rep_info = func_infos[rep].as_ref().expect("rep func has info");
                    if funcs_equal_canonical(
                        rep_u32,
                        &funcs[rep],
                        rep_info,
                        cand_u32,
                        &funcs[cand],
                        cand_info,
                        func_alias,
                        data_alias,
                    ) {
                        matched_rep = Some(rep);
                        break;
                    }
                }
                if let Some(rep) = matched_rep {
                    stub_target[cand] = Some(FuncId(rep as u32));
                    stubbed += 1;
                } else {
                    reps.push(cand_u32);
                }
            }
        }
        i = j;
    }
    (stub_target, stubbed)
}
