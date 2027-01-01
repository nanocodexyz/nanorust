use crate::check::{Adj, Coerce, IterChain, IterStage, Local, Res, Typeck};
use crate::collect::Items;
use crate::deps::DynPred;
use crate::ty::{K, Ty};
use crate::world::{CaptureMode, ClosureCapture, ClosureInfo, ClosureKind, ConstVal, DefKind, NONE, StdInitKind, World};
use nanorust_ir::FastMap;
use nanorust_syntax::T;
use std::collections::BTreeMap;

pub const VERDICT_CACHE_MAGIC: [u8; 8] = *b"NRVRDC01";
pub const VERDICT_CACHE_VERSION: u32 = 1;
const MAX_HASH_DEPTH: u32 = 32;
const MAX_DECODE_ITEMS: usize = 1 << 22;

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug, Default)]
pub struct ReadDigest(pub u128);

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ReadDep {
    pub hash: Option<u128>,
    pub path: String,
    pub digest: u128,
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct CachedDef {
    hash: Option<u128>,
    path: String,
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum CachedTyNode {
    Simple {
        kind: u8,
        a: u32,
        b: u32,
        args: Vec<u32>,
    },
    WithInner {
        kind: u8,
        inner: u32,
        b: u32,
    },
    ArrayConst {
        elem: u32,
        len: u32,
    },
    WithDef {
        kind: u8,
        def_idx: u32,
        b: u32,
        args: Vec<u32>,
    },
    Closure {
        rel_id: u32,
        args: Vec<u32>,
    },
    Dyn {
        preds: Vec<(u8, u128, Vec<u32>, Option<u32>)>,
    },
    ConstInt {
        value: u128,
    },
    ConstExpr {
        op: u32,
        extra: u32,
        def_idx: u32,
        sym: String,
        args: Vec<u32>,
    },
}

#[derive(Clone, Debug)]
enum CachedRes {
    None,
    Local(u32),
    Def(u32),
    Field(u32),
    Builtin,
    PrimConst(u8, u32),
    PrimBytes(u8),
    Mac(u8),
    Combinator(u8),
    FnPtr,
    Closure(u32),
    FnTraitCall,
    BodyConst(u32),
    AsChunks(u32, bool),
    SliceTryInto(u32),
    SliceEq(bool),
    ArrayMap(u32),
    ConstParam(u32),
    MacroIndex(u32, u32),
    Await,
}

#[derive(Clone, Debug)]
enum CachedCoerce {
    None,
    NeverToAny,
    Unsize,
    UnsizeDyn(u32),
    MutToConst,
    RefToPtr,
    ClosureToFnPtr,
    FnItemToFnPtr,
}

#[derive(Clone, Debug)]
struct CachedAdj {
    derefs: u8,
    autoref: u8,
    coerce: CachedCoerce,
    overloaded: u8,
}

#[derive(Clone, Debug)]
struct CachedLocal {
    name_sym: u32,
    ty: u32,
    mutable: bool,
    by_ref: u8,
    rel_node: u32,
}

#[derive(Clone, Debug)]
enum CachedIterStage {
    Filter(u32),
    Map(u32, u32),
    FilterMap(u32, u32, u32),
    TakeWhile(u32),
    SkipWhile(u32),
    Inspect(u32),
    Enumerate,
    Take(u32),
    Skip(u32),
    Copied(u32),
    Cloned(u32, u32),
}

#[derive(Clone, Debug)]
struct CachedIterChain {
    rel_key: u32,
    rel_base: u32,
    base_iter_ty: u32,
    base_item_ty: u32,
    builtin_base: bool,
    into_iter_def: u32,
    stages: Vec<CachedIterStage>,
    out_item_ty: u32,
}

#[derive(Clone, Debug)]
enum CachedStdInit {
    Once,
    OnceLock,
    Mutex(Box<CachedConstVal>),
    RwLock(Box<CachedConstVal>),
    VecEmpty,
    BTreeMapEmpty,
}

#[derive(Clone, Debug)]
enum CachedConstVal {
    Int(u128),
    Float(u64),
    Bool(bool),
    Char(u32),
    Str(String),
    Bytes(Vec<u8>),
    Array(Vec<CachedConstVal>),
    Repeat(Box<CachedConstVal>, usize),
    Tuple(Vec<CachedConstVal>),
    Struct(u32, Vec<CachedConstVal>),
    Function(u32),
    Ref(Box<CachedConstVal>),
    StaticRef(u32),
    FieldAddr(Box<CachedConstVal>, u32),
    StdInit(CachedStdInit),
    RawBytes(Vec<u8>),
    Uninit,
}

#[derive(Clone, Debug)]
struct CachedClosureCapture {
    local: u32,
    mode: u8,
    ty: u32,
}

#[derive(Clone, Debug)]
struct CachedClosureInfo {
    rel_node: u32,
    kind: u8,
    is_move: bool,
    captures: Vec<CachedClosureCapture>,
    params: Vec<u32>,
    ret: u32,
    rel_body: u32,
    rel_param_nodes: Vec<u32>,
}

#[derive(Clone, Debug)]
pub struct CachedTypeck {
    node_count: u32,
    defs: Vec<CachedDef>,
    syms: Vec<String>,
    tys: Vec<CachedTyNode>,
    ty: Vec<u32>,
    res: Vec<CachedRes>,
    args: Vec<u32>,
    adj: Vec<CachedAdj>,
    locals: Vec<CachedLocal>,
    rel_params: Vec<u32>,
    ret: u32,
    rel_body: u32,
    iter_chains: Vec<CachedIterChain>,
    body_consts: Vec<(u32, u32, CachedConstVal)>,
    batch_arrays: Vec<(u32, Vec<u8>)>,
    closures: Vec<CachedClosureInfo>,
}

#[derive(Clone, Debug)]
pub struct ItemVerdict {
    pub item_path: String,
    pub body_digest: ReadDigest,
    pub scope_digest: ReadDigest,
    pub deps: Vec<ReadDep>,
    pub typeck: CachedTypeck,
}

#[derive(Clone, Default, Debug)]
pub struct ItemVerdictCache {
    pub entries: BTreeMap<String, ItemVerdict>,
}

impl ItemVerdictCache {
    pub fn new() -> Self {
        Self { entries: BTreeMap::new() }
    }

    pub fn len(&self) -> usize {
        self.entries.len()
    }

    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    pub fn encode(&self) -> Vec<u8> {
        let mut w = Writer::default();
        w.bytes_raw(&VERDICT_CACHE_MAGIC);
        w.u32(VERDICT_CACHE_VERSION);
        w.u32(self.entries.len() as u32);
        for verdict in self.entries.values() {
            verdict.encode(&mut w);
        }
        w.buf
    }

    pub fn decode(bytes: &[u8]) -> Option<Self> {
        let mut r = Reader::new(bytes);
        let magic = r.take(8)?;
        if magic != VERDICT_CACHE_MAGIC {
            return None;
        }
        let version = r.u32()?;
        if version != VERDICT_CACHE_VERSION {
            return None;
        }
        let count = r.u32()? as usize;
        if count > MAX_DECODE_ITEMS {
            return None;
        }
        let mut entries = BTreeMap::new();
        for _ in 0..count {
            let verdict = ItemVerdict::decode(&mut r)?;
            entries.insert(verdict.item_path.clone(), verdict);
        }
        if r.pos != r.data.len() {
            return None;
        }
        Some(Self { entries })
    }
}

struct Hasher128 {
    lo: u64,
    hi: u64,
}

impl Hasher128 {
    fn new() -> Self {
        Self {
            lo: 0xcbf2_9ce4_8422_2325,
            hi: 0x6c62_272e_07bb_0142,
        }
    }

    #[inline]
    fn mix_u64(&mut self, v: u64) {
        self.lo = (self.lo ^ v).wrapping_mul(0x0100_0000_01b3).rotate_left(29) ^ (v >> 7);
        self.hi = (self.hi ^ v.rotate_left(17)).wrapping_mul(0x9e37_79b9_7f4a_7c15).rotate_right(23) ^ self.lo;
    }

    #[inline]
    fn mix_u8(&mut self, v: u8) {
        self.mix_u64(v as u64);
    }

    #[inline]
    fn mix_u32(&mut self, v: u32) {
        self.mix_u64(v as u64);
    }

    #[inline]
    fn mix_u128(&mut self, v: u128) {
        self.mix_u64(v as u64);
        self.mix_u64((v >> 64) as u64);
    }

    fn mix_bytes(&mut self, data: &[u8]) {
        self.mix_u64(data.len() as u64);
        let mut i = 0;
        while i + 8 <= data.len() {
            let word = u64::from_le_bytes([
                data[i],
                data[i + 1],
                data[i + 2],
                data[i + 3],
                data[i + 4],
                data[i + 5],
                data[i + 6],
                data[i + 7],
            ]);
            self.mix_u64(word);
            i += 8;
        }
        if i < data.len() {
            let mut tail = 0u64;
            let mut shift = 0u32;
            while i < data.len() {
                tail |= (data[i] as u64) << shift;
                shift += 8;
                i += 1;
            }
            self.mix_u64(tail);
        }
    }

    #[inline]
    fn mix_str(&mut self, s: &str) {
        self.mix_bytes(s.as_bytes());
    }

    #[inline]
    fn finish(self) -> ReadDigest {
        ReadDigest((self.lo as u128) | ((self.hi as u128) << 64))
    }
}

fn kind_from_u8(v: u8) -> Option<K> {
    Some(match v {
        0 => K::Bool,
        1 => K::Char,
        2 => K::I8,
        3 => K::I16,
        4 => K::I32,
        5 => K::I64,
        6 => K::I128,
        7 => K::Isize,
        8 => K::U8,
        9 => K::U16,
        10 => K::U32,
        11 => K::U64,
        12 => K::U128,
        13 => K::Usize,
        14 => K::F32,
        15 => K::F64,
        16 => K::Str,
        17 => K::Never,
        18 => K::Tuple,
        19 => K::Ref,
        20 => K::RefMut,
        21 => K::Ptr,
        22 => K::PtrMut,
        23 => K::Array,
        24 => K::Slice,
        25 => K::Adt,
        26 => K::FnDef,
        27 => K::FnPtr,
        28 => K::Param,
        29 => K::Var,
        30 => K::IntVar,
        31 => K::FloatVar,
        32 => K::Closure,
        33 => K::Dyn,
        34 => K::Foreign,
        35 => K::Error,
        36 => K::Region,
        37 => K::Alias,
        38 => K::ConstInt,
        39 => K::ArrayConst,
        40 => K::ConstExpr,
        _ => return None,
    })
}

fn hash_def_identity(world: &World, def: u32, h: &mut Hasher128) {
    if def == NONE || (def as usize) >= world.def_kind.len() {
        h.mix_u8(0);
        return;
    }
    h.mix_u8(1);
    h.mix_u8(world.def_kind[def as usize] as u8);
    if let Some(&dh) = world.def_hash.get(&def) {
        h.mix_u8(2);
        h.mix_u128(dh);
    } else {
        h.mix_u8(3);
        h.mix_str(&world.path(def));
    }
}

fn hash_ty_structural(world: &World, ty: Ty, h: &mut Hasher128, depth: u32) {
    if ty.is_none() || depth > MAX_HASH_DEPTH {
        h.mix_u8(0xff);
        return;
    }
    assert!(!ty.is_scratch(), "cannot hash scratch type in verdict");
    let kind = world.tys.kind(ty);
    h.mix_u8(kind as u8);
    match kind {
        K::Ref | K::RefMut | K::Ptr | K::PtrMut | K::Slice | K::Array => {
            h.mix_u32(world.tys.b(ty));
            hash_ty_structural(world, world.tys.inner(ty), h, depth + 1);
        }
        K::ConstInt => {
            h.mix_u128(world.tys.const_int_val(ty));
        }
        K::ArrayConst => {
            hash_ty_structural(world, world.tys.inner(ty), h, depth + 1);
            hash_ty_structural(world, Ty(world.tys.b(ty)), h, depth + 1);
        }
        K::ConstExpr => {
            let op = world.tys.a(ty);
            let b = world.tys.b(ty);
            h.mix_u32(op);
            if op == crate::ty::CONST_OP_ASSOC {
                hash_def_identity(world, b, h);
            } else if op == crate::ty::CONST_OP_ASSOC_NAME {
                h.mix_str(world.syms.str(b));
            } else {
                h.mix_u32(b);
            }
            let args = world.tys.args_of(ty);
            h.mix_u32(args.len() as u32);
            for &arg in args {
                hash_ty_structural(world, arg, h, depth + 1);
            }
        }
        K::Adt | K::FnDef | K::Alias | K::Foreign => {
            hash_def_identity(world, world.tys.a(ty), h);
            h.mix_u32(world.tys.b(ty));
            let args = world.tys.args_of(ty);
            h.mix_u32(args.len() as u32);
            for &arg in args {
                hash_ty_structural(world, arg, h, depth + 1);
            }
        }
        K::Tuple | K::FnPtr => {
            h.mix_u32(world.tys.b(ty));
            let args = world.tys.args_of(ty);
            h.mix_u32(args.len() as u32);
            for &arg in args {
                hash_ty_structural(world, arg, h, depth + 1);
            }
        }
        K::Closure => {
            let id = world.tys.a(ty);
            if let Some(ext_sym) = world.extern_closure_symbols.get(&id) {
                h.mix_u8(1);
                h.mix_str(ext_sym);
            } else if (id as usize) < world.closures.len() && world.closures[id as usize].parent_def != crate::world::NONE {
                let parent = world.closures[id as usize].parent_def;
                let ord = world.closure_local_ord(id);
                h.mix_u8(2);
                hash_def_identity(world, parent, h);
                h.mix_u32(ord);
            } else {
                h.mix_u8(0);
                h.mix_u32(id);
            }
            let args = world.tys.args_of(ty);
            h.mix_u32(args.len() as u32);
            for &arg in args {
                hash_ty_structural(world, arg, h, depth + 1);
            }
        }
        K::Dyn => {
            let dyn_id = world.tys.a(ty);
            if let Some(preds) = world.dyn_preds_of(dyn_id) {
                h.mix_u32(preds.len() as u32);
                for (pk, th, pargs, pterm) in preds {
                    h.mix_u8(*pk);
                    h.mix_u128(*th);
                    h.mix_u32(pargs.len() as u32);
                    for &pa in pargs {
                        hash_ty_structural(world, pa, h, depth + 1);
                    }
                    if let Some(pt) = pterm {
                        h.mix_u8(1);
                        hash_ty_structural(world, *pt, h, depth + 1);
                    } else {
                        h.mix_u8(0);
                    }
                }
            }
        }
        _ => {
            h.mix_u32(world.tys.a(ty));
            h.mix_u32(world.tys.b(ty));
        }
    }
}

fn hash_const_val(world: &World, val: &ConstVal, h: &mut Hasher128, depth: u32) {
    if depth > MAX_HASH_DEPTH {
        h.mix_u8(0xfe);
        return;
    }
    match val {
        ConstVal::Int(v) => {
            h.mix_u8(1);
            h.mix_u128(*v);
        }
        ConstVal::Float(v) => {
            h.mix_u8(2);
            h.mix_u64(*v);
        }
        ConstVal::Bool(b) => {
            h.mix_u8(3);
            h.mix_u8(u8::from(*b));
        }
        ConstVal::Char(c) => {
            h.mix_u8(4);
            h.mix_u32(*c);
        }
        ConstVal::Str(s) => {
            h.mix_u8(5);
            h.mix_str(s);
        }
        ConstVal::Bytes(b) => {
            h.mix_u8(6);
            h.mix_bytes(b);
        }
        ConstVal::Array(items) => {
            h.mix_u8(7);
            h.mix_u32(items.len() as u32);
            for item in items {
                hash_const_val(world, item, h, depth + 1);
            }
        }
        ConstVal::Repeat(inner, count) => {
            h.mix_u8(8);
            h.mix_u64(*count as u64);
            hash_const_val(world, inner, h, depth + 1);
        }
        ConstVal::Tuple(items) => {
            h.mix_u8(9);
            h.mix_u32(items.len() as u32);
            for item in items {
                hash_const_val(world, item, h, depth + 1);
            }
        }
        ConstVal::Struct(def, fields) => {
            h.mix_u8(10);
            hash_def_identity(world, *def, h);
            h.mix_u32(fields.len() as u32);
            for f in fields {
                hash_const_val(world, f, h, depth + 1);
            }
        }
        ConstVal::Ref(inner) => {
            h.mix_u8(11);
            hash_const_val(world, inner, h, depth + 1);
        }
        ConstVal::FieldAddr(base, field) => {
            h.mix_u8(16);
            h.mix_u32(*field);
            hash_const_val(world, base, h, depth + 1);
        }
        ConstVal::StaticRef(def) => {
            h.mix_u8(15);
            hash_def_identity(world, *def, h);
        }
        ConstVal::StdInit(init) => {
            h.mix_u8(12);
            match init {
                StdInitKind::Once => h.mix_u8(0),
                StdInitKind::OnceLock => h.mix_u8(1),
                StdInitKind::Mutex(v) => {
                    h.mix_u8(2);
                    hash_const_val(world, v, h, depth + 1);
                }
                StdInitKind::RwLock(v) => {
                    h.mix_u8(3);
                    hash_const_val(world, v, h, depth + 1);
                }
                StdInitKind::VecEmpty => h.mix_u8(4),
                StdInitKind::BTreeMapEmpty => h.mix_u8(5),
            }
        }
        ConstVal::RawBytes(raw) => {
            h.mix_u8(13);
            h.mix_bytes(raw);
        }
        ConstVal::Function(ty) => {
            h.mix_u8(17);
            hash_ty_structural(world, *ty, h, depth + 1);
        }
        ConstVal::Uninit => h.mix_u8(14),
    }
}

fn hash_bounds_for(world: &World, def: u32, h: &mut Hasher128) {
    if let Some(bounds) = world.bounds.get(&def) {
        h.mix_u32(bounds.len() as u32);
        for (ty, trait_def, args) in bounds {
            hash_ty_structural(world, *ty, h, 0);
            hash_def_identity(world, *trait_def, h);
            h.mix_u32(args.len() as u32);
            for &a in args {
                hash_ty_structural(world, a, h, 0);
            }
        }
    } else {
        h.mix_u32(0);
    }
    if let Some(pbounds) = world.proj_bounds.get(&def) {
        h.mix_u32(pbounds.len() as u32);
        for (ty, trait_def, assoc_sym, eq_ty) in pbounds {
            hash_ty_structural(world, *ty, h, 0);
            hash_def_identity(world, *trait_def, h);
            h.mix_str(world.syms.str(*assoc_sym));
            hash_ty_structural(world, *eq_ty, h, 0);
        }
    } else {
        h.mix_u32(0);
    }
}

pub struct VerdictEnv {
    local_defs_end: u32,
    path_to_def: FastMap<String, u32>,
    impls_header_digest: ReadDigest,
    dep_digest_memo: FastMap<u32, u128>,
}

impl VerdictEnv {
    pub fn new(world: &World, local_defs_end: u32) -> Self {
        let end = (local_defs_end as usize).min(world.def_kind.len());
        let mut path_to_def: FastMap<String, u32> = FastMap::with_capacity_and_hasher(end, Default::default());
        let mut impl_items_by_impl: FastMap<u32, Vec<u32>> = FastMap::default();
        for def in 0..world.def_kind.len() as u32 {
            if def < end as u32 || !world.def_hash.contains_key(&def) {
                let path = world.path(def);
                path_to_def.entry(path).and_modify(|existing| *existing = NONE).or_insert(def);
            }
        }
        for def in 0..end as u32 {
            let parent = world.def_parent[def as usize];
            if parent != NONE && (parent as usize) < end && world.def_kind[parent as usize] == DefKind::Impl {
                impl_items_by_impl.entry(parent).or_default().push(def);
            }
        }
        let mut impl_digests: Vec<u128> = Vec::new();
        for def in 0..end as u32 {
            if world.def_kind[def as usize] != DefKind::Impl {
                continue;
            }
            let mut h = Hasher128::new();
            h.mix_u32(world.def_params[def as usize]);
            if let Some(&self_ty) = world.impl_self.get(&def) {
                h.mix_u8(1);
                hash_ty_structural(world, self_ty, &mut h, 0);
            } else {
                h.mix_u8(0);
            }
            if let Some((trait_def, targs)) = world.impl_trait.get(&def) {
                h.mix_u8(1);
                hash_def_identity(world, *trait_def, &mut h);
                h.mix_u32(targs.len() as u32);
                for &ta in targs {
                    hash_ty_structural(world, ta, &mut h, 0);
                }
            } else {
                h.mix_u8(0);
            }
            hash_bounds_for(world, def, &mut h);
            if let Some(items) = impl_items_by_impl.get(&def) {
                let mut item_hashes: Vec<(&str, u128)> = Vec::with_capacity(items.len());
                for &item in items {
                    let mut ih = Hasher128::new();
                    let name = world.name(item);
                    ih.mix_str(name);
                    ih.mix_u8(world.def_kind[item as usize] as u8);
                    ih.mix_u32(world.def_params[item as usize]);
                    ih.mix_u8(u8::from(world.def_has_self.contains(item)));
                    hash_ty_structural(world, world.def_ty[item as usize], &mut ih, 0);
                    hash_bounds_for(world, item, &mut ih);
                    if let Some(cv) = world.const_values.get(&item) {
                        ih.mix_u8(1);
                        hash_const_val(world, cv, &mut ih, 0);
                    }
                    item_hashes.push((name, ih.finish().0));
                }
                item_hashes.sort_unstable();
                h.mix_u32(item_hashes.len() as u32);
                for (name, dig) in item_hashes {
                    h.mix_str(name);
                    h.mix_u128(dig);
                }
            }
            impl_digests.push(h.finish().0);
        }
        impl_digests.sort_unstable();
        let mut ih = Hasher128::new();
        ih.mix_u32(impl_digests.len() as u32);
        for d in impl_digests {
            ih.mix_u128(d);
        }
        Self {
            local_defs_end: end as u32,
            path_to_def,
            impls_header_digest: ih.finish(),
            dep_digest_memo: FastMap::default(),
        }
    }

    pub fn dep_digest(&mut self, world: &World, def: u32) -> u128 {
        if let Some(&cached) = self.dep_digest_memo.get(&def) {
            return cached;
        }
        let mut h = Hasher128::new();
        hash_def_identity(world, def, &mut h);
        let idx = def as usize;
        if idx < world.def_kind.len() {
            let kind = world.def_kind[idx];
            h.mix_u8(kind as u8);
            if def >= self.local_defs_end
                && let Some(&dh) = world.def_hash.get(&def)
            {
                h.mix_u8(0xee);
                h.mix_u128(dh);
                if let Some(&(rec_id, row)) = world.ext.def_src.get(&def) {
                    let rec = &world.ext.recs[rec_id as usize];
                    h.mix_u64(rec.stable_crate_id());
                    h.mix_u32(row);
                }
                let dig = h.finish().0;
                self.dep_digest_memo.insert(def, dig);
                return dig;
            }
            h.mix_u32(world.def_params[idx]);
            h.mix_u8(u8::from(world.def_has_self.contains(idx as u32)));
            h.mix_u8(u8::from(world.def_ctor_fn.contains(idx as u32)));
            h.mix_u128(world.def_discr[idx]);
            hash_ty_structural(world, world.def_ty[idx], &mut h, 0);
            hash_bounds_for(world, def, &mut h);
            let parent = world.def_parent[idx];
            if kind == DefKind::AssocFn && parent != NONE {
                if let Some(&self_ty) = world.impl_self.get(&parent) {
                    hash_ty_structural(world, self_ty, &mut h, 0);
                }
                hash_bounds_for(world, parent, &mut h);
            }
            if matches!(kind, DefKind::Struct | DefKind::Enum | DefKind::Union | DefKind::Variant) {
                let fields = &world.def_fields[idx];
                h.mix_u32(fields.len() as u32);
                for f in fields {
                    h.mix_str(world.syms.str(f.name));
                    hash_ty_structural(world, f.ty, &mut h, 0);
                }
                let variants = &world.def_variants[idx];
                h.mix_u32(variants.len() as u32);
                for &v in variants {
                    let vi = v as usize;
                    h.mix_str(world.name(v));
                    h.mix_u128(world.def_discr[vi]);
                    h.mix_u8(u8::from(world.def_ctor_fn.contains(v)));
                    let vfields = &world.def_fields[vi];
                    h.mix_u32(vfields.len() as u32);
                    for vf in vfields {
                        h.mix_str(world.syms.str(vf.name));
                        hash_ty_structural(world, vf.ty, &mut h, 0);
                    }
                }
            }
            if matches!(kind, DefKind::Const | DefKind::AssocConst | DefKind::Static) {
                if let Some(cv) = world.const_values.get(&def) {
                    h.mix_u8(1);
                    hash_const_val(world, cv, &mut h, 0);
                } else {
                    h.mix_u8(0);
                }
            }
            if kind == DefKind::Trait {
                let mut titems: Vec<(String, u8, u128)> = Vec::new();
                for (&(tdef, sym), &item_def) in world.trait_items.iter() {
                    if tdef == def {
                        let mut th = Hasher128::new();
                        hash_ty_structural(world, world.def_ty[item_def as usize], &mut th, 0);
                        titems.push((
                            world.syms.str(sym).to_string(),
                            world.def_kind[item_def as usize] as u8,
                            th.finish().0,
                        ));
                    }
                }
                titems.sort();
                h.mix_u32(titems.len() as u32);
                for (name, dk, dig) in titems {
                    h.mix_str(&name);
                    h.mix_u8(dk);
                    h.mix_u128(dig);
                }
            }
            if kind == DefKind::Impl {
                if let Some(&self_ty) = world.impl_self.get(&def) {
                    hash_ty_structural(world, self_ty, &mut h, 0);
                }
                if let Some((tdef, targs)) = world.impl_trait.get(&def) {
                    hash_def_identity(world, *tdef, &mut h);
                    for &ta in targs {
                        hash_ty_structural(world, ta, &mut h, 0);
                    }
                }
            }
        }
        let dig = h.finish().0;
        self.dep_digest_memo.insert(def, dig);
        dig
    }

    fn resolve_cached_def(&self, world: &mut World, cdef: &CachedDef) -> Option<u32> {
        if let Some(&d) = self.path_to_def.get(&cdef.path) {
            if d == NONE {
                return None;
            }
            return Some(d);
        }
        if let Some(h) = cdef.hash
            && let Some(d) = world.def_for_hash(h)
        {
            return Some(d);
        }
        world.path_def(&cdef.path)
    }

    pub fn is_unique_local_path(&self, path: &str, def: u32) -> bool {
        self.path_to_def.get(path).copied() == Some(def) && def < self.local_defs_end
    }
}

pub fn compute_body_digest(world: &World, items: &Items, def: u32) -> Option<ReadDigest> {
    let &file = items.def_file.get(&def)?;
    let node = world.def_node[def as usize];
    if node == NONE {
        return None;
    }
    let sig = world.def_ty[def as usize];
    if sig.is_none() {
        return None;
    }
    let src = items.files[file as usize].src();
    let base = src.first(node);
    let count = node + 1 - base;
    let tok_lo = src.lo(node);
    let tok_hi = src.hi(node);
    let mut h = Hasher128::new();
    h.mix_str(&world.path_small(def));
    h.mix_u8(world.def_kind[def as usize] as u8);
    h.mix_u32(world.def_params[def as usize]);
    h.mix_u8(u8::from(world.def_has_self.contains(def)));
    h.mix_u8(u8::from(world.async_fns.contains(&def)));
    h.mix_u8(u8::from(world.overflow_checks));
    h.mix_u8(u8::from(world.unwind));
    hash_ty_structural(world, sig, &mut h, 0);
    hash_bounds_for(world, def, &mut h);
    let parent = world.def_parent[def as usize];
    if world.def_kind[def as usize] == DefKind::AssocFn && parent != NONE {
        if let Some(&self_ty) = world.impl_self.get(&parent) {
            hash_ty_structural(world, self_ty, &mut h, 0);
        }
        hash_bounds_for(world, parent, &mut h);
    }
    if let Some(params) = items.params.get(&def) {
        h.mix_u32(params.len() as u32);
        for &p in params {
            h.mix_str(world.syms.str(p));
        }
    } else {
        h.mix_u32(0);
    }
    h.mix_u32(count);
    for idx in 0..count {
        let n = base + idx;
        h.mix_u32(src.kind(n) as u32);
        h.mix_u32(src.first(n).wrapping_sub(base));
        h.mix_u32(src.lo(n).wrapping_sub(tok_lo));
        h.mix_u32(src.hi(n).wrapping_sub(tok_lo));
    }
    h.mix_u32(tok_hi.saturating_sub(tok_lo));
    for tok in tok_lo..tok_hi {
        h.mix_u32(src.tok(tok) as u32);
        h.mix_str(src.text(tok));
    }
    Some(h.finish())
}

pub fn compute_scope_digest(world: &World, items: &Items, env: &VerdictEnv, def: u32) -> Option<ReadDigest> {
    let &file = items.def_file.get(&def)?;
    let node = world.def_node[def as usize];
    if node == NONE {
        return None;
    }
    let src = items.files[file as usize].src();
    let module = crate::collect::module_of(world, def);
    let mut h = Hasher128::new();
    h.mix_u128(env.impls_header_digest.0);
    h.mix_str(&world.path_small(module));
    let tok_lo = src.lo(node);
    let tok_hi = src.hi(node);
    let mut idents: Vec<&str> = Vec::with_capacity(((tok_hi - tok_lo) / 4) as usize);
    for tok in tok_lo..tok_hi {
        if src.tok(tok) == T::Ident {
            idents.push(src.text(tok));
        }
    }
    idents.sort_unstable();
    idents.dedup();
    h.mix_u32(idents.len() as u32);
    for name in idents {
        h.mix_str(name);
        if let Some(sym) = world.syms.get(name) {
            if let Some(&td) = world.types_ns.get(&(module, sym)) {
                h.mix_u8(1);
                hash_def_identity(world, td, &mut h);
            } else {
                h.mix_u8(0);
            }
            if let Some(&vd) = world.values_ns.get(&(module, sym)) {
                h.mix_u8(1);
                hash_def_identity(world, vd, &mut h);
            } else {
                h.mix_u8(0);
            }
        } else {
            h.mix_u8(0);
            h.mix_u8(0);
        }
    }
    if let Some(bscope) = items.body_scopes.get(&def) {
        h.mix_u32(bscope.len() as u32);
        for &(sym, target, is_type) in bscope {
            h.mix_str(world.syms.str(sym));
            hash_def_identity(world, target, &mut h);
            h.mix_u8(u8::from(is_type));
        }
    } else {
        h.mix_u32(0);
    }
    Some(h.finish())
}

struct CaptureCx<'a> {
    world: &'a World,
    base: u32,
    end: u32,
    closure_map: FastMap<u32, u32>,
    defs: Vec<CachedDef>,
    def_to_idx: FastMap<u32, u32>,
    syms: Vec<String>,
    sym_to_idx: FastMap<u32, u32>,
    tys: Vec<CachedTyNode>,
    ty_to_idx: FastMap<Ty, u32>,
}

impl<'a> CaptureCx<'a> {
    fn rel_node(&self, node: u32) -> Option<u32> {
        if node < self.base || node > self.end {
            return None;
        }
        Some(node - self.base)
    }

    fn intern_def(&mut self, def: u32) -> u32 {
        if let Some(&idx) = self.def_to_idx.get(&def) {
            return idx;
        }
        let idx = self.defs.len() as u32;
        self.defs.push(CachedDef {
            hash: self.world.def_hash.get(&def).copied(),
            path: self.world.path(def),
        });
        self.def_to_idx.insert(def, idx);
        idx
    }

    fn intern_sym(&mut self, sym: u32) -> u32 {
        if let Some(&idx) = self.sym_to_idx.get(&sym) {
            return idx;
        }
        let idx = self.syms.len() as u32;
        self.syms.push(self.world.syms.str(sym).to_string());
        self.sym_to_idx.insert(sym, idx);
        idx
    }

    fn intern_ty(&mut self, ty: Ty) -> Option<u32> {
        if ty.is_none() {
            return Some(NONE);
        }
        if ty.is_scratch() {
            return None;
        }
        if let Some(&idx) = self.ty_to_idx.get(&ty) {
            return Some(idx);
        }
        let kind = self.world.tys.kind(ty);
        let node = match kind {
            K::Ref | K::RefMut | K::Ptr | K::PtrMut | K::Slice | K::Array => {
                let inner = self.intern_ty(self.world.tys.inner(ty))?;
                CachedTyNode::WithInner {
                    kind: kind as u8,
                    inner,
                    b: self.world.tys.b(ty),
                }
            }
            K::ConstInt => CachedTyNode::ConstInt {
                value: self.world.tys.const_int_val(ty),
            },
            K::ArrayConst => {
                let elem = self.intern_ty(self.world.tys.inner(ty))?;
                let len = self.intern_ty(Ty(self.world.tys.b(ty)))?;
                CachedTyNode::ArrayConst { elem, len }
            }
            K::ConstExpr => {
                let op = self.world.tys.a(ty);
                let b = self.world.tys.b(ty);
                let (extra, def_idx, sym) = if op == crate::ty::CONST_OP_ASSOC {
                    (0, self.intern_def(b), String::new())
                } else if op == crate::ty::CONST_OP_ASSOC_NAME {
                    (0, NONE, self.world.syms.str(b).to_string())
                } else {
                    (b, NONE, String::new())
                };
                let raw_args = self.world.tys.args_of(ty).to_vec();
                let mut args = Vec::with_capacity(raw_args.len());
                for a in raw_args {
                    args.push(self.intern_ty(a)?);
                }
                CachedTyNode::ConstExpr {
                    op,
                    extra,
                    def_idx,
                    sym,
                    args,
                }
            }
            K::Adt | K::FnDef | K::Alias | K::Foreign => {
                let def_idx = self.intern_def(self.world.tys.a(ty));
                let raw_args = self.world.tys.args_of(ty).to_vec();
                let mut args = Vec::with_capacity(raw_args.len());
                for a in raw_args {
                    args.push(self.intern_ty(a)?);
                }
                CachedTyNode::WithDef {
                    kind: kind as u8,
                    def_idx,
                    b: self.world.tys.b(ty),
                    args,
                }
            }
            K::Closure => {
                let cid = self.world.tys.a(ty);
                let &rel_id = self.closure_map.get(&cid)?;
                let raw_args = self.world.tys.args_of(ty).to_vec();
                let mut args = Vec::with_capacity(raw_args.len());
                for a in raw_args {
                    args.push(self.intern_ty(a)?);
                }
                CachedTyNode::Closure { rel_id, args }
            }
            K::Dyn => {
                let dyn_id = self.world.tys.a(ty);
                let raw_preds = self.world.dyn_preds_of(dyn_id)?.to_vec();
                let mut preds = Vec::with_capacity(raw_preds.len());
                for (pk, th, pargs, pterm) in raw_preds {
                    let mut mpargs = Vec::with_capacity(pargs.len());
                    for pa in pargs {
                        mpargs.push(self.intern_ty(pa)?);
                    }
                    let mpterm = match pterm {
                        Some(t) => Some(self.intern_ty(t)?),
                        None => None,
                    };
                    preds.push((pk, th, mpargs, mpterm));
                }
                CachedTyNode::Dyn { preds }
            }
            _ => {
                let raw_args = self.world.tys.args_of(ty).to_vec();
                let mut args = Vec::with_capacity(raw_args.len());
                for a in raw_args {
                    args.push(self.intern_ty(a)?);
                }
                CachedTyNode::Simple {
                    kind: kind as u8,
                    a: self.world.tys.a(ty),
                    b: self.world.tys.b(ty),
                    args,
                }
            }
        };
        let idx = self.tys.len() as u32;
        self.tys.push(node);
        self.ty_to_idx.insert(ty, idx);
        Some(idx)
    }

    fn capture_const(&mut self, val: &ConstVal) -> Option<CachedConstVal> {
        Some(match val {
            ConstVal::Function(ty) => CachedConstVal::Function(self.intern_ty(*ty)?),
            ConstVal::Int(v) => CachedConstVal::Int(*v),
            ConstVal::Float(v) => CachedConstVal::Float(*v),
            ConstVal::Bool(b) => CachedConstVal::Bool(*b),
            ConstVal::Char(c) => CachedConstVal::Char(*c),
            ConstVal::Str(s) => CachedConstVal::Str(s.clone()),
            ConstVal::Bytes(b) => CachedConstVal::Bytes(b.clone()),
            ConstVal::Array(xs) => CachedConstVal::Array(xs.iter().map(|x| self.capture_const(x)).collect::<Option<_>>()?),
            ConstVal::Repeat(x, n) => CachedConstVal::Repeat(Box::new(self.capture_const(x)?), *n),
            ConstVal::Tuple(xs) => CachedConstVal::Tuple(xs.iter().map(|x| self.capture_const(x)).collect::<Option<_>>()?),
            ConstVal::Struct(def, fs) => {
                let di = self.intern_def(*def);
                CachedConstVal::Struct(di, fs.iter().map(|f| self.capture_const(f)).collect::<Option<_>>()?)
            }
            ConstVal::Ref(x) => CachedConstVal::Ref(Box::new(self.capture_const(x)?)),
            ConstVal::FieldAddr(base, field) => CachedConstVal::FieldAddr(Box::new(self.capture_const(base)?), *field),
            ConstVal::StaticRef(def) => CachedConstVal::StaticRef(self.intern_def(*def)),
            ConstVal::StdInit(init) => CachedConstVal::StdInit(match init {
                StdInitKind::Once => CachedStdInit::Once,
                StdInitKind::OnceLock => CachedStdInit::OnceLock,
                StdInitKind::Mutex(v) => CachedStdInit::Mutex(Box::new(self.capture_const(v)?)),
                StdInitKind::RwLock(v) => CachedStdInit::RwLock(Box::new(self.capture_const(v)?)),
                StdInitKind::VecEmpty => CachedStdInit::VecEmpty,
                StdInitKind::BTreeMapEmpty => CachedStdInit::BTreeMapEmpty,
            }),
            ConstVal::RawBytes(b) => CachedConstVal::RawBytes(b.clone()),
            ConstVal::Uninit => CachedConstVal::Uninit,
        })
    }
}

pub fn record_verdict(cache: &mut ItemVerdictCache, world: &World, items: &Items, env: &mut VerdictEnv, def: u32, tc: &Typeck) {
    let _ = record_verdict_inner(cache, world, items, env, def, tc);
}

fn record_verdict_inner(
    cache: &mut ItemVerdictCache,
    world: &World,
    items: &Items,
    env: &mut VerdictEnv,
    def: u32,
    tc: &Typeck,
) -> Option<()> {
    let item_path = world.path(def);
    if !env.is_unique_local_path(&item_path, def) {
        return None;
    }
    let body_digest = compute_body_digest(world, items, def)?;
    let scope_digest = compute_scope_digest(world, items, env, def)?;
    let end = world.def_node[def as usize];
    if end == NONE || end < tc.base {
        return None;
    }
    let own_closures: Vec<u32> = world.closures_by_parent.get(&def).cloned().unwrap_or_default();
    let mut closure_map: FastMap<u32, u32> = FastMap::default();
    for (rel, &cid) in own_closures.iter().enumerate() {
        closure_map.insert(cid, rel as u32);
    }
    let mut cap = CaptureCx {
        world,
        base: tc.base,
        end,
        closure_map,
        defs: Vec::new(),
        def_to_idx: FastMap::default(),
        syms: Vec::new(),
        sym_to_idx: FastMap::default(),
        tys: Vec::new(),
        ty_to_idx: FastMap::default(),
    };
    let rel_body = cap.rel_node(tc.body)?;
    let ret = cap.intern_ty(tc.ret)?;
    let mut ty = Vec::with_capacity(tc.ty.len());
    for &t in &tc.ty {
        let ct = cap.intern_ty(t)?;
        ty.push(ct);
    }
    let mut args = Vec::with_capacity(tc.args.len());
    for &a in &tc.args {
        let ca = cap.intern_ty(a)?;
        args.push(ca);
    }
    let mut res = Vec::with_capacity(tc.res.len());
    for &r in &tc.res {
        let cr = match r {
            Res::None => CachedRes::None,
            Res::Local(l) => CachedRes::Local(l),
            Res::Def(d) => CachedRes::Def(cap.intern_def(d)),
            Res::Field(f) => CachedRes::Field(f),
            Res::Builtin => CachedRes::Builtin,
            Res::PrimConst(k, sym) => CachedRes::PrimConst(k as u8, cap.intern_sym(sym)),
            Res::PrimBytes(b) => CachedRes::PrimBytes(b),
            Res::Mac(m) => CachedRes::Mac(m),
            Res::Combinator(c) => CachedRes::Combinator(c),
            Res::FnPtr => CachedRes::FnPtr,
            Res::Closure(cid) => {
                let &rel = cap.closure_map.get(&cid)?;
                CachedRes::Closure(rel)
            }
            Res::FnTraitCall => CachedRes::FnTraitCall,
            Res::BodyConst(n) => {
                let rn = cap.rel_node(n)?;
                CachedRes::BodyConst(rn)
            }
            Res::AsChunks(n, b) => CachedRes::AsChunks(n, b),
            Res::SliceTryInto(n) => CachedRes::SliceTryInto(n),
            Res::SliceEq(b) => CachedRes::SliceEq(b),
            Res::ArrayMap(n) => CachedRes::ArrayMap(n),
            Res::ConstParam(n) => CachedRes::ConstParam(n),
            Res::MacroIndex(d, l) => CachedRes::MacroIndex(cap.intern_def(d), l),
            Res::Await => CachedRes::Await,
        };
        res.push(cr);
    }
    let mut adj = Vec::with_capacity(tc.adj.len());
    for a in &tc.adj {
        let coerce = match a.coerce {
            Coerce::None => CachedCoerce::None,
            Coerce::NeverToAny => CachedCoerce::NeverToAny,
            Coerce::Unsize => CachedCoerce::Unsize,
            Coerce::UnsizeDyn(t) => {
                let ct = cap.intern_ty(t)?;
                CachedCoerce::UnsizeDyn(ct)
            }
            Coerce::MutToConst => CachedCoerce::MutToConst,
            Coerce::RefToPtr => CachedCoerce::RefToPtr,
            Coerce::ClosureToFnPtr => CachedCoerce::ClosureToFnPtr,
            Coerce::FnItemToFnPtr => CachedCoerce::FnItemToFnPtr,
        };
        adj.push(CachedAdj {
            derefs: a.derefs,
            autoref: a.autoref,
            coerce,
            overloaded: a.overloaded,
        });
    }
    let mut locals = Vec::with_capacity(tc.locals.len());
    for l in &tc.locals {
        let lty = cap.intern_ty(l.ty)?;
        let rel_node = cap.rel_node(l.node)?;
        locals.push(CachedLocal {
            name_sym: cap.intern_sym(l.name),
            ty: lty,
            mutable: l.mutable,
            by_ref: l.by_ref,
            rel_node,
        });
    }
    let mut rel_params = Vec::with_capacity(tc.params.len());
    for &p in &tc.params {
        let rp = cap.rel_node(p)?;
        rel_params.push(rp);
    }
    let mut chain_keys: Vec<u32> = tc.iter_chains.keys().copied().collect();
    chain_keys.sort_unstable();
    let mut iter_chains = Vec::with_capacity(chain_keys.len());
    for k in chain_keys {
        let chain = &tc.iter_chains[&k];
        let rel_key = cap.rel_node(k)?;
        let rel_base = cap.rel_node(chain.base)?;
        let base_iter_ty = cap.intern_ty(chain.base_iter_ty)?;
        let base_item_ty = cap.intern_ty(chain.base_item_ty)?;
        let out_item_ty = cap.intern_ty(chain.out_item_ty)?;
        let into_iter_def = if chain.into_iter_def == NONE {
            NONE
        } else {
            cap.intern_def(chain.into_iter_def)
        };
        let mut stages = Vec::with_capacity(chain.stages.len());
        for st in &chain.stages {
            let cst = match *st {
                IterStage::Filter(n) => CachedIterStage::Filter(cap.rel_node(n)?),
                IterStage::Map(n, t) => CachedIterStage::Map(cap.rel_node(n)?, cap.intern_ty(t)?),
                IterStage::FilterMap(n, a, b) => CachedIterStage::FilterMap(cap.rel_node(n)?, cap.intern_ty(a)?, cap.intern_ty(b)?),
                IterStage::TakeWhile(n) => CachedIterStage::TakeWhile(cap.rel_node(n)?),
                IterStage::SkipWhile(n) => CachedIterStage::SkipWhile(cap.rel_node(n)?),
                IterStage::Inspect(n) => CachedIterStage::Inspect(cap.rel_node(n)?),
                IterStage::Enumerate => CachedIterStage::Enumerate,
                IterStage::Take(n) => CachedIterStage::Take(cap.rel_node(n)?),
                IterStage::Skip(n) => CachedIterStage::Skip(cap.rel_node(n)?),
                IterStage::Copied(t) => CachedIterStage::Copied(cap.intern_ty(t)?),
                IterStage::Cloned(t, d) => {
                    let cd = if d == NONE { NONE } else { cap.intern_def(d) };
                    CachedIterStage::Cloned(cap.intern_ty(t)?, cd)
                }
            };
            stages.push(cst);
        }
        iter_chains.push(CachedIterChain {
            rel_key,
            rel_base,
            base_iter_ty,
            base_item_ty,
            builtin_base: chain.builtin_base,
            into_iter_def,
            stages,
            out_item_ty,
        });
    }
    let mut const_keys: Vec<u32> = tc.body_consts.keys().copied().collect();
    const_keys.sort_unstable();
    let mut body_consts = Vec::with_capacity(const_keys.len());
    for k in const_keys {
        let (cty, cval) = &tc.body_consts[&k];
        let rk = cap.rel_node(k)?;
        let ity = cap.intern_ty(*cty)?;
        let cv = cap.capture_const(cval)?;
        body_consts.push((rk, ity, cv));
    }
    let mut batch_keys: Vec<u32> = tc.batch_arrays.keys().copied().collect();
    batch_keys.sort_unstable();
    let mut batch_arrays = Vec::with_capacity(batch_keys.len());
    for k in batch_keys {
        let rk = cap.rel_node(k)?;
        batch_arrays.push((rk, tc.batch_arrays[&k].clone()));
    }
    let mut closures = Vec::with_capacity(own_closures.len());
    for &cid in &own_closures {
        let info = &world.closures[cid as usize];
        let rel_node = cap.rel_node(info.node)?;
        let rel_body = cap.rel_node(info.body)?;
        let mut captures = Vec::with_capacity(info.captures.len());
        for c in &info.captures {
            let cty = cap.intern_ty(c.ty)?;
            captures.push(CachedClosureCapture {
                local: c.local,
                mode: match c.mode {
                    CaptureMode::ByValue => 0,
                    CaptureMode::ByRef => 1,
                    CaptureMode::ByMutRef => 2,
                },
                ty: cty,
            });
        }
        let mut params = Vec::with_capacity(info.params.len());
        for &pt in &info.params {
            let cpt = cap.intern_ty(pt)?;
            params.push(cpt);
        }
        let cret = cap.intern_ty(info.ret)?;
        let mut rel_param_nodes = Vec::with_capacity(info.param_nodes.len());
        for &pn in &info.param_nodes {
            let rpn = cap.rel_node(pn)?;
            rel_param_nodes.push(rpn);
        }
        closures.push(CachedClosureInfo {
            rel_node,
            kind: match info.kind {
                ClosureKind::Fn => 0,
                ClosureKind::FnMut => 1,
                ClosureKind::FnOnce => 2,
                ClosureKind::Async => 3,
            },
            is_move: info.is_move,
            captures,
            params,
            ret: cret,
            rel_body,
            rel_param_nodes,
        });
    }

    let mut dep_ids: Vec<u32> = cap.def_to_idx.keys().copied().collect();
    dep_ids.extend_from_slice(&tc.read_defs);
    if let Some(&file) = items.def_file.get(&def) {
        let src = items.files[file as usize].src();
        let module = crate::collect::module_of(world, def);
        for tok in src.lo(end)..src.hi(end) {
            if src.tok(tok) == T::Ident
                && let Some(sym) = world.syms.get(src.text(tok))
            {
                if let Some(&td) = world.types_ns.get(&(module, sym)) {
                    dep_ids.push(td);
                }
                if let Some(&vd) = world.values_ns.get(&(module, sym)) {
                    dep_ids.push(vd);
                }
            }
        }
    }
    let mut extra = Vec::new();
    for &d in &dep_ids {
        if (d as usize) < world.def_kind.len() {
            let p = world.def_parent[d as usize];
            if p != NONE
                && matches!(
                    world.def_kind[d as usize],
                    DefKind::Variant | DefKind::AssocFn | DefKind::AssocConst | DefKind::AssocTy
                )
            {
                extra.push(p);
            }
        }
    }
    dep_ids.extend(extra);
    dep_ids.sort_unstable();
    dep_ids.dedup();
    let mut deps_map: BTreeMap<String, (Option<u128>, u128)> = BTreeMap::new();
    for d in dep_ids {
        if d == def || d == NONE || (d as usize) >= world.def_kind.len() {
            continue;
        }
        let dpath = world.path(d);
        if dpath.is_empty() {
            continue;
        }
        let dhash = world.def_hash.get(&d).copied();
        let dig = env.dep_digest(world, d);
        deps_map.insert(dpath, (dhash, dig));
    }
    let deps: Vec<ReadDep> = deps_map
        .into_iter()
        .map(|(path, (hash, digest))| ReadDep { hash, path, digest })
        .collect();

    let typeck = CachedTypeck {
        node_count: tc.ty.len() as u32,
        defs: cap.defs,
        syms: cap.syms,
        tys: cap.tys,
        ty,
        res,
        args,
        adj,
        locals,
        rel_params,
        ret,
        rel_body,
        iter_chains,
        body_consts,
        batch_arrays,
        closures,
    };
    cache.entries.insert(
        item_path.clone(),
        ItemVerdict {
            item_path,
            body_digest,
            scope_digest,
            deps,
            typeck,
        },
    );
    Some(())
}

fn materialize_const(val: &CachedConstVal, defs: &[u32], tys: &[Ty]) -> ConstVal {
    match val {
        CachedConstVal::Function(index) => ConstVal::Function(tys[*index as usize]),
        CachedConstVal::Int(v) => ConstVal::Int(*v),
        CachedConstVal::Float(v) => ConstVal::Float(*v),
        CachedConstVal::Bool(b) => ConstVal::Bool(*b),
        CachedConstVal::Char(c) => ConstVal::Char(*c),
        CachedConstVal::Str(s) => ConstVal::Str(s.clone()),
        CachedConstVal::Bytes(b) => ConstVal::Bytes(b.clone()),
        CachedConstVal::Array(xs) => ConstVal::Array(xs.iter().map(|x| materialize_const(x, defs, tys)).collect()),
        CachedConstVal::Repeat(x, n) => ConstVal::Repeat(Box::new(materialize_const(x, defs, tys)), *n),
        CachedConstVal::Tuple(xs) => ConstVal::Tuple(xs.iter().map(|x| materialize_const(x, defs, tys)).collect()),
        CachedConstVal::Struct(di, fs) => {
            ConstVal::Struct(defs[*di as usize], fs.iter().map(|f| materialize_const(f, defs, tys)).collect())
        }
        CachedConstVal::Ref(x) => ConstVal::Ref(Box::new(materialize_const(x, defs, tys))),
        CachedConstVal::FieldAddr(base, field) => ConstVal::FieldAddr(Box::new(materialize_const(base, defs, tys)), *field),
        CachedConstVal::StaticRef(di) => ConstVal::StaticRef(defs[*di as usize]),
        CachedConstVal::StdInit(init) => ConstVal::StdInit(match init {
            CachedStdInit::Once => StdInitKind::Once,
            CachedStdInit::OnceLock => StdInitKind::OnceLock,
            CachedStdInit::Mutex(v) => StdInitKind::Mutex(Box::new(materialize_const(v, defs, tys))),
            CachedStdInit::RwLock(v) => StdInitKind::RwLock(Box::new(materialize_const(v, defs, tys))),
            CachedStdInit::VecEmpty => StdInitKind::VecEmpty,
            CachedStdInit::BTreeMapEmpty => StdInitKind::BTreeMapEmpty,
        }),
        CachedConstVal::RawBytes(b) => ConstVal::RawBytes(b.clone()),
        CachedConstVal::Uninit => ConstVal::Uninit,
    }
}

pub fn try_replay_verdict(cache: &ItemVerdictCache, world: &mut World, items: &Items, env: &mut VerdictEnv, def: u32) -> Option<Typeck> {
    let item_path = world.path(def);
    if !env.is_unique_local_path(&item_path, def) {
        return None;
    }
    let verdict = cache.entries.get(&item_path)?;
    let body_digest = compute_body_digest(world, items, def)?;
    if verdict.body_digest != body_digest {
        return None;
    }
    let scope_digest = compute_scope_digest(world, items, env, def)?;
    if verdict.scope_digest != scope_digest {
        return None;
    }
    for dep in &verdict.deps {
        let dep_def = env.resolve_cached_def(
            world,
            &CachedDef {
                hash: dep.hash,
                path: dep.path.clone(),
            },
        )?;
        if env.dep_digest(world, dep_def) != dep.digest {
            return None;
        }
    }
    let &file = items.def_file.get(&def)?;
    let node = world.def_node[def as usize];
    let src = items.files[file as usize].src();
    let base = src.first(node);
    let count = node + 1 - base;
    let c = &verdict.typeck;
    if count != c.node_count {
        return None;
    }
    let mut defs = Vec::with_capacity(c.defs.len());
    for cdef in &c.defs {
        let resolved = env.resolve_cached_def(world, cdef)?;
        if matches!(world.kind(resolved), DefKind::Struct | DefKind::Enum | DefKind::Union) {
            world.load_adt(resolved);
        }
        defs.push(resolved);
    }
    let mut syms = Vec::with_capacity(c.syms.len());
    for s in &c.syms {
        syms.push(world.syms.intern(s));
    }
    let base_closure_id = world.closures.len() as u32;
    let mut tys = Vec::with_capacity(c.tys.len());
    for node in &c.tys {
        let ty = match node {
            CachedTyNode::Simple { kind, a, b, args } => {
                let k = kind_from_u8(*kind)?;
                let mut margs = Vec::with_capacity(args.len());
                for &ai in args {
                    margs.push(if ai == NONE { Ty::NONE } else { *tys.get(ai as usize)? });
                }
                world.tys.intern(k, *a, *b, &margs)
            }
            CachedTyNode::WithInner { kind, inner, b } => {
                let k = kind_from_u8(*kind)?;
                let it = if *inner == NONE { Ty::NONE } else { *tys.get(*inner as usize)? };
                world.tys.intern(k, it.0, *b, &[])
            }
            CachedTyNode::ConstInt { value } => world.tys.const_int_u128(*value),
            CachedTyNode::ArrayConst { elem, len } => {
                let et = *tys.get(*elem as usize)?;
                let lt = *tys.get(*len as usize)?;
                world.tys.array_const(et, lt)
            }
            CachedTyNode::ConstExpr {
                op,
                extra,
                def_idx,
                sym,
                args,
            } => {
                let b = if *op == crate::ty::CONST_OP_ASSOC {
                    *defs.get(*def_idx as usize)?
                } else if *op == crate::ty::CONST_OP_ASSOC_NAME {
                    world.syms.intern(sym)
                } else {
                    *extra
                };
                let mut margs = Vec::with_capacity(args.len());
                for &ai in args {
                    margs.push(if ai == NONE { Ty::NONE } else { *tys.get(ai as usize)? });
                }
                world.tys.const_expr(*op, b, &margs)
            }
            CachedTyNode::WithDef { kind, def_idx, b, args } => {
                let k = kind_from_u8(*kind)?;
                let d = *defs.get(*def_idx as usize)?;
                let mut margs = Vec::with_capacity(args.len());
                for &ai in args {
                    margs.push(if ai == NONE { Ty::NONE } else { *tys.get(ai as usize)? });
                }
                world.tys.intern(k, d, *b, &margs)
            }
            CachedTyNode::Closure { rel_id, args } => {
                let mut margs = Vec::with_capacity(args.len());
                for &ai in args {
                    margs.push(if ai == NONE { Ty::NONE } else { *tys.get(ai as usize)? });
                }
                world.tys.closure(base_closure_id + *rel_id, &margs)
            }
            CachedTyNode::Dyn { preds } => {
                let mut mpreds: Vec<DynPred> = Vec::with_capacity(preds.len());
                for (pk, th, pargs, pterm) in preds {
                    let mut mpargs = Vec::with_capacity(pargs.len());
                    for &ai in pargs {
                        mpargs.push(if ai == NONE { Ty::NONE } else { *tys.get(ai as usize)? });
                    }
                    let mpterm = match pterm {
                        Some(ti) => Some(if *ti == NONE { Ty::NONE } else { *tys.get(*ti as usize)? }),
                        None => None,
                    };
                    mpreds.push((*pk, *th, mpargs, mpterm));
                }
                world.intern_dyn(mpreds)
            }
        };
        assert!(!ty.is_scratch(), "replayed type must not be scratch");
        tys.push(ty);
    }
    let get_ty = |id: u32| -> Option<Ty> {
        if id == NONE {
            Some(Ty::NONE)
        } else {
            tys.get(id as usize).copied()
        }
    };
    let mut ty_vec = Vec::with_capacity(c.ty.len());
    for &ti in &c.ty {
        ty_vec.push(get_ty(ti)?);
    }
    let mut args_vec = Vec::with_capacity(c.args.len());
    for &ai in &c.args {
        args_vec.push(get_ty(ai)?);
    }
    let mut res_vec = Vec::with_capacity(c.res.len());
    for cr in &c.res {
        let r = match *cr {
            CachedRes::None => Res::None,
            CachedRes::Local(l) => Res::Local(l),
            CachedRes::Def(di) => Res::Def(*defs.get(di as usize)?),
            CachedRes::Field(f) => Res::Field(f),
            CachedRes::Builtin => Res::Builtin,
            CachedRes::PrimConst(k, si) => Res::PrimConst(kind_from_u8(k)?, *syms.get(si as usize)?),
            CachedRes::PrimBytes(b) => Res::PrimBytes(b),
            CachedRes::Mac(m) => Res::Mac(m),
            CachedRes::Combinator(cb) => Res::Combinator(cb),
            CachedRes::FnPtr => Res::FnPtr,
            CachedRes::Closure(rel) => Res::Closure(base_closure_id + rel),
            CachedRes::FnTraitCall => Res::FnTraitCall,
            CachedRes::BodyConst(rn) => Res::BodyConst(base + rn),
            CachedRes::AsChunks(n, b) => Res::AsChunks(n, b),
            CachedRes::SliceTryInto(n) => Res::SliceTryInto(n),
            CachedRes::SliceEq(b) => Res::SliceEq(b),
            CachedRes::ArrayMap(n) => Res::ArrayMap(n),
            CachedRes::ConstParam(n) => Res::ConstParam(n),
            CachedRes::MacroIndex(d, l) => Res::MacroIndex(*defs.get(d as usize)?, l),
            CachedRes::Await => Res::Await,
        };
        res_vec.push(r);
    }
    let mut adj_vec = Vec::with_capacity(c.adj.len());
    for ca in &c.adj {
        let coerce = match ca.coerce {
            CachedCoerce::None => Coerce::None,
            CachedCoerce::NeverToAny => Coerce::NeverToAny,
            CachedCoerce::Unsize => Coerce::Unsize,
            CachedCoerce::UnsizeDyn(ti) => Coerce::UnsizeDyn(get_ty(ti)?),
            CachedCoerce::MutToConst => Coerce::MutToConst,
            CachedCoerce::RefToPtr => Coerce::RefToPtr,
            CachedCoerce::ClosureToFnPtr => Coerce::ClosureToFnPtr,
            CachedCoerce::FnItemToFnPtr => Coerce::FnItemToFnPtr,
        };
        adj_vec.push(Adj {
            derefs: ca.derefs,
            autoref: ca.autoref,
            coerce,
            overloaded: ca.overloaded,
        });
    }
    let mut locals = Vec::with_capacity(c.locals.len());
    for cl in &c.locals {
        locals.push(Local {
            name: *syms.get(cl.name_sym as usize)?,
            ty: get_ty(cl.ty)?,
            mutable: cl.mutable,
            by_ref: cl.by_ref,
            node: base + cl.rel_node,
        });
    }
    let params: Vec<u32> = c.rel_params.iter().map(|&rp| base + rp).collect();
    let ret = get_ty(c.ret)?;
    let mut iter_chains = FastMap::default();
    for ch in &c.iter_chains {
        let mut stages = Vec::with_capacity(ch.stages.len());
        for st in &ch.stages {
            let ms = match *st {
                CachedIterStage::Filter(rn) => IterStage::Filter(base + rn),
                CachedIterStage::Map(rn, ti) => IterStage::Map(base + rn, get_ty(ti)?),
                CachedIterStage::FilterMap(rn, ta, tb) => IterStage::FilterMap(base + rn, get_ty(ta)?, get_ty(tb)?),
                CachedIterStage::TakeWhile(rn) => IterStage::TakeWhile(base + rn),
                CachedIterStage::SkipWhile(rn) => IterStage::SkipWhile(base + rn),
                CachedIterStage::Inspect(rn) => IterStage::Inspect(base + rn),
                CachedIterStage::Enumerate => IterStage::Enumerate,
                CachedIterStage::Take(rn) => IterStage::Take(base + rn),
                CachedIterStage::Skip(rn) => IterStage::Skip(base + rn),
                CachedIterStage::Copied(ti) => IterStage::Copied(get_ty(ti)?),
                CachedIterStage::Cloned(ti, di) => {
                    let d = if di == NONE { NONE } else { *defs.get(di as usize)? };
                    IterStage::Cloned(get_ty(ti)?, d)
                }
            };
            stages.push(ms);
        }
        let into_iter_def = if ch.into_iter_def == NONE {
            NONE
        } else {
            *defs.get(ch.into_iter_def as usize)?
        };
        iter_chains.insert(
            base + ch.rel_key,
            IterChain {
                base: base + ch.rel_base,
                base_iter_ty: get_ty(ch.base_iter_ty)?,
                base_item_ty: get_ty(ch.base_item_ty)?,
                builtin_base: ch.builtin_base,
                into_iter_def,
                stages,
                out_item_ty: get_ty(ch.out_item_ty)?,
            },
        );
    }
    let mut body_consts = FastMap::default();
    for (rk, ti, cv) in &c.body_consts {
        body_consts.insert(base + *rk, (get_ty(*ti)?, materialize_const(cv, &defs, &tys)));
    }
    let mut batch_arrays = FastMap::default();
    for (rk, raw) in &c.batch_arrays {
        batch_arrays.insert(base + *rk, raw.clone());
    }
    let mut new_closures = Vec::with_capacity(c.closures.len());
    for cc in &c.closures {
        let mut captures = Vec::with_capacity(cc.captures.len());
        for cap in &cc.captures {
            captures.push(ClosureCapture {
                local: cap.local,
                mode: match cap.mode {
                    0 => CaptureMode::ByValue,
                    1 => CaptureMode::ByRef,
                    2 => CaptureMode::ByMutRef,
                    _ => return None,
                },
                ty: get_ty(cap.ty)?,
            });
        }
        let mut cparams = Vec::with_capacity(cc.params.len());
        for &pt in &cc.params {
            cparams.push(get_ty(pt)?);
        }
        new_closures.push(ClosureInfo {
            parent_def: def,
            node: base + cc.rel_node,
            kind: match cc.kind {
                0 => ClosureKind::Fn,
                1 => ClosureKind::FnMut,
                2 => ClosureKind::FnOnce,
                3 => ClosureKind::Async,
                _ => return None,
            },
            is_move: cc.is_move,
            captures,
            params: cparams,
            ret: get_ty(cc.ret)?,
            body: base + cc.rel_body,
            param_nodes: cc.rel_param_nodes.iter().map(|&rn| base + rn).collect(),
        });
    }
    for (rel, info) in new_closures.into_iter().enumerate() {
        let cid = base_closure_id + rel as u32;
        world.closures.push(info);
        world.closures_by_parent.entry(def).or_default().push(cid);
    }
    Some(Typeck {
        def,
        file,
        base,
        ty: ty_vec,
        res: res_vec,
        args: args_vec,
        adj: adj_vec,
        locals,
        params,
        ret,
        body: base + c.rel_body,
        iter_chains,
        body_consts,
        batch_arrays,
        read_defs: defs,
    })
}

#[derive(Default)]
struct Writer {
    buf: Vec<u8>,
}

impl Writer {
    fn bytes_raw(&mut self, data: &[u8]) {
        self.buf.extend_from_slice(data);
    }

    fn u8(&mut self, v: u8) {
        self.buf.push(v);
    }

    fn bool(&mut self, v: bool) {
        self.u8(u8::from(v));
    }

    fn u32(&mut self, v: u32) {
        self.buf.extend_from_slice(&v.to_le_bytes());
    }

    fn u64(&mut self, v: u64) {
        self.buf.extend_from_slice(&v.to_le_bytes());
    }

    fn u128(&mut self, v: u128) {
        self.buf.extend_from_slice(&v.to_le_bytes());
    }

    fn bytes(&mut self, data: &[u8]) {
        self.u32(data.len() as u32);
        self.buf.extend_from_slice(data);
    }

    fn str(&mut self, s: &str) {
        self.bytes(s.as_bytes());
    }

    fn u32_vec(&mut self, xs: &[u32]) {
        self.u32(xs.len() as u32);
        for &x in xs {
            self.u32(x);
        }
    }
}

struct Reader<'a> {
    data: &'a [u8],
    pos: usize,
}

impl<'a> Reader<'a> {
    fn new(data: &'a [u8]) -> Self {
        Self { data, pos: 0 }
    }

    fn take(&mut self, n: usize) -> Option<&'a [u8]> {
        let end = self.pos.checked_add(n)?;
        if end > self.data.len() {
            return None;
        }
        let slice = &self.data[self.pos..end];
        self.pos = end;
        Some(slice)
    }

    fn u8(&mut self) -> Option<u8> {
        Some(self.take(1)?[0])
    }

    fn bool(&mut self) -> Option<bool> {
        match self.u8()? {
            0 => Some(false),
            1 => Some(true),
            _ => None,
        }
    }

    fn u32(&mut self) -> Option<u32> {
        let b = self.take(4)?;
        Some(u32::from_le_bytes([b[0], b[1], b[2], b[3]]))
    }

    fn u64(&mut self) -> Option<u64> {
        let b = self.take(8)?;
        Some(u64::from_le_bytes([b[0], b[1], b[2], b[3], b[4], b[5], b[6], b[7]]))
    }

    fn u128(&mut self) -> Option<u128> {
        let b = self.take(16)?;
        Some(u128::from_le_bytes([
            b[0], b[1], b[2], b[3], b[4], b[5], b[6], b[7], b[8], b[9], b[10], b[11], b[12], b[13], b[14], b[15],
        ]))
    }

    fn bytes(&mut self) -> Option<Vec<u8>> {
        let len = self.u32()? as usize;
        if len > MAX_DECODE_ITEMS * 4 {
            return None;
        }
        Some(self.take(len)?.to_vec())
    }

    fn str(&mut self) -> Option<String> {
        let b = self.bytes()?;
        String::from_utf8(b).ok()
    }

    fn u32_vec(&mut self) -> Option<Vec<u32>> {
        let len = self.u32()? as usize;
        if len > MAX_DECODE_ITEMS {
            return None;
        }
        let mut out = Vec::with_capacity(len);
        for _ in 0..len {
            out.push(self.u32()?);
        }
        Some(out)
    }
}

impl CachedConstVal {
    fn encode(&self, w: &mut Writer) {
        match self {
            CachedConstVal::Int(v) => {
                w.u8(0);
                w.u128(*v);
            }
            CachedConstVal::Float(v) => {
                w.u8(1);
                w.u64(*v);
            }
            CachedConstVal::Bool(b) => {
                w.u8(2);
                w.bool(*b);
            }
            CachedConstVal::Char(c) => {
                w.u8(3);
                w.u32(*c);
            }
            CachedConstVal::Str(s) => {
                w.u8(4);
                w.str(s);
            }
            CachedConstVal::Bytes(b) => {
                w.u8(5);
                w.bytes(b);
            }
            CachedConstVal::Array(xs) => {
                w.u8(6);
                w.u32(xs.len() as u32);
                for x in xs {
                    x.encode(w);
                }
            }
            CachedConstVal::Repeat(x, n) => {
                w.u8(7);
                x.encode(w);
                w.u64(*n as u64);
            }
            CachedConstVal::Tuple(xs) => {
                w.u8(8);
                w.u32(xs.len() as u32);
                for x in xs {
                    x.encode(w);
                }
            }
            CachedConstVal::Struct(di, fs) => {
                w.u8(9);
                w.u32(*di);
                w.u32(fs.len() as u32);
                for f in fs {
                    f.encode(w);
                }
            }
            CachedConstVal::Ref(x) => {
                w.u8(10);
                x.encode(w);
            }
            CachedConstVal::FieldAddr(base, field) => {
                w.u8(15);
                w.u32(*field);
                base.encode(w);
            }
            CachedConstVal::StaticRef(di) => {
                w.u8(14);
                w.u32(*di);
            }
            CachedConstVal::StdInit(init) => {
                w.u8(11);
                match init {
                    CachedStdInit::Once => w.u8(0),
                    CachedStdInit::OnceLock => w.u8(1),
                    CachedStdInit::Mutex(v) => {
                        w.u8(2);
                        v.encode(w);
                    }
                    CachedStdInit::RwLock(v) => {
                        w.u8(3);
                        v.encode(w);
                    }
                    CachedStdInit::VecEmpty => w.u8(4),
                    CachedStdInit::BTreeMapEmpty => w.u8(5),
                }
            }
            CachedConstVal::RawBytes(b) => {
                w.u8(12);
                w.bytes(b);
            }
            CachedConstVal::Function(ty) => {
                w.u8(16);
                w.u32(*ty);
            }
            CachedConstVal::Uninit => w.u8(13),
        }
    }

    fn decode(r: &mut Reader<'_>) -> Option<Self> {
        Some(match r.u8()? {
            0 => CachedConstVal::Int(r.u128()?),
            1 => CachedConstVal::Float(r.u64()?),
            2 => CachedConstVal::Bool(r.bool()?),
            3 => CachedConstVal::Char(r.u32()?),
            4 => CachedConstVal::Str(r.str()?),
            5 => CachedConstVal::Bytes(r.bytes()?),
            6 => {
                let n = r.u32()? as usize;
                if n > MAX_DECODE_ITEMS {
                    return None;
                }
                let mut xs = Vec::with_capacity(n);
                for _ in 0..n {
                    xs.push(Self::decode(r)?);
                }
                CachedConstVal::Array(xs)
            }
            7 => {
                let x = Self::decode(r)?;
                let n = r.u64()? as usize;
                CachedConstVal::Repeat(Box::new(x), n)
            }
            8 => {
                let n = r.u32()? as usize;
                if n > MAX_DECODE_ITEMS {
                    return None;
                }
                let mut xs = Vec::with_capacity(n);
                for _ in 0..n {
                    xs.push(Self::decode(r)?);
                }
                CachedConstVal::Tuple(xs)
            }
            9 => {
                let di = r.u32()?;
                let n = r.u32()? as usize;
                if n > MAX_DECODE_ITEMS {
                    return None;
                }
                let mut fs = Vec::with_capacity(n);
                for _ in 0..n {
                    fs.push(Self::decode(r)?);
                }
                CachedConstVal::Struct(di, fs)
            }
            10 => CachedConstVal::Ref(Box::new(Self::decode(r)?)),
            14 => CachedConstVal::StaticRef(r.u32()?),
            15 => {
                let field = r.u32()?;
                CachedConstVal::FieldAddr(Box::new(Self::decode(r)?), field)
            }
            11 => CachedConstVal::StdInit(match r.u8()? {
                0 => CachedStdInit::Once,
                1 => CachedStdInit::OnceLock,
                2 => CachedStdInit::Mutex(Box::new(Self::decode(r)?)),
                3 => CachedStdInit::RwLock(Box::new(Self::decode(r)?)),
                4 => CachedStdInit::VecEmpty,
                5 => CachedStdInit::BTreeMapEmpty,
                _ => return None,
            }),
            12 => CachedConstVal::RawBytes(r.bytes()?),
            13 => CachedConstVal::Uninit,
            16 => CachedConstVal::Function(r.u32()?),
            _ => return None,
        })
    }
}

impl ItemVerdict {
    fn encode(&self, w: &mut Writer) {
        w.str(&self.item_path);
        w.u128(self.body_digest.0);
        w.u128(self.scope_digest.0);
        w.u32(self.deps.len() as u32);
        for d in &self.deps {
            match d.hash {
                Some(h) => {
                    w.u8(1);
                    w.u128(h);
                }
                None => w.u8(0),
            }
            w.str(&d.path);
            w.u128(d.digest);
        }
        let c = &self.typeck;
        w.u32(c.node_count);
        w.u32(c.defs.len() as u32);
        for d in &c.defs {
            match d.hash {
                Some(h) => {
                    w.u8(1);
                    w.u128(h);
                }
                None => w.u8(0),
            }
            w.str(&d.path);
        }
        w.u32(c.syms.len() as u32);
        for s in &c.syms {
            w.str(s);
        }
        w.u32(c.tys.len() as u32);
        for tn in &c.tys {
            match tn {
                CachedTyNode::Simple { kind, a, b, args } => {
                    w.u8(0);
                    w.u8(*kind);
                    w.u32(*a);
                    w.u32(*b);
                    w.u32_vec(args);
                }
                CachedTyNode::WithInner { kind, inner, b } => {
                    w.u8(1);
                    w.u8(*kind);
                    w.u32(*inner);
                    w.u32(*b);
                }
                CachedTyNode::ArrayConst { elem, len } => {
                    w.u8(2);
                    w.u32(*elem);
                    w.u32(*len);
                }
                CachedTyNode::WithDef { kind, def_idx, b, args } => {
                    w.u8(3);
                    w.u8(*kind);
                    w.u32(*def_idx);
                    w.u32(*b);
                    w.u32_vec(args);
                }
                CachedTyNode::Closure { rel_id, args } => {
                    w.u8(4);
                    w.u32(*rel_id);
                    w.u32_vec(args);
                }
                CachedTyNode::Dyn { preds } => {
                    w.u8(5);
                    w.u32(preds.len() as u32);
                    for (pk, th, pargs, pterm) in preds {
                        w.u8(*pk);
                        w.u128(*th);
                        w.u32_vec(pargs);
                        match pterm {
                            Some(t) => {
                                w.u8(1);
                                w.u32(*t);
                            }
                            None => w.u8(0),
                        }
                    }
                }
                CachedTyNode::ConstInt { value } => {
                    w.u8(6);
                    w.u128(*value);
                }
                CachedTyNode::ConstExpr {
                    op,
                    extra,
                    def_idx,
                    sym,
                    args,
                } => {
                    w.u8(7);
                    w.u32(*op);
                    w.u32(*extra);
                    w.u32(*def_idx);
                    w.str(sym);
                    w.u32_vec(args);
                }
            }
        }
        w.u32_vec(&c.ty);
        w.u32(c.res.len() as u32);
        for r in &c.res {
            match *r {
                CachedRes::None => w.u8(0),
                CachedRes::Local(l) => {
                    w.u8(1);
                    w.u32(l);
                }
                CachedRes::Def(d) => {
                    w.u8(2);
                    w.u32(d);
                }
                CachedRes::Field(f) => {
                    w.u8(3);
                    w.u32(f);
                }
                CachedRes::Builtin => w.u8(4),
                CachedRes::PrimConst(k, s) => {
                    w.u8(5);
                    w.u8(k);
                    w.u32(s);
                }
                CachedRes::PrimBytes(b) => {
                    w.u8(6);
                    w.u8(b);
                }
                CachedRes::Mac(m) => {
                    w.u8(7);
                    w.u8(m);
                }
                CachedRes::Combinator(cb) => {
                    w.u8(8);
                    w.u8(cb);
                }
                CachedRes::FnPtr => w.u8(9),
                CachedRes::Closure(id) => {
                    w.u8(10);
                    w.u32(id);
                }
                CachedRes::FnTraitCall => w.u8(11),
                CachedRes::BodyConst(n) => {
                    w.u8(12);
                    w.u32(n);
                }
                CachedRes::AsChunks(n, b) => {
                    w.u8(13);
                    w.u32(n);
                    w.bool(b);
                }
                CachedRes::SliceTryInto(n) => {
                    w.u8(14);
                    w.u32(n);
                }
                CachedRes::SliceEq(b) => {
                    w.u8(15);
                    w.bool(b);
                }
                CachedRes::ArrayMap(n) => {
                    w.u8(16);
                    w.u32(n);
                }
                CachedRes::ConstParam(n) => {
                    w.u8(17);
                    w.u32(n);
                }
                CachedRes::Await => w.u8(18),
                CachedRes::MacroIndex(d, l) => {
                    w.u8(19);
                    w.u32(d);
                    w.u32(l);
                }
            }
        }
        w.u32_vec(&c.args);
        w.u32(c.adj.len() as u32);
        for a in &c.adj {
            w.u8(a.derefs);
            w.u8(a.autoref);
            w.u8(a.overloaded);
            match a.coerce {
                CachedCoerce::None => w.u8(0),
                CachedCoerce::NeverToAny => w.u8(1),
                CachedCoerce::Unsize => w.u8(2),
                CachedCoerce::UnsizeDyn(t) => {
                    w.u8(3);
                    w.u32(t);
                }
                CachedCoerce::MutToConst => w.u8(4),
                CachedCoerce::RefToPtr => w.u8(5),
                CachedCoerce::ClosureToFnPtr => w.u8(6),
                CachedCoerce::FnItemToFnPtr => w.u8(7),
            }
        }
        w.u32(c.locals.len() as u32);
        for l in &c.locals {
            w.u32(l.name_sym);
            w.u32(l.ty);
            w.bool(l.mutable);
            w.u8(l.by_ref);
            w.u32(l.rel_node);
        }
        w.u32_vec(&c.rel_params);
        w.u32(c.ret);
        w.u32(c.rel_body);
        w.u32(c.iter_chains.len() as u32);
        for ch in &c.iter_chains {
            w.u32(ch.rel_key);
            w.u32(ch.rel_base);
            w.u32(ch.base_iter_ty);
            w.u32(ch.base_item_ty);
            w.bool(ch.builtin_base);
            w.u32(ch.into_iter_def);
            w.u32(ch.out_item_ty);
            w.u32(ch.stages.len() as u32);
            for st in &ch.stages {
                match *st {
                    CachedIterStage::Filter(n) => {
                        w.u8(0);
                        w.u32(n);
                    }
                    CachedIterStage::Map(n, t) => {
                        w.u8(1);
                        w.u32(n);
                        w.u32(t);
                    }
                    CachedIterStage::FilterMap(n, a, b) => {
                        w.u8(2);
                        w.u32(n);
                        w.u32(a);
                        w.u32(b);
                    }
                    CachedIterStage::TakeWhile(n) => {
                        w.u8(3);
                        w.u32(n);
                    }
                    CachedIterStage::SkipWhile(n) => {
                        w.u8(4);
                        w.u32(n);
                    }
                    CachedIterStage::Inspect(n) => {
                        w.u8(5);
                        w.u32(n);
                    }
                    CachedIterStage::Enumerate => w.u8(6),
                    CachedIterStage::Take(n) => {
                        w.u8(7);
                        w.u32(n);
                    }
                    CachedIterStage::Skip(n) => {
                        w.u8(8);
                        w.u32(n);
                    }
                    CachedIterStage::Copied(t) => {
                        w.u8(9);
                        w.u32(t);
                    }
                    CachedIterStage::Cloned(t, d) => {
                        w.u8(10);
                        w.u32(t);
                        w.u32(d);
                    }
                }
            }
        }
        w.u32(c.body_consts.len() as u32);
        for (rk, ti, cv) in &c.body_consts {
            w.u32(*rk);
            w.u32(*ti);
            cv.encode(w);
        }
        w.u32(c.batch_arrays.len() as u32);
        for (rk, raw) in &c.batch_arrays {
            w.u32(*rk);
            w.bytes(raw);
        }
        w.u32(c.closures.len() as u32);
        for cc in &c.closures {
            w.u32(cc.rel_node);
            w.u8(cc.kind);
            w.bool(cc.is_move);
            w.u32(cc.captures.len() as u32);
            for cap in &cc.captures {
                w.u32(cap.local);
                w.u8(cap.mode);
                w.u32(cap.ty);
            }
            w.u32_vec(&cc.params);
            w.u32(cc.ret);
            w.u32(cc.rel_body);
            w.u32_vec(&cc.rel_param_nodes);
        }
    }

    fn decode(r: &mut Reader<'_>) -> Option<Self> {
        let item_path = r.str()?;
        let body_digest = ReadDigest(r.u128()?);
        let scope_digest = ReadDigest(r.u128()?);
        let deps_len = r.u32()? as usize;
        if deps_len > MAX_DECODE_ITEMS {
            return None;
        }
        let mut deps = Vec::with_capacity(deps_len);
        for _ in 0..deps_len {
            let hash = match r.u8()? {
                0 => None,
                1 => Some(r.u128()?),
                _ => return None,
            };
            deps.push(ReadDep {
                hash,
                path: r.str()?,
                digest: r.u128()?,
            });
        }
        let node_count = r.u32()?;
        let defs_len = r.u32()? as usize;
        if defs_len > MAX_DECODE_ITEMS {
            return None;
        }
        let mut defs = Vec::with_capacity(defs_len);
        for _ in 0..defs_len {
            let hash = match r.u8()? {
                0 => None,
                1 => Some(r.u128()?),
                _ => return None,
            };
            defs.push(CachedDef { hash, path: r.str()? });
        }
        let syms_len = r.u32()? as usize;
        if syms_len > MAX_DECODE_ITEMS {
            return None;
        }
        let mut syms = Vec::with_capacity(syms_len);
        for _ in 0..syms_len {
            syms.push(r.str()?);
        }
        let tys_len = r.u32()? as usize;
        if tys_len > MAX_DECODE_ITEMS {
            return None;
        }
        let mut tys = Vec::with_capacity(tys_len);
        for _ in 0..tys_len {
            let tn = match r.u8()? {
                0 => CachedTyNode::Simple {
                    kind: r.u8()?,
                    a: r.u32()?,
                    b: r.u32()?,
                    args: r.u32_vec()?,
                },
                1 => CachedTyNode::WithInner {
                    kind: r.u8()?,
                    inner: r.u32()?,
                    b: r.u32()?,
                },
                2 => CachedTyNode::ArrayConst {
                    elem: r.u32()?,
                    len: r.u32()?,
                },
                3 => CachedTyNode::WithDef {
                    kind: r.u8()?,
                    def_idx: r.u32()?,
                    b: r.u32()?,
                    args: r.u32_vec()?,
                },
                4 => CachedTyNode::Closure {
                    rel_id: r.u32()?,
                    args: r.u32_vec()?,
                },
                5 => {
                    let plen = r.u32()? as usize;
                    if plen > MAX_DECODE_ITEMS {
                        return None;
                    }
                    let mut preds = Vec::with_capacity(plen);
                    for _ in 0..plen {
                        let pk = r.u8()?;
                        let th = r.u128()?;
                        let pargs = r.u32_vec()?;
                        let pterm = match r.u8()? {
                            0 => None,
                            1 => Some(r.u32()?),
                            _ => return None,
                        };
                        preds.push((pk, th, pargs, pterm));
                    }
                    CachedTyNode::Dyn { preds }
                }
                6 => CachedTyNode::ConstInt { value: r.u128()? },
                7 => CachedTyNode::ConstExpr {
                    op: r.u32()?,
                    extra: r.u32()?,
                    def_idx: r.u32()?,
                    sym: r.str()?,
                    args: r.u32_vec()?,
                },
                _ => return None,
            };
            tys.push(tn);
        }
        let ty = r.u32_vec()?;
        let res_len = r.u32()? as usize;
        if res_len > MAX_DECODE_ITEMS {
            return None;
        }
        let mut res = Vec::with_capacity(res_len);
        for _ in 0..res_len {
            let cr = match r.u8()? {
                0 => CachedRes::None,
                1 => CachedRes::Local(r.u32()?),
                2 => CachedRes::Def(r.u32()?),
                3 => CachedRes::Field(r.u32()?),
                4 => CachedRes::Builtin,
                5 => CachedRes::PrimConst(r.u8()?, r.u32()?),
                6 => CachedRes::PrimBytes(r.u8()?),
                7 => CachedRes::Mac(r.u8()?),
                8 => CachedRes::Combinator(r.u8()?),
                9 => CachedRes::FnPtr,
                10 => CachedRes::Closure(r.u32()?),
                11 => CachedRes::FnTraitCall,
                12 => CachedRes::BodyConst(r.u32()?),
                13 => CachedRes::AsChunks(r.u32()?, r.bool()?),
                14 => CachedRes::SliceTryInto(r.u32()?),
                15 => CachedRes::SliceEq(r.bool()?),
                16 => CachedRes::ArrayMap(r.u32()?),
                17 => CachedRes::ConstParam(r.u32()?),
                18 => CachedRes::Await,
                19 => CachedRes::MacroIndex(r.u32()?, r.u32()?),
                _ => return None,
            };
            res.push(cr);
        }
        let args = r.u32_vec()?;
        let adj_len = r.u32()? as usize;
        if adj_len > MAX_DECODE_ITEMS {
            return None;
        }
        let mut adj = Vec::with_capacity(adj_len);
        for _ in 0..adj_len {
            let derefs = r.u8()?;
            let autoref = r.u8()?;
            let overloaded = r.u8()?;
            let coerce = match r.u8()? {
                0 => CachedCoerce::None,
                1 => CachedCoerce::NeverToAny,
                2 => CachedCoerce::Unsize,
                3 => CachedCoerce::UnsizeDyn(r.u32()?),
                4 => CachedCoerce::MutToConst,
                5 => CachedCoerce::RefToPtr,
                6 => CachedCoerce::ClosureToFnPtr,
                7 => CachedCoerce::FnItemToFnPtr,
                _ => return None,
            };
            adj.push(CachedAdj {
                derefs,
                autoref,
                coerce,
                overloaded,
            });
        }
        let locals_len = r.u32()? as usize;
        if locals_len > MAX_DECODE_ITEMS {
            return None;
        }
        let mut locals = Vec::with_capacity(locals_len);
        for _ in 0..locals_len {
            locals.push(CachedLocal {
                name_sym: r.u32()?,
                ty: r.u32()?,
                mutable: r.bool()?,
                by_ref: r.u8()?,
                rel_node: r.u32()?,
            });
        }
        let rel_params = r.u32_vec()?;
        let ret = r.u32()?;
        let rel_body = r.u32()?;
        let chains_len = r.u32()? as usize;
        if chains_len > MAX_DECODE_ITEMS {
            return None;
        }
        let mut iter_chains = Vec::with_capacity(chains_len);
        for _ in 0..chains_len {
            let rel_key = r.u32()?;
            let rel_base = r.u32()?;
            let base_iter_ty = r.u32()?;
            let base_item_ty = r.u32()?;
            let builtin_base = r.bool()?;
            let into_iter_def = r.u32()?;
            let out_item_ty = r.u32()?;
            let slen = r.u32()? as usize;
            if slen > MAX_DECODE_ITEMS {
                return None;
            }
            let mut stages = Vec::with_capacity(slen);
            for _ in 0..slen {
                let st = match r.u8()? {
                    0 => CachedIterStage::Filter(r.u32()?),
                    1 => CachedIterStage::Map(r.u32()?, r.u32()?),
                    2 => CachedIterStage::FilterMap(r.u32()?, r.u32()?, r.u32()?),
                    3 => CachedIterStage::TakeWhile(r.u32()?),
                    4 => CachedIterStage::SkipWhile(r.u32()?),
                    5 => CachedIterStage::Inspect(r.u32()?),
                    6 => CachedIterStage::Enumerate,
                    7 => CachedIterStage::Take(r.u32()?),
                    8 => CachedIterStage::Skip(r.u32()?),
                    9 => CachedIterStage::Copied(r.u32()?),
                    10 => CachedIterStage::Cloned(r.u32()?, r.u32()?),
                    _ => return None,
                };
                stages.push(st);
            }
            iter_chains.push(CachedIterChain {
                rel_key,
                rel_base,
                base_iter_ty,
                base_item_ty,
                builtin_base,
                into_iter_def,
                stages,
                out_item_ty,
            });
        }
        let bc_len = r.u32()? as usize;
        if bc_len > MAX_DECODE_ITEMS {
            return None;
        }
        let mut body_consts = Vec::with_capacity(bc_len);
        for _ in 0..bc_len {
            body_consts.push((r.u32()?, r.u32()?, CachedConstVal::decode(r)?));
        }
        let ba_len = r.u32()? as usize;
        if ba_len > MAX_DECODE_ITEMS {
            return None;
        }
        let mut batch_arrays = Vec::with_capacity(ba_len);
        for _ in 0..ba_len {
            batch_arrays.push((r.u32()?, r.bytes()?));
        }
        let cl_len = r.u32()? as usize;
        if cl_len > MAX_DECODE_ITEMS {
            return None;
        }
        let mut closures = Vec::with_capacity(cl_len);
        for _ in 0..cl_len {
            let rel_node = r.u32()?;
            let kind = r.u8()?;
            let is_move = r.bool()?;
            let cap_len = r.u32()? as usize;
            if cap_len > MAX_DECODE_ITEMS {
                return None;
            }
            let mut captures = Vec::with_capacity(cap_len);
            for _ in 0..cap_len {
                captures.push(CachedClosureCapture {
                    local: r.u32()?,
                    mode: r.u8()?,
                    ty: r.u32()?,
                });
            }
            let params = r.u32_vec()?;
            let ret = r.u32()?;
            let rel_body = r.u32()?;
            let rel_param_nodes = r.u32_vec()?;
            closures.push(CachedClosureInfo {
                rel_node,
                kind,
                is_move,
                captures,
                params,
                ret,
                rel_body,
                rel_param_nodes,
            });
        }
        Some(ItemVerdict {
            item_path,
            body_digest,
            scope_digest,
            deps,
            typeck: CachedTypeck {
                node_count,
                defs,
                syms,
                tys,
                ty,
                res,
                args,
                adj,
                locals,
                rel_params,
                ret,
                rel_body,
                iter_chains,
                body_consts,
                batch_arrays,
                closures,
            },
        })
    }
}
