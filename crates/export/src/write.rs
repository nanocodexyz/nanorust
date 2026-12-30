use crate::schema::{self, NONE, Op, TAG_CONST, TAG_REGION, TAG_TY};
use crate::section::{S, SECTION_COUNT, WIDTH_BYTES};
use crate::{HEADER_BYTES, MAGIC, SECTION_ALIGN_BYTES, SECTION_ENTRY_BYTES, VERSION};
use nanorust_syntax::hash::Hasher;
use std::collections::HashMap;
use std::hash::{BuildHasherDefault, Hasher as StdHasher};

#[derive(Default, Clone, Copy)]
pub struct FastHasher {
    state: u64,
}

const FAST_SEED: u64 = 0x51_7c_c1_b7_27_22_0a_95;

impl StdHasher for FastHasher {
    #[inline]
    fn write(&mut self, bytes: &[u8]) {
        let (chunks, rest) = bytes.as_chunks::<8>();
        for chunk in chunks {
            self.write_u64(u64::from_le_bytes(*chunk));
        }
        for &byte in rest {
            self.write_u64(byte as u64);
        }
    }

    #[inline]
    fn write_u64(&mut self, value: u64) {
        self.state = (self.state.rotate_left(5) ^ value).wrapping_mul(FAST_SEED);
    }

    #[inline]
    fn write_u32(&mut self, value: u32) {
        self.write_u64(value as u64);
    }

    #[inline]
    fn write_u8(&mut self, value: u8) {
        self.write_u64(value as u64);
    }

    #[inline]
    fn write_u128(&mut self, value: u128) {
        self.write_u64(value as u64);
        self.write_u64((value >> 64) as u64);
    }

    #[inline]
    fn write_usize(&mut self, value: usize) {
        self.write_u64(value as u64);
    }

    #[inline]
    fn finish(&self) -> u64 {
        self.state ^ (self.state >> 32)
    }
}

pub type FastMap<K, V> = HashMap<K, V, BuildHasherDefault<FastHasher>>;

const CSR: [(S, S); 11] = [
    (S::MirLocalStart, S::LocalTy),
    (S::MirBlockStart, S::BlockCode),
    (S::AllocByteStart, S::AllocBytes),
    (S::AllocProvStart, S::ProvOffset),
    (S::ListStart, S::ListItem),
    (S::GenParamStart, S::ParamName),
    (S::AdtVariantStart, S::VarDef),
    (S::VarFieldStart, S::FieldDef),
    (S::LayFieldStart, S::FieldOffset),
    (S::LayVariantStart, S::VariantLayout),
    (S::AbiArgStart, S::ArgMode),
];

const CAST_CSR: (S, S) = (S::ArgCastStart, S::CastOffset);

const EMPTY_SLOT: u64 = u64::MAX;

#[inline]
fn hash_bytes_fast(bytes: &[u8]) -> u64 {
    let mut h = FastHasher::default();
    h.write(bytes);
    h.finish()
}

#[inline]
fn hash_u32s_fast(items: &[u32]) -> u64 {
    let mut h = FastHasher::default();
    h.write_usize(items.len());
    for &item in items {
        h.write_u32(item);
    }
    h.finish()
}

pub struct Builder {
    cols: Vec<Vec<u8>>,
    str_slots: Vec<u64>,
    str_count: usize,
    list_slots: Vec<u64>,
    list_count: usize,
    defs: FastMap<u128, u32>,
    def_hashes: Vec<u128>,
    tys: FastMap<(u8, u32, u32, u32, u32), u32>,
    ty_hashes: Vec<u128>,
    regions: FastMap<(u8, u32, u32), u32>,
    region_hashes: Vec<u128>,
    consts: FastMap<(u8, u32, u32, u32, u128), u32>,
    const_hashes: Vec<u128>,
    preds: FastMap<(u8, u32, u32, u32, u32), u32>,
    pred_hashes: Vec<u128>,
    scalars: FastMap<(u8, u8, u128, u128), u32>,
    scratch_def_order: Vec<(u128, u32)>,
    scratch_impl_order: Vec<(u128, u128, u32)>,
    scratch_u32: Vec<u32>,
}

impl Default for Builder {
    fn default() -> Builder {
        Builder::new()
    }
}

impl Builder {
    pub fn new() -> Builder {
        let mut builder = Builder {
            cols: (0..SECTION_COUNT).map(|_| Vec::new()).collect(),
            str_slots: vec![EMPTY_SLOT; 1024],
            str_count: 0,
            list_slots: vec![EMPTY_SLOT; 512],
            list_count: 0,
            defs: FastMap::default(),
            def_hashes: Vec::new(),
            tys: FastMap::default(),
            ty_hashes: Vec::new(),
            regions: FastMap::default(),
            region_hashes: Vec::new(),
            consts: FastMap::default(),
            const_hashes: Vec::new(),
            preds: FastMap::default(),
            pred_hashes: Vec::new(),
            scalars: FastMap::default(),
            scratch_def_order: Vec::new(),
            scratch_impl_order: Vec::new(),
            scratch_u32: Vec::new(),
        };
        builder.str("");
        builder.list(&[]);
        builder
    }

    pub fn rows(&self, section: S) -> u32 {
        let width = WIDTH_BYTES[section as usize] as usize;
        (self.cols[section as usize].len() / width) as u32
    }

    #[inline]
    pub fn push(&mut self, section: S, value: u128) {
        let width = WIDTH_BYTES[section as usize] as usize;
        assert!(
            width == 16 || value >> (width * 8) == 0,
            "{section:?} value {value} past width {width}"
        );
        self.cols[section as usize].extend_from_slice(&value.to_le_bytes()[..width]);
    }

    #[inline]
    pub fn push_u8(&mut self, section: S, value: u8) {
        debug_assert_eq!(WIDTH_BYTES[section as usize], 1);
        self.cols[section as usize].push(value);
    }

    #[inline]
    pub fn push_u32(&mut self, section: S, value: u32) {
        debug_assert_eq!(WIDTH_BYTES[section as usize], 4);
        self.cols[section as usize].extend_from_slice(&value.to_le_bytes());
    }

    #[inline]
    pub fn push_u32_slice(&mut self, section: S, values: &[u32]) {
        debug_assert_eq!(WIDTH_BYTES[section as usize], 4);
        let col = &mut self.cols[section as usize];
        #[cfg(target_endian = "little")]
        {
            let raw = unsafe { std::slice::from_raw_parts(values.as_ptr().cast::<u8>(), values.len() * 4) };
            col.extend_from_slice(raw);
        }
        #[cfg(not(target_endian = "little"))]
        {
            col.reserve(values.len() * 4);
            for &value in values {
                col.extend_from_slice(&value.to_le_bytes());
            }
        }
    }

    #[inline]
    pub fn push_u128(&mut self, section: S, value: u128) {
        debug_assert_eq!(WIDTH_BYTES[section as usize], 16);
        self.cols[section as usize].extend_from_slice(&value.to_le_bytes());
    }

    #[inline]
    pub fn push_bytes(&mut self, section: S, bytes: &[u8]) {
        assert!(WIDTH_BYTES[section as usize] == 1);
        self.cols[section as usize].extend_from_slice(bytes);
    }

    #[inline]
    pub fn get_u32(&self, section: S, row: u32) -> u32 {
        debug_assert_eq!(WIDTH_BYTES[section as usize], 4);
        let at = row as usize * 4;
        let bytes = &self.cols[section as usize][at..at + 4];
        u32::from_le_bytes([bytes[0], bytes[1], bytes[2], bytes[3]])
    }

    #[inline]
    fn get_u128(&self, section: S, row: u32) -> u128 {
        debug_assert_eq!(WIDTH_BYTES[section as usize], 16);
        let at = row as usize * 16;
        let bytes = &self.cols[section as usize][at..at + 16];
        u128::from_le_bytes(bytes.try_into().expect("16 bytes"))
    }

    pub fn set(&mut self, section: S, row: u32, value: u128) {
        let width = WIDTH_BYTES[section as usize] as usize;
        assert!(width == 16 || value >> (width * 8) == 0);
        let at = row as usize * width;
        self.cols[section as usize][at..at + width].copy_from_slice(&value.to_le_bytes()[..width]);
    }

    pub fn get(&self, section: S, row: u32) -> u128 {
        let width = WIDTH_BYTES[section as usize] as usize;
        let at = row as usize * width;
        let mut bytes = [0u8; 16];
        bytes[..width].copy_from_slice(&self.cols[section as usize][at..at + width]);
        u128::from_le_bytes(bytes)
    }

    #[inline]
    pub fn open(&mut self, start: S) {
        let target = match start {
            S::MirLocalStart => S::LocalTy,
            S::MirBlockStart => S::BlockCode,
            S::AllocByteStart => S::AllocBytes,
            S::AllocProvStart => S::ProvOffset,
            S::ListStart => S::ListItem,
            S::GenParamStart => S::ParamName,
            S::AdtVariantStart => S::VarDef,
            S::VarFieldStart => S::FieldDef,
            S::LayFieldStart => S::FieldOffset,
            S::LayVariantStart => S::VariantLayout,
            S::AbiArgStart => S::ArgMode,
            S::ArgCastStart => S::CastOffset,
            _ => panic!("not a CSR start section: {start:?}"),
        };
        let rows = self.rows(target);
        self.push_u32(start, rows);
    }

    #[inline]
    fn str_bytes_of(&self, id: u32) -> &[u8] {
        let start = if id == 0 { 0 } else { self.get_u32(S::StrEnd, id - 1) as usize };
        let end = self.get_u32(S::StrEnd, id) as usize;
        &self.cols[S::StrBytes as usize][start..end]
    }

    fn grow_str_slots(&mut self) {
        let new_len = (self.str_slots.len() * 2).max(64);
        let mask = new_len - 1;
        let mut slots = vec![EMPTY_SLOT; new_len];
        for &slot in &self.str_slots {
            if slot == EMPTY_SLOT {
                continue;
            }
            let mut idx = ((slot >> 32) as usize) & mask;
            while slots[idx] != EMPTY_SLOT {
                idx = (idx + 1) & mask;
            }
            slots[idx] = slot;
        }
        self.str_slots = slots;
    }

    pub fn str(&mut self, text: &str) -> u32 {
        let bytes = text.as_bytes();
        let tag = hash_bytes_fast(bytes) as u32;
        let mask = self.str_slots.len() - 1;
        let mut idx = (tag as usize) & mask;
        loop {
            let slot = self.str_slots[idx];
            if slot == EMPTY_SLOT {
                break;
            }
            if (slot >> 32) as u32 == tag {
                let existing = slot as u32;
                if self.str_bytes_of(existing) == bytes {
                    return existing;
                }
            }
            idx = (idx + 1) & mask;
        }
        let id = self.rows(S::StrEnd);
        assert!(id < u32::MAX);
        self.cols[S::StrBytes as usize].extend_from_slice(bytes);
        let end = self.cols[S::StrBytes as usize].len();
        assert!(end <= u32::MAX as usize);
        self.push_u32(S::StrEnd, end as u32);
        self.str_slots[idx] = ((tag as u64) << 32) | (id as u64);
        self.str_count += 1;
        if self.str_count * 10 >= self.str_slots.len() * 7 {
            self.grow_str_slots();
        }
        id
    }

    pub fn string(&self, id: u32) -> &str {
        std::str::from_utf8(self.str_bytes_of(id)).expect("interned strings are UTF-8")
    }

    #[inline]
    fn list_bounds_of(&self, id: u32) -> (usize, usize) {
        let start = self.get_u32(S::ListStart, id) as usize;
        let count = self.rows(S::ListStart);
        let end = if id + 1 < count {
            self.get_u32(S::ListStart, id + 1) as usize
        } else {
            self.rows(S::ListItem) as usize
        };
        (start, end)
    }

    #[inline]
    fn list_eq(&self, id: u32, items: &[u32]) -> bool {
        let (start, end) = self.list_bounds_of(id);
        if end - start != items.len() {
            return false;
        }
        let raw = &self.cols[S::ListItem as usize];
        for (i, &want) in items.iter().enumerate() {
            let at = (start + i) * 4;
            let got = u32::from_le_bytes([raw[at], raw[at + 1], raw[at + 2], raw[at + 3]]);
            if got != want {
                return false;
            }
        }
        true
    }

    fn grow_list_slots(&mut self) {
        let new_len = (self.list_slots.len() * 2).max(64);
        let mask = new_len - 1;
        let mut slots = vec![EMPTY_SLOT; new_len];
        for &slot in &self.list_slots {
            if slot == EMPTY_SLOT {
                continue;
            }
            let mut idx = ((slot >> 32) as usize) & mask;
            while slots[idx] != EMPTY_SLOT {
                idx = (idx + 1) & mask;
            }
            slots[idx] = slot;
        }
        self.list_slots = slots;
    }

    pub fn list(&mut self, items: &[u32]) -> u32 {
        let tag = hash_u32s_fast(items) as u32;
        let mask = self.list_slots.len() - 1;
        let mut idx = (tag as usize) & mask;
        loop {
            let slot = self.list_slots[idx];
            if slot == EMPTY_SLOT {
                break;
            }
            if (slot >> 32) as u32 == tag {
                let existing = slot as u32;
                if self.list_eq(existing, items) {
                    return existing;
                }
            }
            idx = (idx + 1) & mask;
        }
        let id = self.rows(S::ListStart);
        assert!(id < u32::MAX);
        self.open(S::ListStart);
        self.push_u32_slice(S::ListItem, items);
        self.list_slots[idx] = ((tag as u64) << 32) | (id as u64);
        self.list_count += 1;
        if self.list_count * 10 >= self.list_slots.len() * 7 {
            self.grow_list_slots();
        }
        id
    }

    pub fn list_items(&self, list: u32) -> Vec<u32> {
        let start = self.get(S::ListStart, list) as u32;
        let end = if list + 1 < self.rows(S::ListStart) {
            self.get(S::ListStart, list + 1) as u32
        } else {
            self.rows(S::ListItem)
        };
        (start..end).map(|at| self.get(S::ListItem, at) as u32).collect()
    }

    pub fn def_of(&self, hash: u128) -> Option<u32> {
        self.defs.get(&hash).copied()
    }

    pub fn def(&mut self, hash: u128, path: &str, name: &str, kind: schema::DefKind, krate: &str, flags: u8) -> u32 {
        if let Some(&id) = self.defs.get(&hash) {
            return id;
        }
        let krate = self.str(krate);
        self.def_with_krate(hash, path, name, kind, krate, flags)
    }

    pub fn def_with_krate(&mut self, hash: u128, path: &str, name: &str, kind: schema::DefKind, krate: u32, flags: u8) -> u32 {
        if let Some(&id) = self.defs.get(&hash) {
            return id;
        }
        let id = self.rows(S::DefHash);
        let path = self.str(path);
        let name = self.str(name);
        self.push_u128(S::DefHash, hash);
        self.push_u32(S::DefPath, path);
        self.push_u32(S::DefName, name);
        self.push_u8(S::DefKind, kind as u8);
        self.push_u32(S::DefParent, NONE);
        self.push_u32(S::DefKrate, krate);
        self.push_u8(S::DefFlags, flags);
        self.push_u32(S::DefGenerics, NONE);
        self.push_u32(S::DefType, NONE);
        self.push_u32(S::DefExtra, NONE);
        self.push_u32(S::DefKernel, NONE);
        self.push_u32(S::DefSpanFile, NONE);
        self.push_u32(S::DefSpanLo, 0);
        self.push_u32(S::DefSpanHi, 0);
        self.defs.insert(hash, id);
        self.def_hashes.push(hash);
        id
    }

    pub fn def_hash(&self, def: u32) -> u128 {
        self.def_hashes[def as usize]
    }

    fn op_hash(&self, hasher: &mut Hasher, op: Op, value: u32) {
        if value == NONE && op != Op::Int {
            hasher.word(u64::MAX);
            return;
        }
        match op {
            Op::Int => hasher.word(value as u64),
            Op::Def => word128(hasher, self.def_hashes[value as usize]),
            Op::Ty => word128(hasher, self.ty_hashes[value as usize]),
            Op::Region => word128(hasher, self.region_hashes[value as usize]),
            Op::Const => word128(hasher, self.const_hashes[value as usize]),
            Op::Str => hasher.bytes(self.str_bytes_of(value)),
            Op::Arg => word128(hasher, self.arg_hash(value)),
        }
    }

    pub fn arg_hash(&self, arg: u32) -> u128 {
        let (tag, id) = schema::untag(arg);
        match tag {
            TAG_TY => self.ty_hashes[id as usize],
            TAG_REGION => self.region_hashes[id as usize],
            TAG_CONST => self.const_hashes[id as usize],
            _ => self.pred_hashes[id as usize],
        }
    }

    fn list_hash(&self, hasher: &mut Hasher, list: u32) {
        let start = self.get_u32(S::ListStart, list);
        let end = if list + 1 < self.rows(S::ListStart) {
            self.get_u32(S::ListStart, list + 1)
        } else {
            self.rows(S::ListItem)
        };
        hasher.word((end - start) as u64);
        let bytes = &self.cols[S::ListItem as usize];
        for at in start as usize..end as usize {
            let off = at * 4;
            let item = u32::from_le_bytes([bytes[off], bytes[off + 1], bytes[off + 2], bytes[off + 3]]);
            word128(hasher, self.arg_hash(item));
        }
    }

    pub fn ty_hash(&self, ty: u32) -> u128 {
        self.ty_hashes[ty as usize]
    }

    pub fn ty(&mut self, kind: schema::Ty, a: u32, b: u32, c: u32, list: u32) -> u32 {
        let key = (kind as u8, a, b, c, list);
        if let Some(&id) = self.tys.get(&key) {
            return id;
        }
        let mut hasher = Hasher::new();
        hasher.word(0x7479_7065 ^ ((kind as u64) << 32));
        let ops = kind.ops();
        self.op_hash(&mut hasher, ops[0], a);
        self.op_hash(&mut hasher, ops[1], b);
        self.op_hash(&mut hasher, ops[2], c);
        self.list_hash(&mut hasher, list);
        let id = self.rows(S::TyKind);
        assert!(id <= schema::ID_MAX);
        self.push_u8(S::TyKind, kind as u8);
        self.push_u32(S::TyA, a);
        self.push_u32(S::TyB, b);
        self.push_u32(S::TyC, c);
        self.push_u32(S::TyList, list);
        let hash = hasher.finish();
        self.push_u128(S::TyHash, hash);
        self.ty_hashes.push(hash);
        self.tys.insert(key, id);
        id
    }

    pub fn region(&mut self, kind: schema::Region, a: u32, b: u32) -> u32 {
        let key = (kind as u8, a, b);
        if let Some(&id) = self.regions.get(&key) {
            return id;
        }
        let mut hasher = Hasher::new();
        hasher.word(0x7265_6769 ^ ((kind as u64) << 32));
        let ops = kind.ops();
        self.op_hash(&mut hasher, ops[0], a);
        self.op_hash(&mut hasher, ops[1], b);
        let id = self.rows(S::RegKind);
        self.push_u8(S::RegKind, kind as u8);
        self.push_u32(S::RegA, a);
        self.push_u32(S::RegB, b);
        let hash = hasher.finish();
        self.push_u128(S::RegHash, hash);
        self.region_hashes.push(hash);
        self.regions.insert(key, id);
        id
    }

    pub fn konst(&mut self, kind: schema::Const, a: u32, b: u32, list: u32, value: u128) -> u32 {
        let key = (kind as u8, a, b, list, value);
        if let Some(&id) = self.consts.get(&key) {
            return id;
        }
        let mut hasher = Hasher::new();
        hasher.word(0x636f_6e73 ^ ((kind as u64) << 32));
        let ops = kind.ops();
        self.op_hash(&mut hasher, ops[0], a);
        self.op_hash(&mut hasher, ops[1], b);
        self.list_hash(&mut hasher, list);
        word128(&mut hasher, value);
        let id = self.rows(S::ConstKind);
        self.push_u8(S::ConstKind, kind as u8);
        self.push_u32(S::ConstA, a);
        self.push_u32(S::ConstB, b);
        self.push_u32(S::ConstList, list);
        self.push_u128(S::ConstValue, value);
        let hash = hasher.finish();
        self.push_u128(S::ConstHash, hash);
        self.const_hashes.push(hash);
        self.consts.insert(key, id);
        id
    }

    pub fn pred(&mut self, kind: schema::Pred, def: u32, list: u32, term: u32, bound: u32) -> u32 {
        let key = (kind as u8, def, list, term, bound);
        if let Some(&id) = self.preds.get(&key) {
            return id;
        }
        let mut hasher = Hasher::new();
        hasher.word(0x7072_6564 ^ ((kind as u64) << 32));
        self.op_hash(&mut hasher, Op::Def, def);
        self.list_hash(&mut hasher, list);
        self.op_hash(&mut hasher, kind.term_op(), term);
        hasher.word(bound as u64);
        let id = self.rows(S::PredKind);
        self.push_u8(S::PredKind, kind as u8);
        self.push_u32(S::PredDef, def);
        self.push_u32(S::PredList, list);
        self.push_u32(S::PredTerm, term);
        self.push_u32(S::PredBound, bound);
        let hash = hasher.finish();
        self.push_u128(S::PredHash, hash);
        self.pred_hashes.push(hash);
        self.preds.insert(key, id);
        id
    }

    pub fn scalar(&mut self, prim: u8, flags: u8, start: u128, end: u128) -> u32 {
        let key = (prim, flags, start, end);
        if let Some(&id) = self.scalars.get(&key) {
            return id;
        }
        let id = self.rows(S::ScPrim);
        self.push_u8(S::ScPrim, prim);
        self.push_u8(S::ScFlags, flags);
        self.push_u128(S::ScStart, start);
        self.push_u128(S::ScEnd, end);
        self.scalars.insert(key, id);
        id
    }

    pub fn clear(&mut self) {
        for col in &mut self.cols {
            col.clear();
        }
        self.str_slots.fill(EMPTY_SLOT);
        self.str_count = 0;
        self.list_slots.fill(EMPTY_SLOT);
        self.list_count = 0;
        self.defs.clear();
        self.def_hashes.clear();
        self.tys.clear();
        self.ty_hashes.clear();
        self.regions.clear();
        self.region_hashes.clear();
        self.consts.clear();
        self.const_hashes.clear();
        self.preds.clear();
        self.pred_hashes.clear();
        self.scalars.clear();
        self.str("");
        self.list(&[]);
    }

    pub fn crate_cfg(&mut self, cfg: &[(String, Option<String>)]) {
        let mut pairs = Vec::with_capacity(cfg.len() * 2);
        for (key, value) in cfg {
            pairs.push(self.str(key));
            pairs.push(value.as_deref().map_or(NONE, |v| self.str(v)));
        }
        let list = self.list(&pairs);
        while self.rows(S::Meta) < schema::META_CFG_LIST {
            self.push(S::Meta, 0);
        }
        assert_eq!(self.rows(S::Meta), schema::META_CFG_LIST);
        self.push(S::Meta, u128::from(list));
    }

    pub fn finish(mut self, krate: &str, stable_crate_id: u64, out: &mut Vec<u8>) {
        self.finish_reusable(krate, stable_crate_id, out);
    }

    pub fn finish_reusable(&mut self, krate: &str, stable_crate_id: u64, out: &mut Vec<u8>) {
        let krate = self.str(krate);
        self.scratch_def_order.clear();
        self.scratch_def_order.reserve(self.def_hashes.len());
        for (def, &hash) in self.def_hashes.iter().enumerate() {
            self.scratch_def_order.push((hash, def as u32));
        }
        self.scratch_def_order.sort_unstable_by_key(|&(hash, _)| hash);
        self.scratch_u32.clear();
        self.scratch_u32.reserve(self.scratch_def_order.len());
        for &(_, def) in &self.scratch_def_order {
            self.scratch_u32.push(def);
        }
        let mut def_by_hash = std::mem::take(&mut self.scratch_u32);
        self.push_u32_slice(S::DefByHash, &def_by_hash);
        let impl_count = self.rows(S::ImplDef);
        self.scratch_impl_order.clear();
        self.scratch_impl_order.reserve(impl_count as usize);
        for row in 0..impl_count {
            let trait_def = self.get_u32(S::ImplTrait, row);
            let trait_hash = if trait_def == NONE {
                0
            } else {
                self.def_hashes[trait_def as usize]
            };
            self.scratch_impl_order.push((trait_hash, self.get_u128(S::ImplSimple, row), row));
        }
        self.scratch_impl_order.sort_unstable();
        def_by_hash.clear();
        def_by_hash.reserve(self.scratch_impl_order.len());
        for &(_, _, row) in &self.scratch_impl_order {
            def_by_hash.push(row);
        }
        self.push_u32_slice(S::ImplOrder, &def_by_hash);
        self.scratch_u32 = def_by_hash;
        for (start, target) in CSR.iter().chain(std::iter::once(&CAST_CSR)) {
            let rows = self.rows(*target);
            self.push_u32(*start, rows);
        }
        let mut total_size = HEADER_BYTES + SECTION_ENTRY_BYTES * SECTION_COUNT;
        for col in self.cols.iter().take(SECTION_COUNT) {
            let rem = total_size & (SECTION_ALIGN_BYTES - 1);
            if rem != 0 {
                total_size += SECTION_ALIGN_BYTES - rem;
            }
            total_size += col.len();
        }
        out.clear();
        out.reserve(total_size);
        out.extend_from_slice(&MAGIC);
        out.extend_from_slice(&VERSION.to_le_bytes());
        out.extend_from_slice(&(SECTION_COUNT as u32).to_le_bytes());
        out.extend_from_slice(&krate.to_le_bytes());
        out.extend_from_slice(&0u32.to_le_bytes());
        out.extend_from_slice(&stable_crate_id.to_le_bytes());
        assert!(out.len() == HEADER_BYTES);
        let table = out.len();
        out.resize(table + SECTION_ENTRY_BYTES * SECTION_COUNT, 0);
        const ZEROS: [u8; SECTION_ALIGN_BYTES] = [0u8; SECTION_ALIGN_BYTES];
        for section in 0..SECTION_COUNT {
            let rem = out.len() & (SECTION_ALIGN_BYTES - 1);
            if rem != 0 {
                out.extend_from_slice(&ZEROS[..SECTION_ALIGN_BYTES - rem]);
            }
            let offset = out.len() as u64;
            let col = &self.cols[section];
            let rows = (col.len() / WIDTH_BYTES[section] as usize) as u64;
            let entry = table + section * SECTION_ENTRY_BYTES;
            out[entry..entry + 8].copy_from_slice(&offset.to_le_bytes());
            out[entry + 8..entry + 16].copy_from_slice(&rows.to_le_bytes());
            out.extend_from_slice(col);
        }
    }
}

fn word128(hasher: &mut Hasher, value: u128) {
    hasher.word(value as u64);
    hasher.word((value >> 64) as u64);
}
