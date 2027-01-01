use crate::ty::{K, Ty, Tys};
use nanorust_index::{DenseBitSet, IndexVec};
use nanorust_ir::{FastMap, FastSet, Kernel, Signature};

pub const NONE: u32 = u32::MAX;
const SMALL_PATH_CAP: usize = 96;

#[derive(Clone, Copy)]
pub(crate) struct StandaloneIterator {
    pub item: Ty,
    pub next: u32,
    pub option: u32,
    pub some: u32,
}

pub struct SmallPath {
    buf: [std::mem::MaybeUninit<u8>; SMALL_PATH_CAP],
    len: u16,
    heap: Option<String>,
}

impl SmallPath {
    #[inline]
    pub fn as_str(&self) -> &str {
        match &self.heap {
            Some(s) => s.as_str(),
            None => unsafe {
                let bytes = std::slice::from_raw_parts(self.buf.as_ptr() as *const u8, self.len as usize);
                std::str::from_utf8_unchecked(bytes)
            },
        }
    }
}

impl std::ops::Deref for SmallPath {
    type Target = str;

    #[inline]
    fn deref(&self) -> &str {
        self.as_str()
    }
}

impl PartialEq<str> for SmallPath {
    #[inline]
    fn eq(&self, other: &str) -> bool {
        self.as_str() == other
    }
}

impl PartialEq<&str> for SmallPath {
    #[inline]
    fn eq(&self, other: &&str) -> bool {
        self.as_str() == *other
    }
}

impl AsRef<str> for SmallPath {
    #[inline]
    fn as_ref(&self) -> &str {
        self.as_str()
    }
}

impl std::fmt::Display for SmallPath {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(self.as_str())
    }
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub enum DefKind {
    Crate,
    Mod,
    Fn,
    AssocFn,
    Struct,
    Enum,
    Union,
    Variant,
    Const,
    AssocConst,
    Static,
    Trait,
    Impl,
    TyAlias,
    AssocTy,
    Use,
    Macro,
    Foreign,
    Opaque,
}

#[inline]
fn sym_hash(bytes: &[u8]) -> u64 {
    let mut h = 0xcbf2_9ce4_8422_2325u64 ^ (bytes.len() as u64);
    let mut i = 0usize;
    while i + 8 <= bytes.len() {
        let w = u64::from_le_bytes([
            bytes[i],
            bytes[i + 1],
            bytes[i + 2],
            bytes[i + 3],
            bytes[i + 4],
            bytes[i + 5],
            bytes[i + 6],
            bytes[i + 7],
        ]);
        h = (h ^ w).wrapping_mul(0x517c_c1b7_2722_0a95);
        i += 8;
    }
    if i + 4 <= bytes.len() {
        let w = u32::from_le_bytes([bytes[i], bytes[i + 1], bytes[i + 2], bytes[i + 3]]) as u64;
        h = (h ^ w).wrapping_mul(0x517c_c1b7_2722_0a95);
        i += 4;
    }
    while i < bytes.len() {
        h = (h ^ (bytes[i] as u64)).wrapping_mul(0x0100_0000_01b3);
        i += 1;
    }
    h ^ (h >> 32)
}

#[derive(Clone, Default)]
struct SymsBase {
    text: Vec<Box<str>>,
    hashes: Vec<u64>,
    buckets: Vec<u32>,
}

#[derive(Clone, Default)]
pub struct Syms {
    base: Option<std::sync::Arc<SymsBase>>,
    base_len: usize,
    extra_text: Vec<Box<str>>,
    extra_hashes: Vec<u64>,
    extra_buckets: Vec<u32>,
}

impl Syms {
    #[inline]
    pub fn len(&self) -> usize {
        self.base_len + self.extra_text.len()
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    fn grow_extra_buckets(&mut self) {
        let new_len = (self.extra_buckets.len() * 2).max(256);
        let mask = new_len - 1;
        let mut new_buckets = vec![u32::MAX; new_len];
        for (id, &h) in self.extra_hashes.iter().enumerate() {
            let mut slot = (h as usize) & mask;
            while new_buckets[slot] != u32::MAX {
                slot = (slot + 1) & mask;
            }
            new_buckets[slot] = id as u32;
        }
        self.extra_buckets = new_buckets;
    }

    pub fn freeze(&mut self) {
        if self.extra_text.is_empty() {
            return;
        }
        match self.base.as_mut() {
            None => {
                let text = std::mem::take(&mut self.extra_text);
                let hashes = std::mem::take(&mut self.extra_hashes);
                let buckets = std::mem::take(&mut self.extra_buckets);
                self.base_len = text.len();
                self.base = Some(std::sync::Arc::new(SymsBase { text, hashes, buckets }));
            }
            Some(arc) => {
                let b = std::sync::Arc::make_mut(arc);
                let old_len = b.text.len();
                b.text.append(&mut self.extra_text);
                let new_hashes = std::mem::take(&mut self.extra_hashes);
                self.extra_buckets.clear();
                self.extra_buckets.shrink_to_fit();
                b.hashes.extend_from_slice(&new_hashes);
                let total = b.text.len();
                if total * 8 >= b.buckets.len() * 5 {
                    let mut new_cap = b.buckets.len().max(256);
                    while total * 8 >= new_cap * 5 {
                        new_cap *= 2;
                    }
                    let mask = new_cap - 1;
                    let mut new_buckets = vec![u32::MAX; new_cap];
                    for (id, &h) in b.hashes.iter().enumerate() {
                        let mut slot = (h as usize) & mask;
                        while new_buckets[slot] != u32::MAX {
                            slot = (slot + 1) & mask;
                        }
                        new_buckets[slot] = id as u32;
                    }
                    b.buckets = new_buckets;
                } else {
                    let mask = b.buckets.len() - 1;
                    for (i, &h) in new_hashes.iter().enumerate() {
                        let mut slot = (h as usize) & mask;
                        while b.buckets[slot] != u32::MAX {
                            slot = (slot + 1) & mask;
                        }
                        b.buckets[slot] = (old_len + i) as u32;
                    }
                }
                self.base_len = b.text.len();
            }
        }
    }

    pub fn slice_from(&self, base_syms: u32) -> Vec<Box<str>> {
        let total = self.len();
        let bs = (base_syms as usize).min(total);
        if bs >= self.base_len {
            self.extra_text[bs - self.base_len..].to_vec()
        } else {
            let mut out = Vec::with_capacity(total - bs);
            if let Some(b) = &self.base {
                out.extend(b.text[bs..].iter().cloned());
            }
            out.extend(self.extra_text.iter().cloned());
            out
        }
    }

    #[inline]
    pub fn intern(&mut self, text: &str) -> u32 {
        let hash = sym_hash(text.as_bytes());
        if let Some(ref b) = self.base {
            let mask = b.buckets.len() - 1;
            let mut slot = (hash as usize) & mask;
            loop {
                let entry = b.buckets[slot];
                if entry == u32::MAX {
                    break;
                }
                let idx = entry as usize;
                if b.hashes[idx] == hash && b.text[idx].as_ref() == text {
                    return entry;
                }
                slot = (slot + 1) & mask;
            }
        }
        let mut slot = 0usize;
        if !self.extra_buckets.is_empty() {
            let mask = self.extra_buckets.len() - 1;
            slot = (hash as usize) & mask;
            loop {
                let entry = self.extra_buckets[slot];
                if entry == u32::MAX {
                    break;
                }
                let idx = entry as usize;
                if self.extra_hashes[idx] == hash && self.extra_text[idx].as_ref() == text {
                    return (self.base_len + idx) as u32;
                }
                slot = (slot + 1) & mask;
            }
        }
        let rel = self.extra_text.len();
        let id = (self.base_len + rel) as u32;
        self.extra_text.push(text.into());
        self.extra_hashes.push(hash);
        if self.extra_buckets.is_empty() {
            self.extra_buckets = vec![u32::MAX; 256];
            self.extra_buckets[(hash as usize) & 255] = rel as u32;
        } else if (rel + 1) * 8 >= self.extra_buckets.len() * 5 {
            self.grow_extra_buckets();
        } else {
            self.extra_buckets[slot] = rel as u32;
        }
        id
    }

    #[inline]
    pub fn get(&self, text: &str) -> Option<u32> {
        let hash = sym_hash(text.as_bytes());
        if let Some(ref b) = self.base {
            let mask = b.buckets.len() - 1;
            let mut slot = (hash as usize) & mask;
            loop {
                let entry = b.buckets[slot];
                if entry == u32::MAX {
                    break;
                }
                let idx = entry as usize;
                if b.hashes[idx] == hash && b.text[idx].as_ref() == text {
                    return Some(entry);
                }
                slot = (slot + 1) & mask;
            }
        }
        if !self.extra_buckets.is_empty() {
            let mask = self.extra_buckets.len() - 1;
            let mut slot = (hash as usize) & mask;
            loop {
                let entry = self.extra_buckets[slot];
                if entry == u32::MAX {
                    break;
                }
                let idx = entry as usize;
                if self.extra_hashes[idx] == hash && self.extra_text[idx].as_ref() == text {
                    return Some((self.base_len + idx) as u32);
                }
                slot = (slot + 1) & mask;
            }
        }
        None
    }

    #[inline]
    pub fn str(&self, sym: u32) -> &str {
        let idx = sym as usize;
        if idx < self.base_len {
            self.base.as_ref().map(|b| b.text[idx].as_ref()).unwrap_or("")
        } else {
            self.extra_text.get(idx - self.base_len).map(Box::as_ref).unwrap_or("")
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Prim {
    I8,
    I16,
    I32,
    I64,
    I128,
    F32,
    F64,
    Ptr,
}

impl Prim {
    pub fn bytes(self) -> u32 {
        match self {
            Prim::I8 => 1,
            Prim::I16 => 2,
            Prim::I32 | Prim::F32 => 4,
            Prim::I64 | Prim::F64 | Prim::Ptr => 8,
            Prim::I128 => 16,
        }
    }

    pub fn ir(self) -> nanorust_ir::Type {
        use nanorust_ir::Type;
        match self {
            Prim::I8 => Type::I8,
            Prim::I16 => Type::I16,
            Prim::I32 => Type::I32,
            Prim::I64 => Type::I64,
            Prim::I128 => Type::I128,
            Prim::F32 => Type::F32,
            Prim::F64 => Type::F64,
            Prim::Ptr => Type::Ptr,
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Scalar {
    pub prim: Prim,
    pub signed: bool,
    pub valid_lo: u128,
    pub valid_hi: u128,
}

impl Scalar {
    pub fn int(prim: Prim, signed: bool) -> Scalar {
        let mask = if prim.bytes() == 16 {
            u128::MAX
        } else {
            (1u128 << (prim.bytes() * 8)) - 1
        };
        Scalar {
            prim,
            signed,
            valid_lo: 0,
            valid_hi: mask,
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Repr {
    Uninhabited,
    Scalar(Scalar),
    Pair(Scalar, Scalar),
    Memory,
    Unsized,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Encoding {
    Direct,
    Niche { untagged: u32, lo: u32, hi: u32, start: u128 },
}

#[derive(Clone, Debug)]
pub struct Layout {
    pub size: u64,
    pub align: u32,
    pub repr: Repr,
    pub offsets: Vec<u64>,
    pub variant: u32,
    pub tag: Option<(Scalar, u64, Encoding)>,
    pub variants: Vec<u32>,
    pub flags: Option<u8>,
}

impl Layout {
    pub fn scalar(scalar: Scalar) -> Layout {
        let bytes = scalar.prim.bytes();
        Layout {
            size: bytes as u64,
            align: bytes,
            repr: Repr::Scalar(scalar),
            offsets: Vec::new(),
            variant: NONE,
            tag: None,
            variants: Vec::new(),
            flags: None,
        }
    }

    pub fn is_zst(&self) -> bool {
        self.size == 0 && self.repr != Repr::Unsized
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Pass {
    Ignore,
    Direct,
    Pair,
    Cast,
    Indirect,
    IndirectOnStack,
    Unsupported,
}

#[derive(Clone, Debug)]
pub struct Mono {
    pub symbol: String,
    pub sig: Signature,
    pub args: Vec<Pass>,
    pub ret: Pass,
    pub local: bool,
    pub arg_casts: Vec<Vec<(u64, nanorust_ir::Type)>>,
    pub ret_cast: Vec<(u64, nanorust_ir::Type)>,
    pub can_unwind: bool,
}

#[derive(Clone, Copy, Debug)]
pub struct Field {
    pub name: u32,
    pub ty: Ty,
    pub def: u32,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum StdInitKind {
    Once,
    OnceLock,
    Mutex(Box<ConstVal>),
    RwLock(Box<ConstVal>),
    VecEmpty,
    BTreeMapEmpty,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ConstVal {
    Int(u128),
    Float(u64),
    Bool(bool),
    Char(u32),
    Str(String),
    Bytes(Vec<u8>),
    Array(Vec<ConstVal>),
    Repeat(Box<ConstVal>, usize),
    Tuple(Vec<ConstVal>),
    Struct(u32, Vec<ConstVal>),
    Function(Ty),
    Ref(Box<ConstVal>),
    StaticRef(u32),
    FieldAddr(Box<ConstVal>, u32),
    StdInit(StdInitKind),
    RawBytes(Vec<u8>),
    Uninit,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum CaptureMode {
    ByValue,
    ByRef,
    ByMutRef,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ClosureKind {
    Fn,
    FnMut,
    FnOnce,
    Async,
}

#[derive(Clone, Debug)]
pub struct AsyncAwaitMeta {
    pub expr: u32,
    pub inner: u32,
    pub fut_ty: Ty,
    pub out_ty: Ty,
    pub borrowed: Vec<(u32, Ty)>,
}

#[derive(Clone, Debug)]
pub struct AsyncBodyMeta {
    pub block_ord: Option<u32>,
    pub owner_def: u32,
    pub body_node: u32,
    pub param_count: usize,
    pub local_tys: Vec<Ty>,
    pub local_ids: Vec<u32>,
    pub awaits: Vec<AsyncAwaitMeta>,
    pub extra_slots: Vec<(u32, Ty)>,
    pub output_ty: Ty,
}

#[derive(Clone, Debug)]
pub struct AsyncFrameLayout {
    pub size: u64,
    pub align: u32,
    pub local_offs: Vec<(u64, Ty)>,
    pub local_ids: Vec<u32>,
    pub await_offs: Vec<(u32, u32, u64, Ty, Ty)>,
    pub borrowed_offs: Vec<Vec<(u32, u64, Ty)>>,
    pub extra_offs: FastMap<u32, (u64, Ty)>,
    pub flags_off: u64,
    pub flags_len: usize,
    pub param_count: usize,
    pub output_ty: Ty,
}

#[derive(Clone, Copy, Debug)]
pub struct ClosureCapture {
    pub local: u32,
    pub mode: CaptureMode,
    pub ty: Ty,
}

#[derive(Clone, Debug)]
pub struct ClosureInfo {
    pub parent_def: u32,
    pub node: u32,
    pub kind: ClosureKind,
    pub is_move: bool,
    pub captures: Vec<ClosureCapture>,
    pub params: Vec<Ty>,
    pub ret: Ty,
    pub body: u32,
    pub param_nodes: Vec<u32>,
}

#[derive(Clone, Copy, PartialEq, Eq, Default, Debug)]
pub struct AdtRepr {
    pub is_c: bool,
    pub is_transparent: bool,
    pub packed: Option<u32>,
    pub align: Option<u32>,
}

pub type BoundsMap = std::sync::Arc<FastMap<u32, Vec<(Ty, u32, Vec<Ty>)>>>;
pub type ProjBoundsMap = std::sync::Arc<FastMap<u32, Vec<(Ty, u32, u32, Ty)>>>;

pub type OpaqueBoundsMap = std::sync::Arc<FastMap<u32, Vec<(u32, Vec<Ty>)>>>;
pub type OpaqueProjMap = std::sync::Arc<FastMap<u32, Vec<(u32, u32, Ty)>>>;

#[derive(Default)]
pub struct World {
    pub tys: Tys,
    pub syms: Syms,
    pub def_kind: Vec<DefKind>,
    pub def_name: Vec<u32>,
    pub def_parent: Vec<u32>,
    pub def_params: Vec<u32>,
    pub def_ty: Vec<Ty>,
    pub def_node: Vec<u32>,
    pub def_has_self: DenseBitSet<u32>,
    pub def_variants: Vec<Vec<u32>>,
    pub def_variant_idx: FastMap<u32, u32>,
    pub def_fields: Vec<Vec<Field>>,
    pub def_discr: Vec<u128>,
    pub def_repr: std::sync::Arc<FastMap<u32, (Prim, bool)>>,
    pub def_adt_repr: std::sync::Arc<FastMap<u32, AdtRepr>>,
    pub def_ctor_fn: DenseBitSet<u32>,
    pub types_ns: std::sync::Arc<FastMap<(u32, u32), u32>>,
    pub values_ns: std::sync::Arc<FastMap<(u32, u32), u32>>,
    pub impl_trait: std::sync::Arc<FastMap<u32, (u32, Vec<Ty>)>>,
    pub impl_self: std::sync::Arc<FastMap<u32, Ty>>,
    pub impl_items: std::sync::Arc<FastMap<(u32, u32), u32>>,
    pub inherent: std::sync::Arc<FastMap<u32, Vec<u32>>>,
    pub prim_inherent: std::sync::Arc<FastMap<K, Vec<u32>>>,
    pub trait_impls: std::sync::Arc<FastMap<u32, Vec<u32>>>,
    pub trait_impls_by_adt: std::sync::Arc<FastMap<(u32, u32), Vec<u32>>>,
    pub trait_impls_non_adt: std::sync::Arc<FastMap<u32, Vec<u32>>>,
    pub trait_impls_by_method: std::sync::Arc<FastMap<u32, Vec<u32>>>,
    pub trait_items: std::sync::Arc<FastMap<(u32, u32), u32>>,
    pub tls_statics: std::sync::Arc<FastMap<u32, u32>>,
    pub lang: std::sync::Arc<FastMap<u32, u32>>,
    pub lang_items: std::sync::Arc<std::collections::BTreeMap<String, u32>>,
    pub track_caller_defs: std::sync::Arc<FastSet<u32>>,
    pub kernel_defs: std::sync::Arc<FastMap<u32, Kernel>>,
    pub bridged_ext_defs: std::sync::Arc<FastSet<u32>>,
    pub layouts: Vec<std::sync::Arc<Layout>>,
    pub layout_of: IndexVec<Ty, u32>,
    pub monos: FastMap<(u32, Ty), u32>,
    pub mono: Vec<std::sync::Arc<Mono>>,
    pub prelude: std::sync::Arc<Vec<u32>>,
    pub overflow_checks: bool,
    pub unwind: bool,
    pub exported: bool,
    pub def_hash: FastMap<u32, u128>,
    pub panic_symbols: std::sync::Arc<std::collections::BTreeMap<String, (String, Signature)>>,
    pub ext: crate::deps::Ext,
    pub bounds: BoundsMap,
    pub relaxed_sized: std::sync::Arc<FastSet<(u32, u32)>>,
    pub proj_bounds: ProjBoundsMap,
    pub const_values: std::sync::Arc<FastMap<u32, ConstVal>>,
    pub const_exprs: std::sync::Arc<FastMap<u32, Ty>>,
    pub closures: Vec<ClosureInfo>,
    pub closures_by_parent: FastMap<u32, Vec<u32>>,
    pub extern_closure_symbols: std::sync::Arc<FastMap<u32, String>>,
    pub extern_symbols: std::sync::Arc<FastMap<u32, String>>,
    pub foreign_defs: std::sync::Arc<FastSet<u32>>,
    pub workspace_crates: std::sync::Arc<FastMap<u32, u32>>,
    pub opaque_owner: std::sync::Arc<FastMap<u32, u32>>,
    pub opaque_concrete: std::sync::Arc<FastMap<u32, Ty>>,
    pub opaque_bounds: OpaqueBoundsMap,
    pub opaque_proj: OpaqueProjMap,
    pub async_fns: std::sync::Arc<FastSet<u32>>,
    pub async_opaque: std::sync::Arc<FastMap<u32, u32>>,
    pub async_output: std::sync::Arc<FastMap<u32, Ty>>,
    pub async_meta: std::sync::Arc<FastMap<u32, AsyncBodyMeta>>,
    pub async_block_meta: std::sync::Arc<FastMap<u32, AsyncBodyMeta>>,
    pub async_frames: FastMap<Ty, std::sync::Arc<AsyncFrameLayout>>,
    pub def_param_kinds: std::sync::Arc<FastMap<u32, Vec<u8>>>,
    pub nrx_meta_consts_len: usize,
    pub nrx_meta_opaques_len: usize,
    pub nrx_meta_defs_len: usize,
    pub skip_nrx_meta: bool,
}

impl World {
    pub(crate) fn core_inherent_receiver(&self, def: u32) -> Option<nanorust_export::schema::Ty> {
        self.inherent_receiver_in(def, "core")
    }

    pub(crate) fn inherent_receiver_in(&self, def: u32, krate: &str) -> Option<nanorust_export::schema::Ty> {
        if !self.ext.def_src.contains_key(&def) {
            return None;
        }
        let parent = self.def_parent[def as usize];
        if parent == NONE || self.kind(parent) != DefKind::Impl {
            return None;
        }
        let &(rec_id, row) = self.ext.def_src.get(&parent)?;
        let rec = self.ext.recs[rec_id as usize];
        if rec.krate() != krate {
            return None;
        }
        let extra = rec.def_extra(row);
        if extra == NONE || extra as usize >= rec.rows(nanorust_export::S::ImplDef) {
            return None;
        }
        let self_ty = rec.u32(nanorust_export::S::ImplSelf, extra as usize);
        (rec.u32(nanorust_export::S::ImplTrait, extra as usize) == NONE).then(|| rec.ty_kind(self_ty))
    }

    pub fn new() -> World {
        let mut world = World {
            overflow_checks: true,
            unwind: true,
            ..World::default()
        };
        let name = world.syms.intern("crate");
        world.syms.intern("Output");
        world.add_def(DefKind::Crate, name, NONE, NONE);
        world
    }

    pub fn add_def(&mut self, kind: DefKind, name: u32, parent: u32, node: u32) -> u32 {
        let id = self.def_kind.len() as u32;
        self.def_kind.push(kind);
        self.def_name.push(name);
        self.def_parent.push(parent);
        self.def_params.push(0);
        self.def_ty.push(Ty::NONE);
        self.def_node.push(node);
        self.def_has_self.resize(self.def_has_self.domain_size() + 1);
        self.def_variants.push(Vec::new());
        self.def_fields.push(Vec::new());
        self.def_discr.push(0);
        self.def_ctor_fn.resize(self.def_ctor_fn.domain_size() + 1);
        id
    }

    pub fn is_ext_origin(&self, def: u32) -> bool {
        self.ext.def_src.contains_key(&def) || self.bridged_ext_defs.contains(&def)
    }

    pub fn kind(&self, def: u32) -> DefKind {
        self.def_kind[def as usize]
    }

    pub fn crate_root_of(&self, mut def: u32) -> u32 {
        while def != NONE {
            if self.def_kind[def as usize] == DefKind::Crate {
                return def;
            }
            def = self.def_parent[def as usize];
        }
        0
    }

    pub fn name(&self, def: u32) -> &str {
        self.syms.str(self.def_name[def as usize])
    }

    pub fn write_path(&self, def: u32, out: &mut String) {
        let mut stack = [""; 16];
        let mut depth = 0usize;
        let mut overflow = Vec::new();
        let mut cursor = def;
        while cursor != NONE {
            let seg = self.name(cursor);
            if depth < stack.len() {
                stack[depth] = seg;
                depth += 1;
            } else {
                if overflow.is_empty() {
                    overflow.extend_from_slice(&stack);
                }
                overflow.push(seg);
            }
            cursor = self.def_parent[cursor as usize];
        }
        let segs: &[&str] = if overflow.is_empty() { &stack[..depth] } else { &overflow };
        let extra_bytes: usize = segs.iter().map(|s| s.len()).sum::<usize>() + segs.len().saturating_sub(1) * 2;
        out.reserve(extra_bytes);
        for (i, seg) in segs.iter().rev().enumerate() {
            if i > 0 {
                out.push_str("::");
            }
            out.push_str(seg);
        }
    }

    pub fn path(&self, def: u32) -> String {
        let mut out = String::new();
        self.write_path(def, &mut out);
        out
    }

    #[inline]
    pub fn path_small(&self, def: u32) -> SmallPath {
        let mut stack = [std::mem::MaybeUninit::<&str>::uninit(); 16];
        let mut depth = 0usize;
        let mut overflow: Vec<&str> = Vec::new();
        let mut total_bytes = 0usize;
        let mut cursor = def;
        while cursor != NONE {
            let seg = self.name(cursor);
            total_bytes += seg.len();
            if depth < 16 && overflow.is_empty() {
                stack[depth].write(seg);
                depth += 1;
            } else {
                if overflow.is_empty() {
                    overflow.reserve(24);
                    for slot in &stack {
                        overflow.push(unsafe { slot.assume_init() });
                    }
                }
                overflow.push(seg);
            }
            cursor = self.def_parent[cursor as usize];
        }
        let segs: &[&str] = if overflow.is_empty() {
            unsafe { std::slice::from_raw_parts(stack.as_ptr() as *const &str, depth) }
        } else {
            &overflow
        };
        total_bytes += segs.len().saturating_sub(1) * 2;
        if total_bytes <= SMALL_PATH_CAP {
            let mut buf = [std::mem::MaybeUninit::<u8>::uninit(); SMALL_PATH_CAP];
            let mut pos = 0usize;
            for (i, seg) in segs.iter().rev().enumerate() {
                if i > 0 {
                    buf[pos].write(b':');
                    buf[pos + 1].write(b':');
                    pos += 2;
                }
                let bytes = seg.as_bytes();
                unsafe {
                    std::ptr::copy_nonoverlapping(bytes.as_ptr(), (buf.as_mut_ptr() as *mut u8).add(pos), bytes.len());
                }
                pos += bytes.len();
            }
            SmallPath {
                buf,
                len: pos as u16,
                heap: None,
            }
        } else {
            let mut out = String::with_capacity(total_bytes);
            for (i, seg) in segs.iter().rev().enumerate() {
                if i > 0 {
                    out.push_str("::");
                }
                out.push_str(seg);
            }
            SmallPath {
                buf: [std::mem::MaybeUninit::<u8>::uninit(); SMALL_PATH_CAP],
                len: 0,
                heap: Some(out),
            }
        }
    }

    #[inline]
    pub fn path_eq(&self, def: u32, expected: &str) -> bool {
        let mut rem = expected;
        let mut cursor = def;
        let mut first = true;
        while cursor != NONE {
            if !first {
                let Some(stripped) = rem.strip_suffix("::") else {
                    return false;
                };
                rem = stripped;
            }
            first = false;
            let seg = self.name(cursor);
            let Some(stripped) = rem.strip_suffix(seg) else {
                return false;
            };
            rem = stripped;
            cursor = self.def_parent[cursor as usize];
        }
        rem.is_empty() && !first
    }

    pub(crate) fn standalone_vec_ref_element(&self, ty: Ty) -> Option<Ty> {
        if !self.tys.kind(ty).is_ref() {
            return None;
        }
        let vec = self.tys.inner(ty);
        if self.tys.kind(vec) != K::Adt || !self.path_eq(self.tys.a(vec), "crate::__sa_rt::Vec") {
            return None;
        }
        let &[elem] = self.tys.args_of(vec) else {
            return None;
        };
        Some(elem)
    }

    pub(crate) fn standalone_iterator(&mut self, ty: Ty) -> Option<StandaloneIterator> {
        if self.tys.kind(ty) != K::Adt {
            return None;
        }
        let adt = self.tys.a(ty);
        let item = match self.tys.args_of(ty) {
            [_, item] if self.path_eq(adt, "crate::__sa_rt::SaIter") => *item,
            [item] if self.path_eq(adt, "crate::__sa_rt::std::iter::Once") => *item,
            [item, _] if self.path_eq(adt, "crate::__sa_rt::std::iter::OnceArrayChain") => *item,
            [Tys::REGION] if self.path_eq(adt, "crate::__sa_rt::std::path::Ancestors") => {
                let module = self.def_parent[adt as usize];
                let path = *self.types_ns.get(&(module, self.syms.get("Path")?))?;
                let path = self.tys.adt(path, &[]);
                self.tys.reference(path, false)
            }
            _ => return None,
        };
        let name = self.syms.get("next")?;
        let next = self
            .inherent
            .get(&adt)?
            .iter()
            .find_map(|imp| self.impl_items.get(&(*imp, name)).copied())?;
        let sig = self.def_ty[next as usize];
        if sig.is_none() || self.tys.kind(sig) != K::FnPtr {
            return None;
        }
        let params = self.tys.args_small(ty);
        let sig = self.subst_ty(sig, &params);
        let receiver = self.tys.reference(ty, true);
        let [input, output] = self.tys.args_of(sig) else {
            return None;
        };
        if *input != receiver || self.tys.kind(*output) != K::Adt || self.tys.args_of(*output) != [item] {
            return None;
        }
        let option = self.tys.a(*output);
        if !self.path_eq(option, "crate::__sa_rt::Option") {
            return None;
        }
        let some = self.def_variants[option as usize]
            .iter()
            .copied()
            .find(|&v| self.name(v) == "Some")?;
        Some(StandaloneIterator { item, next, option, some })
    }

    pub fn has_drop_impl(&self, def: u32) -> bool {
        if let Some(&drop_trait) = self.ext.lang.get("drop") {
            if let Some(&hash) = self.def_hash.get(&def)
                && self.has_trait_impl(drop_trait, hash)
            {
                return true;
            }
            if let Some(&trait_def) = self.ext.def_of_hash.get(&drop_trait)
                && self.trait_impls_by_adt.contains_key(&(trait_def, def))
            {
                return true;
            }
        }
        false
    }

    #[inline]
    pub fn trait_impls_for_owned(&self, trait_def: u32, self_ty: Ty) -> crate::ty::SmallU32s {
        if self.tys.kind(self_ty) == K::Adt {
            let adt = self.tys.a(self_ty);
            let a = self.trait_impls_by_adt.get(&(trait_def, adt)).map(Vec::as_slice).unwrap_or(&[]);
            let b = self.trait_impls_non_adt.get(&trait_def).map(Vec::as_slice).unwrap_or(&[]);
            crate::ty::SmallU32s::from_two(a, b)
        } else {
            let all = self.trait_impls.get(&trait_def).map(Vec::as_slice).unwrap_or(&[]);
            crate::ty::SmallU32s::from_slice(all)
        }
    }

    #[inline]
    pub fn inherent_owned(&self, adt: u32) -> crate::ty::SmallU32s {
        let s = self.inherent.get(&adt).map(Vec::as_slice).unwrap_or(&[]);
        crate::ty::SmallU32s::from_slice(s)
    }

    #[inline]
    pub fn dyn_preds_of(&self, dyn_id: u32) -> Option<&[crate::deps::DynPred]> {
        if (dyn_id & crate::ty::SCRATCH_BIT) != 0 {
            self.tys.scratch_dyn_preds(dyn_id)
        } else {
            self.ext.dyn_preds.get(dyn_id as usize).map(Vec::as_slice)
        }
    }

    #[inline]
    pub fn layout_id(&self, ty: Ty) -> Option<u32> {
        if ty.is_scratch() {
            return None;
        }
        let id = *self.layout_of.get(ty)?;
        if id == NONE { None } else { Some(id) }
    }

    #[inline]
    pub fn set_layout_id(&mut self, ty: Ty, id: u32) {
        assert!(!ty.is_scratch(), "cannot cache layout for scratch type");
        let idx = ty.0 as usize;
        if idx >= self.layout_of.len() {
            self.layout_of.resize(idx + 1, NONE);
        }
        self.layout_of[ty] = id;
    }

    pub fn add_mono(&mut self, def: u32, args: Ty, mono: Mono) -> u32 {
        let id = self.mono.len() as u32;
        self.mono.push(std::sync::Arc::new(mono));
        self.monos.insert((def, args), id);
        id
    }

    pub fn sync_nrx_meta(&mut self) {
        if self.skip_nrx_meta {
            return;
        }
        let clen = self.const_values.len() + self.const_exprs.len();
        let olen = self.opaque_concrete.len();
        let local_dlen = self.def_kind.len().saturating_sub(self.ext.def_src.len());
        if clen == self.nrx_meta_consts_len && olen == self.nrx_meta_opaques_len && local_dlen == self.nrx_meta_defs_len {
            return;
        }
        self.nrx_meta_consts_len = clen;
        self.nrx_meta_opaques_len = olen;
        self.nrx_meta_defs_len = local_dlen;
        let total = self.def_kind.len();
        let mut updates: Vec<(u32, Ty, String)> = Vec::new();
        for def_idx in 0..total {
            let def = def_idx as u32;
            if self.ext.def_src.contains_key(&def) {
                continue;
            }
            let kind = self.def_kind[def_idx];
            match kind {
                DefKind::Const | DefKind::AssocConst => {
                    if !self.monos.contains_key(&(def, Tys::NEVER))
                        && let Some(val) = self.const_values.get(&def)
                    {
                        let mut sym = String::from("__nr_m:c:");
                        self.push_nrx_canon_path(def, &mut sym);
                        sym.push('=');
                        if self.encode_nrx_const_val(val, &mut sym, 0) {
                            updates.push((def, Tys::NEVER, sym));
                        }
                    } else if !self.monos.contains_key(&(def, Tys::NEVER))
                        && let Some(&expr) = self.const_exprs.get(&def)
                        && self.tys.has_param(expr)
                    {
                        let mut sym = String::from("__nr_m:e:");
                        self.push_nrx_canon_path(def, &mut sym);
                        sym.push('=');
                        if self.encode_nrx_ty(expr, &mut sym, 0) {
                            updates.push((def, Tys::NEVER, sym));
                        }
                    }
                }
                DefKind::Opaque => {
                    let concrete = self.opaque_concrete.get(&def).copied();
                    let bounds = self.opaque_bounds.get(&def);
                    let projs = self.opaque_proj.get(&def);
                    if concrete.is_some() || bounds.is_some_and(|v| !v.is_empty()) || projs.is_some_and(|v| !v.is_empty()) {
                        let mut sym = String::from("__nr_m:o:");
                        self.push_nrx_canon_path(def, &mut sym);
                        sym.push('=');
                        let mut ok = true;
                        if let Some(cty) = concrete
                            && !cty.is_none()
                            && cty != Tys::ERROR
                            && !self.tys.has_infer(cty)
                        {
                            sym.push('Y');
                            ok &= self.encode_nrx_ty(cty, &mut sym, 0);
                        } else {
                            sym.push('N');
                        }
                        sym.push(';');
                        let blen = bounds.map_or(0, Vec::len);
                        push_u32_str(&mut sym, blen as u32);
                        sym.push('[');
                        if let Some(blist) = bounds {
                            for (idx, (tdef, bargs)) in blist.iter().enumerate() {
                                if idx > 0 {
                                    sym.push(',');
                                }
                                ok &= self.encode_nrx_def_ref(*tdef, &mut sym);
                                sym.push('(');
                                push_u32_str(&mut sym, bargs.len() as u32);
                                sym.push(':');
                                for (ai, &arg) in bargs.iter().enumerate() {
                                    if ai > 0 {
                                        sym.push(',');
                                    }
                                    ok &= self.encode_nrx_ty(arg, &mut sym, 0);
                                }
                                sym.push(')');
                            }
                        }
                        sym.push(']');
                        sym.push(';');
                        let plen = projs.map_or(0, Vec::len);
                        push_u32_str(&mut sym, plen as u32);
                        sym.push('[');
                        if let Some(plist) = projs {
                            for (idx, &(tdef, asym, eq_ty)) in plist.iter().enumerate() {
                                if idx > 0 {
                                    sym.push(',');
                                }
                                ok &= self.encode_nrx_def_ref(tdef, &mut sym);
                                sym.push(',');
                                let s = self.syms.str(asym);
                                push_u32_str(&mut sym, s.len() as u32);
                                sym.push(':');
                                sym.push_str(s);
                                sym.push(',');
                                ok &= self.encode_nrx_ty(eq_ty, &mut sym, 0);
                            }
                        }
                        sym.push(']');
                        if ok {
                            updates.push((def, Tys::NEVER, sym));
                        }
                    }
                }
                DefKind::Struct | DefKind::Enum | DefKind::Union if !self.monos.contains_key(&(def, Tys::prim(K::I16))) => {
                    let single = [def];
                    let variants: &[u32] = if kind == DefKind::Enum {
                        &self.def_variants[def_idx]
                    } else {
                        &single
                    };
                    let any_needs = variants
                        .iter()
                        .any(|&vd| self.def_fields[vd as usize].iter().any(|f| self.ty_needs_nrx_meta(f.ty, 0)));
                    if any_needs {
                        let mut sym = String::from("__nr_m:f:");
                        self.push_nrx_canon_path(def, &mut sym);
                        sym.push('=');
                        push_u32_str(&mut sym, variants.len() as u32);
                        sym.push('[');
                        let mut ok = true;
                        for (vi, &vd) in variants.iter().enumerate() {
                            if vi > 0 {
                                sym.push(',');
                            }
                            ok &= self.encode_nrx_def_ref(vd, &mut sym);
                            sym.push(',');
                            let fields = &self.def_fields[vd as usize];
                            push_u32_str(&mut sym, fields.len() as u32);
                            sym.push('[');
                            for (fi, f) in fields.iter().enumerate() {
                                if fi > 0 {
                                    sym.push(',');
                                }
                                let fname = self.syms.str(f.name);
                                push_u32_str(&mut sym, fname.len() as u32);
                                sym.push(':');
                                sym.push_str(fname);
                                sym.push(',');
                                ok &= self.encode_nrx_ty(f.ty, &mut sym, 0);
                            }
                            sym.push(']');
                        }
                        sym.push(']');
                        if ok {
                            updates.push((def, Tys::prim(K::I16), sym));
                        }
                    }
                }
                _ => {}
            }
            if matches!(
                kind,
                DefKind::Fn
                    | DefKind::AssocFn
                    | DefKind::TyAlias
                    | DefKind::AssocTy
                    | DefKind::Static
                    | DefKind::Const
                    | DefKind::AssocConst
            ) && !self.monos.contains_key(&(def, Tys::prim(K::I8)))
            {
                let dty = self.def_ty[def_idx];
                if !dty.is_none() && dty != Tys::ERROR && !self.tys.has_infer(dty) && self.ty_needs_nrx_meta(dty, 0) {
                    let mut sym = String::from("__nr_m:t:");
                    self.push_nrx_canon_path(def, &mut sym);
                    sym.push('=');
                    if self.encode_nrx_ty(dty, &mut sym, 0) {
                        updates.push((def, Tys::prim(K::I8), sym));
                    }
                }
            }
            if !self.monos.contains_key(&(def, Tys::I32)) {
                let blist = self.bounds.get(&def);
                let plist = self.proj_bounds.get(&def);
                if blist.is_some_and(|v| !v.is_empty()) || plist.is_some_and(|v| !v.is_empty()) {
                    let mut sym = String::from("__nr_m:b:");
                    self.push_nrx_canon_path(def, &mut sym);
                    sym.push('=');
                    let mut ok = true;
                    push_u32_str(&mut sym, blist.map_or(0, Vec::len) as u32);
                    sym.push('[');
                    if let Some(bl) = blist {
                        for (bi, (bty, tdef, bargs)) in bl.iter().enumerate() {
                            if bi > 0 {
                                sym.push(',');
                            }
                            ok &= self.encode_nrx_ty(*bty, &mut sym, 0);
                            sym.push(',');
                            ok &= self.encode_nrx_def_ref(*tdef, &mut sym);
                            sym.push('(');
                            push_u32_str(&mut sym, bargs.len() as u32);
                            sym.push(':');
                            for (ai, &arg) in bargs.iter().enumerate() {
                                if ai > 0 {
                                    sym.push(',');
                                }
                                ok &= self.encode_nrx_ty(arg, &mut sym, 0);
                            }
                            sym.push(')');
                        }
                    }
                    sym.push(']');
                    sym.push(';');
                    push_u32_str(&mut sym, plist.map_or(0, Vec::len) as u32);
                    sym.push('[');
                    if let Some(pl) = plist {
                        for (pi, &(pty, tdef, asym, eq_ty)) in pl.iter().enumerate() {
                            if pi > 0 {
                                sym.push(',');
                            }
                            ok &= self.encode_nrx_ty(pty, &mut sym, 0);
                            sym.push(',');
                            ok &= self.encode_nrx_def_ref(tdef, &mut sym);
                            sym.push(',');
                            let s = self.syms.str(asym);
                            push_u32_str(&mut sym, s.len() as u32);
                            sym.push(':');
                            sym.push_str(s);
                            sym.push(',');
                            ok &= self.encode_nrx_ty(eq_ty, &mut sym, 0);
                        }
                    }
                    sym.push(']');
                    if ok {
                        updates.push((def, Tys::I32, sym));
                    }
                }
            }
            if !self.monos.contains_key(&(def, Tys::prim(K::I64)))
                && let Some(pk) = self.def_param_kinds.get(&def)
                && !pk.is_empty()
            {
                let total_params = self.def_params[def_idx] as usize;
                let mut sym = String::from("__nr_m:p:");
                self.push_nrx_canon_path(def, &mut sym);
                sym.push('=');
                for i in 0..total_params.max(pk.len()) {
                    let k = pk.get(i).copied().unwrap_or(nanorust_export::schema::PARAM_TYPE);
                    sym.push(match k {
                        nanorust_export::schema::PARAM_LIFETIME => 'L',
                        nanorust_export::schema::PARAM_CONST => 'C',
                        _ => 'T',
                    });
                }
                updates.push((def, Tys::prim(K::I64), sym));
            }
        }
        for (def, key_ty, symbol) in updates {
            if let Some(&mono_id) = self.monos.get(&(def, key_ty)) {
                std::sync::Arc::make_mut(&mut self.mono[mono_id as usize]).symbol = symbol;
            } else {
                self.add_mono(
                    def,
                    key_ty,
                    Mono {
                        symbol,
                        sig: Signature::new(&[], &[]),
                        args: Vec::new(),
                        arg_casts: Vec::new(),
                        ret: Pass::Ignore,
                        ret_cast: Vec::new(),
                        can_unwind: false,
                        local: true,
                    },
                );
            }
        }
    }

    pub fn push_nrx_canon_path(&self, def: u32, out: &mut String) {
        let mut segs: Vec<&str> = Vec::new();
        let mut cur = def;
        let mut depth = 0usize;
        while cur != NONE && (cur as usize) < self.def_parent.len() && depth < 64 {
            depth += 1;
            let parent = self.def_parent[cur as usize];
            if parent == NONE || parent == cur {
                break;
            }
            let name = self.name(cur);
            if !name.is_empty() {
                segs.push(name);
            }
            cur = parent;
        }
        for (i, s) in segs.iter().rev().enumerate() {
            if i > 0 {
                out.push_str("::");
            }
            out.push_str(s);
        }
    }

    fn ty_needs_nrx_meta(&self, ty: Ty, depth: u8) -> bool {
        if ty.is_none() || depth > 24 {
            return false;
        }
        match self.tys.kind(ty) {
            K::Dyn | K::Foreign | K::ConstInt | K::ArrayConst | K::ConstExpr | K::Closure => true,
            K::FnPtr if self.tys.b(ty) != 0 => true,
            K::Ref | K::RefMut | K::Ptr | K::PtrMut | K::Slice | K::Array => self.ty_needs_nrx_meta(self.tys.inner(ty), depth + 1),
            K::Tuple | K::Adt | K::FnDef | K::FnPtr | K::Alias => {
                self.tys.args_of(ty).iter().any(|&a| self.ty_needs_nrx_meta(a, depth + 1))
            }
            _ => false,
        }
    }

    fn encode_nrx_def_ref(&self, def: u32, out: &mut String) -> bool {
        if def == NONE || (def as usize) >= self.def_kind.len() {
            return false;
        }
        if let Some(&hash) = self.def_hash.get(&def) {
            out.push('h');
            push_hex_u128(out, hash);
            return true;
        }
        if let Some(&(rec_id, row)) = self.ext.def_src.get(&def) {
            let hash = self.ext.recs[rec_id as usize].def_hash(row);
            out.push('h');
            push_hex_u128(out, hash);
            return true;
        }
        let mut rel = String::new();
        self.push_nrx_canon_path(def, &mut rel);
        out.push('l');
        push_u32_str(out, rel.len() as u32);
        out.push(':');
        out.push_str(&rel);
        true
    }

    fn encode_nrx_ty(&self, ty: Ty, out: &mut String, depth: u8) -> bool {
        if ty.is_none() || depth > 32 {
            return false;
        }
        let k = self.tys.kind(ty);
        let a = self.tys.a(ty);
        let b = self.tys.b(ty);
        match k {
            K::Bool => out.push('b'),
            K::Char => out.push('c'),
            K::I8 => out.push_str("s1"),
            K::I16 => out.push_str("s2"),
            K::I32 => out.push_str("s3"),
            K::I64 => out.push_str("s4"),
            K::I128 => out.push_str("s5"),
            K::Isize => out.push_str("s0"),
            K::U8 => out.push_str("u1"),
            K::U16 => out.push_str("u2"),
            K::U32 => out.push_str("u3"),
            K::U64 => out.push_str("u4"),
            K::U128 => out.push_str("u5"),
            K::Usize => out.push_str("u0"),
            K::F32 => out.push_str("f1"),
            K::F64 => out.push_str("f2"),
            K::Str => out.push('S'),
            K::Never => out.push('!'),
            K::Region => out.push('g'),
            K::Error => out.push('E'),
            K::Ref => {
                out.push('&');
                return self.encode_nrx_ty(Ty(a), out, depth + 1);
            }
            K::RefMut => {
                out.push('m');
                return self.encode_nrx_ty(Ty(a), out, depth + 1);
            }
            K::Ptr => {
                out.push('*');
                return self.encode_nrx_ty(Ty(a), out, depth + 1);
            }
            K::PtrMut => {
                out.push('M');
                return self.encode_nrx_ty(Ty(a), out, depth + 1);
            }
            K::Slice => {
                out.push('[');
                if !self.encode_nrx_ty(Ty(a), out, depth + 1) {
                    return false;
                }
                out.push(']');
            }
            K::Array => {
                out.push('a');
                push_u32_str(out, b);
                out.push(';');
                return self.encode_nrx_ty(Ty(a), out, depth + 1);
            }
            K::ArrayConst => {
                out.push('A');
                if !self.encode_nrx_ty(Ty(b), out, depth + 1) {
                    return false;
                }
                out.push(';');
                return self.encode_nrx_ty(Ty(a), out, depth + 1);
            }
            K::Tuple => {
                let args = self.tys.args_of(ty);
                out.push('(');
                push_u32_str(out, args.len() as u32);
                out.push(':');
                for (i, &arg) in args.iter().enumerate() {
                    if i > 0 {
                        out.push(',');
                    }
                    if !self.encode_nrx_ty(arg, out, depth + 1) {
                        return false;
                    }
                }
                out.push(')');
            }
            K::Adt | K::FnDef | K::Alias => {
                out.push(match k {
                    K::Adt => 'd',
                    K::FnDef => 'F',
                    _ => 'q',
                });
                if !self.encode_nrx_def_ref(a, out) {
                    return false;
                }
                let args = self.tys.args_of(ty);
                out.push('(');
                push_u32_str(out, args.len() as u32);
                out.push(':');
                for (i, &arg) in args.iter().enumerate() {
                    if i > 0 {
                        out.push(',');
                    }
                    if !self.encode_nrx_ty(arg, out, depth + 1) {
                        return false;
                    }
                }
                out.push(')');
            }
            K::FnPtr => {
                out.push('P');
                push_u32_str(out, b);
                let args = self.tys.args_of(ty);
                out.push('(');
                push_u32_str(out, args.len() as u32);
                out.push(':');
                for (i, &arg) in args.iter().enumerate() {
                    if i > 0 {
                        out.push(',');
                    }
                    if !self.encode_nrx_ty(arg, out, depth + 1) {
                        return false;
                    }
                }
                out.push(')');
            }
            K::Param => {
                out.push('p');
                push_u32_str(out, a);
                out.push(';');
            }
            K::ConstInt => {
                use std::fmt::Write as _;
                let _ = write!(out, "k{};", self.tys.const_int_val(ty));
            }
            K::ConstExpr => {
                use std::fmt::Write as _;
                let args = self.tys.args_of(ty);
                if a == crate::ty::CONST_OP_ASSOC {
                    out.push('Y');
                    if !self.encode_nrx_def_ref(b, out) {
                        return false;
                    }
                } else if a == crate::ty::CONST_OP_ASSOC_NAME {
                    let s = self.syms.str(b);
                    let _ = write!(out, "W{}:{s}", s.len());
                } else {
                    let _ = write!(out, "Z{a}:{b}");
                }
                out.push('(');
                push_u32_str(out, args.len() as u32);
                out.push(':');
                for (i, &arg) in args.iter().enumerate() {
                    if i > 0 {
                        out.push(',');
                    }
                    if !self.encode_nrx_ty(arg, out, depth + 1) {
                        return false;
                    }
                }
                out.push(')');
            }
            K::Foreign => {
                out.push('x');
                return self.encode_nrx_def_ref(a, out);
            }
            K::Dyn => {
                let Some(preds) = self.dyn_preds_of(a) else {
                    return false;
                };
                out.push('D');
                out.push('(');
                push_u32_str(out, preds.len() as u32);
                out.push(':');
                for (i, (pkind, pdef_hash, pargs, term)) in preds.iter().enumerate() {
                    if i > 0 {
                        out.push(',');
                    }
                    push_u32_str(out, *pkind as u32);
                    out.push(',');
                    if *pdef_hash == 0 {
                        out.push('z');
                    } else if self.ext.def_of_hash.contains_key(pdef_hash) || *pdef_hash > (u32::MAX as u128) {
                        out.push('h');
                        push_hex_u128(out, *pdef_hash);
                    } else if (*pdef_hash as usize) < self.def_kind.len() {
                        if !self.encode_nrx_def_ref(*pdef_hash as u32, out) {
                            return false;
                        }
                    } else {
                        out.push('h');
                        push_hex_u128(out, *pdef_hash);
                    }
                    out.push('(');
                    push_u32_str(out, pargs.len() as u32);
                    out.push(':');
                    for (ai, &arg) in pargs.iter().enumerate() {
                        if ai > 0 {
                            out.push(',');
                        }
                        if !self.encode_nrx_ty(arg, out, depth + 1) {
                            return false;
                        }
                    }
                    out.push(')');
                    if let Some(tty) = term {
                        out.push('Y');
                        if !self.encode_nrx_ty(*tty, out, depth + 1) {
                            return false;
                        }
                    } else {
                        out.push('N');
                    }
                }
                out.push(')');
            }
            K::Closure => {
                let Some(info) = self.closures.get(a as usize) else {
                    return false;
                };
                if info.parent_def == NONE || self.ext.def_src.contains_key(&info.parent_def) {
                    return false;
                }
                let local_ord = self.closures[..a as usize]
                    .iter()
                    .filter(|c| c.parent_def == info.parent_def)
                    .count() as u32;
                let kind_code: u32 = match info.kind {
                    ClosureKind::Fn => 0,
                    ClosureKind::FnMut => 1,
                    ClosureKind::FnOnce => 2,
                    ClosureKind::Async => 3,
                };
                out.push('L');
                push_u32_str(out, kind_code);
                out.push(',');
                let mut rel = String::new();
                self.push_nrx_canon_path(info.parent_def, &mut rel);
                push_u32_str(out, rel.len() as u32);
                out.push(':');
                out.push_str(&rel);
                out.push(',');
                push_u32_str(out, local_ord);
                out.push(',');
                push_u32_str(out, info.captures.len() as u32);
                out.push('[');
                for (ci, cap) in info.captures.iter().enumerate() {
                    if ci > 0 {
                        out.push(',');
                    }
                    let mcode: u32 = match cap.mode {
                        CaptureMode::ByValue => 0,
                        CaptureMode::ByRef => 1,
                        CaptureMode::ByMutRef => 2,
                    };
                    push_u32_str(out, mcode);
                    out.push(',');
                    if !self.encode_nrx_ty(cap.ty, out, depth + 1) {
                        return false;
                    }
                }
                out.push(']');
                out.push(',');
                push_u32_str(out, info.params.len() as u32);
                out.push('[');
                for (pi, &pt) in info.params.iter().enumerate() {
                    if pi > 0 {
                        out.push(',');
                    }
                    if !self.encode_nrx_ty(pt, out, depth + 1) {
                        return false;
                    }
                }
                out.push(']');
                out.push(',');
                if !self.encode_nrx_ty(info.ret, out, depth + 1) {
                    return false;
                }
                let cargs = self.tys.args_of(ty);
                out.push('(');
                push_u32_str(out, cargs.len() as u32);
                out.push(':');
                for (ai, &carg) in cargs.iter().enumerate() {
                    if ai > 0 {
                        out.push(',');
                    }
                    if !self.encode_nrx_ty(carg, out, depth + 1) {
                        return false;
                    }
                }
                out.push(')');
            }
            _ => return false,
        }
        true
    }

    fn encode_nrx_const_val(&self, val: &ConstVal, out: &mut String, depth: u8) -> bool {
        if depth > 32 || out.len() > 131_072 {
            return false;
        }
        match val {
            ConstVal::Int(v) => {
                out.push('I');
                push_hex_u128_compact(out, *v);
                out.push(';');
                true
            }
            ConstVal::Float(bits) => {
                out.push('F');
                push_hex_u128_compact(out, u128::from(*bits));
                out.push(';');
                true
            }
            ConstVal::Bool(b) => {
                out.push('B');
                out.push(if *b { '1' } else { '0' });
                true
            }
            ConstVal::Char(c) => {
                out.push('C');
                push_hex_u128_compact(out, u128::from(*c));
                out.push(';');
                true
            }
            ConstVal::Str(s) => {
                out.push('S');
                push_u32_str(out, s.len() as u32);
                out.push(':');
                push_hex_bytes(out, s.as_bytes());
                true
            }
            ConstVal::Bytes(b) => {
                if b.len() > 65_536 {
                    return false;
                }
                out.push('Y');
                push_u32_str(out, b.len() as u32);
                out.push(':');
                push_hex_bytes(out, b);
                true
            }
            ConstVal::Array(elems) => {
                out.push('A');
                push_u32_str(out, elems.len() as u32);
                out.push('[');
                for (i, e) in elems.iter().enumerate() {
                    if i > 0 {
                        out.push(',');
                    }
                    if !self.encode_nrx_const_val(e, out, depth + 1) {
                        return false;
                    }
                }
                out.push(']');
                true
            }
            ConstVal::Repeat(elem, count) => {
                out.push('P');
                push_u32_str(out, *count as u32);
                out.push(';');
                self.encode_nrx_const_val(elem, out, depth + 1)
            }
            ConstVal::Tuple(elems) => {
                out.push('T');
                push_u32_str(out, elems.len() as u32);
                out.push('[');
                for (i, e) in elems.iter().enumerate() {
                    if i > 0 {
                        out.push(',');
                    }
                    if !self.encode_nrx_const_val(e, out, depth + 1) {
                        return false;
                    }
                }
                out.push(']');
                true
            }
            ConstVal::Struct(def, fields) => {
                out.push('K');
                if !self.encode_nrx_def_ref(*def, out) {
                    return false;
                }
                out.push(',');
                push_u32_str(out, fields.len() as u32);
                out.push('[');
                for (i, f) in fields.iter().enumerate() {
                    if i > 0 {
                        out.push(',');
                    }
                    if !self.encode_nrx_const_val(f, out, depth + 1) {
                        return false;
                    }
                }
                out.push(']');
                true
            }
            ConstVal::Ref(inner) => {
                out.push('R');
                self.encode_nrx_const_val(inner, out, depth + 1)
            }
            ConstVal::FieldAddr(base, field) => {
                out.push('D');
                push_u32_str(out, *field);
                out.push(';');
                self.encode_nrx_const_val(base, out, depth + 1)
            }
            ConstVal::StaticRef(def) => {
                out.push('G');
                self.encode_nrx_def_ref(*def, out)
            }
            ConstVal::StdInit(kind) => {
                out.push('Z');
                match kind {
                    StdInitKind::Once => {
                        out.push('0');
                        true
                    }
                    StdInitKind::OnceLock => {
                        out.push('1');
                        true
                    }
                    StdInitKind::Mutex(v) => {
                        out.push('2');
                        self.encode_nrx_const_val(v, out, depth + 1)
                    }
                    StdInitKind::RwLock(v) => {
                        out.push('3');
                        self.encode_nrx_const_val(v, out, depth + 1)
                    }
                    StdInitKind::VecEmpty => {
                        out.push('4');
                        true
                    }
                    StdInitKind::BTreeMapEmpty => {
                        out.push('5');
                        true
                    }
                }
            }
            ConstVal::RawBytes(b) => {
                if b.len() > 65_536 {
                    return false;
                }
                out.push('W');
                push_u32_str(out, b.len() as u32);
                out.push(':');
                push_hex_bytes(out, b);
                true
            }
            ConstVal::Function(ty) => {
                out.push('H');
                self.encode_nrx_ty(*ty, out, depth + 1)
            }
            ConstVal::Uninit => {
                out.push('X');
                true
            }
        }
    }

    pub fn write_ty_name(&self, ty: Ty, out: &mut String) {
        use std::fmt::Write as _;
        let tys = &self.tys;
        let kind = tys.kind(ty);
        match kind {
            _ if kind <= K::Str => out.push_str(kind.prim_name()),
            K::Never => out.push('!'),
            K::Tuple => {
                let args = tys.args_of(ty);
                out.push('(');
                for (i, &arg) in args.iter().enumerate() {
                    if i > 0 {
                        out.push_str(", ");
                    }
                    self.write_ty_name(arg, out);
                }
                if args.len() == 1 {
                    out.push(',');
                }
                out.push(')');
            }
            K::Ref => {
                out.push('&');
                self.write_ty_name(tys.inner(ty), out);
            }
            K::RefMut => {
                out.push_str("&mut ");
                self.write_ty_name(tys.inner(ty), out);
            }
            K::Ptr => {
                out.push_str("*const ");
                self.write_ty_name(tys.inner(ty), out);
            }
            K::PtrMut => {
                out.push_str("*mut ");
                self.write_ty_name(tys.inner(ty), out);
            }
            K::Array => {
                out.push('[');
                self.write_ty_name(tys.inner(ty), out);
                let _ = write!(out, "; {}]", tys.b(ty));
            }
            K::ConstInt => {
                let _ = write!(out, "{}", tys.const_int_val(ty));
            }
            K::ConstExpr => {
                let _ = write!(out, "{{const#{}}}", ty.0);
            }
            K::ArrayConst => {
                out.push('[');
                self.write_ty_name(tys.inner(ty), out);
                out.push_str("; ");
                self.write_ty_name(Ty(tys.b(ty)), out);
                out.push(']');
            }
            K::Slice => {
                out.push('[');
                self.write_ty_name(tys.inner(ty), out);
                out.push(']');
            }
            K::Adt | K::FnDef => {
                let args = tys.args_of(ty);
                self.write_path(tys.a(ty), out);
                if !args.is_empty() {
                    out.push('<');
                    for (i, &arg) in args.iter().enumerate() {
                        if i > 0 {
                            out.push_str(", ");
                        }
                        self.write_ty_name(arg, out);
                    }
                    out.push('>');
                }
            }
            K::FnPtr => {
                let args = tys.args_of(ty);
                let (output, inputs) = args.split_last().expect("fn pointer output");
                out.push_str("fn(");
                for (i, &arg) in inputs.iter().enumerate() {
                    if i > 0 {
                        out.push_str(", ");
                    }
                    self.write_ty_name(arg, out);
                }
                out.push_str(") -> ");
                self.write_ty_name(*output, out);
            }
            K::Closure => {
                let id = tys.a(ty);
                let args = tys.args_of(ty);
                if let Some(ext_sym) = self.extern_closure_symbols.get(&id) {
                    out.push_str(ext_sym);
                } else if (id as usize) < self.closures.len() && self.closures[id as usize].parent_def != NONE {
                    let parent = self.closures[id as usize].parent_def;
                    let ord = self.closure_local_ord(id);
                    out.push_str("closure#");
                    out.push_str(&self.path(parent));
                    let _ = write!(out, "#{ord}");
                } else {
                    let _ = write!(out, "closure#{id}");
                }
                if !args.is_empty() {
                    out.push('<');
                    for (i, &arg) in args.iter().enumerate() {
                        if i > 0 {
                            out.push_str(", ");
                        }
                        self.write_ty_name(arg, out);
                    }
                    out.push('>');
                }
            }
            K::Param => {
                let _ = write!(out, "P{}", tys.a(ty));
            }
            K::Region => out.push_str("'_"),
            K::Alias => {
                out.push('<');
                self.write_ty_name(tys.args_of(ty).first().copied().unwrap_or(Ty::NONE), out);
                out.push_str(" as _>::");
                out.push_str(self.name(tys.a(ty)));
            }
            K::Var => {
                let _ = write!(out, "?{}", tys.a(ty));
            }
            K::IntVar => {
                let _ = write!(out, "{{integer{}}}", tys.a(ty));
            }
            K::FloatVar => {
                let _ = write!(out, "{{float{}}}", tys.a(ty));
            }
            other => {
                let _ = write!(out, "{other:?}");
            }
        }
    }

    pub fn closure_local_ord(&self, id: u32) -> u32 {
        let idx = id as usize;
        if idx >= self.closures.len() {
            return id;
        }
        let info = &self.closures[idx];
        self.closures[..idx]
            .iter()
            .filter(|c| c.parent_def == info.parent_def)
            .take_while(|c| c.node != info.node || info.node == NONE)
            .count() as u32
    }

    pub fn ty_name(&self, ty: Ty) -> String {
        let mut out = String::with_capacity(32);
        self.write_ty_name(ty, &mut out);
        out
    }

    pub fn extract_delta(&self, base_tys: u32, base_defs: u32, base_dyns: u32) -> WorkerWorldDelta {
        self.extract_delta_with_syms(base_tys, base_defs, base_dyns, self.syms.len() as u32)
    }

    pub fn extract_delta_slice(&self, prev_tys: u32, prev_defs: u32, prev_dyns: u32, prev_syms: u32) -> WorkerWorldDelta {
        assert!(!self.tys.has_scratch(), "cannot extract delta while scratch overlay is active");
        let pt = prev_tys as usize;
        let prev_args = self.tys.args_start[pt] as usize;
        let kind = self.tys.kind.raw[pt..].to_vec();
        let a = self.tys.a.raw[pt..].to_vec();
        let b = self.tys.b.raw[pt..].to_vec();
        let args_start: Vec<u32> = self.tys.args_start[pt..].iter().map(|&s| s - prev_args as u32).collect();
        let args = self.tys.args[prev_args..].to_vec();
        let mut new_def_hashes: FastMap<u32, u128> = FastMap::default();
        let end_defs = self.def_kind.len() as u32;
        for def in prev_defs..end_defs {
            if let Some(&hash) = self.def_hash.get(&def) {
                new_def_hashes.insert(def, hash);
            } else if let Some(&(rec_id, row)) = self.ext.def_src.get(&def) {
                let hash = self.ext.recs[rec_id as usize].def_hash(row);
                new_def_hashes.insert(def, hash);
            }
        }
        let pd = prev_dyns as usize;
        let dyn_hashes = self.ext.dyn_hashes[pd..].to_vec();
        let dyn_preds = self.ext.dyn_preds[pd..].to_vec();
        let new_syms = self.syms.slice_from(prev_syms);
        WorkerWorldDelta {
            base_tys: prev_tys,
            base_defs: prev_defs,
            base_dyns: prev_dyns,
            base_syms: prev_syms,
            kind,
            a,
            b,
            args_start,
            args,
            new_def_hashes,
            dyn_hashes,
            dyn_preds,
            new_syms,
            loaded_adts: Vec::new(),
            const_wide: self.tys.const_wide.clone(),
        }
    }

    pub fn extract_delta_with_syms(&self, base_tys: u32, base_defs: u32, base_dyns: u32, base_syms: u32) -> WorkerWorldDelta {
        assert!(!self.tys.has_scratch(), "cannot extract delta while scratch overlay is active");
        let bt = base_tys as usize;
        let base_args = self.tys.args_start[bt] as usize;
        let kind = self.tys.kind.raw[bt..].to_vec();
        let a = self.tys.a.raw[bt..].to_vec();
        let b = self.tys.b.raw[bt..].to_vec();
        let args_start: Vec<u32> = self.tys.args_start[bt..].iter().map(|&s| s - base_args as u32).collect();
        let args = self.tys.args[base_args..].to_vec();
        let mut new_def_hashes: FastMap<u32, u128> = FastMap::default();
        let end_defs = self.def_kind.len() as u32;
        for def in base_defs..end_defs {
            if let Some(&hash) = self.def_hash.get(&def) {
                new_def_hashes.insert(def, hash);
            } else if let Some(&(rec_id, row)) = self.ext.def_src.get(&def) {
                let hash = self.ext.recs[rec_id as usize].def_hash(row);
                new_def_hashes.insert(def, hash);
            }
        }
        let bd = base_dyns as usize;
        let dyn_hashes = self.ext.dyn_hashes[bd..].to_vec();
        let dyn_preds = self.ext.dyn_preds[bd..].to_vec();
        let new_syms = self.syms.slice_from(base_syms);
        let mut loaded_adts: Vec<u128> = self
            .ext
            .adt_loaded
            .iter()
            .filter_map(|(&d, &ok)| {
                if !ok {
                    return None;
                }
                if let Some(&h) = self.def_hash.get(&d) {
                    Some(h)
                } else {
                    self.ext
                        .def_src
                        .get(&d)
                        .map(|&(rec_id, row)| self.ext.recs[rec_id as usize].def_hash(row))
                }
            })
            .collect();
        loaded_adts.sort_unstable();
        loaded_adts.dedup();
        WorkerWorldDelta {
            base_tys,
            base_defs,
            base_dyns,
            base_syms,
            kind,
            a,
            b,
            args_start,
            args,
            new_def_hashes,
            dyn_hashes,
            dyn_preds,
            new_syms,
            loaded_adts,
            const_wide: self.tys.const_wide.clone(),
        }
    }

    #[inline]
    pub fn translate_sym_from_delta(&mut self, delta: &WorkerWorldDelta, sym: u32) -> u32 {
        if sym >= delta.base_syms {
            let rel = (sym - delta.base_syms) as usize;
            if let Some(text) = delta.new_syms.get(rel) {
                return self.syms.intern(text);
            }
        }
        sym
    }

    #[inline]
    pub fn translate_def_from_delta(&mut self, delta: &WorkerWorldDelta, def: u32) -> u32 {
        if def >= delta.base_defs
            && let Some(&hash) = delta.new_def_hashes.get(&def)
        {
            self.def_for_hash(hash).unwrap_or(def)
        } else {
            def
        }
    }

    #[inline]
    pub fn translate_ty_from_delta(&mut self, delta: &WorkerWorldDelta, ty: Ty, memo: &mut [Ty]) -> Ty {
        self.translate_ty_from_delta_with_closures(delta, None, ty, memo)
    }

    #[inline]
    pub fn translate_ty_from_delta_with_closures(
        &mut self,
        delta: &WorkerWorldDelta,
        closures: Option<(u32, &[u32])>,
        ty: Ty,
        memo: &mut [Ty],
    ) -> Ty {
        if ty.is_none() || ty.0 < delta.base_tys {
            return ty;
        }
        let rel = (ty.0 - delta.base_tys) as usize;
        let cached = memo[rel];
        if !cached.is_none() {
            return cached;
        }
        self.translate_ty_from_delta_slow(delta, closures, rel, memo)
    }

    fn translate_ty_from_delta_slow(
        &mut self,
        delta: &WorkerWorldDelta,
        closures: Option<(u32, &[u32])>,
        rel: usize,
        memo: &mut [Ty],
    ) -> Ty {
        let kind = delta.kind[rel];
        let raw_a = delta.a[rel];
        let raw_b = delta.b[rel];
        if kind == K::ConstInt {
            let interned = if raw_b == 0 {
                self.tys.const_int(raw_a)
            } else {
                let val = delta.const_wide[raw_a as usize];
                self.tys.const_int_u128(val)
            };
            memo[rel] = interned;
            return interned;
        }
        if kind == K::ConstExpr {
            let new_b = if raw_a == crate::ty::CONST_OP_ASSOC {
                self.translate_def_from_delta(delta, raw_b)
            } else if raw_a == crate::ty::CONST_OP_ASSOC_NAME {
                self.translate_sym_from_delta(delta, raw_b)
            } else {
                raw_b
            };
            let s0 = delta.args_start[rel] as usize;
            let s1 = delta.args_start[rel + 1] as usize;
            let mut new_args = Vec::with_capacity(s1 - s0);
            for &arg in &delta.args[s0..s1] {
                new_args.push(self.translate_ty_from_delta_with_closures(delta, closures, arg, memo));
            }
            let interned = self.tys.const_expr(raw_a, new_b, &new_args);
            memo[rel] = interned;
            return interned;
        }
        if kind == K::Dyn {
            let interned = if raw_a >= delta.base_dyns {
                let drel = (raw_a - delta.base_dyns) as usize;
                let preds: Vec<crate::deps::DynPred> = delta.dyn_preds[drel]
                    .iter()
                    .map(|(pk, th, pargs, pty)| {
                        let mth = if *th < (1u128 << 32) && (*th as u32) >= delta.base_syms {
                            self.translate_sym_from_delta(delta, *th as u32) as u128
                        } else {
                            *th
                        };
                        let mpargs = pargs
                            .iter()
                            .map(|&t| self.translate_ty_from_delta_with_closures(delta, closures, t, memo))
                            .collect();
                        let mpty = pty.map(|t| self.translate_ty_from_delta_with_closures(delta, closures, t, memo));
                        (*pk, mth, mpargs, mpty)
                    })
                    .collect();
                self.intern_dyn(preds)
            } else {
                self.tys.intern(K::Dyn, raw_a, raw_b, &[])
            };
            memo[rel] = interned;
            return interned;
        }
        let new_a = match kind {
            K::Ref | K::RefMut | K::Ptr | K::PtrMut | K::Array | K::Slice | K::ArrayConst => {
                self.translate_ty_from_delta_with_closures(delta, closures, Ty(raw_a), memo).0
            }
            K::Closure => {
                if let Some((base_c, cmap)) = closures
                    && raw_a >= base_c
                    && ((raw_a - base_c) as usize) < cmap.len()
                {
                    cmap[(raw_a - base_c) as usize]
                } else {
                    raw_a
                }
            }
            K::Adt | K::Alias | K::FnDef | K::Foreign => self.translate_def_from_delta(delta, raw_a),
            _ => raw_a,
        };
        let new_b = if kind == K::ArrayConst {
            self.translate_ty_from_delta_with_closures(delta, closures, Ty(raw_b), memo).0
        } else {
            raw_b
        };
        let s0 = delta.args_start[rel] as usize;
        let s1 = delta.args_start[rel + 1] as usize;
        let argc = s1 - s0;
        let interned = if argc <= 8 {
            let mut stack_args = [Ty::NONE; 8];
            for i in 0..argc {
                stack_args[i] = self.translate_ty_from_delta_with_closures(delta, closures, delta.args[s0 + i], memo);
            }
            self.tys.intern(kind, new_a, new_b, &stack_args[..argc])
        } else {
            let mut new_args = Vec::with_capacity(argc);
            for &arg in &delta.args[s0..s1] {
                new_args.push(self.translate_ty_from_delta_with_closures(delta, closures, arg, memo));
            }
            self.tys.intern(kind, new_a, new_b, &new_args)
        };
        memo[rel] = interned;
        interned
    }
}

pub struct WorkerWorldDelta {
    pub base_tys: u32,
    pub base_defs: u32,
    pub base_dyns: u32,
    pub base_syms: u32,
    pub kind: Vec<K>,
    pub a: Vec<u32>,
    pub b: Vec<u32>,
    pub args_start: Vec<u32>,
    pub args: Vec<Ty>,
    pub new_def_hashes: FastMap<u32, u128>,
    pub dyn_hashes: Vec<u128>,
    pub dyn_preds: Vec<Vec<crate::deps::DynPred>>,
    pub new_syms: Vec<Box<str>>,
    pub loaded_adts: Vec<u128>,
    pub const_wide: Vec<u128>,
}

impl WorkerWorldDelta {
    pub fn empty(base_tys: u32, base_defs: u32, base_dyns: u32, base_syms: u32) -> Self {
        Self {
            base_tys,
            base_defs,
            base_dyns,
            base_syms,
            kind: Vec::new(),
            a: Vec::new(),
            b: Vec::new(),
            args_start: vec![0],
            args: Vec::new(),
            new_def_hashes: FastMap::default(),
            dyn_hashes: Vec::new(),
            dyn_preds: Vec::new(),
            new_syms: Vec::new(),
            loaded_adts: Vec::new(),
            const_wide: Vec::new(),
        }
    }

    pub fn append(&mut self, mut slice: WorkerWorldDelta) {
        if !slice.kind.is_empty() {
            let arg_off = self.args.len() as u32;
            self.kind.extend_from_slice(&slice.kind);
            self.a.extend_from_slice(&slice.a);
            self.b.extend_from_slice(&slice.b);
            self.args_start.extend(slice.args_start.iter().skip(1).map(|&s| s + arg_off));
            self.args.extend_from_slice(&slice.args);
        }
        if !slice.new_def_hashes.is_empty() {
            self.new_def_hashes.extend(slice.new_def_hashes);
        }
        if !slice.dyn_hashes.is_empty() {
            self.dyn_hashes.extend_from_slice(&slice.dyn_hashes);
            self.dyn_preds.append(&mut slice.dyn_preds);
        }
        if !slice.new_syms.is_empty() {
            self.new_syms.append(&mut slice.new_syms);
        }
        if slice.const_wide.len() > self.const_wide.len() {
            self.const_wide = slice.const_wide;
        }
    }
}

pub type ImplsBySelfIndex = (std::sync::Arc<[(u64, u16, u32)]>, std::sync::Arc<FastMap<u128, (u32, u32)>>);

pub struct WorldSnapshot {
    pub base_tys: u32,
    pub base_defs: u32,
    pub base_dyns: u32,
    pub base_syms: u32,
    tys: Tys,
    syms: Syms,
    def_kind: Vec<DefKind>,
    def_name: Vec<u32>,
    def_parent: Vec<u32>,
    def_params: Vec<u32>,
    def_ty: Vec<Ty>,
    def_node: Vec<u32>,
    def_has_self: DenseBitSet<u32>,
    def_variants: Vec<Vec<u32>>,
    def_variant_idx: FastMap<u32, u32>,
    def_fields: Vec<Vec<Field>>,
    def_discr: Vec<u128>,
    def_repr: std::sync::Arc<FastMap<u32, (Prim, bool)>>,
    def_adt_repr: std::sync::Arc<FastMap<u32, AdtRepr>>,
    def_ctor_fn: DenseBitSet<u32>,
    types_ns: std::sync::Arc<FastMap<(u32, u32), u32>>,
    values_ns: std::sync::Arc<FastMap<(u32, u32), u32>>,
    impl_trait: std::sync::Arc<FastMap<u32, (u32, Vec<Ty>)>>,
    impl_self: std::sync::Arc<FastMap<u32, Ty>>,
    impl_items: std::sync::Arc<FastMap<(u32, u32), u32>>,
    inherent: std::sync::Arc<FastMap<u32, Vec<u32>>>,
    prim_inherent: std::sync::Arc<FastMap<K, Vec<u32>>>,
    trait_impls: std::sync::Arc<FastMap<u32, Vec<u32>>>,
    trait_impls_by_adt: std::sync::Arc<FastMap<(u32, u32), Vec<u32>>>,
    trait_impls_non_adt: std::sync::Arc<FastMap<u32, Vec<u32>>>,
    trait_impls_by_method: std::sync::Arc<FastMap<u32, Vec<u32>>>,
    trait_items: std::sync::Arc<FastMap<(u32, u32), u32>>,
    tls_statics: std::sync::Arc<FastMap<u32, u32>>,
    lang: std::sync::Arc<FastMap<u32, u32>>,
    lang_items: std::sync::Arc<std::collections::BTreeMap<String, u32>>,
    track_caller_defs: std::sync::Arc<FastSet<u32>>,
    kernel_defs: std::sync::Arc<FastMap<u32, Kernel>>,
    bridged_ext_defs: std::sync::Arc<FastSet<u32>>,
    layouts: Vec<std::sync::Arc<Layout>>,
    layout_of: IndexVec<Ty, u32>,
    monos: FastMap<(u32, Ty), u32>,
    mono: Vec<std::sync::Arc<Mono>>,
    prelude: std::sync::Arc<Vec<u32>>,
    overflow_checks: bool,
    unwind: bool,
    exported: bool,
    def_hash: FastMap<u32, u128>,
    panic_symbols: std::sync::Arc<std::collections::BTreeMap<String, (String, Signature)>>,
    bounds: BoundsMap,
    relaxed_sized: std::sync::Arc<FastSet<(u32, u32)>>,
    proj_bounds: ProjBoundsMap,
    const_values: std::sync::Arc<FastMap<u32, ConstVal>>,
    const_exprs: std::sync::Arc<FastMap<u32, Ty>>,
    closures: Vec<ClosureInfo>,
    closures_by_parent: FastMap<u32, Vec<u32>>,
    extern_closure_symbols: std::sync::Arc<FastMap<u32, String>>,
    extern_symbols: std::sync::Arc<FastMap<u32, String>>,
    foreign_defs: std::sync::Arc<FastSet<u32>>,
    workspace_crates: std::sync::Arc<FastMap<u32, u32>>,
    opaque_owner: std::sync::Arc<FastMap<u32, u32>>,
    opaque_concrete: std::sync::Arc<FastMap<u32, Ty>>,
    opaque_bounds: OpaqueBoundsMap,
    opaque_proj: OpaqueProjMap,
    async_fns: std::sync::Arc<FastSet<u32>>,
    async_opaque: std::sync::Arc<FastMap<u32, u32>>,
    async_output: std::sync::Arc<FastMap<u32, Ty>>,
    async_meta: std::sync::Arc<FastMap<u32, AsyncBodyMeta>>,
    async_block_meta: std::sync::Arc<FastMap<u32, AsyncBodyMeta>>,
    def_param_kinds: std::sync::Arc<FastMap<u32, Vec<u8>>>,
    ext_recs: Vec<nanorust_export::Record<'static>>,
    ext_universe: Option<std::sync::Arc<nanorust_export::Universe<'static>>>,
    ext_lang: std::sync::Arc<FastMap<String, u128>>,
    ext_marker_hashes: [u128; 7],
    ext_marker_hashes_len: usize,
    impls_index: Option<ImplsBySelfIndex>,
    ext_def_of_hash: FastMap<u128, u32>,
    ext_def_src: FastMap<u32, (u16, u32)>,
    ext_ty_memo: FastMap<(u16, u32), Ty>,
    ext_adt_loaded: FastMap<u32, bool>,
    ext_drop_memo: IndexVec<Ty, u8>,
    ext_prelude: std::sync::Arc<FastMap<(u32, bool), u32>>,
    ext_local_rec: Option<u16>,
    ext_local_shards: std::sync::Arc<FastSet<u16>>,
    ext_dyn_hashes: Vec<u128>,
    ext_dyn_preds: Vec<Vec<crate::deps::DynPred>>,
    ext_dyn_index: FastMap<u128, u32>,
    ext_krates: std::sync::Arc<FastSet<String>>,
    ext_mono_index: FastMap<u128, FastMap<Ty, (u16, u32)>>,
    ext_mono_recs: std::sync::Arc<Vec<u16>>,
    ext_layout_recs: std::sync::Arc<Vec<u16>>,
    ext_local_root_def: Option<u32>,
    ext_local_mod_children: Option<std::sync::Arc<FastMap<(u32, String), u32>>>,
    ext_upstream_shard_dirs: std::sync::Arc<Vec<std::path::PathBuf>>,
    ext_upstream_next_dir: usize,
    ext_mono_index_recs_len: usize,
    ext_mono_by_def_sorted: std::sync::Arc<[(u64, u16, u32)]>,
    ext_layout_index_recs_len: usize,
    ext_layout_by_key_sorted: std::sync::Arc<[(u64, u16, u32)]>,
    ext_nrx_meta_indexed_recs: usize,
    ext_nrx_meta_by_def: std::sync::Arc<FastMap<(u16, u32, u8), u32>>,
    ext_opaque_loaded: FastSet<u32>,
    ext_bounds_loaded: FastSet<u32>,
    ext_closure_by_sym: FastMap<Box<str>, u32>,
    ext_param_kinds_pool: Vec<u8>,
    ext_param_kinds_ranges: FastMap<u32, (u32, u16)>,
    nrx_meta_consts_len: usize,
    nrx_meta_opaques_len: usize,
    nrx_meta_defs_len: usize,
    skip_nrx_meta: bool,
}

impl WorldSnapshot {
    pub fn from_world(world: &mut World, _dep_records: Vec<&'static [u8]>, impls_index: Option<ImplsBySelfIndex>) -> WorldSnapshot {
        assert!(!world.tys.has_scratch(), "cannot snapshot world while scratch overlay is active");
        world.syms.freeze();
        WorldSnapshot {
            base_tys: world.tys.len() as u32,
            base_defs: world.def_kind.len() as u32,
            base_dyns: world.ext.dyn_hashes.len() as u32,
            base_syms: world.syms.len() as u32,
            tys: world.tys.clone(),
            syms: world.syms.clone(),
            def_kind: world.def_kind.clone(),
            def_name: world.def_name.clone(),
            def_parent: world.def_parent.clone(),
            def_params: world.def_params.clone(),
            def_ty: world.def_ty.clone(),
            def_node: world.def_node.clone(),
            def_has_self: world.def_has_self.clone(),
            def_variants: world.def_variants.clone(),
            def_variant_idx: world.def_variant_idx.clone(),
            def_fields: world.def_fields.clone(),
            def_discr: world.def_discr.clone(),
            def_repr: world.def_repr.clone(),
            def_adt_repr: world.def_adt_repr.clone(),
            def_ctor_fn: world.def_ctor_fn.clone(),
            types_ns: world.types_ns.clone(),
            values_ns: world.values_ns.clone(),
            impl_trait: world.impl_trait.clone(),
            impl_self: world.impl_self.clone(),
            impl_items: world.impl_items.clone(),
            inherent: world.inherent.clone(),
            prim_inherent: world.prim_inherent.clone(),
            trait_impls: world.trait_impls.clone(),
            trait_impls_by_adt: world.trait_impls_by_adt.clone(),
            trait_impls_non_adt: world.trait_impls_non_adt.clone(),
            trait_impls_by_method: world.trait_impls_by_method.clone(),
            trait_items: world.trait_items.clone(),
            tls_statics: world.tls_statics.clone(),
            lang: world.lang.clone(),
            lang_items: world.lang_items.clone(),
            track_caller_defs: world.track_caller_defs.clone(),
            kernel_defs: world.kernel_defs.clone(),
            bridged_ext_defs: world.bridged_ext_defs.clone(),
            layouts: world.layouts.clone(),
            layout_of: world.layout_of.clone(),
            monos: world.monos.clone(),
            mono: world.mono.clone(),
            prelude: world.prelude.clone(),
            overflow_checks: world.overflow_checks,
            unwind: world.unwind,
            exported: world.exported,
            def_hash: world.def_hash.clone(),
            panic_symbols: world.panic_symbols.clone(),
            bounds: world.bounds.clone(),
            relaxed_sized: world.relaxed_sized.clone(),
            proj_bounds: world.proj_bounds.clone(),
            const_values: world.const_values.clone(),
            const_exprs: world.const_exprs.clone(),
            closures: world.closures.clone(),
            closures_by_parent: world.closures_by_parent.clone(),
            extern_closure_symbols: world.extern_closure_symbols.clone(),
            extern_symbols: world.extern_symbols.clone(),
            foreign_defs: world.foreign_defs.clone(),
            workspace_crates: world.workspace_crates.clone(),
            opaque_owner: world.opaque_owner.clone(),
            opaque_concrete: world.opaque_concrete.clone(),
            opaque_bounds: world.opaque_bounds.clone(),
            opaque_proj: world.opaque_proj.clone(),
            async_fns: world.async_fns.clone(),
            async_opaque: world.async_opaque.clone(),
            async_output: world.async_output.clone(),
            async_meta: world.async_meta.clone(),
            async_block_meta: world.async_block_meta.clone(),
            def_param_kinds: world.def_param_kinds.clone(),
            ext_recs: world.ext.recs.clone(),
            ext_universe: world.ext.universe.as_ref().map(std::sync::Arc::clone),
            ext_lang: world.ext.lang.clone(),
            ext_marker_hashes: world.ext.marker_hashes,
            ext_marker_hashes_len: world.ext.marker_hashes_len,
            impls_index,
            ext_def_of_hash: world.ext.def_of_hash.clone(),
            ext_def_src: world.ext.def_src.clone(),
            ext_ty_memo: world.ext.ty_memo.clone(),
            ext_adt_loaded: world.ext.adt_loaded.clone(),
            ext_drop_memo: world.ext.drop_memo.clone(),
            ext_prelude: world.ext.prelude.clone(),
            ext_local_rec: world.ext.local_rec,
            ext_local_shards: world.ext.local_shards.clone(),
            ext_dyn_hashes: world.ext.dyn_hashes.clone(),
            ext_dyn_preds: world.ext.dyn_preds.clone(),
            ext_dyn_index: world.ext.dyn_index.clone(),
            ext_krates: world.ext.krates.clone(),
            ext_mono_index: world.ext.mono_index.clone(),
            ext_mono_recs: world.ext.mono_recs.clone(),
            ext_layout_recs: world.ext.layout_recs.clone(),
            ext_local_root_def: world.ext.local_root_def,
            ext_local_mod_children: world.ext.local_mod_children.clone(),
            ext_upstream_shard_dirs: world.ext.upstream_shard_dirs.clone(),
            ext_upstream_next_dir: world.ext.upstream_next_dir,
            ext_mono_index_recs_len: world.ext.mono_index_recs_len,
            ext_mono_by_def_sorted: std::sync::Arc::clone(&world.ext.mono_by_def_sorted),
            ext_layout_index_recs_len: world.ext.layout_index_recs_len,
            ext_layout_by_key_sorted: std::sync::Arc::clone(&world.ext.layout_by_key_sorted),
            ext_nrx_meta_indexed_recs: world.ext.nrx_meta_indexed_recs,
            ext_nrx_meta_by_def: std::sync::Arc::clone(&world.ext.nrx_meta_by_def),
            ext_opaque_loaded: world.ext.ext_opaque_loaded.clone(),
            ext_bounds_loaded: world.ext.ext_bounds_loaded.clone(),
            ext_closure_by_sym: world.ext.ext_closure_by_sym.clone(),
            ext_param_kinds_pool: world.ext.param_kinds_pool.clone(),
            ext_param_kinds_ranges: world.ext.param_kinds_ranges.clone(),
            nrx_meta_consts_len: world.nrx_meta_consts_len,
            nrx_meta_opaques_len: world.nrx_meta_opaques_len,
            nrx_meta_defs_len: world.nrx_meta_defs_len,
            skip_nrx_meta: world.skip_nrx_meta,
        }
    }

    pub fn materialize(&self) -> World {
        let mut world = World {
            tys: self.tys.clone(),
            syms: self.syms.clone(),
            def_kind: self.def_kind.clone(),
            def_name: self.def_name.clone(),
            def_parent: self.def_parent.clone(),
            def_params: self.def_params.clone(),
            def_ty: self.def_ty.clone(),
            def_node: self.def_node.clone(),
            def_has_self: self.def_has_self.clone(),
            def_variants: self.def_variants.clone(),
            def_variant_idx: self.def_variant_idx.clone(),
            def_fields: self.def_fields.clone(),
            def_discr: self.def_discr.clone(),
            def_repr: self.def_repr.clone(),
            def_adt_repr: self.def_adt_repr.clone(),
            def_ctor_fn: self.def_ctor_fn.clone(),
            types_ns: self.types_ns.clone(),
            values_ns: self.values_ns.clone(),
            impl_trait: self.impl_trait.clone(),
            impl_self: self.impl_self.clone(),
            impl_items: self.impl_items.clone(),
            inherent: self.inherent.clone(),
            prim_inherent: self.prim_inherent.clone(),
            trait_impls: self.trait_impls.clone(),
            trait_impls_by_adt: self.trait_impls_by_adt.clone(),
            trait_impls_non_adt: self.trait_impls_non_adt.clone(),
            trait_impls_by_method: self.trait_impls_by_method.clone(),
            trait_items: self.trait_items.clone(),
            tls_statics: self.tls_statics.clone(),
            lang: self.lang.clone(),
            lang_items: self.lang_items.clone(),
            track_caller_defs: self.track_caller_defs.clone(),
            kernel_defs: self.kernel_defs.clone(),
            bridged_ext_defs: self.bridged_ext_defs.clone(),
            layouts: self.layouts.clone(),
            layout_of: self.layout_of.clone(),
            monos: self.monos.clone(),
            mono: self.mono.clone(),
            prelude: self.prelude.clone(),
            overflow_checks: self.overflow_checks,
            unwind: self.unwind,
            exported: self.exported,
            def_hash: self.def_hash.clone(),
            panic_symbols: self.panic_symbols.clone(),
            ext: crate::deps::Ext::default(),
            bounds: self.bounds.clone(),
            relaxed_sized: self.relaxed_sized.clone(),
            proj_bounds: self.proj_bounds.clone(),
            const_values: self.const_values.clone(),
            const_exprs: self.const_exprs.clone(),
            closures: self.closures.clone(),
            closures_by_parent: self.closures_by_parent.clone(),
            extern_closure_symbols: self.extern_closure_symbols.clone(),
            extern_symbols: self.extern_symbols.clone(),
            foreign_defs: self.foreign_defs.clone(),
            workspace_crates: self.workspace_crates.clone(),
            opaque_owner: self.opaque_owner.clone(),
            opaque_concrete: self.opaque_concrete.clone(),
            opaque_bounds: self.opaque_bounds.clone(),
            opaque_proj: self.opaque_proj.clone(),
            async_fns: self.async_fns.clone(),
            async_opaque: self.async_opaque.clone(),
            async_output: self.async_output.clone(),
            async_meta: self.async_meta.clone(),
            async_block_meta: self.async_block_meta.clone(),
            async_frames: FastMap::default(),
            def_param_kinds: self.def_param_kinds.clone(),
            nrx_meta_consts_len: self.nrx_meta_consts_len,
            nrx_meta_opaques_len: self.nrx_meta_opaques_len,
            nrx_meta_defs_len: self.nrx_meta_defs_len,
            skip_nrx_meta: self.skip_nrx_meta,
        };
        world.ext.recs = self.ext_recs.clone();
        world.ext.universe = self.ext_universe.as_ref().map(std::sync::Arc::clone);
        world.ext.lang = self.ext_lang.clone();
        world.ext.marker_hashes = self.ext_marker_hashes;
        world.ext.marker_hashes_len = self.ext_marker_hashes_len;
        if let Some((ref pool, ref ranges)) = self.impls_index {
            world.install_impls_by_self_index_arc(std::sync::Arc::clone(pool), std::sync::Arc::clone(ranges));
        }
        world.ext.def_of_hash = self.ext_def_of_hash.clone();
        world.ext.def_src = self.ext_def_src.clone();
        world.ext.ty_memo = self.ext_ty_memo.clone();
        world.ext.adt_loaded = self.ext_adt_loaded.clone();
        world.ext.drop_memo = self.ext_drop_memo.clone();
        world.ext.prelude = self.ext_prelude.clone();
        world.ext.local_rec = self.ext_local_rec;
        world.ext.local_shards = self.ext_local_shards.clone();
        world.ext.dyn_hashes = self.ext_dyn_hashes.clone();
        world.ext.dyn_preds = self.ext_dyn_preds.clone();
        world.ext.dyn_index = self.ext_dyn_index.clone();
        world.ext.krates = self.ext_krates.clone();
        world.ext.mono_index = self.ext_mono_index.clone();
        world.ext.mono_recs = self.ext_mono_recs.clone();
        world.ext.layout_recs = self.ext_layout_recs.clone();
        world.ext.local_root_def = self.ext_local_root_def;
        world.ext.local_mod_children = self.ext_local_mod_children.clone();
        world.ext.upstream_shard_dirs = self.ext_upstream_shard_dirs.clone();
        world.ext.upstream_next_dir = self.ext_upstream_next_dir;
        world.ext.nrx_meta_indexed_recs = self.ext_nrx_meta_indexed_recs;
        world.ext.nrx_meta_by_def = std::sync::Arc::clone(&self.ext_nrx_meta_by_def);
        world.ext.ext_opaque_loaded = self.ext_opaque_loaded.clone();
        world.ext.ext_bounds_loaded = self.ext_bounds_loaded.clone();
        world.ext.ext_closure_by_sym = self.ext_closure_by_sym.clone();
        world.ext.param_kinds_pool = self.ext_param_kinds_pool.clone();
        world.ext.param_kinds_ranges = self.ext_param_kinds_ranges.clone();
        if self.ext_mono_index_recs_len > 0 {
            world.install_mono_index_arc(std::sync::Arc::clone(&self.ext_mono_by_def_sorted), self.ext_mono_index_recs_len);
        }
        if self.ext_layout_index_recs_len > 0 {
            world.install_layout_index_arc(
                std::sync::Arc::clone(&self.ext_layout_by_key_sorted),
                self.ext_layout_index_recs_len,
            );
        }
        world
    }
}

pub struct WorkerWorldRef<'a>(&'a World);

unsafe impl Sync for WorkerWorldRef<'_> {}

impl<'a> WorkerWorldRef<'a> {
    pub fn new(world: &'a World) -> Self {
        assert!(!world.tys.has_scratch(), "cannot share world while scratch overlay is active");
        Self(world)
    }

    pub fn clone_for_worker(&self, impls_index: Option<&ImplsBySelfIndex>) -> World {
        self.0.clone_for_worker_mode(impls_index, true, true)
    }

    pub fn clone_for_check(&self, impls_index: Option<&ImplsBySelfIndex>) -> World {
        self.0.clone_for_worker_mode(impls_index, false, true)
    }

    pub fn clone_for_sigs(&self, impls_index: Option<&ImplsBySelfIndex>) -> World {
        self.0.clone_for_worker_mode(impls_index, false, false)
    }

    pub fn const_values(&self) -> &std::sync::Arc<FastMap<u32, ConstVal>> {
        &self.0.const_values
    }
}

impl World {
    pub fn clone_for_worker(&self, impls_index: Option<&ImplsBySelfIndex>) -> World {
        self.clone_for_worker_mode(impls_index, true, true)
    }

    pub fn clone_for_worker_mode(&self, impls_index: Option<&ImplsBySelfIndex>, with_lower_caches: bool, with_closures: bool) -> World {
        assert!(!self.tys.has_scratch(), "cannot clone world while scratch overlay is active");
        let mut world = World {
            tys: self.tys.clone(),
            syms: self.syms.clone(),
            def_kind: self.def_kind.clone(),
            def_name: self.def_name.clone(),
            def_parent: self.def_parent.clone(),
            def_params: self.def_params.clone(),
            def_ty: self.def_ty.clone(),
            def_node: self.def_node.clone(),
            def_has_self: self.def_has_self.clone(),
            def_variants: if with_closures {
                self.def_variants.clone()
            } else {
                vec![Vec::new(); self.def_variants.len()]
            },
            def_variant_idx: if with_closures {
                self.def_variant_idx.clone()
            } else {
                FastMap::default()
            },
            def_fields: if with_closures {
                self.def_fields.clone()
            } else {
                vec![Vec::new(); self.def_fields.len()]
            },
            def_discr: if with_closures {
                self.def_discr.clone()
            } else {
                vec![0; self.def_discr.len()]
            },
            def_repr: std::sync::Arc::clone(&self.def_repr),
            def_adt_repr: std::sync::Arc::clone(&self.def_adt_repr),
            def_ctor_fn: self.def_ctor_fn.clone(),
            types_ns: std::sync::Arc::clone(&self.types_ns),
            values_ns: std::sync::Arc::clone(&self.values_ns),
            impl_trait: std::sync::Arc::clone(&self.impl_trait),
            impl_self: std::sync::Arc::clone(&self.impl_self),
            impl_items: std::sync::Arc::clone(&self.impl_items),
            inherent: std::sync::Arc::clone(&self.inherent),
            prim_inherent: std::sync::Arc::clone(&self.prim_inherent),
            trait_impls: std::sync::Arc::clone(&self.trait_impls),
            trait_impls_by_adt: std::sync::Arc::clone(&self.trait_impls_by_adt),
            trait_impls_non_adt: std::sync::Arc::clone(&self.trait_impls_non_adt),
            trait_impls_by_method: std::sync::Arc::clone(&self.trait_impls_by_method),
            trait_items: std::sync::Arc::clone(&self.trait_items),
            tls_statics: std::sync::Arc::clone(&self.tls_statics),
            lang: std::sync::Arc::clone(&self.lang),
            lang_items: std::sync::Arc::clone(&self.lang_items),
            track_caller_defs: std::sync::Arc::clone(&self.track_caller_defs),
            kernel_defs: std::sync::Arc::clone(&self.kernel_defs),
            bridged_ext_defs: std::sync::Arc::clone(&self.bridged_ext_defs),
            layouts: if with_lower_caches { self.layouts.clone() } else { Vec::new() },
            layout_of: if with_lower_caches {
                self.layout_of.clone()
            } else {
                IndexVec::new()
            },
            monos: if with_lower_caches {
                self.monos.clone()
            } else {
                FastMap::default()
            },
            mono: if with_lower_caches { self.mono.clone() } else { Vec::new() },
            prelude: std::sync::Arc::clone(&self.prelude),
            overflow_checks: self.overflow_checks,
            unwind: self.unwind,
            exported: self.exported,
            def_hash: self.def_hash.clone(),
            panic_symbols: std::sync::Arc::clone(&self.panic_symbols),
            ext: crate::deps::Ext::default(),
            bounds: std::sync::Arc::clone(&self.bounds),
            relaxed_sized: self.relaxed_sized.clone(),
            proj_bounds: std::sync::Arc::clone(&self.proj_bounds),
            const_values: std::sync::Arc::clone(&self.const_values),
            const_exprs: std::sync::Arc::clone(&self.const_exprs),
            closures: if with_closures { self.closures.clone() } else { Vec::new() },
            closures_by_parent: if with_closures && with_lower_caches {
                self.closures_by_parent.clone()
            } else {
                FastMap::default()
            },
            extern_closure_symbols: std::sync::Arc::clone(&self.extern_closure_symbols),
            extern_symbols: std::sync::Arc::clone(&self.extern_symbols),
            foreign_defs: std::sync::Arc::clone(&self.foreign_defs),
            workspace_crates: std::sync::Arc::clone(&self.workspace_crates),
            opaque_owner: std::sync::Arc::clone(&self.opaque_owner),
            opaque_concrete: std::sync::Arc::clone(&self.opaque_concrete),
            opaque_bounds: std::sync::Arc::clone(&self.opaque_bounds),
            opaque_proj: std::sync::Arc::clone(&self.opaque_proj),
            async_fns: std::sync::Arc::clone(&self.async_fns),
            async_opaque: std::sync::Arc::clone(&self.async_opaque),
            async_output: std::sync::Arc::clone(&self.async_output),
            async_meta: std::sync::Arc::clone(&self.async_meta),
            async_block_meta: std::sync::Arc::clone(&self.async_block_meta),
            async_frames: FastMap::default(),
            def_param_kinds: std::sync::Arc::clone(&self.def_param_kinds),
            nrx_meta_consts_len: self.nrx_meta_consts_len,
            nrx_meta_opaques_len: self.nrx_meta_opaques_len,
            nrx_meta_defs_len: self.nrx_meta_defs_len,
            skip_nrx_meta: self.skip_nrx_meta,
        };
        world.ext.recs = self.ext.recs.clone();
        world.ext.universe = self.ext.universe.as_ref().map(std::sync::Arc::clone);
        world.ext.lang = std::sync::Arc::clone(&self.ext.lang);
        world.ext.marker_hashes = self.ext.marker_hashes;
        world.ext.marker_hashes_len = self.ext.marker_hashes_len;
        if let Some((pool, ranges)) = impls_index {
            world.install_impls_by_self_index_arc(std::sync::Arc::clone(pool), std::sync::Arc::clone(ranges));
        }
        world.ext.def_of_hash = self.ext.def_of_hash.clone();
        world.ext.def_src = self.ext.def_src.clone();
        world.ext.ty_memo = self.ext.ty_memo.clone();
        world.ext.adt_loaded = self.ext.adt_loaded.clone();
        world.ext.drop_memo = if with_closures {
            self.ext.drop_memo.clone()
        } else {
            IndexVec::new()
        };
        world.ext.prelude = std::sync::Arc::clone(&self.ext.prelude);
        world.ext.local_rec = self.ext.local_rec;
        world.ext.local_shards = std::sync::Arc::clone(&self.ext.local_shards);
        world.ext.dyn_hashes = self.ext.dyn_hashes.clone();
        world.ext.dyn_preds = self.ext.dyn_preds.clone();
        world.ext.dyn_index = self.ext.dyn_index.clone();
        world.ext.krates = std::sync::Arc::clone(&self.ext.krates);
        world.ext.mono_index = if with_lower_caches {
            self.ext.mono_index.clone()
        } else {
            FastMap::default()
        };
        world.ext.mono_recs = std::sync::Arc::clone(&self.ext.mono_recs);
        world.ext.layout_recs = std::sync::Arc::clone(&self.ext.layout_recs);
        world.ext.local_root_def = self.ext.local_root_def;
        world.ext.local_mod_children = self.ext.local_mod_children.as_ref().map(std::sync::Arc::clone);
        world.ext.upstream_shard_dirs = std::sync::Arc::clone(&self.ext.upstream_shard_dirs);
        world.ext.upstream_next_dir = self.ext.upstream_next_dir;
        world.ext.implemented_cache = if with_lower_caches {
            self.ext.implemented_cache.clone()
        } else {
            FastMap::default()
        };
        world.ext.nrx_meta_indexed_recs = self.ext.nrx_meta_indexed_recs;
        world.ext.nrx_meta_by_def = std::sync::Arc::clone(&self.ext.nrx_meta_by_def);
        world.ext.ext_opaque_loaded = self.ext.ext_opaque_loaded.clone();
        world.ext.ext_bounds_loaded = self.ext.ext_bounds_loaded.clone();
        world.ext.ext_closure_by_sym = if with_closures {
            self.ext.ext_closure_by_sym.clone()
        } else {
            FastMap::default()
        };
        if self.ext.local_trait_methods_built {
            world.ext.local_trait_methods_built = true;
            world.ext.local_trait_methods = self.ext.local_trait_methods.clone();
        }
        world.ext.param_kinds_pool = self.ext.param_kinds_pool.clone();
        world.ext.param_kinds_ranges = self.ext.param_kinds_ranges.clone();
        if self.ext.mono_index_recs_len > 0 {
            world.install_mono_index_arc(std::sync::Arc::clone(&self.ext.mono_by_def_sorted), self.ext.mono_index_recs_len);
        }
        if self.ext.layout_index_recs_len > 0 {
            world.install_layout_index_arc(
                std::sync::Arc::clone(&self.ext.layout_by_key_sorted),
                self.ext.layout_index_recs_len,
            );
        }
        world
    }
}

fn push_u32_str(out: &mut String, mut v: u32) {
    let mut buf = [0u8; 10];
    let mut pos = buf.len();
    if v == 0 {
        out.push('0');
        return;
    }
    while v > 0 {
        pos -= 1;
        buf[pos] = b'0' + (v % 10) as u8;
        v /= 10;
    }
    for &b in &buf[pos..] {
        out.push(b as char);
    }
}

const HEX_DIGITS: &[u8; 16] = b"0123456789abcdef";

fn push_hex_u128(out: &mut String, v: u128) {
    for shift in (0..32).rev() {
        let nib = ((v >> (shift * 4)) & 0xf) as usize;
        out.push(HEX_DIGITS[nib] as char);
    }
}

fn push_hex_u128_compact(out: &mut String, mut v: u128) {
    if v == 0 {
        out.push('0');
        return;
    }
    let mut buf = [0u8; 32];
    let mut pos = buf.len();
    while v > 0 {
        pos -= 1;
        buf[pos] = HEX_DIGITS[(v & 0xf) as usize];
        v >>= 4;
    }
    for &b in &buf[pos..] {
        out.push(b as char);
    }
}

fn push_hex_bytes(out: &mut String, bytes: &[u8]) {
    out.reserve(bytes.len() * 2);
    for &b in bytes {
        out.push(HEX_DIGITS[(b >> 4) as usize] as char);
        out.push(HEX_DIGITS[(b & 0xf) as usize] as char);
    }
}
