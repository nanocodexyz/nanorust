use nanorust_index::{Idx, IndexVec};
use nanorust_ir::FastSet;

pub const FN_PTR_VARIADIC: u32 = 4;
pub const SCRATCH_BIT: u32 = 1u32 << 31;
pub const SCRATCH_TYS_MAX: usize = 1 << 28;
pub const SCRATCH_ARGS_MAX: usize = 1 << 28;
const SCRATCH_BUCKETS_INIT: usize = 512;
const SCRATCH_BUCKETS_SHRINK_MAX: usize = 4096;
const SCRATCH_VEC_SHRINK_MAX: usize = 8192;

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct Ty(pub u32);

impl Ty {
    pub const NONE: Ty = Ty(u32::MAX);

    #[inline]
    pub fn is_none(self) -> bool {
        self.0 == u32::MAX
    }

    #[inline]
    pub fn is_scratch(self) -> bool {
        self.0 != u32::MAX && (self.0 & SCRATCH_BIT) != 0
    }

    #[inline]
    pub fn scratch_index(self) -> usize {
        assert!(self.is_scratch(), "expected scratch type");
        (self.0 & !SCRATCH_BIT) as usize
    }

    #[inline]
    pub fn from_scratch_index(index: usize) -> Ty {
        assert!(index < SCRATCH_TYS_MAX, "scratch type index out of bounds");
        Ty((index as u32) | SCRATCH_BIT)
    }
}

impl Idx for Ty {
    #[inline]
    fn new(index: usize) -> Ty {
        Ty(index as u32)
    }

    #[inline]
    fn index(self) -> usize {
        self.0 as usize
    }
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
#[repr(u8)]
pub enum K {
    Bool,
    Char,
    I8,
    I16,
    I32,
    I64,
    I128,
    Isize,
    U8,
    U16,
    U32,
    U64,
    U128,
    Usize,
    F32,
    F64,
    Str,
    Never,
    Tuple,
    Ref,
    RefMut,
    Ptr,
    PtrMut,
    Array,
    Slice,
    Adt,
    FnDef,
    FnPtr,
    Param,
    Var,
    IntVar,
    FloatVar,
    Closure,
    Dyn,
    Foreign,
    Error,
    Region,
    Alias,
    ConstInt,
    ArrayConst,
    ConstExpr,
}

pub const CONST_OP_ADD: u32 = 1;
pub const CONST_OP_SUB: u32 = 2;
pub const CONST_OP_MUL: u32 = 3;
pub const CONST_OP_DIV: u32 = 4;
pub const CONST_OP_REM: u32 = 5;
pub const CONST_OP_SHL: u32 = 6;
pub const CONST_OP_SHR: u32 = 7;
pub const CONST_OP_BITAND: u32 = 8;
pub const CONST_OP_BITOR: u32 = 9;
pub const CONST_OP_BITXOR: u32 = 10;
pub const CONST_OP_EQ: u32 = 11;
pub const CONST_OP_NE: u32 = 12;
pub const CONST_OP_LT: u32 = 13;
pub const CONST_OP_LE: u32 = 14;
pub const CONST_OP_GT: u32 = 15;
pub const CONST_OP_GE: u32 = 16;
pub const CONST_OP_AND: u32 = 17;
pub const CONST_OP_OR: u32 = 18;
pub const CONST_OP_MIN: u32 = 19;
pub const CONST_OP_MAX: u32 = 20;
pub const CONST_OP_DIV_CEIL: u32 = 21;
pub const CONST_OP_NEG: u32 = 22;
pub const CONST_OP_NOT: u32 = 23;
pub const CONST_OP_BOOL_NOT: u32 = 24;
pub const CONST_OP_IF: u32 = 25;
pub const CONST_OP_CAST: u32 = 26;
pub const CONST_OP_ASSOC: u32 = 27;
pub const CONST_OP_ASSOC_NAME: u32 = 28;

impl K {
    pub fn is_int(self) -> bool {
        self >= K::I8 && self <= K::Usize
    }

    pub fn is_signed(self) -> bool {
        self >= K::I8 && self <= K::Isize
    }

    pub fn is_float(self) -> bool {
        matches!(self, K::F32 | K::F64)
    }

    pub fn is_numeric(self) -> bool {
        self.is_int() || self.is_float()
    }

    pub fn is_scalar_prim(self) -> bool {
        self <= K::F64
    }

    pub fn is_infer(self) -> bool {
        matches!(self, K::Var | K::IntVar | K::FloatVar)
    }

    pub fn is_ref(self) -> bool {
        matches!(self, K::Ref | K::RefMut)
    }

    pub fn is_ptr(self) -> bool {
        matches!(self, K::Ptr | K::PtrMut)
    }

    pub fn int_bytes(self) -> u32 {
        match self {
            K::I8 | K::U8 | K::Bool => 1,
            K::I16 | K::U16 => 2,
            K::I32 | K::U32 | K::Char | K::F32 => 4,
            K::I64 | K::U64 | K::Isize | K::Usize | K::F64 => 8,
            K::I128 | K::U128 => 16,
            _ => 0,
        }
    }

    pub fn prim_name(self) -> &'static str {
        match self {
            K::Bool => "bool",
            K::Char => "char",
            K::I8 => "i8",
            K::I16 => "i16",
            K::I32 => "i32",
            K::I64 => "i64",
            K::I128 => "i128",
            K::Isize => "isize",
            K::U8 => "u8",
            K::U16 => "u16",
            K::U32 => "u32",
            K::U64 => "u64",
            K::U128 => "u128",
            K::Usize => "usize",
            K::F32 => "f32",
            K::F64 => "f64",
            K::Str => "str",
            _ => "",
        }
    }

    pub fn from_prim_name(name: &str) -> Option<K> {
        Some(match name {
            "bool" => K::Bool,
            "char" => K::Char,
            "i8" => K::I8,
            "i16" => K::I16,
            "i32" => K::I32,
            "i64" => K::I64,
            "i128" => K::I128,
            "isize" => K::Isize,
            "u8" => K::U8,
            "u16" => K::U16,
            "u32" => K::U32,
            "u64" => K::U64,
            "u128" => K::U128,
            "usize" => K::Usize,
            "f32" => K::F32,
            "f64" => K::F64,
            "str" => K::Str,
            _ => return None,
        })
    }
}

pub const TYS_MAX: usize = 1 << 28;
pub const ARGS_MAX: usize = 1 << 28;

pub const FLAG_PARAM: u8 = 1;
pub const FLAG_INFER: u8 = 2;
pub const FLAG_ALIAS: u8 = 4;
pub const FLAG_OPAQUE: u8 = 8;
pub const FLAG_ERROR: u8 = 16;
pub const FLAG_DYN: u8 = 32;

pub struct ScratchTys {
    pub kind: Vec<K>,
    pub a: Vec<u32>,
    pub b: Vec<u32>,
    pub args_start: Vec<u32>,
    pub args: Vec<Ty>,
    flags: Vec<u8>,
    hashes: Vec<u64>,
    buckets: Vec<u32>,
    written_slots: Vec<u32>,
    buckets_dirty_full: bool,
    pub dyn_hashes: Vec<u128>,
    pub dyn_preds: Vec<Vec<crate::deps::DynPred>>,
    dyn_index: nanorust_ir::FastMap<u128, u32>,
    var_slots: Vec<Ty>,
}

impl Default for ScratchTys {
    fn default() -> Self {
        Self::new()
    }
}

impl ScratchTys {
    pub fn new() -> Self {
        let mut args_start = Vec::with_capacity(129);
        args_start.push(0);
        Self {
            kind: Vec::with_capacity(128),
            a: Vec::with_capacity(128),
            b: Vec::with_capacity(128),
            args_start,
            args: Vec::with_capacity(256),
            flags: Vec::with_capacity(128),
            hashes: Vec::with_capacity(128),
            buckets: vec![u32::MAX; SCRATCH_BUCKETS_INIT],
            written_slots: Vec::with_capacity(128),
            buckets_dirty_full: false,
            dyn_hashes: Vec::new(),
            dyn_preds: Vec::new(),
            dyn_index: nanorust_ir::FastMap::default(),
            var_slots: Vec::with_capacity(192),
        }
    }

    pub fn clear(&mut self) {
        if self.kind.is_empty() && self.dyn_hashes.is_empty() && self.var_slots.is_empty() && !self.buckets_dirty_full {
            return;
        }
        self.kind.clear();
        self.a.clear();
        self.b.clear();
        self.args_start.clear();
        self.args_start.push(0);
        self.args.clear();
        self.flags.clear();
        self.hashes.clear();
        if self.buckets.len() > SCRATCH_BUCKETS_SHRINK_MAX {
            self.buckets = vec![u32::MAX; SCRATCH_BUCKETS_INIT];
        } else if !self.buckets_dirty_full && self.written_slots.len() * 8 < self.buckets.len() {
            for &s in &self.written_slots {
                self.buckets[s as usize] = u32::MAX;
            }
        } else {
            self.buckets.fill(u32::MAX);
        }
        self.written_slots.clear();
        self.buckets_dirty_full = false;
        if self.kind.capacity() > SCRATCH_VEC_SHRINK_MAX {
            self.kind.shrink_to(512);
            self.a.shrink_to(512);
            self.b.shrink_to(512);
            self.args_start.shrink_to(513);
            self.flags.shrink_to(512);
            self.hashes.shrink_to(512);
            self.written_slots.shrink_to(512);
        }
        if self.args.capacity() > SCRATCH_VEC_SHRINK_MAX * 2 {
            self.args.shrink_to(1024);
        }
        if !self.dyn_hashes.is_empty() {
            self.dyn_hashes.clear();
            self.dyn_preds.clear();
            self.dyn_index.clear();
        }
        self.var_slots.clear();
        if self.var_slots.capacity() > SCRATCH_VEC_SHRINK_MAX {
            self.var_slots.shrink_to(384);
        }
    }

    #[inline]
    pub fn len(&self) -> usize {
        self.kind.len()
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.kind.is_empty()
    }

    #[inline]
    fn args_at(&self, index: usize) -> &[Ty] {
        &self.args[self.args_start[index] as usize..self.args_start[index + 1] as usize]
    }

    fn grow_buckets(&mut self) {
        let new_len = self.buckets.len() * 2;
        let mask = new_len - 1;
        let mut new_buckets = vec![u32::MAX; new_len];
        for (id, &h) in self.hashes.iter().enumerate() {
            let mut slot = (h as usize) & mask;
            while new_buckets[slot] != u32::MAX {
                slot = (slot + 1) & mask;
            }
            new_buckets[slot] = id as u32;
        }
        self.buckets = new_buckets;
    }

    #[inline]
    pub fn intern_var(&mut self, kind: K, index: u32) -> Ty {
        let k_off = match kind {
            K::Var => 0usize,
            K::IntVar => 1usize,
            K::FloatVar => 2usize,
            _ => unreachable!(),
        };
        let slot = (index as usize) * 3 + k_off;
        if slot < self.var_slots.len() {
            let cached = self.var_slots[slot];
            if !cached.is_none() {
                return cached;
            }
        }
        let ty = self.intern(kind, index, 0, &[], FLAG_INFER, 0);
        if slot >= self.var_slots.len() {
            self.var_slots.resize(slot + 1, Ty::NONE);
        }
        self.var_slots[slot] = ty;
        ty
    }

    pub fn intern(&mut self, kind: K, a: u32, b: u32, args: &[Ty], flag: u8, extra_flags: u8) -> Ty {
        assert!(flag & FLAG_INFER != 0, "scratch intern requires FLAG_INFER");
        let mut hash = mix(0xcbf2_9ce4_8422_2325, kind as u64);
        hash = mix(hash, a as u64);
        hash = mix(hash, b as u64);
        for arg in args {
            hash = mix(hash, arg.0 as u64);
        }
        let mask = self.buckets.len() - 1;
        let mut slot = (hash as usize) & mask;
        let empty_args = args.is_empty();
        loop {
            let entry = self.buckets[slot];
            if entry == u32::MAX {
                break;
            }
            let index = entry as usize;
            if self.hashes[index] == hash
                && self.kind[index] == kind
                && self.a[index] == a
                && self.b[index] == b
                && if empty_args {
                    self.args_start[index] == self.args_start[index + 1]
                } else {
                    self.args_at(index) == args
                }
            {
                if extra_flags != 0 {
                    self.flags[index] |= extra_flags;
                }
                return Ty::from_scratch_index(index);
            }
            slot = (slot + 1) & mask;
        }
        assert!(self.kind.len() < SCRATCH_TYS_MAX, "scratch type table full");
        assert!(self.args.len() + args.len() < SCRATCH_ARGS_MAX, "scratch type argument table full");
        let id = self.kind.len();
        self.kind.push(kind);
        self.a.push(a);
        self.b.push(b);
        self.args.extend_from_slice(args);
        self.args_start.push(self.args.len() as u32);
        self.flags.push(flag);
        self.hashes.push(hash);
        if (id + 1) * 8 >= self.buckets.len() * 5 {
            self.grow_buckets();
            self.buckets_dirty_full = true;
            self.written_slots.clear();
        } else {
            self.buckets[slot] = id as u32;
            if !self.buckets_dirty_full {
                self.written_slots.push(slot as u32);
            }
        }
        Ty::from_scratch_index(id)
    }

    pub fn intern_dyn_preds(&mut self, hash: u128, preds: Vec<crate::deps::DynPred>) -> u32 {
        if let Some(&existing) = self.dyn_index.get(&hash) {
            return existing | SCRATCH_BIT;
        }
        let next = self.dyn_hashes.len() as u32;
        assert!((next as usize) < SCRATCH_TYS_MAX, "scratch dyn table full");
        self.dyn_hashes.push(hash);
        self.dyn_preds.push(preds);
        self.dyn_index.insert(hash, next);
        next | SCRATCH_BIT
    }
}

pub struct Tys {
    pub kind: IndexVec<Ty, K>,
    pub a: IndexVec<Ty, u32>,
    pub b: IndexVec<Ty, u32>,
    pub args_start: Vec<u32>,
    pub args: Vec<Ty>,
    flags: IndexVec<Ty, u8>,
    hashes: IndexVec<Ty, u64>,
    buckets: Vec<u32>,
    ref_cache: Vec<(Ty, Ty)>,
    pub opaque_defs: FastSet<u32>,
    pub ext_closure_defs: FastSet<u32>,
    pub coroutine_defs: FastSet<u32>,
    pub const_wide: Vec<u128>,
    const_wide_map: nanorust_ir::FastMap<u128, u32>,
    scratch: Option<Box<ScratchTys>>,
}

impl Clone for Tys {
    fn clone(&self) -> Self {
        assert!(self.scratch.is_none(), "cannot clone Tys with active scratch overlay");
        Self {
            kind: self.kind.clone(),
            a: self.a.clone(),
            b: self.b.clone(),
            args_start: self.args_start.clone(),
            args: self.args.clone(),
            flags: self.flags.clone(),
            hashes: self.hashes.clone(),
            buckets: self.buckets.clone(),
            ref_cache: self.ref_cache.clone(),
            opaque_defs: self.opaque_defs.clone(),
            ext_closure_defs: self.ext_closure_defs.clone(),
            coroutine_defs: self.coroutine_defs.clone(),
            const_wide: self.const_wide.clone(),
            const_wide_map: self.const_wide_map.clone(),
            scratch: None,
        }
    }
}

#[inline(always)]
fn mix(hash: u64, value: u64) -> u64 {
    (hash ^ value).wrapping_mul(0x0100_0000_01b3).rotate_left(29) ^ (value >> 7)
}

impl Default for Tys {
    fn default() -> Tys {
        let mut tys = Tys {
            kind: IndexVec::with_capacity(1024),
            a: IndexVec::with_capacity(1024),
            b: IndexVec::with_capacity(1024),
            args_start: {
                let mut v = Vec::with_capacity(1025);
                v.push(0);
                v
            },
            args: Vec::with_capacity(2048),
            flags: IndexVec::with_capacity(1024),
            hashes: IndexVec::with_capacity(1024),
            buckets: vec![u32::MAX; 4096],
            ref_cache: Vec::new(),
            opaque_defs: FastSet::default(),
            ext_closure_defs: FastSet::default(),
            coroutine_defs: FastSet::default(),
            const_wide: Vec::new(),
            const_wide_map: nanorust_ir::FastMap::default(),
            scratch: None,
        };
        for kind in [
            K::Bool,
            K::Char,
            K::I8,
            K::I16,
            K::I32,
            K::I64,
            K::I128,
            K::Isize,
            K::U8,
            K::U16,
            K::U32,
            K::U64,
            K::U128,
            K::Usize,
            K::F32,
            K::F64,
            K::Str,
            K::Never,
        ] {
            let ty = tys.intern(kind, 0, 0, &[]);
            assert_eq!(ty.0, kind as u32);
        }
        let unit = tys.intern(K::Tuple, 0, 0, &[]);
        assert_eq!(unit, Tys::UNIT);
        let error = tys.intern(K::Error, 0, 0, &[]);
        assert_eq!(error, Tys::ERROR);
        let region = tys.intern(K::Region, 0, 0, &[]);
        assert_eq!(region, Tys::REGION);
        tys
    }
}

impl Tys {
    pub const BOOL: Ty = Ty(K::Bool as u32);
    pub const CHAR: Ty = Ty(K::Char as u32);
    pub const I32: Ty = Ty(K::I32 as u32);
    pub const U8: Ty = Ty(K::U8 as u32);
    pub const U32: Ty = Ty(K::U32 as u32);
    pub const USIZE: Ty = Ty(K::Usize as u32);
    pub const ISIZE: Ty = Ty(K::Isize as u32);
    pub const F64: Ty = Ty(K::F64 as u32);
    pub const STR: Ty = Ty(K::Str as u32);
    pub const NEVER: Ty = Ty(K::Never as u32);
    pub const UNIT: Ty = Ty(K::Never as u32 + 1);
    pub const ERROR: Ty = Ty(K::Never as u32 + 2);
    pub const REGION: Ty = Ty(K::Never as u32 + 3);

    pub fn prim(kind: K) -> Ty {
        assert!(kind <= K::Never);
        Ty(kind as u32)
    }

    pub fn len(&self) -> usize {
        self.kind.len()
    }

    pub fn is_empty(&self) -> bool {
        self.kind.is_empty()
    }

    fn grow_buckets(&mut self) {
        let new_len = self.buckets.len() * 2;
        let mask = new_len - 1;
        let mut new_buckets = vec![u32::MAX; new_len];
        for (id, &h) in self.hashes.iter_enumerated() {
            let mut slot = (h as usize) & mask;
            while new_buckets[slot] != u32::MAX {
                slot = (slot + 1) & mask;
            }
            new_buckets[slot] = id.0;
        }
        self.buckets = new_buckets;
    }

    pub fn attach_scratch(&mut self, mut scratch: Box<ScratchTys>) {
        assert!(self.scratch.is_none(), "scratch overlay already attached");
        scratch.clear();
        self.scratch = Some(scratch);
    }

    pub fn detach_scratch(&mut self) -> Option<Box<ScratchTys>> {
        self.scratch.take().map(|mut s| {
            s.clear();
            s
        })
    }

    #[inline]
    pub fn has_scratch(&self) -> bool {
        self.scratch.is_some()
    }

    #[inline]
    pub fn scratch_len(&self) -> usize {
        self.scratch.as_ref().map_or(0, |s| s.len())
    }

    #[inline]
    pub fn scratch_dyn_preds(&self, dyn_id: u32) -> Option<&[crate::deps::DynPred]> {
        if (dyn_id & SCRATCH_BIT) == 0 {
            return None;
        }
        let idx = (dyn_id & !SCRATCH_BIT) as usize;
        self.scratch.as_ref()?.dyn_preds.get(idx).map(Vec::as_slice)
    }

    pub fn intern_scratch_dyn_preds(&mut self, hash: u128, preds: Vec<crate::deps::DynPred>) -> u32 {
        self.scratch
            .as_mut()
            .expect("scratch overlay required for scratch dyn")
            .intern_dyn_preds(hash, preds)
    }

    #[inline]
    fn compute_flag(&self, kind: K, a: u32, b: u32, args: &[Ty], extra_flags: u8) -> u8 {
        let mut flag = extra_flags
            | match kind {
                K::Param => FLAG_PARAM,
                K::Var | K::IntVar | K::FloatVar => FLAG_INFER,
                K::Alias => FLAG_ALIAS,
                K::Error => FLAG_ERROR,
                K::Adt => {
                    if !self.opaque_defs.is_empty() && self.opaque_defs.contains(&a) {
                        FLAG_OPAQUE
                    } else {
                        0
                    }
                }
                K::Ref | K::RefMut | K::Ptr | K::PtrMut | K::Array | K::Slice => self.flags_of(Ty(a)),
                K::ArrayConst => self.flags_of(Ty(a)) | self.flags_of(Ty(b)),
                K::ConstExpr => {
                    if matches!(a, CONST_OP_ASSOC | CONST_OP_ASSOC_NAME) {
                        FLAG_ALIAS
                    } else {
                        0
                    }
                }
                K::Dyn => FLAG_DYN,
                _ => 0,
            };
        for &arg in args {
            flag |= self.flags_of(arg);
        }
        flag
    }

    fn intern_with_flags(&mut self, kind: K, a: u32, b: u32, args: &[Ty], extra_flags: u8) -> Ty {
        let mut precomputed_flag = None;
        if self.scratch.is_some() {
            let quick_concrete = extra_flags == 0
                && args.is_empty()
                && matches!(kind, K::Ref | K::RefMut | K::Ptr | K::PtrMut | K::Array | K::Slice)
                && (a & SCRATCH_BIT) == 0
                && (self.flags.raw[a as usize] & FLAG_INFER) == 0;
            if quick_concrete {
                precomputed_flag = Some(self.flags.raw[a as usize]);
            } else {
                let flag = self.compute_flag(kind, a, b, args, extra_flags);
                if (flag & FLAG_INFER) != 0
                    && let Some(scratch) = self.scratch.as_mut()
                {
                    return scratch.intern(kind, a, b, args, flag, extra_flags);
                }
                if matches!(kind, K::Ref | K::RefMut | K::Ptr | K::PtrMut | K::Array | K::Slice | K::ArrayConst) {
                    assert!(!Ty(a).is_scratch(), "concrete type references scratch inner");
                }
                if kind == K::ArrayConst {
                    assert!(!Ty(b).is_scratch(), "concrete array const references scratch len");
                }
                if kind == K::Dyn {
                    assert!((a & SCRATCH_BIT) == 0, "concrete dyn references scratch dyn_id");
                }
                for &arg in args {
                    assert!(!arg.is_scratch(), "concrete type references scratch arg");
                }
                precomputed_flag = Some(flag);
            }
        }
        let mut hash = mix(0xcbf2_9ce4_8422_2325, kind as u64);
        hash = mix(hash, a as u64);
        hash = mix(hash, b as u64);
        for arg in args {
            hash = mix(hash, arg.0 as u64);
        }
        let mask = self.buckets.len() - 1;
        let mut slot = (hash as usize) & mask;
        let empty_args = args.is_empty();
        loop {
            let entry = self.buckets[slot];
            if entry == u32::MAX {
                break;
            }
            let index = entry as usize;
            if self.hashes[Ty::new(index)] == hash
                && self.kind[Ty::new(index)] == kind
                && self.a[Ty::new(index)] == a
                && self.b[Ty::new(index)] == b
                && if empty_args {
                    self.args_start[index] == self.args_start[index + 1]
                } else {
                    let s = self.args_start[index] as usize;
                    let e = self.args_start[index + 1] as usize;
                    &self.args[s..e] == args
                }
            {
                if extra_flags != 0 {
                    self.flags[Ty::new(index)] |= extra_flags;
                }
                return Ty(entry);
            }
            slot = (slot + 1) & mask;
        }
        assert!(self.kind.len() < TYS_MAX, "type table full");
        assert!(self.args.len() + args.len() < ARGS_MAX, "type argument table full");
        let flag = precomputed_flag.unwrap_or_else(|| self.compute_flag(kind, a, b, args, extra_flags));
        let id = self.kind.len() as u32;
        self.kind.push(kind);
        self.a.push(a);
        self.b.push(b);
        self.args.extend_from_slice(args);
        self.args_start.push(self.args.len() as u32);
        self.flags.push(flag);
        self.hashes.push(hash);
        if (id as usize + 1) * 8 >= self.buckets.len() * 5 {
            self.grow_buckets();
        } else {
            self.buckets[slot] = id;
        }
        Ty(id)
    }

    pub fn intern(&mut self, kind: K, a: u32, b: u32, args: &[Ty]) -> Ty {
        self.intern_with_flags(kind, a, b, args, 0)
    }

    #[inline(always)]
    pub fn kind(&self, ty: Ty) -> K {
        if (ty.0 & SCRATCH_BIT) != 0 {
            self.scratch.as_ref().expect("scratch overlay missing").kind[ty.scratch_index()]
        } else {
            self.kind[ty]
        }
    }

    #[inline(always)]
    pub fn a(&self, ty: Ty) -> u32 {
        if (ty.0 & SCRATCH_BIT) != 0 {
            self.scratch.as_ref().expect("scratch overlay missing").a[ty.scratch_index()]
        } else {
            self.a[ty]
        }
    }

    #[inline(always)]
    pub fn b(&self, ty: Ty) -> u32 {
        if (ty.0 & SCRATCH_BIT) != 0 {
            self.scratch.as_ref().expect("scratch overlay missing").b[ty.scratch_index()]
        } else {
            self.b[ty]
        }
    }

    #[inline(always)]
    pub fn inner(&self, ty: Ty) -> Ty {
        Ty(self.a(ty))
    }

    #[inline(always)]
    pub fn args_of(&self, ty: Ty) -> &[Ty] {
        if (ty.0 & SCRATCH_BIT) != 0 {
            self.scratch.as_ref().expect("scratch overlay missing").args_at(ty.scratch_index())
        } else {
            let index = ty.0 as usize;
            &self.args[self.args_start[index] as usize..self.args_start[index + 1] as usize]
        }
    }

    pub fn arg(&self, ty: Ty, index: usize) -> Ty {
        self.args_of(ty)[index]
    }

    pub fn tuple(&mut self, elems: &[Ty]) -> Ty {
        self.intern(K::Tuple, 0, 0, elems)
    }

    #[inline]
    pub fn reference(&mut self, pointee: Ty, mutable: bool) -> Ty {
        if (pointee.0 & SCRATCH_BIT) == 0 {
            let idx = pointee.0 as usize;
            if idx < self.ref_cache.len() {
                let cached = if mutable { self.ref_cache[idx].1 } else { self.ref_cache[idx].0 };
                if !cached.is_none() {
                    return cached;
                }
            }
            let ty = self.intern(if mutable { K::RefMut } else { K::Ref }, pointee.0, 0, &[]);
            if (ty.0 & SCRATCH_BIT) == 0 {
                if idx >= self.ref_cache.len() {
                    self.ref_cache.resize(idx + 1, (Ty::NONE, Ty::NONE));
                }
                if mutable {
                    self.ref_cache[idx].1 = ty;
                } else {
                    self.ref_cache[idx].0 = ty;
                }
            }
            return ty;
        }
        self.intern(if mutable { K::RefMut } else { K::Ref }, pointee.0, 0, &[])
    }

    pub fn ptr(&mut self, pointee: Ty, mutable: bool) -> Ty {
        self.intern(if mutable { K::PtrMut } else { K::Ptr }, pointee.0, 0, &[])
    }

    pub fn slice(&mut self, elem: Ty) -> Ty {
        self.intern(K::Slice, elem.0, 0, &[])
    }

    pub fn array(&mut self, elem: Ty, len: u32) -> Ty {
        self.intern(K::Array, elem.0, len, &[])
    }

    pub fn const_int(&mut self, value: u32) -> Ty {
        self.intern(K::ConstInt, value, 0, &[])
    }

    pub fn const_int_u128(&mut self, value: u128) -> Ty {
        if value <= u128::from(u32::MAX) {
            return self.intern(K::ConstInt, value as u32, 0, &[]);
        }
        let idx = match self.const_wide_map.entry(value) {
            std::collections::hash_map::Entry::Occupied(e) => *e.get(),
            std::collections::hash_map::Entry::Vacant(e) => {
                let idx = self.const_wide.len() as u32;
                self.const_wide.push(value);
                *e.insert(idx)
            }
        };
        self.intern(K::ConstInt, idx, 1, &[])
    }

    #[inline]
    pub fn const_int_val(&self, ty: Ty) -> u128 {
        assert_eq!(self.kind(ty), K::ConstInt, "expected ConstInt");
        if self.b(ty) == 0 {
            u128::from(self.a(ty))
        } else {
            self.const_wide[self.a(ty) as usize]
        }
    }

    #[inline]
    pub fn const_int_usize(&self, ty: Ty) -> Option<u32> {
        (self.kind(ty) == K::ConstInt)
            .then(|| u32::try_from(self.const_int_val(ty)).ok())
            .flatten()
    }

    pub fn const_expr(&mut self, op: u32, extra: u32, args: &[Ty]) -> Ty {
        if op == CONST_OP_IF && args.len() == 3 && self.kind(args[0]) == K::ConstInt {
            return if self.const_int_val(args[0]) != 0 { args[1] } else { args[2] };
        }
        if !matches!(op, CONST_OP_ASSOC | CONST_OP_ASSOC_NAME) && args.iter().all(|&a| self.kind(a) == K::ConstInt) {
            let folded = match (op, args) {
                (CONST_OP_ADD, &[l, r]) => Some(self.const_int_val(l).wrapping_add(self.const_int_val(r))),
                (CONST_OP_SUB, &[l, r]) => Some(self.const_int_val(l).wrapping_sub(self.const_int_val(r))),
                (CONST_OP_MUL, &[l, r]) => Some(self.const_int_val(l).wrapping_mul(self.const_int_val(r))),
                (CONST_OP_DIV, &[l, r]) => {
                    let rv = self.const_int_val(r);
                    (rv != 0).then(|| self.const_int_val(l) / rv)
                }
                (CONST_OP_REM, &[l, r]) => {
                    let rv = self.const_int_val(r);
                    (rv != 0).then(|| self.const_int_val(l) % rv)
                }
                (CONST_OP_SHL, &[l, r]) => Some(self.const_int_val(l).wrapping_shl(self.const_int_val(r) as u32)),
                (CONST_OP_SHR, &[l, r]) => Some(self.const_int_val(l).wrapping_shr(self.const_int_val(r) as u32)),
                (CONST_OP_BITAND, &[l, r]) => Some(self.const_int_val(l) & self.const_int_val(r)),
                (CONST_OP_BITOR, &[l, r]) => Some(self.const_int_val(l) | self.const_int_val(r)),
                (CONST_OP_BITXOR, &[l, r]) => Some(self.const_int_val(l) ^ self.const_int_val(r)),
                (CONST_OP_EQ, &[l, r]) => Some(u128::from(self.const_int_val(l) == self.const_int_val(r))),
                (CONST_OP_NE, &[l, r]) => Some(u128::from(self.const_int_val(l) != self.const_int_val(r))),
                (CONST_OP_LT, &[l, r]) => Some(u128::from(self.const_int_val(l) < self.const_int_val(r))),
                (CONST_OP_LE, &[l, r]) => Some(u128::from(self.const_int_val(l) <= self.const_int_val(r))),
                (CONST_OP_GT, &[l, r]) => Some(u128::from(self.const_int_val(l) > self.const_int_val(r))),
                (CONST_OP_GE, &[l, r]) => Some(u128::from(self.const_int_val(l) >= self.const_int_val(r))),
                (CONST_OP_AND, &[l, r]) => Some(u128::from(self.const_int_val(l) != 0 && self.const_int_val(r) != 0)),
                (CONST_OP_OR, &[l, r]) => Some(u128::from(self.const_int_val(l) != 0 || self.const_int_val(r) != 0)),
                (CONST_OP_MIN, &[l, r]) => Some(self.const_int_val(l).min(self.const_int_val(r))),
                (CONST_OP_MAX, &[l, r]) => Some(self.const_int_val(l).max(self.const_int_val(r))),
                (CONST_OP_DIV_CEIL, &[l, r]) => {
                    let rv = self.const_int_val(r);
                    (rv != 0).then(|| self.const_int_val(l).div_ceil(rv))
                }
                (CONST_OP_NEG, &[v]) => Some(self.const_int_val(v).wrapping_neg()),
                (CONST_OP_NOT, &[v]) => Some(!self.const_int_val(v)),
                (CONST_OP_BOOL_NOT, &[v]) => Some(u128::from(self.const_int_val(v) == 0)),
                (CONST_OP_CAST, &[v]) => {
                    let raw = self.const_int_val(v);
                    let casted = match extra as u8 {
                        x if x == K::Bool as u8 => u128::from(raw != 0),
                        x if x == K::Char as u8 => u128::from(raw as u32),
                        x if x == K::U8 as u8 => u128::from(raw as u8),
                        x if x == K::U16 as u8 => u128::from(raw as u16),
                        x if x == K::U32 as u8 => u128::from(raw as u32),
                        x if x == K::U64 as u8 || x == K::Usize as u8 => u128::from(raw as u64),
                        x if x == K::U128 as u8 => raw,
                        x if x == K::I8 as u8 => (raw as i8) as i128 as u128,
                        x if x == K::I16 as u8 => (raw as i16) as i128 as u128,
                        x if x == K::I32 as u8 => (raw as i32) as i128 as u128,
                        x if x == K::I64 as u8 || x == K::Isize as u8 => (raw as i64) as i128 as u128,
                        x if x == K::I128 as u8 => raw,
                        _ => raw,
                    };
                    Some(casted)
                }
                _ => None,
            };
            if let Some(val) = folded {
                return self.const_int_u128(val);
            }
        }
        self.intern(K::ConstExpr, op, extra, args)
    }

    pub fn array_const(&mut self, elem: Ty, len_ty: Ty) -> Ty {
        if let Some(n) = self.const_int_usize(len_ty) {
            return self.array(elem, n);
        }
        self.intern(K::ArrayConst, elem.0, len_ty.0, &[])
    }

    pub fn adt(&mut self, def: u32, args: &[Ty]) -> Ty {
        self.intern(K::Adt, def, 0, args)
    }

    pub fn fn_def(&mut self, def: u32, args: &[Ty]) -> Ty {
        self.intern(K::FnDef, def, 0, args)
    }

    pub fn fn_ptr(&mut self, inputs_and_output: &[Ty], flags: u32) -> Ty {
        self.intern(K::FnPtr, 0, flags, inputs_and_output)
    }

    pub fn closure(&mut self, id: u32, args: &[Ty]) -> Ty {
        self.intern(K::Closure, id, 0, args)
    }

    pub fn param(&mut self, index: u32) -> Ty {
        self.intern(K::Param, index, 0, &[])
    }

    #[inline]
    pub fn var(&mut self, kind: K, index: u32) -> Ty {
        assert!(kind.is_infer());
        if let Some(scratch) = self.scratch.as_mut() {
            return scratch.intern_var(kind, index);
        }
        self.intern(kind, index, 0, &[])
    }

    #[inline]
    pub fn has_param(&self, ty: Ty) -> bool {
        self.flags_of(ty) & FLAG_PARAM != 0
    }

    #[inline]
    pub fn has_infer(&self, ty: Ty) -> bool {
        self.flags_of(ty) & FLAG_INFER != 0
    }

    #[inline]
    pub fn has_alias(&self, ty: Ty) -> bool {
        self.flags_of(ty) & FLAG_ALIAS != 0
    }

    #[inline]
    pub fn has_infer_or_alias(&self, ty: Ty) -> bool {
        self.flags_of(ty) & (FLAG_INFER | FLAG_ALIAS) != 0
    }

    #[inline]
    pub fn has_alias_or_opaque(&self, ty: Ty) -> bool {
        self.flags_of(ty) & (FLAG_ALIAS | FLAG_OPAQUE) != 0
    }

    #[inline]
    pub fn has_infer_or_error(&self, ty: Ty) -> bool {
        self.flags_of(ty) & (FLAG_INFER | FLAG_ERROR) != 0
    }

    #[inline]
    pub fn has_dyn(&self, ty: Ty) -> bool {
        self.flags_of(ty) & FLAG_DYN != 0
    }

    #[inline(always)]
    pub fn flags_of(&self, ty: Ty) -> u8 {
        if (ty.0 & SCRATCH_BIT) != 0 {
            self.scratch.as_ref().expect("scratch overlay missing").flags[ty.scratch_index()]
        } else {
            self.flags[ty]
        }
    }

    pub fn dyn_ty(&mut self, dyn_id: u32, extra_flags: u8) -> Ty {
        self.intern_with_flags(K::Dyn, dyn_id, 0, &[], extra_flags | FLAG_DYN)
    }

    pub fn subst(&mut self, ty: Ty, args: &[Ty]) -> Ty {
        if args.is_empty() || !self.has_param(ty) {
            return ty;
        }
        let kind = self.kind(ty);
        match kind {
            K::Param => {
                let index = self.a(ty) as usize;
                if index < args.len() { args[index] } else { ty }
            }
            K::Ref | K::RefMut | K::Ptr | K::PtrMut | K::Slice | K::Array => {
                let old_inner = self.inner(ty);
                let inner = self.subst(old_inner, args);
                if inner == old_inner {
                    return ty;
                }
                let b = self.b(ty);
                self.intern(kind, inner.0, b, &[])
            }
            K::ArrayConst => {
                let old_inner = self.inner(ty);
                let old_len = Ty(self.b(ty));
                let inner = self.subst(old_inner, args);
                let len = self.subst(old_len, args);
                if inner == old_inner && len == old_len {
                    return ty;
                }
                self.array_const(inner, len)
            }
            K::ConstExpr => {
                let count = self.args_of(ty).len();
                let (a, b) = (self.a(ty), self.b(ty));
                if count <= 8 {
                    let mut buf = [Ty::NONE; 8];
                    let mut changed = false;
                    for (index, slot) in buf.iter_mut().enumerate().take(count) {
                        let arg = self.arg(ty, index);
                        let sub = self.subst(arg, args);
                        changed |= sub != arg;
                        *slot = sub;
                    }
                    if !changed {
                        return ty;
                    }
                    self.const_expr(a, b, &buf[..count])
                } else {
                    let mut out = Vec::with_capacity(count);
                    let mut changed = false;
                    for index in 0..count {
                        let arg = self.arg(ty, index);
                        let sub = self.subst(arg, args);
                        changed |= sub != arg;
                        out.push(sub);
                    }
                    if !changed {
                        return ty;
                    }
                    self.const_expr(a, b, &out)
                }
            }
            K::Tuple | K::Adt | K::FnDef | K::FnPtr | K::Closure | K::Alias => {
                let count = self.args_of(ty).len();
                if count == 0 {
                    return ty;
                }
                let (a, b) = (self.a(ty), self.b(ty));
                if count <= 8 {
                    let mut buf = [Ty::NONE; 8];
                    let mut changed = false;
                    for (index, slot) in buf.iter_mut().enumerate().take(count) {
                        let arg = self.arg(ty, index);
                        let sub = self.subst(arg, args);
                        changed |= sub != arg;
                        *slot = sub;
                    }
                    if !changed {
                        return ty;
                    }
                    self.intern(kind, a, b, &buf[..count])
                } else {
                    let mut out = Vec::with_capacity(count);
                    let mut changed = false;
                    for index in 0..count {
                        let arg = self.arg(ty, index);
                        let sub = self.subst(arg, args);
                        changed |= sub != arg;
                        out.push(sub);
                    }
                    if !changed {
                        return ty;
                    }
                    self.intern(kind, a, b, &out)
                }
            }
            _ => ty,
        }
    }

    #[inline]
    pub fn args_small(&self, ty: Ty) -> SmallTys {
        SmallTys::from_slice(self.args_of(ty))
    }
}

pub enum SmallTys {
    Inline([Ty; 8], u8),
    Heap(Vec<Ty>),
}

impl SmallTys {
    #[inline]
    pub fn from_slice(src: &[Ty]) -> Self {
        let len = src.len();
        if len <= 8 {
            let mut buf = [Ty::NONE; 8];
            buf[..len].copy_from_slice(src);
            Self::Inline(buf, len as u8)
        } else {
            Self::Heap(src.to_vec())
        }
    }
}

impl std::ops::Deref for SmallTys {
    type Target = [Ty];

    #[inline]
    fn deref(&self) -> &[Ty] {
        match self {
            Self::Inline(buf, len) => &buf[..*len as usize],
            Self::Heap(v) => v,
        }
    }
}

pub struct SmallTysIter {
    inner: SmallTys,
    pos: usize,
}

impl Iterator for SmallTysIter {
    type Item = Ty;

    #[inline]
    fn next(&mut self) -> Option<Ty> {
        let slice: &[Ty] = &self.inner;
        if self.pos < slice.len() {
            let item = slice[self.pos];
            self.pos += 1;
            Some(item)
        } else {
            None
        }
    }

    #[inline]
    fn size_hint(&self) -> (usize, Option<usize>) {
        let rem = self.inner.len() - self.pos;
        (rem, Some(rem))
    }
}

impl ExactSizeIterator for SmallTysIter {}

impl IntoIterator for SmallTys {
    type Item = Ty;
    type IntoIter = SmallTysIter;

    #[inline]
    fn into_iter(self) -> SmallTysIter {
        SmallTysIter { inner: self, pos: 0 }
    }
}

pub enum SmallU32s {
    Inline([u32; 8], u8),
    Heap(Vec<u32>),
}

impl SmallU32s {
    #[inline]
    pub fn from_slice(src: &[u32]) -> Self {
        let len = src.len();
        if len <= 8 {
            let mut buf = [0u32; 8];
            buf[..len].copy_from_slice(src);
            Self::Inline(buf, len as u8)
        } else {
            Self::Heap(src.to_vec())
        }
    }

    #[inline]
    pub fn from_two(a: &[u32], b: &[u32]) -> Self {
        let total = a.len() + b.len();
        if total <= 8 {
            let mut buf = [0u32; 8];
            buf[..a.len()].copy_from_slice(a);
            buf[a.len()..total].copy_from_slice(b);
            Self::Inline(buf, total as u8)
        } else {
            let mut v = Vec::with_capacity(total);
            v.extend_from_slice(a);
            v.extend_from_slice(b);
            Self::Heap(v)
        }
    }
}

impl std::ops::Deref for SmallU32s {
    type Target = [u32];

    #[inline]
    fn deref(&self) -> &[u32] {
        match self {
            Self::Inline(buf, len) => &buf[..*len as usize],
            Self::Heap(v) => v,
        }
    }
}
