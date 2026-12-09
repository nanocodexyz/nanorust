use nanorust_ir::FastSet;

pub const FN_PTR_VARIADIC: u32 = 4;

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct Ty(pub u32);

impl Ty {
    pub const NONE: Ty = Ty(u32::MAX);

    pub fn is_none(self) -> bool {
        self.0 == u32::MAX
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
}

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

const FLAG_PARAM: u8 = 1;
const FLAG_INFER: u8 = 2;
const FLAG_ALIAS: u8 = 4;
const FLAG_OPAQUE: u8 = 8;
const FLAG_ERROR: u8 = 16;
const FLAG_DYN: u8 = 32;

pub struct Tys {
    pub kind: Vec<K>,
    pub a: Vec<u32>,
    pub b: Vec<u32>,
    pub args_start: Vec<u32>,
    pub args: Vec<Ty>,
    flags: Vec<u8>,
    hashes: Vec<u64>,
    buckets: Vec<u32>,
    pub opaque_defs: FastSet<u32>,
}

#[inline]
fn mix(hash: u64, value: u64) -> u64 {
    (hash ^ value).wrapping_mul(0x0100_0000_01b3).rotate_left(29) ^ (value >> 7)
}

impl Default for Tys {
    fn default() -> Tys {
        let mut tys = Tys {
            kind: Vec::with_capacity(1024),
            a: Vec::with_capacity(1024),
            b: Vec::with_capacity(1024),
            args_start: {
                let mut v = Vec::with_capacity(1025);
                v.push(0);
                v
            },
            args: Vec::with_capacity(2048),
            flags: Vec::with_capacity(1024),
            hashes: Vec::with_capacity(1024),
            buckets: vec![u32::MAX; 4096],
            opaque_defs: FastSet::default(),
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
        for (id, &h) in self.hashes.iter().enumerate() {
            let mut slot = (h as usize) & mask;
            while new_buckets[slot] != u32::MAX {
                slot = (slot + 1) & mask;
            }
            new_buckets[slot] = id as u32;
        }
        self.buckets = new_buckets;
    }

    pub fn intern(&mut self, kind: K, a: u32, b: u32, args: &[Ty]) -> Ty {
        let mut hash = mix(0xcbf2_9ce4_8422_2325, kind as u64);
        hash = mix(hash, a as u64);
        hash = mix(hash, b as u64);
        for arg in args {
            hash = mix(hash, arg.0 as u64);
        }
        let mask = self.buckets.len() - 1;
        let mut slot = (hash as usize) & mask;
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
                && self.args_of(Ty(entry)) == args
            {
                return Ty(entry);
            }
            slot = (slot + 1) & mask;
        }
        assert!(self.kind.len() < TYS_MAX, "type table full");
        assert!(self.args.len() + args.len() < ARGS_MAX, "type argument table full");
        let mut flag = match kind {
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
            K::Ref | K::RefMut | K::Ptr | K::PtrMut | K::Array | K::Slice => self.flags[a as usize],
            K::ArrayConst => self.flags[a as usize] | self.flags[b as usize],
            K::Dyn => FLAG_DYN,
            _ => 0,
        };
        for arg in args {
            flag |= self.flags[arg.0 as usize];
        }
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

    pub fn kind(&self, ty: Ty) -> K {
        self.kind[ty.0 as usize]
    }

    pub fn a(&self, ty: Ty) -> u32 {
        self.a[ty.0 as usize]
    }

    pub fn b(&self, ty: Ty) -> u32 {
        self.b[ty.0 as usize]
    }

    pub fn inner(&self, ty: Ty) -> Ty {
        Ty(self.a[ty.0 as usize])
    }

    pub fn args_of(&self, ty: Ty) -> &[Ty] {
        let index = ty.0 as usize;
        &self.args[self.args_start[index] as usize..self.args_start[index + 1] as usize]
    }

    pub fn arg(&self, ty: Ty, index: usize) -> Ty {
        self.args_of(ty)[index]
    }

    pub fn tuple(&mut self, elems: &[Ty]) -> Ty {
        self.intern(K::Tuple, 0, 0, elems)
    }

    pub fn reference(&mut self, pointee: Ty, mutable: bool) -> Ty {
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

    pub fn array_const(&mut self, elem: Ty, len_ty: Ty) -> Ty {
        if self.kind(len_ty) == K::ConstInt {
            return self.array(elem, self.a(len_ty));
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

    pub fn var(&mut self, kind: K, index: u32) -> Ty {
        assert!(kind.is_infer());
        self.intern(kind, index, 0, &[])
    }

    #[inline]
    pub fn has_param(&self, ty: Ty) -> bool {
        self.flags[ty.0 as usize] & FLAG_PARAM != 0
    }

    #[inline]
    pub fn has_infer(&self, ty: Ty) -> bool {
        self.flags[ty.0 as usize] & FLAG_INFER != 0
    }

    #[inline]
    pub fn has_alias(&self, ty: Ty) -> bool {
        self.flags[ty.0 as usize] & FLAG_ALIAS != 0
    }

    #[inline]
    pub fn has_infer_or_alias(&self, ty: Ty) -> bool {
        self.flags[ty.0 as usize] & (FLAG_INFER | FLAG_ALIAS) != 0
    }

    #[inline]
    pub fn has_alias_or_opaque(&self, ty: Ty) -> bool {
        self.flags[ty.0 as usize] & (FLAG_ALIAS | FLAG_OPAQUE) != 0
    }

    #[inline]
    pub fn has_infer_or_error(&self, ty: Ty) -> bool {
        self.flags[ty.0 as usize] & (FLAG_INFER | FLAG_ERROR) != 0
    }

    #[inline]
    pub fn has_dyn(&self, ty: Ty) -> bool {
        self.flags[ty.0 as usize] & FLAG_DYN != 0
    }

    #[inline]
    pub fn flags_of(&self, ty: Ty) -> u8 {
        self.flags[ty.0 as usize]
    }

    pub fn dyn_ty(&mut self, dyn_id: u32, extra_flags: u8) -> Ty {
        let ty = self.intern(K::Dyn, dyn_id, 0, &[]);
        self.flags[ty.0 as usize] |= extra_flags | FLAG_DYN;
        ty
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
            K::Tuple | K::Adt | K::FnDef | K::FnPtr | K::Closure | K::Alias => {
                let start = self.args_start[ty.0 as usize] as usize;
                let end = self.args_start[ty.0 as usize + 1] as usize;
                let count = end - start;
                if count == 0 {
                    return ty;
                }
                let (a, b) = (self.a(ty), self.b(ty));
                if count <= 8 {
                    let mut buf = [Ty::NONE; 8];
                    let mut changed = false;
                    for (index, slot) in buf.iter_mut().enumerate().take(count) {
                        let arg = self.args[start + index];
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
                        let arg = self.args[start + index];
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
