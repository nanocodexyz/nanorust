use crate::schema::{self, NONE};
use crate::section::{S, SECTION_COUNT, WIDTH_BYTES};
use crate::{HEADER_BYTES, MAGIC, SECTION_ALIGN_BYTES, SECTION_ENTRY_BYTES, VERSION};
use std::fmt;
use std::ops::Range;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum RecordError {
    Short,
    Magic,
    Version(u32),
    Sections(u32),
    Bounds(&'static str),
    Csr(&'static str),
    Utf8,
}

impl fmt::Display for RecordError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            RecordError::Short => write!(f, "export record shorter than its header"),
            RecordError::Magic => write!(f, "export record magic"),
            RecordError::Version(version) => write!(f, "export record version {version}"),
            RecordError::Sections(count) => write!(f, "export record holds {count} sections"),
            RecordError::Bounds(section) => write!(f, "export section {section} out of bounds"),
            RecordError::Csr(section) => write!(f, "export CSR {section} not monotonic"),
            RecordError::Utf8 => write!(f, "export strings are not UTF-8"),
        }
    }
}

#[derive(Clone, Copy)]
pub struct Record<'a> {
    bytes: &'a [u8],
    offsets: [usize; SECTION_COUNT],
    rows: [usize; SECTION_COUNT],
}

const CSR_CHECKED: [(S, S); 12] = [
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
    (S::ArgCastStart, S::CastOffset),
];

fn read_u32(bytes: &[u8], at: usize) -> u32 {
    u32::from_le_bytes(bytes[at..at + 4].try_into().expect("4 bytes"))
}

fn read_u64(bytes: &[u8], at: usize) -> u64 {
    u64::from_le_bytes(bytes[at..at + 8].try_into().expect("8 bytes"))
}

impl<'a> Record<'a> {
    pub fn parse(bytes: &'a [u8]) -> Result<Record<'a>, RecordError> {
        let record = Record::open(bytes)?;
        if std::str::from_utf8(record.section_bytes(S::StrBytes)).is_err() {
            return Err(RecordError::Utf8);
        }
        record.check_monotonic(S::StrEnd, record.rows(S::StrBytes))?;
        for (start, target) in CSR_CHECKED {
            record.check_monotonic(start, record.rows(target))?;
        }
        Ok(record)
    }

    pub fn open(bytes: &'a [u8]) -> Result<Record<'a>, RecordError> {
        if bytes.len() < HEADER_BYTES {
            return Err(RecordError::Short);
        }
        if bytes[..8] != MAGIC {
            return Err(RecordError::Magic);
        }
        let version = read_u32(bytes, 8);
        if version != VERSION {
            return Err(RecordError::Version(version));
        }
        let count = read_u32(bytes, 12);
        if count as usize != SECTION_COUNT {
            return Err(RecordError::Sections(count));
        }
        if bytes.len() < HEADER_BYTES + SECTION_ENTRY_BYTES * SECTION_COUNT {
            return Err(RecordError::Short);
        }
        let mut record = Record {
            bytes,
            offsets: [0; SECTION_COUNT],
            rows: [0; SECTION_COUNT],
        };
        for section in 0..SECTION_COUNT {
            let entry = HEADER_BYTES + section * SECTION_ENTRY_BYTES;
            let offset = read_u64(bytes, entry);
            let rows = read_u64(bytes, entry + 8);
            let width = WIDTH_BYTES[section] as u64;
            let name = crate::section::NAMES[section];
            if !offset.is_multiple_of(SECTION_ALIGN_BYTES as u64) {
                return Err(RecordError::Bounds(name));
            }
            let end = rows.checked_mul(width).and_then(|len| len.checked_add(offset));
            if end.is_none_or(|end| end > bytes.len() as u64) {
                return Err(RecordError::Bounds(name));
            }
            record.offsets[section] = offset as usize;
            record.rows[section] = rows as usize;
        }
        Ok(record)
    }

    fn check_monotonic(&self, section: S, bound: usize) -> Result<(), RecordError> {
        let mut last = 0u32;
        for row in 0..self.rows(section) {
            let value = self.u32(section, row);
            if value < last || value as usize > bound {
                return Err(RecordError::Csr(crate::section::NAMES[section as usize]));
            }
            last = value;
        }
        Ok(())
    }

    pub fn bytes(&self) -> usize {
        self.bytes.len()
    }

    pub fn section_bytes(&self, section: S) -> &'a [u8] {
        let offset = self.offsets[section as usize];
        &self.bytes[offset..offset + self.rows[section as usize] * WIDTH_BYTES[section as usize] as usize]
    }

    pub fn rows(&self, section: S) -> usize {
        self.rows[section as usize]
    }

    fn at(&self, section: S, row: usize, width: usize) -> usize {
        assert!(
            WIDTH_BYTES[section as usize] as usize == width,
            "{section:?} is not {width} bytes wide"
        );
        assert!(
            row < self.rows[section as usize],
            "{section:?} row {row} past {}",
            self.rows[section as usize]
        );
        self.offsets[section as usize] + row * width
    }

    pub fn u8(&self, section: S, row: usize) -> u8 {
        self.bytes[self.at(section, row, 1)]
    }

    pub fn u32(&self, section: S, row: usize) -> u32 {
        read_u32(self.bytes, self.at(section, row, 4))
    }

    pub fn u64(&self, section: S, row: usize) -> u64 {
        read_u64(self.bytes, self.at(section, row, 8))
    }

    pub fn u128(&self, section: S, row: usize) -> u128 {
        let at = self.at(section, row, 16);
        u128::from_le_bytes(self.bytes[at..at + 16].try_into().expect("16 bytes"))
    }

    pub fn krate(&self) -> &'a str {
        self.str(read_u32(self.bytes, 16))
    }

    pub fn meta(&self, at: u32) -> Option<u128> {
        ((at as usize) < self.rows(S::Meta)).then(|| self.u128(S::Meta, at as usize))
    }

    pub fn stable_crate_id(&self) -> u64 {
        read_u64(self.bytes, 24)
    }

    pub fn str_bytes(&self, id: u32) -> &'a [u8] {
        let start = if id == 0 {
            0
        } else {
            self.u32(S::StrEnd, id as usize - 1) as usize
        };
        let end = self.u32(S::StrEnd, id as usize) as usize;
        let blob = self.section_bytes(S::StrBytes);
        &blob[start..end]
    }

    pub fn str(&self, id: u32) -> &'a str {
        std::str::from_utf8(self.str_bytes(id)).expect("validated UTF-8 at a char boundary")
    }

    pub fn csr(&self, start: S, row: usize) -> Range<usize> {
        let lo = self.u32(start, row) as usize;
        let hi = self.u32(start, row + 1) as usize;
        lo..hi
    }

    pub fn list(&self, list: u32) -> impl Iterator<Item = u32> + 'a {
        let record = *self;
        self.csr(S::ListStart, list as usize).map(move |at| record.u32(S::ListItem, at))
    }

    pub fn list_len(&self, list: u32) -> usize {
        self.csr(S::ListStart, list as usize).len()
    }

    pub fn defs(&self) -> usize {
        self.rows(S::DefHash)
    }

    pub fn def_hash(&self, def: u32) -> u128 {
        self.u128(S::DefHash, def as usize)
    }

    pub fn def_segment(&self, def: u32) -> &'a str {
        self.str(self.u32(S::DefPath, def as usize))
    }

    pub fn def_path(&self, def: u32, out: &mut String) {
        let parent = self.def_parent(def);
        if parent == NONE {
            out.push_str(self.str(self.u32(S::DefKrate, def as usize)));
        } else {
            self.def_path(parent, out);
            out.push_str("::");
            out.push_str(self.def_segment(def));
        }
    }

    pub fn def_path_string(&self, def: u32) -> String {
        let mut out = String::new();
        self.def_path(def, &mut out);
        out
    }

    pub fn def_name(&self, def: u32) -> &'a str {
        self.str(self.u32(S::DefName, def as usize))
    }

    pub fn def_flags(&self, def: u32) -> u8 {
        self.u8(S::DefFlags, def as usize)
    }

    pub fn def_kind(&self, def: u32) -> u8 {
        self.u8(S::DefKind, def as usize)
    }

    pub fn def_generics(&self, def: u32) -> u32 {
        self.u32(S::DefGenerics, def as usize)
    }

    pub fn def_type(&self, def: u32) -> u32 {
        self.u32(S::DefType, def as usize)
    }

    pub fn def_extra(&self, def: u32) -> u32 {
        self.u32(S::DefExtra, def as usize)
    }

    pub fn def_span(&self, def: u32) -> Option<(&'a str, u32, u32)> {
        let file = self.u32(S::DefSpanFile, def as usize);
        (file != NONE).then(|| {
            (
                self.str(file),
                self.u32(S::DefSpanLo, def as usize),
                self.u32(S::DefSpanHi, def as usize),
            )
        })
    }

    pub fn def_parent(&self, def: u32) -> u32 {
        self.u32(S::DefParent, def as usize)
    }

    pub fn find_def(&self, hash: u128) -> Option<u32> {
        let (mut lo, mut hi) = (0usize, self.rows(S::DefByHash));
        while lo < hi {
            let mid = lo + (hi - lo) / 2;
            let def = self.u32(S::DefByHash, mid);
            match self.def_hash(def).cmp(&hash) {
                std::cmp::Ordering::Less => lo = mid + 1,
                std::cmp::Ordering::Greater => hi = mid,
                std::cmp::Ordering::Equal => return Some(def),
            }
        }
        None
    }

    fn lower_bound(&self, rows: usize, less: impl Fn(usize) -> bool) -> usize {
        let (mut lo, mut hi) = (0usize, rows);
        while lo < hi {
            let mid = lo + (hi - lo) / 2;
            if less(mid) {
                lo = mid + 1;
            } else {
                hi = mid;
            }
        }
        lo
    }

    pub fn children(&self, module: u32) -> Range<usize> {
        let rows = self.rows(S::ChildModule);
        let lo = self.lower_bound(rows, |row| self.u32(S::ChildModule, row) < module);
        let hi = self.lower_bound(rows, |row| self.u32(S::ChildModule, row) <= module);
        lo..hi
    }

    pub fn child(&self, module: u32, name: &str, namespace: u8) -> Option<usize> {
        let range = self.children(module);
        let start = range.start + self.lower_bound(range.len(), |at| self.str(self.u32(S::ChildName, range.start + at)) < name);
        (start..range.end)
            .take_while(|&row| self.str(self.u32(S::ChildName, row)) == name)
            .find(|&row| self.u8(S::ChildFlags, row) & namespace != 0)
    }

    pub fn inherent_impls(&self, simple: u128) -> Range<usize> {
        let range = self.trait_impls(0);
        let key = |at: usize| self.u128(S::ImplSimple, self.u32(S::ImplOrder, range.start + at) as usize);
        let lo = range.start + self.lower_bound(range.len(), |at| key(at) < simple);
        let hi = range.start + self.lower_bound(range.len(), |at| key(at) <= simple);
        lo..hi
    }

    pub fn trait_impls(&self, trait_hash: u128) -> Range<usize> {
        let rows = self.rows(S::ImplOrder);
        let key = |at: usize| {
            let trait_def = self.u32(S::ImplTrait, self.u32(S::ImplOrder, at) as usize);
            if trait_def == NONE { 0 } else { self.def_hash(trait_def) }
        };
        let lo = self.lower_bound(rows, |at| key(at) < trait_hash);
        let hi = self.lower_bound(rows, |at| key(at) <= trait_hash);
        lo..hi
    }

    pub fn ty_kind(&self, ty: u32) -> schema::Ty {
        schema::Ty::from_u8(self.u8(S::TyKind, ty as usize)).expect("a type kind")
    }

    pub fn ty_ops(&self, ty: u32) -> [u32; 3] {
        let row = ty as usize;
        [self.u32(S::TyA, row), self.u32(S::TyB, row), self.u32(S::TyC, row)]
    }

    pub fn ty_list(&self, ty: u32) -> u32 {
        self.u32(S::TyList, ty as usize)
    }

    pub fn ty_hash(&self, ty: u32) -> u128 {
        self.u128(S::TyHash, ty as usize)
    }

    pub fn child_prim(&self, module: u32, name: &str) -> Option<u8> {
        let row = self.child(module, name, schema::CHILD_NS_TYPE)?;
        if self.u32(S::ChildRes, row) != NONE {
            return None;
        }
        let prim = self.u8(S::ChildPrim, row);
        (prim != 0).then_some(prim)
    }

    pub fn reexports(&self, module: u32) -> impl Iterator<Item = usize> + '_ {
        self.children(module)
            .filter(move |&row| self.u8(S::ChildFlags, row) & schema::CHILD_REEXPORT != 0)
    }

    pub fn const_value(&self, def: u32) -> Option<u32> {
        let kind = self.def_kind(def);
        if kind != schema::DefKind::Const as u8 && kind != schema::DefKind::AssocConst as u8 {
            return None;
        }
        let extra = self.def_extra(def);
        (extra != NONE).then_some(extra)
    }

    pub fn layout_for_ty(&self, ty_id: u32) -> Option<usize> {
        (0..self.rows(S::LayTy)).find(|&row| self.u32(S::LayTy, row) == ty_id)
    }

    pub fn coverage(&self) -> CoverageStats {
        let mut stats = CoverageStats {
            bytes: self.bytes.len(),
            defs: self.defs(),
            adts: self.rows(S::AdtDef),
            layouts: self.rows(S::LayTy),
            monos: self.rows(S::MonoDef),
            bodies: self.rows(S::MirDef),
            ..CoverageStats::default()
        };
        let mut layout_tys: std::collections::HashSet<u32> = std::collections::HashSet::with_capacity(stats.layouts);
        for row in 0..stats.layouts {
            layout_tys.insert(self.u32(S::LayTy, row));
        }
        for def in 0..self.defs() as u32 {
            if self.def_flags(def) & schema::DEF_FOREIGN != 0 {
                continue;
            }
            let kind = self.def_kind(def);
            if kind == schema::DefKind::Struct as u8 || kind == schema::DefKind::Union as u8 || kind == schema::DefKind::Enum as u8 {
                let generics = self.def_generics(def);
                let zero_params = generics == NONE
                    || (self.u32(S::GenParent, generics as usize) == NONE && self.csr(S::GenParamStart, generics as usize).is_empty());
                if zero_params {
                    stats.concrete_adts += 1;
                    let ty = self.def_type(def);
                    if ty != NONE && layout_tys.contains(&ty) {
                        stats.concrete_adts_with_layout += 1;
                    }
                }
            } else if kind == schema::DefKind::AssocFn as u8 {
                stats.assoc_fns += 1;
            } else if kind == schema::DefKind::AssocTy as u8 {
                stats.assoc_types += 1;
            } else if kind == schema::DefKind::AssocConst as u8 {
                stats.assoc_consts += 1;
                if self.def_extra(def) != NONE {
                    stats.evaluated_consts += 1;
                }
            } else if kind == schema::DefKind::Const as u8 && self.def_extra(def) != NONE {
                stats.evaluated_consts += 1;
            }
        }
        for row in 0..self.rows(S::ImplDef) {
            if self.u32(S::ImplTrait, row) == NONE {
                stats.inherent_impls += 1;
            } else {
                stats.trait_impls += 1;
            }
        }
        for row in 0..self.rows(S::ChildFlags) {
            if self.u8(S::ChildFlags, row) & schema::CHILD_REEXPORT != 0 {
                stats.reexports += 1;
            }
        }
        stats
    }

    pub fn none() -> u32 {
        NONE
    }
}

#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct CoverageStats {
    pub bytes: usize,
    pub defs: usize,
    pub adts: usize,
    pub concrete_adts: usize,
    pub concrete_adts_with_layout: usize,
    pub layouts: usize,
    pub trait_impls: usize,
    pub inherent_impls: usize,
    pub assoc_fns: usize,
    pub assoc_types: usize,
    pub assoc_consts: usize,
    pub evaluated_consts: usize,
    pub reexports: usize,
    pub monos: usize,
    pub bodies: usize,
}
