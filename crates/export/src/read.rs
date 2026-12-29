use crate::schema::{self, NONE};
use crate::section::{S, SECTION_COUNT, WIDTH_BYTES};
use crate::write::FastMap;
use crate::{HEADER_BYTES, MAGIC, SECTION_ALIGN_BYTES, SECTION_ENTRY_BYTES, VERSION};
use std::fmt;
use std::ops::Range;
use std::sync::Arc;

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

#[inline(always)]
fn trait_bloom_mask(h: u128) -> u64 {
    let x = (h as u64) ^ ((h >> 64) as u64).wrapping_mul(0x9e37_79b9_7f4a_7c15);
    (1u64 << (x & 63)) | (1u64 << ((x >> 6) & 63))
}

pub struct RecordIndex {
    trait_bloom: u64,
    inherent_bloom: u64,
    trait_impls: FastMap<u128, (u32, u32)>,
    inherent_impls: FastMap<u128, (u32, u32)>,
    def_by_hash: FastMap<u128, u32>,
    children: FastMap<u32, (u32, u32)>,
    validated_utf8: bool,
}

impl RecordIndex {
    pub fn build(record: Record<'_>, validate_utf8: bool) -> Result<RecordIndex, RecordError> {
        let mut validated_utf8 = false;
        if validate_utf8 {
            let str_bytes = record.section_bytes(S::StrBytes);
            let is_ascii = str_bytes.is_ascii();
            let text = if is_ascii {
                unsafe { std::str::from_utf8_unchecked(str_bytes) }
            } else {
                let Ok(t) = std::str::from_utf8(str_bytes) else {
                    return Err(RecordError::Utf8);
                };
                t
            };
            let n_ends = record.rows(S::StrEnd);
            let (end_off, _) = record.section_header(S::StrEnd);
            let base = unsafe { record.bytes.as_ptr().add(end_off) };
            let mut last = 0u32;
            if is_ascii {
                let limit = str_bytes.len() as u32;
                for row in 0..n_ends {
                    let end = unsafe { u32::from_le(base.add(row * 4).cast::<u32>().read_unaligned()) };
                    if end < last || end > limit {
                        return Err(RecordError::Csr(crate::section::NAMES[S::StrEnd as usize]));
                    }
                    last = end;
                }
            } else {
                for row in 0..n_ends {
                    let end = unsafe { u32::from_le(base.add(row * 4).cast::<u32>().read_unaligned()) };
                    if end < last || end as usize > str_bytes.len() || !text.is_char_boundary(end as usize) {
                        return Err(RecordError::Csr(crate::section::NAMES[S::StrEnd as usize]));
                    }
                    last = end;
                }
            }
            validated_utf8 = true;
        }

        let base_ptr = record.bytes.as_ptr();
        let (dh_off, dh_rows) = record.section_header(S::DefHash);
        let (dbh_off, dbh_rows) = record.section_header(S::DefByHash);
        let mut def_by_hash: FastMap<u128, u32> = FastMap::with_capacity_and_hasher(dbh_rows, Default::default());
        let dh_ptr = unsafe { base_ptr.add(dh_off) };
        if dbh_rows == dh_rows {
            for def in 0..dh_rows {
                let hash = unsafe { u128::from_le(dh_ptr.add(def * 16).cast::<u128>().read_unaligned()) };
                def_by_hash.insert(hash, def as u32);
            }
        } else {
            let dbh_ptr = unsafe { base_ptr.add(dbh_off) };
            for mid in 0..dbh_rows {
                let def = unsafe { u32::from_le(dbh_ptr.add(mid * 4).cast::<u32>().read_unaligned()) };
                assert!((def as usize) < dh_rows);
                let hash = unsafe { u128::from_le(dh_ptr.add(def as usize * 16).cast::<u128>().read_unaligned()) };
                def_by_hash.insert(hash, def);
            }
        }

        let (io_off, impl_rows) = record.section_header(S::ImplOrder);
        let (it_off, it_rows) = record.section_header(S::ImplTrait);
        let (is_off, is_rows) = record.section_header(S::ImplSimple);
        let mut trait_bloom = 0u64;
        let mut inherent_bloom = 0u64;
        let mut trait_impls: FastMap<u128, (u32, u32)> = FastMap::with_capacity_and_hasher((impl_rows / 4).max(16), Default::default());
        let mut inherent_impls: FastMap<u128, (u32, u32)> = FastMap::with_capacity_and_hasher((impl_rows / 4).max(16), Default::default());
        if impl_rows > 0 {
            let io_ptr = unsafe { base_ptr.add(io_off) };
            let it_ptr = unsafe { base_ptr.add(it_off) };
            let is_ptr = unsafe { base_ptr.add(is_off) };
            let read_order = |i: usize| -> usize { unsafe { u32::from_le(io_ptr.add(i * 4).cast::<u32>().read_unaligned()) as usize } };
            let read_trait_hash = |row: usize| -> u128 {
                assert!(row < it_rows);
                let td = unsafe { u32::from_le(it_ptr.add(row * 4).cast::<u32>().read_unaligned()) };
                if td == NONE {
                    0
                } else {
                    assert!((td as usize) < dh_rows);
                    unsafe { u128::from_le(dh_ptr.add(td as usize * 16).cast::<u128>().read_unaligned()) }
                }
            };
            let read_simple = |row: usize| -> u128 {
                assert!(row < is_rows);
                unsafe { u128::from_le(is_ptr.add(row * 16).cast::<u128>().read_unaligned()) }
            };
            let mut idx = 0usize;
            while idx < impl_rows {
                let row0 = read_order(idx);
                let th0 = read_trait_hash(row0);
                let start = idx;
                idx += 1;
                while idx < impl_rows {
                    let row = read_order(idx);
                    if read_trait_hash(row) != th0 {
                        break;
                    }
                    idx += 1;
                }
                trait_bloom |= trait_bloom_mask(th0);
                trait_impls.insert(th0, (start as u32, idx as u32));
                if th0 == 0 {
                    let mut j = start;
                    while j < idx {
                        let s0 = read_simple(read_order(j));
                        let s_start = j;
                        j += 1;
                        while j < idx {
                            if read_simple(read_order(j)) != s0 {
                                break;
                            }
                            j += 1;
                        }
                        inherent_bloom |= trait_bloom_mask(s0);
                        inherent_impls.insert(s0, (s_start as u32, j as u32));
                    }
                }
            }
        }

        let (cm_off, child_rows) = record.section_header(S::ChildModule);
        let mut children: FastMap<u32, (u32, u32)> = FastMap::with_capacity_and_hasher((child_rows / 8).max(16), Default::default());
        if child_rows > 0 {
            let cm_ptr = unsafe { base_ptr.add(cm_off) };
            let mut idx = 0usize;
            while idx < child_rows {
                let m0 = unsafe { u32::from_le(cm_ptr.add(idx * 4).cast::<u32>().read_unaligned()) };
                let start = idx;
                idx += 1;
                while idx < child_rows && unsafe { u32::from_le(cm_ptr.add(idx * 4).cast::<u32>().read_unaligned()) } == m0 {
                    idx += 1;
                }
                children.insert(m0, (start as u32, idx as u32));
            }
        }

        Ok(RecordIndex {
            trait_bloom,
            inherent_bloom,
            trait_impls,
            inherent_impls,
            def_by_hash,
            children,
            validated_utf8,
        })
    }
}

pub struct IndexedRecord {
    bytes: &'static [u8],
    index: Arc<RecordIndex>,
}

impl IndexedRecord {
    pub fn parse(bytes: &'static [u8]) -> Result<IndexedRecord, RecordError> {
        let base = Record::open(bytes)?;
        for (start, target) in CSR_CHECKED {
            base.check_monotonic(start, base.rows(target))?;
        }
        let index = RecordIndex::build(base, true)?;
        Ok(IndexedRecord {
            bytes,
            index: Arc::new(index),
        })
    }

    pub fn open(bytes: &'static [u8]) -> Result<IndexedRecord, RecordError> {
        let base = Record::open(bytes)?;
        let index = RecordIndex::build(base, false)?;
        Ok(IndexedRecord {
            bytes,
            index: Arc::new(index),
        })
    }

    #[inline]
    pub fn record(&self) -> Record<'_> {
        Record {
            bytes: self.bytes,
            index: Some(&self.index),
        }
    }

    #[inline]
    pub fn index(&self) -> &Arc<RecordIndex> {
        &self.index
    }

    #[inline]
    pub fn raw_bytes(&self) -> &'static [u8] {
        self.bytes
    }
}

#[derive(Clone, Copy)]
pub struct Record<'a> {
    bytes: &'a [u8],
    index: Option<&'a RecordIndex>,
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

#[inline(always)]
fn read_u32(bytes: &[u8], at: usize) -> u32 {
    u32::from_le_bytes(bytes[at..at + 4].try_into().expect("4 bytes"))
}

#[inline(always)]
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
        for (section, width_byte) in WIDTH_BYTES.iter().copied().enumerate() {
            let entry = HEADER_BYTES + section * SECTION_ENTRY_BYTES;
            let offset = read_u64(bytes, entry);
            let rows = read_u64(bytes, entry + 8);
            let width = width_byte as u64;
            let name = crate::section::NAMES[section];
            if !offset.is_multiple_of(SECTION_ALIGN_BYTES as u64) {
                return Err(RecordError::Bounds(name));
            }
            let end = rows.checked_mul(width).and_then(|len| len.checked_add(offset));
            if end.is_none_or(|end| end > bytes.len() as u64) {
                return Err(RecordError::Bounds(name));
            }
        }
        Ok(Record { bytes, index: None })
    }

    #[inline]
    pub fn with_index(self, index: &'a RecordIndex) -> Record<'a> {
        Record {
            bytes: self.bytes,
            index: Some(index),
        }
    }

    pub fn parse_and_index(bytes: &'a [u8]) -> Result<(Record<'a>, RecordIndex), RecordError> {
        let base = Record::open(bytes)?;
        for (start, target) in CSR_CHECKED {
            base.check_monotonic(start, base.rows(target))?;
        }
        let index = RecordIndex::build(base, true)?;
        Ok((base, index))
    }

    pub fn open_and_index(bytes: &'a [u8]) -> Result<(Record<'a>, RecordIndex), RecordError> {
        let base = Record::open(bytes)?;
        let index = RecordIndex::build(base, true)?;
        Ok((base, index))
    }

    fn check_monotonic(&self, section: S, bound: usize) -> Result<(), RecordError> {
        assert!(WIDTH_BYTES[section as usize] == 4);
        let (off, rows) = self.section_header(section);
        let ptr = unsafe { self.bytes.as_ptr().add(off) };
        let limit = bound as u32;
        let mut last = 0u32;
        for row in 0..rows {
            let value = unsafe { u32::from_le(ptr.add(row * 4).cast::<u32>().read_unaligned()) };
            if value < last || value > limit {
                return Err(RecordError::Csr(crate::section::NAMES[section as usize]));
            }
            last = value;
        }
        Ok(())
    }

    #[inline(always)]
    fn section_header(&self, section: S) -> (usize, usize) {
        let entry = HEADER_BYTES + (section as usize) * SECTION_ENTRY_BYTES;
        unsafe {
            let p = self.bytes.as_ptr().add(entry).cast::<u64>();
            let offset = u64::from_le(p.read_unaligned()) as usize;
            let rows = u64::from_le(p.add(1).read_unaligned()) as usize;
            (offset, rows)
        }
    }

    #[inline(always)]
    pub fn bytes(&self) -> usize {
        self.bytes.len()
    }

    #[inline(always)]
    pub fn raw_bytes(&self) -> &'a [u8] {
        self.bytes
    }

    #[inline(always)]
    pub fn section_bytes(&self, section: S) -> &'a [u8] {
        let (offset, rows) = self.section_header(section);
        let len = rows * WIDTH_BYTES[section as usize] as usize;
        &self.bytes[offset..offset + len]
    }

    #[inline(always)]
    pub fn rows(&self, section: S) -> usize {
        let entry = HEADER_BYTES + (section as usize) * SECTION_ENTRY_BYTES + 8;
        unsafe { u64::from_le(self.bytes.as_ptr().add(entry).cast::<u64>().read_unaligned()) as usize }
    }

    #[inline(always)]
    fn at(&self, section: S, row: usize, width: usize) -> usize {
        assert!(
            WIDTH_BYTES[section as usize] as usize == width,
            "{section:?} is not {width} bytes wide"
        );
        let (offset, rows) = self.section_header(section);
        assert!(row < rows, "{section:?} row {row} past {rows}");
        offset + row * width
    }

    #[inline(always)]
    pub fn u8(&self, section: S, row: usize) -> u8 {
        let at = self.at(section, row, 1);
        unsafe { *self.bytes.as_ptr().add(at) }
    }

    #[inline(always)]
    pub fn u32(&self, section: S, row: usize) -> u32 {
        let at = self.at(section, row, 4);
        unsafe { u32::from_le(self.bytes.as_ptr().add(at).cast::<u32>().read_unaligned()) }
    }

    #[inline(always)]
    pub fn u64(&self, section: S, row: usize) -> u64 {
        let at = self.at(section, row, 8);
        unsafe { u64::from_le(self.bytes.as_ptr().add(at).cast::<u64>().read_unaligned()) }
    }

    #[inline(always)]
    pub fn u128(&self, section: S, row: usize) -> u128 {
        let at = self.at(section, row, 16);
        unsafe { u128::from_le(self.bytes.as_ptr().add(at).cast::<u128>().read_unaligned()) }
    }

    #[inline]
    pub fn krate(&self) -> &'a str {
        self.str(read_u32(self.bytes, 16))
    }

    #[inline]
    pub fn meta(&self, at: u32) -> Option<u128> {
        ((at as usize) < self.rows(S::Meta)).then(|| self.u128(S::Meta, at as usize))
    }

    #[inline(always)]
    pub fn stable_crate_id(&self) -> u64 {
        read_u64(self.bytes, 24)
    }

    #[inline(always)]
    pub fn str_bytes(&self, id: u32) -> &'a [u8] {
        let idx = id as usize;
        let (end_off, end_rows) = self.section_header(S::StrEnd);
        assert!(idx < end_rows, "StrEnd row {idx} past {end_rows}");
        let (start, end) = unsafe {
            let base = self.bytes.as_ptr().add(end_off);
            if idx == 0 {
                let end = u32::from_le(base.cast::<u32>().read_unaligned()) as usize;
                (0usize, end)
            } else {
                let pair = u64::from_le(base.add((idx - 1) * 4).cast::<u64>().read_unaligned());
                ((pair as u32) as usize, (pair >> 32) as usize)
            }
        };
        let (str_off, str_len) = self.section_header(S::StrBytes);
        assert!(start <= end && end <= str_len);
        unsafe { std::slice::from_raw_parts(self.bytes.as_ptr().add(str_off + start), end - start) }
    }

    #[inline(always)]
    pub fn str(&self, id: u32) -> &'a str {
        let bytes = self.str_bytes(id);
        if self.index.is_some_and(|idx| idx.validated_utf8) {
            unsafe { std::str::from_utf8_unchecked(bytes) }
        } else {
            std::str::from_utf8(bytes).expect("validated UTF-8 at a char boundary")
        }
    }

    #[inline(always)]
    pub fn csr(&self, start: S, row: usize) -> Range<usize> {
        assert!(WIDTH_BYTES[start as usize] == 4, "{start:?} is not 4 bytes wide");
        let (offset, rows) = self.section_header(start);
        assert!(row + 1 < rows, "{start:?} row {} past {rows}", row + 1);
        let pair = unsafe { u64::from_le(self.bytes.as_ptr().add(offset + row * 4).cast::<u64>().read_unaligned()) };
        ((pair as u32) as usize)..((pair >> 32) as usize)
    }

    #[inline]
    pub fn list(&self, list: u32) -> impl Iterator<Item = u32> + 'a {
        let record = *self;
        self.csr(S::ListStart, list as usize).map(move |at| record.u32(S::ListItem, at))
    }

    #[inline(always)]
    pub fn list_len(&self, list: u32) -> usize {
        self.csr(S::ListStart, list as usize).len()
    }

    #[inline(always)]
    pub fn defs(&self) -> usize {
        self.rows(S::DefHash)
    }

    #[inline(always)]
    pub fn def_hash(&self, def: u32) -> u128 {
        self.u128(S::DefHash, def as usize)
    }

    #[inline]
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

    #[inline]
    pub fn def_name(&self, def: u32) -> &'a str {
        self.str(self.u32(S::DefName, def as usize))
    }

    #[inline(always)]
    pub fn def_flags(&self, def: u32) -> u8 {
        self.u8(S::DefFlags, def as usize)
    }

    #[inline(always)]
    pub fn def_kind(&self, def: u32) -> u8 {
        self.u8(S::DefKind, def as usize)
    }

    #[inline(always)]
    pub fn def_generics(&self, def: u32) -> u32 {
        self.u32(S::DefGenerics, def as usize)
    }

    #[inline(always)]
    pub fn def_type(&self, def: u32) -> u32 {
        self.u32(S::DefType, def as usize)
    }

    #[inline(always)]
    pub fn def_extra(&self, def: u32) -> u32 {
        self.u32(S::DefExtra, def as usize)
    }

    #[inline(always)]
    pub fn def_kernel(&self, def: u32) -> u32 {
        self.u32(S::DefKernel, def as usize)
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

    #[inline(always)]
    pub fn def_parent(&self, def: u32) -> u32 {
        self.u32(S::DefParent, def as usize)
    }

    #[inline]
    pub fn find_def(&self, hash: u128) -> Option<u32> {
        if let Some(idx) = self.index {
            return idx.def_by_hash.get(&hash).copied();
        }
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

    #[inline]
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

    #[inline]
    pub fn children(&self, module: u32) -> Range<usize> {
        if let Some(idx) = self.index {
            return match idx.children.get(&module) {
                Some(&(lo, hi)) => lo as usize..hi as usize,
                None => 0..0,
            };
        }
        let rows = self.rows(S::ChildModule);
        let lo = self.lower_bound(rows, |row| self.u32(S::ChildModule, row) < module);
        let hi = self.lower_bound(rows, |row| self.u32(S::ChildModule, row) <= module);
        lo..hi
    }

    #[inline]
    pub fn child(&self, module: u32, name: &str, namespace: u8) -> Option<usize> {
        let range = self.children(module);
        if range.is_empty() {
            return None;
        }
        let target = name.as_bytes();
        let (cn_off, _) = self.section_header(S::ChildName);
        let (cf_off, _) = self.section_header(S::ChildFlags);
        let (se_off, se_rows) = self.section_header(S::StrEnd);
        let (sb_off, sb_len) = self.section_header(S::StrBytes);
        let base = self.bytes.as_ptr();
        let name_at = |row: usize| -> &'a [u8] {
            let id = unsafe { u32::from_le(base.add(cn_off + row * 4).cast::<u32>().read_unaligned()) } as usize;
            assert!(id < se_rows);
            let (s, e) = unsafe {
                let ep = base.add(se_off);
                if id == 0 {
                    (0usize, u32::from_le(ep.cast::<u32>().read_unaligned()) as usize)
                } else {
                    let pair = u64::from_le(ep.add((id - 1) * 4).cast::<u64>().read_unaligned());
                    ((pair as u32) as usize, (pair >> 32) as usize)
                }
            };
            assert!(s <= e && e <= sb_len);
            unsafe { std::slice::from_raw_parts(base.add(sb_off + s), e - s) }
        };
        let mut lo = range.start;
        let mut hi = range.end;
        while lo < hi {
            let mid = lo + ((hi - lo) >> 1);
            if name_at(mid) < target {
                lo = mid + 1;
            } else {
                hi = mid;
            }
        }
        let mut row = lo;
        while row < range.end && name_at(row) == target {
            let flags = unsafe { *base.add(cf_off + row) };
            if flags & namespace != 0 {
                return Some(row);
            }
            row += 1;
        }
        None
    }

    #[inline(always)]
    pub fn inherent_impls(&self, simple: u128) -> Range<usize> {
        if let Some(idx) = self.index {
            let mask = trait_bloom_mask(simple);
            if (idx.inherent_bloom & mask) != mask {
                return 0..0;
            }
            return match idx.inherent_impls.get(&simple) {
                Some(&(lo, hi)) => lo as usize..hi as usize,
                None => 0..0,
            };
        }
        let range = self.trait_impls(0);
        let key = |at: usize| self.u128(S::ImplSimple, self.u32(S::ImplOrder, range.start + at) as usize);
        let lo = range.start + self.lower_bound(range.len(), |at| key(at) < simple);
        let hi = range.start + self.lower_bound(range.len(), |at| key(at) <= simple);
        lo..hi
    }

    #[inline(always)]
    pub fn trait_impls(&self, trait_hash: u128) -> Range<usize> {
        if let Some(idx) = self.index {
            let mask = trait_bloom_mask(trait_hash);
            if (idx.trait_bloom & mask) != mask {
                return 0..0;
            }
            return match idx.trait_impls.get(&trait_hash) {
                Some(&(lo, hi)) => lo as usize..hi as usize,
                None => 0..0,
            };
        }
        let rows = self.rows(S::ImplOrder);
        let key = |at: usize| {
            let trait_def = self.u32(S::ImplTrait, self.u32(S::ImplOrder, at) as usize);
            if trait_def == NONE { 0 } else { self.def_hash(trait_def) }
        };
        let lo = self.lower_bound(rows, |at| key(at) < trait_hash);
        let hi = self.lower_bound(rows, |at| key(at) <= trait_hash);
        lo..hi
    }

    #[inline(always)]
    pub fn ty_kind(&self, ty: u32) -> schema::Ty {
        schema::Ty::from_u8(self.u8(S::TyKind, ty as usize)).expect("a type kind")
    }

    #[inline(always)]
    pub fn ty_ops(&self, ty: u32) -> [u32; 3] {
        let row = ty as usize;
        [self.u32(S::TyA, row), self.u32(S::TyB, row), self.u32(S::TyC, row)]
    }

    #[inline(always)]
    pub fn ty_list(&self, ty: u32) -> u32 {
        self.u32(S::TyList, ty as usize)
    }

    #[inline(always)]
    pub fn ty_hash(&self, ty: u32) -> u128 {
        self.u128(S::TyHash, ty as usize)
    }

    #[inline]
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

    #[inline]
    pub fn const_value(&self, def: u32) -> Option<u32> {
        let kind = self.def_kind(def);
        if kind != schema::DefKind::Const as u8 && kind != schema::DefKind::AssocConst as u8 {
            return None;
        }
        let extra = self.def_extra(def);
        (extra != NONE).then_some(extra)
    }

    #[inline]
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
        let mut layout_tys: std::collections::BTreeSet<u32> = std::collections::BTreeSet::new();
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

    #[inline(always)]
    pub fn none() -> u32 {
        NONE
    }

    pub fn public_api_digest(&self) -> Option<[u8; 32]> {
        crate::api::public_api_digest(self)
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
