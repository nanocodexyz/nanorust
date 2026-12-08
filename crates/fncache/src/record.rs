use crate::key::Key;
use nanorust_backend::{CodeReloc, CodeTarget, CompiledFunction, FUNCTION_ALIGN_BYTES_MAX};
use nanorust_ir::SymbolRef;
use nanorust_object::RelocKind;
use nanorust_object::unwind::{Action, CallSite, Cfi};
use std::cell::RefCell;
use std::fmt;

pub const RECORD_MAGIC: u32 = u32::from_le_bytes(*b"NRFC");
pub const RECORD_VERSION: u32 = 1;
pub const RECORD_BYTES_MAX: usize = 64 * 1024 * 1024;
const HEADER_BYTES: usize = 4 * 10 + 16;
const NONE_U32: u32 = u32::MAX;
const TAG_REF: u8 = 0;
const TAG_EXTERN: u8 = 1;

#[derive(Clone, PartialEq, Eq, Debug)]
pub enum RecordError {
    Truncated,
    Magic(u32),
    Version(u32),
    Key,
    Field(&'static str),
}

impl fmt::Display for RecordError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            RecordError::Truncated => write!(f, "truncated record"),
            RecordError::Magic(magic) => write!(f, "record magic {magic:#x}"),
            RecordError::Version(version) => write!(f, "record version {version}"),
            RecordError::Key => write!(f, "record holds another key"),
            RecordError::Field(field) => write!(f, "record field {field} out of range"),
        }
    }
}

const _: () = {
    let mut i = 0usize;
    while i < RelocKind::ALL.len() {
        assert!(RelocKind::ALL[i] as usize == i);
        i += 1;
    }
};

const INLINE_EXTERNS: usize = 16;

struct ExternBuf<'a> {
    inline: [&'a str; INLINE_EXTERNS],
    len: usize,
    overflow: Vec<&'a str>,
}

impl<'a> ExternBuf<'a> {
    #[inline(always)]
    fn new() -> Self {
        Self {
            inline: [""; INLINE_EXTERNS],
            len: 0,
            overflow: Vec::new(),
        }
    }

    #[inline(always)]
    fn len(&self) -> usize {
        self.len
    }

    #[inline(always)]
    fn get(&self, index: usize) -> Option<&'a str> {
        if index < self.len {
            if index < INLINE_EXTERNS {
                Some(self.inline[index])
            } else {
                Some(self.overflow[index - INLINE_EXTERNS])
            }
        } else {
            None
        }
    }

    #[inline(always)]
    fn push(&mut self, name: &'a str) {
        if self.len < INLINE_EXTERNS {
            self.inline[self.len] = name;
        } else {
            self.overflow.push(name);
        }
        self.len += 1;
    }

    #[inline(always)]
    fn intern(&mut self, name: &'a str) -> u32 {
        let inline_len = self.len.min(INLINE_EXTERNS);
        for (i, &existing) in self.inline[..inline_len].iter().enumerate() {
            if existing == name {
                return i as u32;
            }
        }
        for (i, &existing) in self.overflow.iter().enumerate() {
            if existing == name {
                return (INLINE_EXTERNS + i) as u32;
            }
        }
        let idx = self.len as u32;
        self.push(name);
        idx
    }
}

#[derive(Clone, Copy)]
struct RemapBucket {
    stamp: u32,
    key: u64,
    dst_idx: u32,
}

const EMPTY_REMAP_BUCKET: RemapBucket = RemapBucket {
    stamp: 0,
    key: 0,
    dst_idx: 0,
};

struct RemapScratch {
    buckets: Vec<RemapBucket>,
    stamp: u32,
}

impl RemapScratch {
    const fn new() -> Self {
        Self {
            buckets: Vec::new(),
            stamp: 0,
        }
    }

    #[inline(always)]
    fn encode_sym(sym: SymbolRef) -> u64 {
        match sym {
            SymbolRef::Func(id) => u64::from(id.0) << 1,
            SymbolRef::Data(id) => (u64::from(id.0) << 1) | 1,
        }
    }

    #[inline(always)]
    fn hash_sym(key: u64) -> usize {
        (key.wrapping_mul(0x9e37_79b9_7f4a_7c15) >> 32) as usize
    }

    fn populate(&mut self, refs: &[SymbolRef]) {
        let needed = (refs.len().saturating_mul(2)).next_power_of_two().max(64);
        if self.buckets.len() < needed {
            self.buckets.resize(needed, EMPTY_REMAP_BUCKET);
        }
        self.stamp = self.stamp.wrapping_add(1);
        if self.stamp == 0 {
            self.stamp = 1;
            self.buckets.fill(EMPTY_REMAP_BUCKET);
        }
        let mask = self.buckets.len() - 1;
        let stamp = self.stamp;
        for (idx, &sym) in refs.iter().enumerate() {
            let key = Self::encode_sym(sym);
            let mut slot = Self::hash_sym(key) & mask;
            loop {
                let b = self.buckets[slot];
                if b.stamp != stamp {
                    self.buckets[slot] = RemapBucket {
                        stamp,
                        key,
                        dst_idx: idx as u32,
                    };
                    break;
                }
                if b.key == key {
                    break;
                }
                slot = (slot + 1) & mask;
            }
        }
    }

    #[inline(always)]
    fn lookup(&self, sym: SymbolRef) -> Option<usize> {
        let key = Self::encode_sym(sym);
        let mask = self.buckets.len() - 1;
        let stamp = self.stamp;
        let mut slot = Self::hash_sym(key) & mask;
        loop {
            let b = self.buckets[slot];
            if b.stamp != stamp {
                return None;
            }
            if b.key == key {
                return Some(b.dst_idx as usize);
            }
            slot = (slot + 1) & mask;
        }
    }
}

thread_local! {
    static REMAP_SCRATCH: RefCell<RemapScratch> = const { RefCell::new(RemapScratch::new()) };
}

#[inline(always)]
fn push_u32(out: &mut Vec<u8>, value: u32) {
    out.extend_from_slice(&value.to_le_bytes());
}

#[inline(always)]
fn kind_index(kind: RelocKind) -> u8 {
    kind as u8
}

#[inline(always)]
fn cfi_parts(cfi: Cfi) -> (u8, u16, i64) {
    match cfi {
        Cfi::DefCfa { register, offset } => (0, register, offset),
        Cfi::DefCfaOffset(offset) => (1, 0, offset),
        Cfi::DefCfaRegister(register) => (2, register, 0),
        Cfi::Offset { register, cfa_offset } => (3, register, cfa_offset),
        Cfi::Restore(register) => (4, register, 0),
        Cfi::RememberState => (5, 0, 0),
        Cfi::RestoreState => (6, 0, 0),
    }
}

#[inline(always)]
fn cfi_from(tag: u8, register: u16, value: i64) -> Option<Cfi> {
    Some(match tag {
        0 => Cfi::DefCfa { register, offset: value },
        1 => Cfi::DefCfaOffset(value),
        2 => Cfi::DefCfaRegister(register),
        3 => Cfi::Offset {
            register,
            cfa_offset: value,
        },
        4 => Cfi::Restore(register),
        5 => Cfi::RememberState,
        6 => Cfi::RestoreState,
        _ => return None,
    })
}

#[inline(always)]
fn target_of<'a>(target: &'a CodeTarget, ref_index: &impl Fn(SymbolRef) -> Option<u32>, externs: &mut ExternBuf<'a>) -> Option<(u8, u32)> {
    match target {
        CodeTarget::Symbol(symbol) => ref_index(*symbol).map(|index| (TAG_REF, index)),
        CodeTarget::Extern(name) => Some((TAG_EXTERN, externs.intern(name.as_str()))),
    }
}

pub fn encode(key: Key, compiled: &CompiledFunction, ref_index: impl Fn(SymbolRef) -> Option<u32>, out: &mut Vec<u8>) -> bool {
    out.clear();
    let Ok(code_len) = u32::try_from(compiled.code.len()) else {
        return false;
    };
    let Ok(align) = u32::try_from(compiled.align) else {
        return false;
    };
    let Ok(reloc_count) = u32::try_from(compiled.relocs.len()) else {
        return false;
    };
    let Ok(cfi_count) = u32::try_from(compiled.cfi.len()) else {
        return false;
    };
    let Ok(site_count) = u32::try_from(compiled.call_sites.len()) else {
        return false;
    };
    let fixed_bytes = HEADER_BYTES
        .saturating_add(compiled.code.len())
        .saturating_add(compiled.relocs.len().saturating_mul(18))
        .saturating_add(compiled.cfi.len().saturating_mul(15))
        .saturating_add(compiled.call_sites.len().saturating_mul(13));
    if fixed_bytes > RECORD_BYTES_MAX {
        return false;
    }
    out.reserve(fixed_bytes.saturating_add(64));
    out.resize(HEADER_BYTES, 0);
    out.extend_from_slice(&compiled.code);

    let mut externs = ExternBuf::new();
    for reloc in &compiled.relocs {
        let (Ok(offset), Some((tag, target))) = (u32::try_from(reloc.offset), target_of(&reloc.target, &ref_index, &mut externs)) else {
            out.clear();
            return false;
        };
        let mut buf = [0u8; 18];
        buf[0..4].copy_from_slice(&offset.to_le_bytes());
        buf[4] = kind_index(reloc.kind);
        buf[5] = tag;
        buf[6..10].copy_from_slice(&target.to_le_bytes());
        buf[10..18].copy_from_slice(&reloc.addend.to_le_bytes());
        out.extend_from_slice(&buf);
    }

    let personality = match &compiled.personality {
        None => (TAG_REF, NONE_U32),
        Some(target) => match target_of(target, &ref_index, &mut externs) {
            Some(parts) => parts,
            None => {
                out.clear();
                return false;
            }
        },
    };

    for (offset, cfi) in &compiled.cfi {
        let (tag, register, value) = cfi_parts(*cfi);
        let mut buf = [0u8; 15];
        buf[0..4].copy_from_slice(&offset.to_le_bytes());
        buf[4] = tag;
        buf[5..7].copy_from_slice(&register.to_le_bytes());
        buf[7..15].copy_from_slice(&value.to_le_bytes());
        out.extend_from_slice(&buf);
    }
    for site in &compiled.call_sites {
        let mut buf = [0u8; 13];
        buf[0..4].copy_from_slice(&site.start.to_le_bytes());
        buf[4..8].copy_from_slice(&site.length.to_le_bytes());
        buf[8..12].copy_from_slice(&site.landing_pad.unwrap_or(NONE_U32).to_le_bytes());
        buf[12] = match site.action {
            Action::Cleanup => 0,
            Action::CatchAll => 1,
        };
        out.extend_from_slice(&buf);
    }
    let ext_len = externs.len();
    if ext_len > 0 {
        let mut ext_bytes = 0usize;
        for i in 0..ext_len {
            ext_bytes = ext_bytes.saturating_add(4 + externs.get(i).expect("extern index in bounds").len());
        }
        if out.len().saturating_add(ext_bytes) > RECORD_BYTES_MAX {
            out.clear();
            return false;
        }
        out.reserve(ext_bytes);
        for i in 0..ext_len {
            let name = externs.get(i).expect("extern index in bounds");
            push_u32(out, name.len() as u32);
            out.extend_from_slice(name.as_bytes());
        }
    }
    if out.len() > RECORD_BYTES_MAX {
        out.clear();
        return false;
    }

    let mut header = [0u8; HEADER_BYTES];
    header[0..4].copy_from_slice(&RECORD_MAGIC.to_le_bytes());
    header[4..8].copy_from_slice(&RECORD_VERSION.to_le_bytes());
    header[8..24].copy_from_slice(&key.to_bytes());
    header[24..28].copy_from_slice(&code_len.to_le_bytes());
    header[28..32].copy_from_slice(&align.to_le_bytes());
    header[32..36].copy_from_slice(&reloc_count.to_le_bytes());
    header[36..40].copy_from_slice(&cfi_count.to_le_bytes());
    header[40..44].copy_from_slice(&site_count.to_le_bytes());
    header[44..48].copy_from_slice(&u32::from(personality.0).to_le_bytes());
    header[48..52].copy_from_slice(&personality.1.to_le_bytes());
    header[52..56].copy_from_slice(&(ext_len as u32).to_le_bytes());
    out[0..HEADER_BYTES].copy_from_slice(&header);
    true
}

pub fn remap_compiled(source: &CompiledFunction, src_refs: &[SymbolRef], dst_refs: &[SymbolRef]) -> Option<CompiledFunction> {
    if src_refs.len() != dst_refs.len() {
        return None;
    }
    if src_refs == dst_refs {
        return Some(source.clone());
    }
    if src_refs.len() <= 16 {
        let find_dst = |symbol: SymbolRef| -> Option<SymbolRef> {
            src_refs.iter().position(|&candidate| candidate == symbol).map(|idx| dst_refs[idx])
        };
        let mut relocs = Vec::with_capacity(source.relocs.len());
        for reloc in &source.relocs {
            let target = match &reloc.target {
                CodeTarget::Symbol(symbol) => CodeTarget::Symbol(find_dst(*symbol)?),
                CodeTarget::Extern(name) => CodeTarget::Extern(name.clone()),
            };
            relocs.push(CodeReloc {
                offset: reloc.offset,
                kind: reloc.kind,
                target,
                addend: reloc.addend,
            });
        }
        let personality = match &source.personality {
            None => None,
            Some(CodeTarget::Symbol(symbol)) => Some(CodeTarget::Symbol(find_dst(*symbol)?)),
            Some(CodeTarget::Extern(name)) => Some(CodeTarget::Extern(name.clone())),
        };
        return Some(CompiledFunction {
            code: source.code.clone(),
            align: source.align,
            relocs,
            cfi: source.cfi.clone(),
            call_sites: source.call_sites.clone(),
            personality,
        });
    }
    REMAP_SCRATCH.with(|cell| {
        let mut scratch = cell.borrow_mut();
        scratch.populate(src_refs);
        let mut relocs = Vec::with_capacity(source.relocs.len());
        for reloc in &source.relocs {
            let target = match &reloc.target {
                CodeTarget::Symbol(symbol) => CodeTarget::Symbol(dst_refs[scratch.lookup(*symbol)?]),
                CodeTarget::Extern(name) => CodeTarget::Extern(name.clone()),
            };
            relocs.push(CodeReloc {
                offset: reloc.offset,
                kind: reloc.kind,
                target,
                addend: reloc.addend,
            });
        }
        let personality = match &source.personality {
            None => None,
            Some(CodeTarget::Symbol(symbol)) => Some(CodeTarget::Symbol(dst_refs[scratch.lookup(*symbol)?])),
            Some(CodeTarget::Extern(name)) => Some(CodeTarget::Extern(name.clone())),
        };
        Some(CompiledFunction {
            code: source.code.clone(),
            align: source.align,
            relocs,
            cfi: source.cfi.clone(),
            call_sites: source.call_sites.clone(),
            personality,
        })
    })
}

struct Cursor<'a> {
    bytes: &'a [u8],
    at: usize,
}

impl<'a> Cursor<'a> {
    #[inline(always)]
    fn take(&mut self, count: usize) -> Result<&'a [u8], RecordError> {
        let end = self.at.checked_add(count).ok_or(RecordError::Truncated)?;
        let slice = self.bytes.get(self.at..end).ok_or(RecordError::Truncated)?;
        self.at = end;
        Ok(slice)
    }

    #[inline(always)]
    fn u32(&mut self) -> Result<u32, RecordError> {
        let s = self.take(4)?;
        Ok(u32::from_le_bytes([s[0], s[1], s[2], s[3]]))
    }

    #[inline(always)]
    fn count(&mut self, unit_bytes: usize) -> Result<usize, RecordError> {
        let count = self.u32()? as usize;
        if count.saturating_mul(unit_bytes) > self.bytes.len() {
            return Err(RecordError::Truncated);
        }
        Ok(count)
    }
}

pub struct RecordView<'a> {
    pub code: &'a [u8],
    pub align: u64,
    pub reloc_count: usize,
    pub cfi_count: usize,
    pub site_count: usize,
    relocs_raw: &'a [u8],
    cfi_raw: &'a [u8],
    sites_raw: &'a [u8],
    personality_tag: u32,
    personality_target: u32,
    externs: ExternBuf<'a>,
}

#[inline(always)]
fn read_u32_at(slice: &[u8], at: usize) -> u32 {
    u32::from_le_bytes([slice[at], slice[at + 1], slice[at + 2], slice[at + 3]])
}

pub fn decode_view<'a>(key: Key, bytes: &'a [u8]) -> Result<RecordView<'a>, RecordError> {
    if bytes.len() > RECORD_BYTES_MAX {
        return Err(RecordError::Field("length"));
    }
    let header = bytes.get(..HEADER_BYTES).ok_or(RecordError::Truncated)?;
    let magic = read_u32_at(header, 0);
    if magic != RECORD_MAGIC {
        return Err(RecordError::Magic(magic));
    }
    let version = read_u32_at(header, 4);
    if version != RECORD_VERSION {
        return Err(RecordError::Version(version));
    }
    let held: [u8; 16] = header[8..24].try_into().expect("sixteen bytes");
    if Key::from_bytes(held) != key {
        return Err(RecordError::Key);
    }
    let code_len = read_u32_at(header, 24) as usize;
    let align = u64::from(read_u32_at(header, 28));
    if !align.is_power_of_two() || align > FUNCTION_ALIGN_BYTES_MAX {
        return Err(RecordError::Field("align"));
    }
    let reloc_count = read_u32_at(header, 32) as usize;
    let cfi_count = read_u32_at(header, 36) as usize;
    let site_count = read_u32_at(header, 40) as usize;
    let personality_tag = read_u32_at(header, 44);
    let personality_target = read_u32_at(header, 48);
    let extern_count = read_u32_at(header, 52) as usize;

    let code_end = HEADER_BYTES.checked_add(code_len).ok_or(RecordError::Truncated)?;
    let relocs_end = reloc_count
        .checked_mul(18)
        .and_then(|v| code_end.checked_add(v))
        .ok_or(RecordError::Truncated)?;
    let cfi_end = cfi_count
        .checked_mul(15)
        .and_then(|v| relocs_end.checked_add(v))
        .ok_or(RecordError::Truncated)?;
    let externs_at = site_count
        .checked_mul(13)
        .and_then(|v| cfi_end.checked_add(v))
        .ok_or(RecordError::Truncated)?;
    if externs_at > bytes.len() {
        return Err(RecordError::Truncated);
    }

    let mut externs = ExternBuf::new();
    if extern_count > 0 {
        let mut ext_cursor = Cursor { bytes, at: externs_at };
        for _ in 0..extern_count {
            let len = ext_cursor.count(1)?;
            let name = std::str::from_utf8(ext_cursor.take(len)?).map_err(|_| RecordError::Field("extern name"))?;
            externs.push(name);
        }
        if ext_cursor.at != bytes.len() {
            return Err(RecordError::Field("trailing bytes"));
        }
    } else if externs_at != bytes.len() {
        return Err(RecordError::Field("trailing bytes"));
    }

    Ok(RecordView {
        code: &bytes[HEADER_BYTES..code_end],
        align,
        reloc_count,
        cfi_count,
        site_count,
        relocs_raw: &bytes[code_end..relocs_end],
        cfi_raw: &bytes[relocs_end..cfi_end],
        sites_raw: &bytes[cfi_end..externs_at],
        personality_tag,
        personality_target,
        externs,
    })
}

impl<'a> RecordView<'a> {
    #[inline(always)]
    fn resolve_target(&self, refs: &[SymbolRef], tag: u8, target: u32) -> Result<CodeTarget, RecordError> {
        match tag {
            TAG_REF => refs
                .get(target as usize)
                .map(|symbol| CodeTarget::Symbol(*symbol))
                .ok_or(RecordError::Field("reference")),
            TAG_EXTERN => self
                .externs
                .get(target as usize)
                .map(|name| CodeTarget::Extern(name.to_string()))
                .ok_or(RecordError::Field("extern")),
            _ => Err(RecordError::Field("target tag")),
        }
    }

    pub fn materialize(&self, refs: &[SymbolRef]) -> Result<CompiledFunction, RecordError> {
        let mut dst = CompiledFunction {
            code: Vec::with_capacity(self.code.len()),
            align: self.align,
            relocs: Vec::with_capacity(self.reloc_count),
            cfi: Vec::with_capacity(self.cfi_count),
            call_sites: Vec::with_capacity(self.site_count),
            personality: None,
        };
        self.materialize_into(refs, &mut dst)?;
        Ok(dst)
    }

    pub fn materialize_into(&self, refs: &[SymbolRef], dst: &mut CompiledFunction) -> Result<(), RecordError> {
        dst.code.clear();
        dst.code.extend_from_slice(self.code);
        dst.align = self.align;
        dst.relocs.clear();
        dst.relocs.reserve(self.reloc_count);
        let code_len = self.code.len();
        for chunk in self.relocs_raw.as_chunks::<18>().0 {
            let offset = u32::from_le_bytes([chunk[0], chunk[1], chunk[2], chunk[3]]);
            let kind = *RelocKind::ALL.get(chunk[4] as usize).ok_or(RecordError::Field("reloc kind"))?;
            let tag = chunk[5];
            let target = u32::from_le_bytes([chunk[6], chunk[7], chunk[8], chunk[9]]);
            let addend = i64::from_le_bytes([
                chunk[10], chunk[11], chunk[12], chunk[13], chunk[14], chunk[15], chunk[16], chunk[17],
            ]);
            if offset as usize >= code_len {
                return Err(RecordError::Field("reloc offset"));
            }
            dst.relocs.push(CodeReloc {
                offset: u64::from(offset),
                kind,
                target: self.resolve_target(refs, tag, target)?,
                addend,
            });
        }
        dst.cfi.clear();
        dst.cfi.reserve(self.cfi_count);
        for chunk in self.cfi_raw.as_chunks::<15>().0 {
            let offset = u32::from_le_bytes([chunk[0], chunk[1], chunk[2], chunk[3]]);
            let tag = chunk[4];
            let register = u16::from_le_bytes([chunk[5], chunk[6]]);
            let value = i64::from_le_bytes([chunk[7], chunk[8], chunk[9], chunk[10], chunk[11], chunk[12], chunk[13], chunk[14]]);
            dst.cfi
                .push((offset, cfi_from(tag, register, value).ok_or(RecordError::Field("cfi"))?));
        }
        dst.call_sites.clear();
        dst.call_sites.reserve(self.site_count);
        for chunk in self.sites_raw.as_chunks::<13>().0 {
            let start = u32::from_le_bytes([chunk[0], chunk[1], chunk[2], chunk[3]]);
            let length = u32::from_le_bytes([chunk[4], chunk[5], chunk[6], chunk[7]]);
            let landing = u32::from_le_bytes([chunk[8], chunk[9], chunk[10], chunk[11]]);
            let action = match chunk[12] {
                0 => Action::Cleanup,
                1 => Action::CatchAll,
                _ => return Err(RecordError::Field("call site action")),
            };
            dst.call_sites.push(CallSite {
                start,
                length,
                landing_pad: if landing == NONE_U32 { None } else { Some(landing) },
                action,
            });
        }
        dst.personality = if self.personality_target == NONE_U32 && self.personality_tag == u32::from(TAG_REF) {
            None
        } else {
            let tag = u8::try_from(self.personality_tag).map_err(|_| RecordError::Field("personality"))?;
            Some(self.resolve_target(refs, tag, self.personality_target)?)
        };
        Ok(())
    }
}

pub fn decode_into(key: Key, bytes: &[u8], refs: &[SymbolRef], dst: &mut CompiledFunction) -> Result<(), RecordError> {
    let view = decode_view(key, bytes)?;
    view.materialize_into(refs, dst)
}

pub fn decode(key: Key, bytes: &[u8], refs: &[SymbolRef]) -> Result<CompiledFunction, RecordError> {
    decode_view(key, bytes)?.materialize(refs)
}
