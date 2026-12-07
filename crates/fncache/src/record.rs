use crate::key::Key;
use nanorust_backend::{CodeReloc, CodeTarget, CompiledFunction, FUNCTION_ALIGN_BYTES_MAX};
use nanorust_ir::SymbolRef;
use nanorust_object::RelocKind;
use nanorust_object::unwind::{Action, CallSite, Cfi};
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

fn push_u32(out: &mut Vec<u8>, value: u32) {
    out.extend_from_slice(&value.to_le_bytes());
}

fn push_i64(out: &mut Vec<u8>, value: i64) {
    out.extend_from_slice(&value.to_le_bytes());
}

fn kind_index(kind: RelocKind) -> Option<u8> {
    RelocKind::ALL
        .iter()
        .position(|candidate| *candidate == kind)
        .map(|index| index as u8)
}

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

pub fn encode(key: Key, compiled: &CompiledFunction, ref_index: impl Fn(SymbolRef) -> Option<u32>, out: &mut Vec<u8>) -> bool {
    out.clear();
    let Ok(code_len) = u32::try_from(compiled.code.len()) else {
        return false;
    };
    let mut externs: Vec<&str> = Vec::new();
    fn target_of<'a>(
        target: &'a CodeTarget,
        ref_index: &impl Fn(SymbolRef) -> Option<u32>,
        externs: &mut Vec<&'a str>,
    ) -> Option<(u8, u32)> {
        match target {
            CodeTarget::Symbol(symbol) => ref_index(*symbol).map(|index| (TAG_REF, index)),
            CodeTarget::Extern(name) => {
                let index = match externs.iter().position(|existing| *existing == name.as_str()) {
                    Some(index) => index,
                    None => {
                        externs.push(name.as_str());
                        externs.len() - 1
                    }
                };
                Some((TAG_EXTERN, index as u32))
            }
        }
    }
    let mut relocs: Vec<(u32, u8, u8, u32, i64)> = Vec::with_capacity(compiled.relocs.len());
    for reloc in &compiled.relocs {
        let (Ok(offset), Some(kind), Some((tag, target))) = (
            u32::try_from(reloc.offset),
            kind_index(reloc.kind),
            target_of(&reloc.target, &ref_index, &mut externs),
        ) else {
            return false;
        };
        relocs.push((offset, kind, tag, target, reloc.addend));
    }
    let personality = match &compiled.personality {
        None => (TAG_REF, NONE_U32),
        Some(target) => match target_of(target, &ref_index, &mut externs) {
            Some(parts) => parts,
            None => return false,
        },
    };
    let Ok(align) = u32::try_from(compiled.align) else {
        return false;
    };
    let extern_bytes: usize = externs.iter().map(|name| 4 + name.len()).sum();
    let total_bytes =
        HEADER_BYTES + compiled.code.len() + relocs.len() * 18 + compiled.cfi.len() * 15 + compiled.call_sites.len() * 13 + extern_bytes;
    if total_bytes > RECORD_BYTES_MAX {
        return false;
    }
    out.reserve(total_bytes);
    push_u32(out, RECORD_MAGIC);
    push_u32(out, RECORD_VERSION);
    out.extend_from_slice(&key.to_bytes());
    push_u32(out, code_len);
    push_u32(out, align);
    push_u32(out, relocs.len() as u32);
    push_u32(out, compiled.cfi.len() as u32);
    push_u32(out, compiled.call_sites.len() as u32);
    push_u32(out, u32::from(personality.0));
    push_u32(out, personality.1);
    push_u32(out, externs.len() as u32);
    assert!(out.len() == HEADER_BYTES);
    out.extend_from_slice(&compiled.code);
    for (offset, kind, tag, target, addend) in relocs {
        push_u32(out, offset);
        out.push(kind);
        out.push(tag);
        push_u32(out, target);
        push_i64(out, addend);
    }
    for (offset, cfi) in &compiled.cfi {
        let (tag, register, value) = cfi_parts(*cfi);
        push_u32(out, *offset);
        out.push(tag);
        out.extend_from_slice(&register.to_le_bytes());
        push_i64(out, value);
    }
    for site in &compiled.call_sites {
        push_u32(out, site.start);
        push_u32(out, site.length);
        push_u32(out, site.landing_pad.unwrap_or(NONE_U32));
        out.push(match site.action {
            Action::Cleanup => 0,
            Action::CatchAll => 1,
        });
    }
    for name in externs {
        push_u32(out, name.len() as u32);
        out.extend_from_slice(name.as_bytes());
    }
    out.len() <= RECORD_BYTES_MAX
}

struct Cursor<'a> {
    bytes: &'a [u8],
    at: usize,
}

impl<'a> Cursor<'a> {
    fn take(&mut self, count: usize) -> Result<&'a [u8], RecordError> {
        let end = self.at.checked_add(count).ok_or(RecordError::Truncated)?;
        let slice = self.bytes.get(self.at..end).ok_or(RecordError::Truncated)?;
        self.at = end;
        Ok(slice)
    }

    fn u8(&mut self) -> Result<u8, RecordError> {
        Ok(self.take(1)?[0])
    }

    fn u16(&mut self) -> Result<u16, RecordError> {
        Ok(u16::from_le_bytes(self.take(2)?.try_into().expect("two bytes")))
    }

    fn u32(&mut self) -> Result<u32, RecordError> {
        Ok(u32::from_le_bytes(self.take(4)?.try_into().expect("four bytes")))
    }

    fn i64(&mut self) -> Result<i64, RecordError> {
        Ok(i64::from_le_bytes(self.take(8)?.try_into().expect("eight bytes")))
    }

    fn count(&mut self, unit_bytes: usize) -> Result<usize, RecordError> {
        let count = self.u32()? as usize;
        if count.saturating_mul(unit_bytes) > self.bytes.len() {
            return Err(RecordError::Truncated);
        }
        Ok(count)
    }
}

pub fn decode(key: Key, bytes: &[u8], refs: &[SymbolRef]) -> Result<CompiledFunction, RecordError> {
    if bytes.len() > RECORD_BYTES_MAX {
        return Err(RecordError::Field("length"));
    }
    let mut cursor = Cursor { bytes, at: 0 };
    let magic = cursor.u32()?;
    if magic != RECORD_MAGIC {
        return Err(RecordError::Magic(magic));
    }
    let version = cursor.u32()?;
    if version != RECORD_VERSION {
        return Err(RecordError::Version(version));
    }
    let held: [u8; 16] = cursor.take(16)?.try_into().expect("sixteen bytes");
    if Key::from_bytes(held) != key {
        return Err(RecordError::Key);
    }
    let code_len = cursor.count(1)?;
    let align = u64::from(cursor.u32()?);
    if !align.is_power_of_two() || align > FUNCTION_ALIGN_BYTES_MAX {
        return Err(RecordError::Field("align"));
    }
    let reloc_count = cursor.count(18)?;
    let cfi_count = cursor.count(15)?;
    let site_count = cursor.count(13)?;
    let personality_tag = cursor.u32()?;
    let personality_target = cursor.u32()?;
    let extern_count = cursor.count(4)?;
    let code = cursor.take(code_len)?.to_vec();
    let mut relocs = Vec::with_capacity(reloc_count);
    let mut raw_relocs = if extern_count == 0 {
        Vec::new()
    } else {
        Vec::with_capacity(reloc_count)
    };
    for _ in 0..reloc_count {
        let offset = cursor.u32()?;
        let kind = *RelocKind::ALL.get(cursor.u8()? as usize).ok_or(RecordError::Field("reloc kind"))?;
        let tag = cursor.u8()?;
        let target = cursor.u32()?;
        let addend = cursor.i64()?;
        if offset as usize >= code_len {
            return Err(RecordError::Field("reloc offset"));
        }
        if extern_count == 0 {
            if tag != TAG_REF {
                return Err(RecordError::Field(if tag == TAG_EXTERN { "extern" } else { "target tag" }));
            }
            let symbol = *refs.get(target as usize).ok_or(RecordError::Field("reference"))?;
            relocs.push(CodeReloc {
                offset: u64::from(offset),
                kind,
                target: CodeTarget::Symbol(symbol),
                addend,
            });
        } else {
            raw_relocs.push((offset, kind, tag, target, addend));
        }
    }
    let mut cfi = Vec::with_capacity(cfi_count);
    for _ in 0..cfi_count {
        let offset = cursor.u32()?;
        let tag = cursor.u8()?;
        let register = cursor.u16()?;
        let value = cursor.i64()?;
        cfi.push((offset, cfi_from(tag, register, value).ok_or(RecordError::Field("cfi"))?));
    }
    let mut call_sites = Vec::with_capacity(site_count);
    for _ in 0..site_count {
        let start = cursor.u32()?;
        let length = cursor.u32()?;
        let landing = cursor.u32()?;
        let action = match cursor.u8()? {
            0 => Action::Cleanup,
            1 => Action::CatchAll,
            _ => return Err(RecordError::Field("call site action")),
        };
        call_sites.push(CallSite {
            start,
            length,
            landing_pad: if landing == NONE_U32 { None } else { Some(landing) },
            action,
        });
    }
    let mut externs: Vec<&str> = Vec::with_capacity(extern_count);
    for _ in 0..extern_count {
        let len = cursor.count(1)?;
        let name = std::str::from_utf8(cursor.take(len)?).map_err(|_| RecordError::Field("extern name"))?;
        externs.push(name);
    }
    if cursor.at != bytes.len() {
        return Err(RecordError::Field("trailing bytes"));
    }
    let target_of = |tag: u8, target: u32| -> Result<CodeTarget, RecordError> {
        match tag {
            TAG_REF => refs
                .get(target as usize)
                .map(|symbol| CodeTarget::Symbol(*symbol))
                .ok_or(RecordError::Field("reference")),
            TAG_EXTERN => externs
                .get(target as usize)
                .map(|name| CodeTarget::Extern((*name).to_string()))
                .ok_or(RecordError::Field("extern")),
            _ => Err(RecordError::Field("target tag")),
        }
    };
    for (offset, kind, tag, target, addend) in raw_relocs {
        relocs.push(CodeReloc {
            offset: u64::from(offset),
            kind,
            target: target_of(tag, target)?,
            addend,
        });
    }
    let personality = if personality_target == NONE_U32 && personality_tag == u32::from(TAG_REF) {
        None
    } else {
        let tag = u8::try_from(personality_tag).map_err(|_| RecordError::Field("personality"))?;
        Some(target_of(tag, personality_target)?)
    };
    Ok(CompiledFunction {
        code,
        align,
        relocs,
        cfi,
        call_sites,
        personality,
    })
}
