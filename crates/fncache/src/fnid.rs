use crate::key::{Key, digest};
use crate::record::RecordError;
use nanorust_ir::{Module, SymbolRef};
use nanorust_sim_core::{Canary, armed};

pub const FNID_SECTION: &str = ".nanorust.fnid";
pub const FNID_MAGIC: u32 = u32::from_le_bytes(*b"NRID");
pub const FNID_VERSION: u32 = 1;
pub const FNID_ENTRY_FIXED_BYTES: usize = 16 + 16 + 4;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct FnId {
    pub func: usize,
    pub code: Key,
    pub link: Key,
}

pub fn link_id(module: &Module, code: Key, refs: &[SymbolRef], scratch: &mut Vec<u8>) -> Key {
    scratch.clear();
    scratch.extend_from_slice(&code.to_bytes());
    scratch.extend_from_slice(&(refs.len() as u32).to_le_bytes());
    if !armed(Canary::FnidIgnoresNames) {
        for target in refs {
            let name = match *target {
                SymbolRef::Func(func) => module.func(func).name.as_str(),
                SymbolRef::Data(data) => module.data(data).name.as_str(),
            };
            scratch.extend_from_slice(&(name.len() as u32).to_le_bytes());
            scratch.extend_from_slice(name.as_bytes());
        }
    }
    digest(scratch)
}

pub fn encode_fnids(module: &Module, ids: &mut [FnId], out: &mut Vec<u8>) {
    ids.sort_by(|a, b| module.funcs[a.func].name.cmp(&module.funcs[b.func].name));
    out.clear();
    out.extend_from_slice(&FNID_MAGIC.to_le_bytes());
    out.extend_from_slice(&FNID_VERSION.to_le_bytes());
    out.extend_from_slice(&(ids.len() as u32).to_le_bytes());
    for id in ids.iter() {
        let name = module.funcs[id.func].name.as_bytes();
        out.extend_from_slice(&id.code.to_bytes());
        out.extend_from_slice(&id.link.to_bytes());
        out.extend_from_slice(&(name.len() as u32).to_le_bytes());
        out.extend_from_slice(name);
    }
}

fn take<'a>(bytes: &'a [u8], at: &mut usize, count: usize) -> Result<&'a [u8], RecordError> {
    let end = at.checked_add(count).ok_or(RecordError::Truncated)?;
    let slice = bytes.get(*at..end).ok_or(RecordError::Truncated)?;
    *at = end;
    Ok(slice)
}

fn u32_at(bytes: &[u8], at: &mut usize) -> Result<u32, RecordError> {
    Ok(u32::from_le_bytes(take(bytes, at, 4)?.try_into().expect("four bytes")))
}

fn key_at(bytes: &[u8], at: &mut usize) -> Result<Key, RecordError> {
    Ok(Key::from_bytes(take(bytes, at, 16)?.try_into().expect("sixteen bytes")))
}

pub fn decode_fnids(bytes: &[u8]) -> Result<Vec<(String, Key, Key)>, RecordError> {
    let mut at = 0usize;
    let magic = u32_at(bytes, &mut at)?;
    if magic != FNID_MAGIC {
        return Err(RecordError::Magic(magic));
    }
    let version = u32_at(bytes, &mut at)?;
    if version != FNID_VERSION {
        return Err(RecordError::Version(version));
    }
    let count = u32_at(bytes, &mut at)? as usize;
    if count.saturating_mul(FNID_ENTRY_FIXED_BYTES) > bytes.len() {
        return Err(RecordError::Truncated);
    }
    let mut entries = Vec::with_capacity(count);
    for _ in 0..count {
        let code = key_at(bytes, &mut at)?;
        let link = key_at(bytes, &mut at)?;
        let len = u32_at(bytes, &mut at)? as usize;
        let name = std::str::from_utf8(take(bytes, &mut at, len)?).map_err(|_| RecordError::Field("fnid name"))?;
        entries.push((name.to_string(), code, link));
    }
    if at != bytes.len() {
        return Err(RecordError::Field("trailing bytes"));
    }
    Ok(entries)
}
