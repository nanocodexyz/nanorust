use crate::key::{Key, StreamDigest};
use crate::record::RecordError;
use nanorust_ir::{FuncId, Module, SymbolRef};
use nanorust_sim_core::{Canary, armed};
use std::hash::Hasher;

pub const FNID_SECTION: &str = ".nanorust.fnid";
pub const FNID_MAGIC: u32 = u32::from_le_bytes(*b"NRID");
pub const FNID_VERSION: u32 = 1;
pub const FNID_ENTRY_FIXED_BYTES: usize = 16 + 16 + 4;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct FnId {
    pub func: FuncId,
    pub code: Key,
    pub link: Key,
}

pub fn link_id(module: &Module, code: Key, refs: &[SymbolRef], _scratch: &mut Vec<u8>) -> Key {
    let mut sink = StreamDigest::new();
    sink.write(&code.to_bytes());
    sink.u32(refs.len() as u32);
    if !armed(Canary::FnidIgnoresNames) {
        for target in refs {
            let name = match *target {
                SymbolRef::Func(func) => module.func(func).name.as_str(),
                SymbolRef::Data(data) => module.data(data).name.as_str(),
            };
            sink.u32(name.len() as u32);
            sink.write(name.as_bytes());
        }
    }
    sink.finish_key()
}

pub fn encode_fnids(module: &Module, ids: &mut [FnId], out: &mut Vec<u8>) {
    ids.sort_by(|a, b| module.funcs[a.func].name.cmp(&module.funcs[b.func].name));
    let total_bytes: usize = 12
        + ids
            .iter()
            .map(|id| FNID_ENTRY_FIXED_BYTES + module.funcs[id.func].name.len())
            .sum::<usize>();
    out.clear();
    out.reserve(total_bytes);
    let mut header = [0u8; 12];
    header[0..4].copy_from_slice(&FNID_MAGIC.to_le_bytes());
    header[4..8].copy_from_slice(&FNID_VERSION.to_le_bytes());
    header[8..12].copy_from_slice(&(ids.len() as u32).to_le_bytes());
    out.extend_from_slice(&header);
    for id in ids.iter() {
        let name = module.funcs[id.func].name.as_bytes();
        let mut entry = [0u8; FNID_ENTRY_FIXED_BYTES];
        entry[0..16].copy_from_slice(&id.code.to_bytes());
        entry[16..32].copy_from_slice(&id.link.to_bytes());
        entry[32..36].copy_from_slice(&(name.len() as u32).to_le_bytes());
        out.extend_from_slice(&entry);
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
