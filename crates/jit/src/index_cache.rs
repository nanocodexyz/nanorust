use crate::archive::{is_archive, is_elf_object, parse_archive};
use crate::mem::MappedFile;
use crate::{JitError, elf};
use std::collections::BTreeSet;
use std::fs;
use std::path::Path;
use std::time::UNIX_EPOCH;

const INDEX_MAGIC: [u8; 8] = *b"NRIDX001";
const INDEX_VERSION: u32 = 1;
const HEADER_BYTES: usize = 64;
const SOURCE_ENTRY_BYTES: usize = 32;
const SLOT_BYTES: usize = 16;
const ARCHIVE_HEADER_BYTES: usize = 60;
const ARCHIVE_MAGIC_LEN: usize = 8;

pub const WHOLE_OBJECT_OFFSET: u32 = u32::MAX;

#[derive(Clone, Copy)]
pub struct DepSource<'a> {
    pub path: &'a Path,
    pub bytes: &'a [u8],
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct DepSourceStamp {
    pub path_hash: u64,
    pub file_len: u64,
    pub mtime_sec: u64,
    pub mtime_nsec: u32,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct DepIndexStats {
    pub source_count: usize,
    pub slot_count: usize,
    pub indexed_symbols: usize,
    pub bytes_len: usize,
    pub cache_hit: bool,
}

enum IndexBacking {
    Mapped(MappedFile),
    Owned(Vec<u8>),
}

impl IndexBacking {
    #[inline(always)]
    fn as_bytes(&self) -> &[u8] {
        match self {
            IndexBacking::Mapped(mapped) => mapped.as_bytes(),
            IndexBacking::Owned(bytes) => bytes.as_slice(),
        }
    }
}

pub struct PersistentDepIndex {
    backing: IndexBacking,
    source_count: usize,
    slot_count: usize,
    indexed_symbols: usize,
    slots_off: usize,
    strtab_off: usize,
    strtab_len: usize,
    cache_hit: bool,
}

impl PersistentDepIndex {
    pub fn open_or_build(cache_path: &Path, sources: &[DepSource<'_>]) -> Result<PersistentDepIndex, JitError> {
        let stamps = collect_stamps(sources)?;
        if let Some(index) = try_open_mapped(cache_path, &stamps) {
            return Ok(index);
        }
        let built = build_index_bytes(sources, &stamps)?;
        write_atomic(cache_path, &built);
        if let Some(mapped) = try_open_mapped(cache_path, &stamps) {
            let mut idx = mapped;
            idx.cache_hit = false;
            return Ok(idx);
        }
        parse_owned_index(built, false)
    }

    pub fn build_in_memory(sources: &[DepSource<'_>]) -> Result<PersistentDepIndex, JitError> {
        let stamps = collect_stamps(sources)?;
        let built = build_index_bytes(sources, &stamps)?;
        parse_owned_index(built, false)
    }

    pub fn stats(&self) -> DepIndexStats {
        DepIndexStats {
            source_count: self.source_count,
            slot_count: self.slot_count,
            indexed_symbols: self.indexed_symbols,
            bytes_len: self.backing.as_bytes().len(),
            cache_hit: self.cache_hit,
        }
    }

    #[inline]
    pub fn lookup(&self, sym: &[u8]) -> Option<(usize, u32)> {
        if self.slot_count == 0 || sym.is_empty() {
            return None;
        }
        let raw = self.backing.as_bytes();
        let slots_raw = &raw[self.slots_off..self.slots_off + self.slot_count * SLOT_BYTES];
        let strtab = &raw[self.strtab_off..self.strtab_off + self.strtab_len];
        let target_hash = sym_hash32(sym);
        let mask = self.slot_count - 1;
        let mut slot = (target_hash as usize) & mask;
        loop {
            let base = slot * SLOT_BYTES;
            let h = read_u32(slots_raw, base);
            if h == 0 {
                return None;
            }
            if h == target_hash {
                let str_off = read_u32(slots_raw, base + 4) as usize;
                if str_matches_cstr(strtab, str_off, sym) {
                    let archive_idx = read_u32(slots_raw, base + 8) as usize;
                    let member_off = read_u32(slots_raw, base + 12);
                    return Some((archive_idx, member_off));
                }
            }
            slot = (slot + 1) & mask;
        }
    }
}

pub fn extract_member(source_bytes: &[u8], member_off: u32) -> Option<&[u8]> {
    if member_off == WHOLE_OBJECT_OFFSET {
        return is_elf_object(source_bytes).then_some(source_bytes);
    }
    let off = member_off as usize;
    if off + ARCHIVE_HEADER_BYTES > source_bytes.len() {
        return None;
    }
    let header = &source_bytes[off..off + ARCHIVE_HEADER_BYTES];
    if header[58] != 0x60 || header[59] != 0x0a {
        return None;
    }
    let size = parse_ascii_usize(&header[48..58])?;
    let data_start = off + ARCHIVE_HEADER_BYTES;
    let data_end = data_start.checked_add(size)?;
    if data_end > source_bytes.len() {
        return None;
    }
    let raw_name = &header[..16];
    let trimmed = std::str::from_utf8(raw_name).unwrap_or("").trim_end();
    let data = if let Some(rest) = trimmed.strip_prefix("#1/") {
        let name_len = rest.parse::<usize>().ok()?;
        if name_len > size {
            return None;
        }
        &source_bytes[data_start + name_len..data_end]
    } else {
        &source_bytes[data_start..data_end]
    };
    is_elf_object(data).then_some(data)
}

fn collect_stamps(sources: &[DepSource<'_>]) -> Result<Vec<DepSourceStamp>, JitError> {
    let mut stamps = Vec::with_capacity(sources.len());
    for src in sources {
        let path_bytes = src.path.as_os_str().as_encoded_bytes();
        let path_hash = fnv1a_64(path_bytes);
        let (mtime_sec, mtime_nsec) = match fs::metadata(src.path) {
            Ok(meta) => match meta
                .modified()
                .and_then(|t| t.duration_since(UNIX_EPOCH).map_err(std::io::Error::other))
            {
                Ok(dur) => (dur.as_secs(), dur.subsec_nanos()),
                Err(_) => (0, 0),
            },
            Err(_) => (0, 0),
        };
        stamps.push(DepSourceStamp {
            path_hash,
            file_len: src.bytes.len() as u64,
            mtime_sec,
            mtime_nsec,
        });
    }
    Ok(stamps)
}

fn try_open_mapped(cache_path: &Path, expected_stamps: &[DepSourceStamp]) -> Option<PersistentDepIndex> {
    let mapped = MappedFile::open(cache_path).ok()?;
    let raw = mapped.as_bytes();
    let meta = validate_index_bytes(raw, expected_stamps)?;
    Some(PersistentDepIndex {
        backing: IndexBacking::Mapped(mapped),
        source_count: meta.0,
        slot_count: meta.1,
        indexed_symbols: meta.2,
        slots_off: meta.3,
        strtab_off: meta.4,
        strtab_len: meta.5,
        cache_hit: true,
    })
}

fn parse_owned_index(bytes: Vec<u8>, cache_hit: bool) -> Result<PersistentDepIndex, JitError> {
    let raw = bytes.as_slice();
    if raw.len() < HEADER_BYTES || raw[..8] != INDEX_MAGIC {
        return Err(JitError::ElfInvalid {
            reason: "corrupt in-memory dep index".to_string(),
        });
    }
    let source_count = read_u32(raw, 16) as usize;
    let slot_count = read_u32(raw, 20) as usize;
    let indexed_symbols = read_u32(raw, 12) as usize;
    let slots_off = read_u64(raw, 32) as usize;
    let strtab_off = read_u64(raw, 40) as usize;
    let strtab_len = read_u64(raw, 48) as usize;
    Ok(PersistentDepIndex {
        backing: IndexBacking::Owned(bytes),
        source_count,
        slot_count,
        indexed_symbols,
        slots_off,
        strtab_off,
        strtab_len,
        cache_hit,
    })
}

fn validate_index_bytes(raw: &[u8], expected_stamps: &[DepSourceStamp]) -> Option<(usize, usize, usize, usize, usize, usize)> {
    if raw.len() < HEADER_BYTES {
        return None;
    }
    if raw[..8] != INDEX_MAGIC {
        return None;
    }
    let version = read_u32(raw, 8);
    if version != INDEX_VERSION {
        return None;
    }
    let indexed_symbols = read_u32(raw, 12) as usize;
    let source_count = read_u32(raw, 16) as usize;
    let slot_count = read_u32(raw, 20) as usize;
    let entries_off = read_u64(raw, 24) as usize;
    let slots_off = read_u64(raw, 32) as usize;
    let strtab_off = read_u64(raw, 40) as usize;
    let strtab_len = read_u64(raw, 48) as usize;
    let total_len = read_u64(raw, 56) as usize;
    if total_len != raw.len() || source_count != expected_stamps.len() {
        return None;
    }
    if slot_count != 0 && !slot_count.is_power_of_two() {
        return None;
    }
    let entries_end = entries_off.checked_add(source_count.checked_mul(SOURCE_ENTRY_BYTES)?)?;
    let slots_end = slots_off.checked_add(slot_count.checked_mul(SLOT_BYTES)?)?;
    let strtab_end = strtab_off.checked_add(strtab_len)?;
    if entries_end > slots_off || slots_end > strtab_off || strtab_end > raw.len() {
        return None;
    }
    for (idx, stamp) in expected_stamps.iter().enumerate() {
        let base = entries_off + idx * SOURCE_ENTRY_BYTES;
        if read_u64(raw, base) != stamp.path_hash
            || read_u64(raw, base + 8) != stamp.file_len
            || read_u64(raw, base + 16) != stamp.mtime_sec
            || read_u32(raw, base + 24) != stamp.mtime_nsec
        {
            return None;
        }
    }
    Some((source_count, slot_count, indexed_symbols, slots_off, strtab_off, strtab_len))
}

fn build_index_bytes(sources: &[DepSource<'_>], stamps: &[DepSourceStamp]) -> Result<Vec<u8>, JitError> {
    let mut entries: Vec<(u32, u32, u32, u32)> = Vec::new();
    let mut strtab: Vec<u8> = Vec::new();
    let mut seen: BTreeSet<Vec<u8>> = BTreeSet::new();

    for (src_idx, src) in sources.iter().enumerate() {
        let src_u32 = src_idx as u32;
        if is_archive(src.bytes) {
            if !collect_archive_symtab(src.bytes, src_u32, &mut entries, &mut strtab, &mut seen) {
                let members = parse_archive(src.bytes)?;
                for member in members {
                    if let Ok(member_off) = u32::try_from(member.header_offset) {
                        collect_elf_defined_syms(member.bytes, src_u32, member_off, &mut entries, &mut strtab, &mut seen);
                    }
                }
            }
        } else if is_elf_object(src.bytes) {
            collect_elf_defined_syms(src.bytes, src_u32, WHOLE_OBJECT_OFFSET, &mut entries, &mut strtab, &mut seen);
        }
    }

    let indexed_symbols = entries.len();
    let slot_count = if indexed_symbols == 0 {
        0usize
    } else {
        (indexed_symbols * 2).next_power_of_two().max(64)
    };
    let entries_off = HEADER_BYTES;
    let slots_off = entries_off + sources.len() * SOURCE_ENTRY_BYTES;
    let strtab_off = slots_off + slot_count * SLOT_BYTES;
    let total_len = strtab_off + strtab.len();

    let mut out = vec![0u8; total_len];
    out[..8].copy_from_slice(&INDEX_MAGIC);
    write_u32(&mut out, 8, INDEX_VERSION);
    write_u32(&mut out, 12, indexed_symbols as u32);
    write_u32(&mut out, 16, sources.len() as u32);
    write_u32(&mut out, 20, slot_count as u32);
    write_u64(&mut out, 24, entries_off as u64);
    write_u64(&mut out, 32, slots_off as u64);
    write_u64(&mut out, 40, strtab_off as u64);
    write_u64(&mut out, 48, strtab.len() as u64);
    write_u64(&mut out, 56, total_len as u64);

    for (idx, stamp) in stamps.iter().enumerate() {
        let base = entries_off + idx * SOURCE_ENTRY_BYTES;
        write_u64(&mut out, base, stamp.path_hash);
        write_u64(&mut out, base + 8, stamp.file_len);
        write_u64(&mut out, base + 16, stamp.mtime_sec);
        write_u32(&mut out, base + 24, stamp.mtime_nsec);
        write_u32(&mut out, base + 28, 0);
    }

    if slot_count > 0 {
        let mask = slot_count - 1;
        for (h, str_off, archive_idx, member_off) in entries {
            let mut slot = (h as usize) & mask;
            loop {
                let base = slots_off + slot * SLOT_BYTES;
                if read_u32(&out, base) == 0 {
                    write_u32(&mut out, base, h);
                    write_u32(&mut out, base + 4, str_off);
                    write_u32(&mut out, base + 8, archive_idx);
                    write_u32(&mut out, base + 12, member_off);
                    break;
                }
                slot = (slot + 1) & mask;
            }
        }
    }

    out[strtab_off..strtab_off + strtab.len()].copy_from_slice(&strtab);
    Ok(out)
}

fn collect_archive_symtab(
    bytes: &[u8],
    src_idx: u32,
    entries: &mut Vec<(u32, u32, u32, u32)>,
    strtab: &mut Vec<u8>,
    seen: &mut BTreeSet<Vec<u8>>,
) -> bool {
    let mut pos = ARCHIVE_MAGIC_LEN;
    for _ in 0..3 {
        if pos + ARCHIVE_HEADER_BYTES > bytes.len() {
            break;
        }
        let header = &bytes[pos..pos + ARCHIVE_HEADER_BYTES];
        if header[58] != 0x60 || header[59] != 0x0a {
            return false;
        }
        let Some(size) = parse_ascii_usize(&header[48..58]) else {
            return false;
        };
        let data_start = pos + ARCHIVE_HEADER_BYTES;
        let Some(data_end) = data_start.checked_add(size) else {
            return false;
        };
        if data_end > bytes.len() {
            return false;
        }
        let data = &bytes[data_start..data_end];
        let trimmed = std::str::from_utf8(&header[..16]).unwrap_or("").trim_end();
        pos = data_end + (size & 1);
        let is_64 = if trimmed == "/" {
            false
        } else if trimmed == "/SYM64/" {
            true
        } else if trimmed.len() == 2 && trimmed.bytes().all(|b| b == b'/') {
            continue;
        } else {
            break;
        };
        let entry_bytes = if is_64 { 8usize } else { 4usize };
        if data.len() < entry_bytes {
            return false;
        }
        let count = if is_64 {
            u64::from_be_bytes(data[..8].try_into().unwrap_or([0; 8])) as usize
        } else {
            u32::from_be_bytes(data[..4].try_into().unwrap_or([0; 4])) as usize
        };
        let Some(strings_start) = entry_bytes.checked_add(count.saturating_mul(entry_bytes)) else {
            return false;
        };
        if strings_start > data.len() {
            return false;
        }
        let mut cursor = strings_start;
        for i in 0..count {
            let mut end = cursor;
            while end < data.len() && data[end] != 0 {
                end += 1;
            }
            let name = &data[cursor..end];
            cursor = (end + 1).min(data.len());
            if name.is_empty() {
                continue;
            }
            let off_pos = entry_bytes + i * entry_bytes;
            let raw_off = if is_64 {
                u64::from_be_bytes(data[off_pos..off_pos + 8].try_into().unwrap_or([0; 8]))
            } else {
                u64::from(u32::from_be_bytes(data[off_pos..off_pos + 4].try_into().unwrap_or([0; 4])))
            };
            let Ok(member_off) = u32::try_from(raw_off) else {
                continue;
            };
            if member_off == WHOLE_OBJECT_OFFSET {
                continue;
            }
            if seen.insert(name.to_vec()) {
                let Ok(str_off) = u32::try_from(strtab.len()) else {
                    break;
                };
                strtab.extend_from_slice(name);
                strtab.push(0);
                entries.push((sym_hash32(name), str_off, src_idx, member_off));
            }
        }
        return true;
    }
    false
}

fn collect_elf_defined_syms(
    obj_bytes: &[u8],
    src_idx: u32,
    member_off: u32,
    entries: &mut Vec<(u32, u32, u32, u32)>,
    strtab: &mut Vec<u8>,
    seen: &mut BTreeSet<Vec<u8>>,
) {
    let Ok(names) = elf::defined_global_symbols(obj_bytes) else {
        return;
    };
    for name in names {
        let nb = name.as_bytes();
        if nb.is_empty() {
            continue;
        }
        if seen.insert(nb.to_vec()) {
            let Ok(str_off) = u32::try_from(strtab.len()) else {
                break;
            };
            strtab.extend_from_slice(nb);
            strtab.push(0);
            entries.push((sym_hash32(nb), str_off, src_idx, member_off));
        }
    }
}

fn write_atomic(cache_path: &Path, bytes: &[u8]) {
    if let Some(parent) = cache_path.parent()
        && !parent.as_os_str().is_empty()
    {
        let _ = fs::create_dir_all(parent);
    }
    let tmp = cache_path.with_extension(format!("idx.tmp.{}", std::process::id()));
    if fs::write(&tmp, bytes).is_ok() && fs::rename(&tmp, cache_path).is_err() {
        let _ = fs::remove_file(&tmp);
    }
}

#[inline(always)]
fn sym_hash32(bytes: &[u8]) -> u32 {
    let mut h = 0x811c_9dc5u32;
    for &b in bytes {
        h ^= u32::from(b);
        h = h.wrapping_mul(0x0100_0193);
    }
    if h == 0 { 1 } else { h }
}

#[inline(always)]
fn fnv1a_64(bytes: &[u8]) -> u64 {
    let mut h = 0xcbf2_9ce4_8422_2325u64;
    for &b in bytes {
        h ^= u64::from(b);
        h = h.wrapping_mul(0x0000_0100_0000_01b3);
    }
    h
}

#[inline(always)]
fn str_matches_cstr(strtab: &[u8], off: usize, target: &[u8]) -> bool {
    let end = match off.checked_add(target.len()) {
        Some(v) => v,
        None => return false,
    };
    if end >= strtab.len() {
        return false;
    }
    strtab[end] == 0 && &strtab[off..end] == target
}

fn parse_ascii_usize(field: &[u8]) -> Option<usize> {
    let mut val = 0usize;
    let mut seen = false;
    for &b in field {
        if b == b' ' {
            if seen {
                break;
            }
            continue;
        }
        if !b.is_ascii_digit() {
            return None;
        }
        seen = true;
        val = val.checked_mul(10)?.checked_add((b - b'0') as usize)?;
    }
    seen.then_some(val)
}

#[inline(always)]
fn read_u32(buf: &[u8], off: usize) -> u32 {
    u32::from_le_bytes([buf[off], buf[off + 1], buf[off + 2], buf[off + 3]])
}

#[inline(always)]
fn read_u64(buf: &[u8], off: usize) -> u64 {
    u64::from_le_bytes([
        buf[off],
        buf[off + 1],
        buf[off + 2],
        buf[off + 3],
        buf[off + 4],
        buf[off + 5],
        buf[off + 6],
        buf[off + 7],
    ])
}

#[inline(always)]
fn write_u32(buf: &mut [u8], off: usize, v: u32) {
    buf[off..off + 4].copy_from_slice(&v.to_le_bytes());
}

#[inline(always)]
fn write_u64(buf: &mut [u8], off: usize, v: u64) {
    buf[off..off + 8].copy_from_slice(&v.to_le_bytes());
}
