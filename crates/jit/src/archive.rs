use std::sync::{Arc, Mutex};

use crate::JitError;
use crate::table::{IntMap, find_nul, fx_hash_bytes};

const ARCHIVE_MAGIC: &[u8; 8] = b"!<arch>\n";
const HEADER_BYTES: usize = 60;
const SHORT_NAME_BYTES_MAX: usize = 15;
const ELF_MAGIC: [u8; 4] = [0x7f, b'E', b'L', b'F'];

fn ar_err(reason: String) -> JitError {
    JitError::ElfInvalid { reason }
}

pub struct ArchiveMember<'a> {
    pub name: String,
    pub bytes: &'a [u8],
    pub header_offset: usize,
}

#[derive(Clone, Copy)]
struct SymSlot {
    hash: u32,
    str_off: u32,
    member_off: u32,
}

const EMPTY_SLOT: SymSlot = SymSlot {
    hash: 0,
    str_off: u32::MAX,
    member_off: 0,
};

const ARCHIVE_CACHE_MAX: usize = 8;

struct CachedSymIndex {
    raw_len: usize,
    table_len: usize,
    sym_count: usize,
    is_64: bool,
    digest: (u64, u64),
    slots: Arc<[SymSlot]>,
}

static ARCHIVE_INDEX_CACHE: Mutex<Vec<CachedSymIndex>> = Mutex::new(Vec::new());
static ARCHIVE_SEEN: Mutex<[(usize, usize, usize); ARCHIVE_CACHE_MAX]> = Mutex::new([(0, 0, 0); ARCHIVE_CACHE_MAX]);
const LINEAR_SCAN_BUDGET: u8 = 8;

fn mark_archive_seen(sig: (usize, usize, usize)) -> bool {
    let Ok(mut seen) = ARCHIVE_SEEN.lock() else {
        return false;
    };
    if seen.contains(&sig) {
        return true;
    }
    for slot in seen.iter_mut() {
        if *slot == (0, 0, 0) {
            *slot = sig;
            return false;
        }
    }
    seen.rotate_left(1);
    seen[ARCHIVE_CACHE_MAX - 1] = sig;
    false
}

#[inline]
fn fast_table_digest(bytes: &[u8]) -> (u64, u64) {
    let len = bytes.len() as u64;
    let mut h0 = 0x517cc1b727220a95u64 ^ len;
    let mut h1 = 0x9e3779b97f4a7c15u64 ^ len.rotate_left(17);
    let mut h2 = 0x94d049bb133111ebu64 ^ len.rotate_left(31);
    let mut h3 = 0xbf58476d1ce4e5b9u64 ^ len.rotate_right(13);
    let (chunks, rem) = bytes.as_chunks::<32>();
    for chunk in chunks {
        let a = u64::from_le_bytes([chunk[0], chunk[1], chunk[2], chunk[3], chunk[4], chunk[5], chunk[6], chunk[7]]);
        let b = u64::from_le_bytes([chunk[8], chunk[9], chunk[10], chunk[11], chunk[12], chunk[13], chunk[14], chunk[15]]);
        let c = u64::from_le_bytes([
            chunk[16], chunk[17], chunk[18], chunk[19], chunk[20], chunk[21], chunk[22], chunk[23],
        ]);
        let d = u64::from_le_bytes([
            chunk[24], chunk[25], chunk[26], chunk[27], chunk[28], chunk[29], chunk[30], chunk[31],
        ]);
        h0 = (h0.rotate_left(5) ^ a).wrapping_mul(0x517cc1b727220a95);
        h1 = (h1.rotate_left(7) ^ b).wrapping_mul(0x9e3779b97f4a7c15);
        h2 = (h2.rotate_left(11) ^ c).wrapping_mul(0x94d049bb133111eb);
        h3 = (h3.rotate_left(13) ^ d).wrapping_mul(0xbf58476d1ce4e5b9);
    }
    let (tail8, tail1) = rem.as_chunks::<8>();
    for chunk in tail8 {
        let a = u64::from_le_bytes(*chunk);
        h0 = (h0.rotate_left(5) ^ a).wrapping_mul(0x517cc1b727220a95);
    }
    for &b in tail1 {
        h1 = (h1.rotate_left(5) ^ u64::from(b)).wrapping_mul(0x517cc1b727220a95);
    }
    h0 ^= h2.rotate_left(23);
    h1 ^= h3.rotate_right(19);
    h0 = h0.wrapping_mul(0x517cc1b727220a95) ^ h1.rotate_left(17);
    h1 = h1.wrapping_mul(0x9e3779b97f4a7c15) ^ h0.rotate_right(29);
    (h0, h1)
}

pub struct Archive<'a> {
    pub members: Vec<ArchiveMember<'a>>,
    pub indexed: bool,
    raw: &'a [u8],
    symtab: Option<(&'a [u8], bool)>,
    sym_strings_start: usize,
    sym_count: usize,
    lazy: bool,
    built: bool,
    linear_checked_cache: bool,
    linear_scans: u8,
    slots: Arc<[SymSlot]>,
    manual_entries: Vec<(&'a [u8], usize)>,
    manual_slots: Vec<u32>,
    member_by_off: IntMap<usize>,
}

impl<'a> Archive<'a> {
    pub fn lookup(&mut self, name: &str) -> Option<usize> {
        let key = name.as_bytes();
        if self.lazy {
            let member_off = self.lookup_symtab_offset(key)?;
            return self.materialize_member(member_off);
        }
        if !self.built && self.symtab.is_some() {
            if let Some(member_off) = self.lookup_symtab_offset(key) {
                return self.member_by_off.get(member_off as u64).copied();
            }
            return None;
        }
        self.lookup_manual(key)
    }

    fn lookup_symtab_linear(&self, key: &[u8]) -> Option<usize> {
        let (table, is_64) = self.symtab?;
        let key_len = key.len();
        if key_len == 0 || self.sym_count == 0 {
            return None;
        }
        let first = key[0];
        let last = key[key_len - 1];
        let entry_bytes = if is_64 { 8 } else { 4 };
        let offsets_start = entry_bytes;
        let strings = &table[self.sym_strings_start..];
        let mut pos = 0usize;
        for sym_idx in 0..self.sym_count {
            if pos >= strings.len() {
                break;
            }
            let rel_nul = find_nul(&strings[pos..]).unwrap_or(strings.len() - pos);
            if rel_nul == key_len && strings[pos] == first && strings[pos + key_len - 1] == last && &strings[pos..pos + key_len] == key {
                let at = offsets_start + sym_idx * entry_bytes;
                let member_off = if is_64 {
                    u64::from_be_bytes(table[at..at + 8].try_into().expect("8 bytes")) as usize
                } else {
                    u32::from_be_bytes(table[at..at + 4].try_into().expect("4 bytes")) as usize
                };
                return Some(member_off);
            }
            pos += rel_nul + 1;
        }
        None
    }

    fn try_attach_cached(&mut self) -> bool {
        let Some((table, is_64)) = self.symtab else { return false };
        let has_entries = ARCHIVE_INDEX_CACHE.lock().map(|c| !c.is_empty()).unwrap_or(false);
        if !has_entries {
            return false;
        }
        let digest = fast_table_digest(table);
        if let Ok(cache) = ARCHIVE_INDEX_CACHE.lock()
            && let Some(hit) = cache.iter().find(|entry| {
                entry.raw_len == self.raw.len()
                    && entry.table_len == table.len()
                    && entry.sym_count == self.sym_count
                    && entry.is_64 == is_64
                    && entry.digest == digest
            })
        {
            self.slots = Arc::clone(&hit.slots);
            self.built = true;
            return true;
        }
        false
    }

    fn lookup_symtab_offset(&mut self, key: &[u8]) -> Option<usize> {
        if !self.built {
            if !self.linear_checked_cache {
                self.linear_checked_cache = true;
                if self.try_attach_cached() {
                    return self.lookup_symtab_indexed(key);
                }
                if let Some((table, _)) = self.symtab
                    && self.sym_count >= 512
                    && !mark_archive_seen((self.raw.len(), table.len(), self.sym_count))
                {
                    self.linear_scans = 1;
                    return self.lookup_symtab_linear(key);
                }
            } else if self.linear_scans > 0 && self.linear_scans < LINEAR_SCAN_BUDGET {
                self.linear_scans += 1;
                return self.lookup_symtab_linear(key);
            }
            self.build_compact_index();
        }
        self.lookup_symtab_indexed(key)
    }

    fn lookup_symtab_indexed(&self, key: &[u8]) -> Option<usize> {
        let (table, _) = self.symtab?;
        if self.slots.is_empty() {
            return None;
        }
        let strings = &table[self.sym_strings_start..];
        let hash = fx_hash_bytes(key) as u32;
        let mask = self.slots.len() - 1;
        let mut idx = (hash as usize) & mask;
        loop {
            let slot = self.slots[idx];
            if slot.str_off == u32::MAX {
                return None;
            }
            if slot.hash == hash {
                let start = slot.str_off as usize;
                let end = start + key.len();
                if end < strings.len() && strings[end] == 0 && &strings[start..end] == key {
                    return Some(slot.member_off as usize);
                }
            }
            idx = (idx + 1) & mask;
        }
    }

    fn build_compact_index(&mut self) {
        self.built = true;
        let Some((table, is_64)) = self.symtab else { return };
        let count = self.sym_count;
        if count == 0 {
            return;
        }
        let digest = fast_table_digest(table);
        if let Ok(cache) = ARCHIVE_INDEX_CACHE.lock()
            && let Some(hit) = cache.iter().find(|entry| {
                entry.raw_len == self.raw.len()
                    && entry.table_len == table.len()
                    && entry.sym_count == count
                    && entry.is_64 == is_64
                    && entry.digest == digest
            })
        {
            self.slots = Arc::clone(&hit.slots);
            return;
        }
        let entry_bytes = if is_64 { 8 } else { 4 };
        let offsets_start = entry_bytes;
        let strings = &table[self.sym_strings_start..];
        let cap = (count * 2).next_power_of_two().max(64);
        let mask = cap - 1;
        let mut slots = vec![EMPTY_SLOT; cap];
        let mut pos = 0usize;
        for sym_idx in 0..count {
            if pos >= strings.len() {
                break;
            }
            let rel_nul = find_nul(&strings[pos..]).unwrap_or(strings.len() - pos);
            let name = &strings[pos..pos + rel_nul];
            let str_off = pos as u32;
            pos += rel_nul + 1;
            if name.is_empty() {
                continue;
            }
            let at = offsets_start + sym_idx * entry_bytes;
            let member_off = if is_64 {
                u64::from_be_bytes(table[at..at + 8].try_into().expect("8 bytes")) as u32
            } else {
                u32::from_be_bytes(table[at..at + 4].try_into().expect("4 bytes"))
            };
            let hash = fx_hash_bytes(name) as u32;
            let mut slot = (hash as usize) & mask;
            loop {
                let cur = slots[slot];
                if cur.str_off == u32::MAX {
                    slots[slot] = SymSlot { hash, str_off, member_off };
                    break;
                }
                if cur.hash == hash {
                    let s = cur.str_off as usize;
                    let e = s + name.len();
                    if e < strings.len() && strings[e] == 0 && &strings[s..e] == name {
                        break;
                    }
                }
                slot = (slot + 1) & mask;
            }
        }
        let shared: Arc<[SymSlot]> = Arc::from(slots);
        if let Ok(mut cache) = ARCHIVE_INDEX_CACHE.lock() {
            if cache.len() >= ARCHIVE_CACHE_MAX {
                cache.remove(0);
            }
            cache.push(CachedSymIndex {
                raw_len: self.raw.len(),
                table_len: table.len(),
                sym_count: count,
                is_64,
                digest,
                slots: Arc::clone(&shared),
            });
        }
        self.slots = shared;
    }

    fn materialize_member(&mut self, header_offset: usize) -> Option<usize> {
        if let Some(&idx) = self.member_by_off.get(header_offset as u64) {
            return Some(idx);
        }
        if header_offset + HEADER_BYTES > self.raw.len() {
            return None;
        }
        let header = &self.raw[header_offset..header_offset + HEADER_BYTES];
        if header[58] != 0x60 || header[59] != 0x0a {
            return None;
        }
        let size = parse_ascii_usize(&header[48..58])?;
        let data_start = header_offset + HEADER_BYTES;
        let data_end = data_start.checked_add(size)?;
        if data_end > self.raw.len() {
            return None;
        }
        let raw_name = &header[..16];
        let trimmed = std::str::from_utf8(raw_name).unwrap_or("").trim_end();
        let data = if let Some(rest) = trimmed.strip_prefix("#1/") {
            let name_len = rest.parse::<usize>().ok()?;
            if name_len > size {
                return None;
            }
            &self.raw[data_start + name_len..data_end]
        } else {
            &self.raw[data_start..data_end]
        };
        if !is_elf_object(data) {
            return None;
        }
        let idx = self.members.len();
        self.members.push(ArchiveMember {
            name: String::new(),
            bytes: data,
            header_offset,
        });
        self.member_by_off.insert(header_offset as u64, idx);
        Some(idx)
    }

    fn lookup_manual(&self, key: &[u8]) -> Option<usize> {
        if self.manual_slots.is_empty() {
            return None;
        }
        let mask = self.manual_slots.len() - 1;
        let mut slot = (fx_hash_bytes(key) as usize) & mask;
        loop {
            let entry = self.manual_slots[slot];
            if entry == 0 {
                return None;
            }
            let (stored, member) = self.manual_entries[(entry - 1) as usize];
            if stored == key {
                return Some(member);
            }
            slot = (slot + 1) & mask;
        }
    }

    pub fn insert_symbol(&mut self, key: &'a [u8], member: usize) {
        if self.manual_slots.is_empty() || (self.manual_entries.len() + 1) * 10 >= self.manual_slots.len() * 7 {
            let next_cap = (self.manual_slots.len() * 2).max(64);
            self.grow_manual(next_cap);
        }
        let mask = self.manual_slots.len() - 1;
        let mut slot = (fx_hash_bytes(key) as usize) & mask;
        loop {
            let entry = self.manual_slots[slot];
            if entry == 0 {
                let idx = self.manual_entries.len();
                self.manual_entries.push((key, member));
                self.manual_slots[slot] = (idx + 1) as u32;
                return;
            }
            if self.manual_entries[(entry - 1) as usize].0 == key {
                return;
            }
            slot = (slot + 1) & mask;
        }
    }

    fn grow_manual(&mut self, next_cap: usize) {
        let mut next = vec![0u32; next_cap];
        let mask = next_cap - 1;
        for (idx, &(key, _)) in self.manual_entries.iter().enumerate() {
            let mut slot = (fx_hash_bytes(key) as usize) & mask;
            while next[slot] != 0 {
                slot = (slot + 1) & mask;
            }
            next[slot] = (idx + 1) as u32;
        }
        self.manual_slots = next;
    }
}

pub fn is_archive(bytes: &[u8]) -> bool {
    bytes.len() >= ARCHIVE_MAGIC.len() && &bytes[..ARCHIVE_MAGIC.len()] == ARCHIVE_MAGIC
}

pub fn is_elf_object(bytes: &[u8]) -> bool {
    bytes.len() >= ELF_MAGIC.len() && bytes[..ELF_MAGIC.len()] == ELF_MAGIC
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

fn parse_symtab_header(table: &[u8], is_64: bool) -> Option<(usize, usize)> {
    let entry_bytes = if is_64 { 8 } else { 4 };
    if table.len() < entry_bytes {
        return None;
    }
    let count = if is_64 {
        u64::from_be_bytes(table[..8].try_into().ok()?) as usize
    } else {
        u32::from_be_bytes(table[..4].try_into().ok()?) as usize
    };
    let strings_start = entry_bytes.checked_add(count.checked_mul(entry_bytes)?)?;
    if strings_start > table.len() {
        return None;
    }
    Some((count, strings_start))
}

pub fn parse_archive(bytes: &[u8]) -> Result<Vec<ArchiveMember<'_>>, JitError> {
    Ok(parse_archive_eager(bytes)?.members)
}

pub fn parse_archive_indexed(bytes: &[u8]) -> Result<Archive<'_>, JitError> {
    if !is_archive(bytes) {
        return Err(ar_err("not an ar archive (missing !<arch>\n magic)".to_string()));
    }
    let mut pos = ARCHIVE_MAGIC.len();
    let mut symtab: Option<(&[u8], bool)> = None;
    let mut sym_count = 0usize;
    let mut sym_strings_start = 0usize;

    for _ in 0..3 {
        if pos + HEADER_BYTES > bytes.len() {
            break;
        }
        let header = &bytes[pos..pos + HEADER_BYTES];
        if header[58] != 0x60 || header[59] != 0x0a {
            return Err(ar_err(format!("corrupt ar member header at offset {pos}")));
        }
        let size = parse_ascii_usize(&header[48..58]).ok_or_else(|| ar_err(format!("invalid ar member size at offset {pos}")))?;
        let data_start = pos + HEADER_BYTES;
        let data_end = data_start
            .checked_add(size)
            .ok_or_else(|| ar_err("ar member size overflow".to_string()))?;
        if data_end > bytes.len() {
            return Err(ar_err(format!("truncated ar member at offset {pos}")));
        }
        let data = &bytes[data_start..data_end];
        let raw_name = &header[..16];
        let trimmed = std::str::from_utf8(raw_name).unwrap_or("").trim_end();
        pos = data_end + (size & 1);
        if trimmed == "/" {
            if let Some((count, strings_start)) = parse_symtab_header(data, false) {
                symtab = Some((data, false));
                sym_count = count;
                sym_strings_start = strings_start;
            }
            continue;
        }
        if trimmed == "/SYM64/" {
            if let Some((count, strings_start)) = parse_symtab_header(data, true) {
                symtab = Some((data, true));
                sym_count = count;
                sym_strings_start = strings_start;
            }
            continue;
        }
        if trimmed == "//" {
            continue;
        }
        break;
    }

    if symtab.is_some() {
        return Ok(Archive {
            members: Vec::new(),
            indexed: true,
            raw: bytes,
            symtab,
            sym_strings_start,
            sym_count,
            lazy: true,
            built: false,
            linear_checked_cache: false,
            linear_scans: 0,
            slots: Arc::from([] as [SymSlot; 0]),
            manual_entries: Vec::new(),
            manual_slots: Vec::new(),
            member_by_off: IntMap::new(),
        });
    }

    parse_archive_eager(bytes)
}

fn parse_archive_eager(bytes: &[u8]) -> Result<Archive<'_>, JitError> {
    if !is_archive(bytes) {
        return Err(ar_err("not an ar archive (missing !<arch>\n magic)".to_string()));
    }
    let mut pos = ARCHIVE_MAGIC.len();
    let mut long_names: Option<&[u8]> = None;
    let mut symtab: Option<(&[u8], bool)> = None;
    let mut sym_count = 0usize;
    let mut sym_strings_start = 0usize;
    let mut members = Vec::new();
    let mut member_by_off = IntMap::new();

    while pos < bytes.len() {
        if pos + HEADER_BYTES > bytes.len() {
            break;
        }
        let header_offset = pos;
        let header = &bytes[pos..pos + HEADER_BYTES];
        if header[58] != 0x60 || header[59] != 0x0a {
            return Err(ar_err(format!("corrupt ar member header at offset {pos}")));
        }
        let raw_name = &header[..16];
        let size = parse_ascii_usize(&header[48..58]).ok_or_else(|| ar_err(format!("invalid ar member size at offset {pos}")))?;
        let data_start = pos + HEADER_BYTES;
        let data_end = data_start
            .checked_add(size)
            .ok_or_else(|| ar_err("ar member size overflow".to_string()))?;
        if data_end > bytes.len() {
            return Err(ar_err(format!("truncated ar member at offset {pos}")));
        }
        let data = &bytes[data_start..data_end];
        pos = data_end + (size & 1);

        let trimmed = std::str::from_utf8(raw_name).unwrap_or("").trim_end();
        if trimmed == "/" {
            if let Some((count, strings_start)) = parse_symtab_header(data, false) {
                symtab = Some((data, false));
                sym_count = count;
                sym_strings_start = strings_start;
            }
            continue;
        }
        if trimmed == "/SYM64/" {
            if let Some((count, strings_start)) = parse_symtab_header(data, true) {
                symtab = Some((data, true));
                sym_count = count;
                sym_strings_start = strings_start;
            }
            continue;
        }
        if trimmed == "//" {
            long_names = Some(data);
            continue;
        }
        if let Some(rest) = trimmed.strip_prefix("#1/") {
            let name_len = rest
                .parse::<usize>()
                .map_err(|_| ar_err(format!("invalid BSD extended name length: {trimmed}")))?;
            if name_len > data.len() {
                return Err(ar_err("BSD extended name exceeds member payload".to_string()));
            }
            let payload = &data[name_len..];
            if !is_elf_object(payload) {
                continue;
            }
            let name_raw = &data[..name_len];
            let name_end = name_raw.iter().position(|&b| b == 0).unwrap_or(name_raw.len());
            let name = String::from_utf8_lossy(&name_raw[..name_end]).into_owned();
            let idx = members.len();
            member_by_off.insert(header_offset as u64, idx);
            members.push(ArchiveMember {
                name,
                bytes: payload,
                header_offset,
            });
            continue;
        }
        if !is_elf_object(data) {
            continue;
        }
        let name = if let Some(off_str) = trimmed.strip_prefix('/') {
            let off = off_str
                .parse::<usize>()
                .map_err(|_| ar_err(format!("invalid GNU long name offset: {trimmed}")))?;
            let table = long_names.ok_or_else(|| ar_err("GNU long name without // table".to_string()))?;
            if off >= table.len() {
                return Err(ar_err("GNU long name offset out of range".to_string()));
            }
            let tail = &table[off..];
            let end = tail.iter().position(|&b| b == 0x0a || b == 0).unwrap_or(tail.len());
            let slice = &tail[..end];
            let slice = slice.strip_suffix(b"/").unwrap_or(slice);
            String::from_utf8_lossy(slice).into_owned()
        } else {
            trimmed.trim_end_matches('/').to_string()
        };
        let idx = members.len();
        member_by_off.insert(header_offset as u64, idx);
        members.push(ArchiveMember {
            name,
            bytes: data,
            header_offset,
        });
    }
    let indexed = symtab.is_some();
    Ok(Archive {
        members,
        indexed,
        raw: bytes,
        symtab,
        sym_strings_start,
        sym_count,
        lazy: false,
        built: false,
        linear_checked_cache: false,
        linear_scans: 0,
        slots: Arc::from([] as [SymSlot; 0]),
        manual_entries: Vec::new(),
        manual_slots: Vec::new(),
        member_by_off,
    })
}

pub fn build_archive(entries: &[(&str, &[u8])], symbols: &[(&str, usize)]) -> Vec<u8> {
    let mut long_names = Vec::new();
    let mut name_specs: Vec<String> = Vec::with_capacity(entries.len());
    for &(name, _) in entries {
        if name.len() <= SHORT_NAME_BYTES_MAX && !name.contains(' ') {
            name_specs.push(format!("{name}/"));
        } else {
            let offset = long_names.len();
            long_names.extend_from_slice(name.as_bytes());
            long_names.extend_from_slice(b"/\n");
            name_specs.push(format!("/{offset}"));
        }
    }
    let member_bytes = |len: usize| HEADER_BYTES + len + (len & 1);
    let mut table_names = Vec::new();
    for &(symbol, _) in symbols {
        table_names.extend_from_slice(symbol.as_bytes());
        table_names.push(0);
    }
    let table_len = 4 + 4 * symbols.len() + table_names.len();
    let mut cursor = ARCHIVE_MAGIC.len();
    if !symbols.is_empty() {
        cursor += member_bytes(table_len);
    }
    if !long_names.is_empty() {
        cursor += member_bytes(long_names.len());
    }
    let mut member_offsets = Vec::with_capacity(entries.len());
    for &(_, bytes) in entries {
        member_offsets.push(cursor);
        cursor += member_bytes(bytes.len());
    }
    let mut out = Vec::with_capacity(cursor);
    out.extend_from_slice(ARCHIVE_MAGIC);
    if !symbols.is_empty() {
        let mut table = Vec::with_capacity(table_len);
        let count = u32::try_from(symbols.len()).expect("archive symbol count fits u32");
        table.extend_from_slice(&count.to_be_bytes());
        for &(_, member) in symbols {
            let offset = u32::try_from(member_offsets[member]).expect("archive offsets fit u32");
            table.extend_from_slice(&offset.to_be_bytes());
        }
        table.extend_from_slice(&table_names);
        push_member(&mut out, "/", &table);
    }
    if !long_names.is_empty() {
        push_member(&mut out, "//", &long_names);
    }
    for (spec, &(_, bytes)) in name_specs.iter().zip(entries) {
        push_member(&mut out, spec, bytes);
    }
    assert_eq!(out.len(), cursor);
    out
}

fn push_member(out: &mut Vec<u8>, name_field: &str, payload: &[u8]) {
    let header = format!(
        "{:<16}{:<12}{:<6}{:<6}{:<8}{:<10}\x60\n",
        name_field,
        0,
        0,
        0,
        100644,
        payload.len()
    );
    assert_eq!(header.len(), HEADER_BYTES);
    out.extend_from_slice(header.as_bytes());
    out.extend_from_slice(payload);
    if payload.len() & 1 == 1 {
        out.push(0x0a);
    }
}
