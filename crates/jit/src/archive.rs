use crate::JitError;
use crate::table::{find_nul, fx_hash_bytes};

const AR_MAGIC: &[u8; 8] = b"!<arch>\n";
const ARCHIVE_MAGIC: &[u8; 8] = AR_MAGIC;
const THIN_MAGIC: &[u8; 8] = b"!<thin>\n";
const HEADER_LEN: usize = 60;
const HEADER_BYTES: usize = HEADER_LEN;
const SHORT_NAME_BYTES_MAX: usize = 15;

#[derive(Clone)]
pub struct ArchiveMember<'a> {
    pub name: String,
    pub bytes: &'a [u8],
    pub header_offset: usize,
}

pub struct Archive<'a> {
    pub members: Vec<ArchiveMember<'a>>,
    pub indexed: bool,
    symtab: Option<(&'a [u8], bool)>,
    built: bool,
    entries: Vec<(u64, &'a [u8], u32)>,
    slots: Vec<u64>,
}

impl<'a> Archive<'a> {
    pub fn lookup(&mut self, name: &str) -> Option<usize> {
        if !self.built {
            self.build_index();
        }
        if self.slots.is_empty() {
            return None;
        }
        let key = name.as_bytes();
        let hash = fx_hash_bytes(key);
        let tag = hash & 0xffff_ffff_0000_0000;
        let mask = self.slots.len() - 1;
        let mut slot = (hash as usize) & mask;
        loop {
            let entry = self.slots[slot];
            if entry == 0 {
                return None;
            }
            if (entry & 0xffff_ffff_0000_0000) == tag {
                let (_, stored, member) = self.entries[(entry as u32 - 1) as usize];
                if stored == key {
                    return Some(member as usize);
                }
            }
            slot = (slot + 1) & mask;
        }
    }

    pub fn insert_symbol(&mut self, key: &'a [u8], member: usize) {
        self.built = true;
        if self.slots.is_empty() {
            self.slots = vec![0u64; 64];
        } else if (self.entries.len() + 1) * 2 > self.slots.len() {
            let new_cap = (self.slots.len() * 2).max(64);
            self.rehash(new_cap);
        }
        self.insert_raw(key, member as u32);
    }

    fn insert_raw(&mut self, key: &'a [u8], member: u32) {
        let hash = fx_hash_bytes(key);
        let tag = hash & 0xffff_ffff_0000_0000;
        let mask = self.slots.len() - 1;
        let mut slot = (hash as usize) & mask;
        loop {
            let entry = self.slots[slot];
            if entry == 0 {
                let idx = self.entries.len() as u64;
                self.entries.push((hash, key, member));
                self.slots[slot] = tag | (idx + 1);
                return;
            }
            if (entry & 0xffff_ffff_0000_0000) == tag && self.entries[(entry as u32 - 1) as usize].1 == key {
                return;
            }
            slot = (slot + 1) & mask;
        }
    }

    fn rehash(&mut self, cap: usize) {
        let mut slots = vec![0u64; cap];
        let mask = cap - 1;
        for (idx, &(hash, _, _)) in self.entries.iter().enumerate() {
            let tag = hash & 0xffff_ffff_0000_0000;
            let mut slot = (hash as usize) & mask;
            while slots[slot] != 0 {
                slot = (slot + 1) & mask;
            }
            slots[slot] = tag | (idx as u64 + 1);
        }
        self.slots = slots;
    }

    fn build_index(&mut self) {
        self.built = true;
        let Some((data, is_64)) = self.symtab else {
            return;
        };
        let entry_len = if is_64 { 8 } else { 4 };
        if data.len() < entry_len {
            return;
        }
        let count = if is_64 {
            u64::from_be_bytes(data[..8].try_into().expect("8")) as usize
        } else {
            u32::from_be_bytes(data[..4].try_into().expect("4")) as usize
        };
        let Some(offsets_end) = entry_len.checked_add(count.saturating_mul(entry_len)) else {
            return;
        };
        if offsets_end > data.len() || count == 0 {
            return;
        }
        let cap = (count.saturating_mul(2)).next_power_of_two().max(16);
        self.entries.reserve(count);
        self.slots = vec![0u64; cap];
        let mut name_pos = offsets_end;
        let mut last_off = usize::MAX;
        let mut last_member = None;
        for entry in 0..count {
            let off_at = entry_len + entry * entry_len;
            let member_off = if is_64 {
                u64::from_be_bytes(data[off_at..off_at + 8].try_into().expect("8")) as usize
            } else {
                u32::from_be_bytes(data[off_at..off_at + 4].try_into().expect("4")) as usize
            };
            if name_pos >= data.len() {
                break;
            }
            let nul = find_nul(&data[name_pos..]).unwrap_or(data.len() - name_pos);
            let name = &data[name_pos..name_pos + nul];
            name_pos = (name_pos + nul + 1).min(data.len());
            if name.is_empty() {
                continue;
            }
            let member = if member_off == last_off {
                last_member
            } else {
                last_off = member_off;
                last_member = self.members.binary_search_by_key(&member_off, |m| m.header_offset).ok();
                last_member
            };
            if let Some(m) = member {
                self.insert_raw(name, m as u32);
            }
        }
    }
}

pub fn is_archive(bytes: &[u8]) -> bool {
    bytes.len() >= 8 && &bytes[..8] == AR_MAGIC
}

fn ar_err(msg: impl Into<String>) -> JitError {
    JitError::ElfInvalid { reason: msg.into() }
}

fn parse_decimal(field: &[u8]) -> Result<usize, JitError> {
    let text = std::str::from_utf8(field)
        .map_err(|_| ar_err("archive header field is not UTF-8".to_string()))?
        .trim();
    text.parse::<usize>()
        .map_err(|_| ar_err(format!("invalid archive decimal field '{text}'")))
}

fn is_elf_object(bytes: &[u8]) -> bool {
    bytes.len() >= 18 && &bytes[..4] == b"ELF" && bytes[4] == 2 && bytes[5] == 1 && u16::from_le_bytes([bytes[16], bytes[17]]) == 1
}

pub fn parse_archive(bytes: &[u8]) -> Result<Vec<ArchiveMember<'_>>, JitError> {
    Ok(parse_archive_indexed(bytes)?.members)
}

pub fn parse_archive_indexed(bytes: &[u8]) -> Result<Archive<'_>, JitError> {
    if bytes.len() >= 8 && &bytes[..8] == THIN_MAGIC {
        return Err(ar_err("thin archives are not supported".to_string()));
    }
    if !is_archive(bytes) {
        return Err(ar_err("not an ar archive".to_string()));
    }
    let mut pos = 8usize;
    let mut long_names: Option<&[u8]> = None;
    let mut symtab: Option<(&[u8], bool)> = None;
    let mut members = Vec::new();
    while pos + HEADER_LEN <= bytes.len() {
        let header_offset = pos;
        let hdr = &bytes[pos..pos + HEADER_LEN];
        if &hdr[58..60] != b"`\n" {
            return Err(ar_err(format!("corrupt ar member header magic at offset {pos}")));
        }
        let raw_name = &hdr[0..16];
        let size = parse_decimal(&hdr[48..58])?;
        let data_start = pos + HEADER_LEN;
        let data_end = data_start
            .checked_add(size)
            .ok_or_else(|| ar_err("archive member size overflow".to_string()))?;
        if data_end > bytes.len() {
            return Err(ar_err(format!("archive member extends past EOF ({data_end} > {})", bytes.len())));
        }
        let mut data = &bytes[data_start..data_end];
        pos = data_end + (size & 1);

        let trimmed = std::str::from_utf8(raw_name)
            .map_err(|_| ar_err("archive member name not UTF-8".to_string()))?
            .trim_end_matches(' ');

        if trimmed == "/" {
            if symtab.is_none() {
                symtab = Some((data, false));
            }
            continue;
        }
        if trimmed == "/SYM64/" {
            symtab = Some((data, true));
            continue;
        }
        if trimmed == "//" {
            long_names = Some(data);
            continue;
        }
        if trimmed == "__.SYMDEF" || trimmed == "__.SYMDEF SORTED" {
            continue;
        }

        let name = if let Some(rest) = trimmed.strip_prefix("#1/") {
            let nlen = rest
                .parse::<usize>()
                .map_err(|_| ar_err(format!("bad BSD long name length '{trimmed}'")))?;
            if nlen > data.len() {
                return Err(ar_err("BSD long name past member end".to_string()));
            }
            let nbytes = &data[..nlen];
            let end = nbytes.iter().position(|&b| b == 0).unwrap_or(nlen);
            let s = String::from_utf8_lossy(&nbytes[..end]).into_owned();
            data = &data[nlen..];
            s
        } else if let Some(rest) = trimmed.strip_prefix('/') {
            let off = rest
                .trim_end_matches('/')
                .parse::<usize>()
                .map_err(|_| ar_err(format!("bad GNU long name offset '{trimmed}'")))?;
            let table = long_names.ok_or_else(|| ar_err("GNU long name without // table".to_string()))?;
            if off >= table.len() {
                return Err(ar_err("GNU long name offset out of range".to_string()));
            }
            let tail = &table[off..];
            let end = tail.iter().position(|&b| b == b'\n' || b == 0).unwrap_or(tail.len());
            let slice = &tail[..end];
            let slice = slice.strip_suffix(b"/").unwrap_or(slice);
            String::from_utf8_lossy(slice).into_owned()
        } else {
            trimmed.trim_end_matches('/').to_string()
        };

        if !is_elf_object(data) {
            continue;
        }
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
        symtab,
        built: false,
        entries: Vec::new(),
        slots: Vec::new(),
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
        out.push(b'\n');
    }
}
