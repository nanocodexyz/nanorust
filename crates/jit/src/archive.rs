use std::collections::BTreeMap;

use crate::JitError;

pub const ARCHIVE_MAGIC: &[u8; 8] = b"!<arch>\n";
const HEADER_BYTES: usize = 60;
const NAME_FIELD_BYTES: usize = 16;
const SHORT_NAME_BYTES_MAX: usize = 15;

pub struct ArchiveMember<'a> {
    pub name: String,
    pub header_offset: usize,
    pub bytes: &'a [u8],
}

pub struct Archive<'a> {
    pub members: Vec<ArchiveMember<'a>>,
    pub index: BTreeMap<String, usize>,
    pub indexed: bool,
}

fn archive_err(reason: impl Into<String>) -> JitError {
    JitError::ElfInvalid { reason: reason.into() }
}

pub fn is_archive(bytes: &[u8]) -> bool {
    bytes.starts_with(ARCHIVE_MAGIC)
}

enum SymbolTable<'a> {
    Gnu32(&'a [u8]),
    Gnu64(&'a [u8]),
}

fn read_be(bytes: &[u8], at: usize, width: usize) -> Result<usize, JitError> {
    let field = bytes
        .get(at..at + width)
        .ok_or_else(|| archive_err("archive symbol table truncated"))?;
    let mut value = 0u64;
    for &byte in field {
        value = (value << 8) | u64::from(byte);
    }
    usize::try_from(value).map_err(|_| archive_err("archive symbol table offset overflow"))
}

fn decode_symbol_table(table: &[u8], width: usize, by_offset: &BTreeMap<usize, usize>) -> Result<BTreeMap<String, usize>, JitError> {
    let count = read_be(table, 0, width)?;
    let names_at = width
        .checked_add(
            count
                .checked_mul(width)
                .ok_or_else(|| archive_err("archive symbol count overflow"))?,
        )
        .ok_or_else(|| archive_err("archive symbol count overflow"))?;
    if names_at > table.len() {
        return Err(archive_err("archive symbol table truncated"));
    }
    let mut names = table[names_at..].split(|&b| b == 0);
    let mut index = BTreeMap::new();
    for entry in 0..count {
        let offset = read_be(table, width + entry * width, width)?;
        let name = names.next().ok_or_else(|| archive_err("archive symbol names truncated"))?;
        let Some(&member) = by_offset.get(&offset) else {
            return Err(archive_err(format!("archive symbol points at offset {offset} with no member")));
        };
        let name = String::from_utf8_lossy(name).into_owned();
        index.entry(name).or_insert(member);
    }
    Ok(index)
}

pub fn parse_archive(bytes: &[u8]) -> Result<Vec<ArchiveMember<'_>>, JitError> {
    Ok(parse_archive_indexed(bytes)?.members)
}

pub fn parse_archive_indexed(bytes: &[u8]) -> Result<Archive<'_>, JitError> {
    if !is_archive(bytes) {
        return Err(archive_err("not a Unix archive"));
    }
    let mut pos = ARCHIVE_MAGIC.len();
    let mut strtab: &[u8] = &[];
    let mut symbols: Option<SymbolTable<'_>> = None;
    let mut members = Vec::new();
    while pos + HEADER_BYTES <= bytes.len() {
        let header_offset = pos;
        let hdr = &bytes[pos..pos + HEADER_BYTES];
        if &hdr[58..60] != b"\x60\n" {
            return Err(archive_err(format!("invalid archive member header magic at offset {pos}")));
        }
        let raw_name = std::str::from_utf8(&hdr[0..NAME_FIELD_BYTES])
            .map_err(|_| archive_err("non-UTF8 archive member name"))?
            .trim_end_matches(' ');
        let size_str = std::str::from_utf8(&hdr[48..58])
            .map_err(|_| archive_err("non-UTF8 archive member size"))?
            .trim();
        let size = size_str
            .parse::<usize>()
            .map_err(|_| archive_err(format!("invalid archive member size {size_str:?}")))?;
        let data_start = pos + HEADER_BYTES;
        let data_end = data_start
            .checked_add(size)
            .ok_or_else(|| archive_err("archive member size overflow"))?;
        if data_end > bytes.len() {
            return Err(archive_err("truncated archive member"));
        }
        let mut payload = &bytes[data_start..data_end];
        pos = data_end + (size & 1);
        match raw_name {
            "/" => {
                symbols = Some(SymbolTable::Gnu32(payload));
                continue;
            }
            "/SYM64/" => {
                symbols = Some(SymbolTable::Gnu64(payload));
                continue;
            }
            "__.SYMDEF" | "__.SYMDEF SORTED" => continue,
            "//" => {
                strtab = payload;
                continue;
            }
            _ => {}
        }
        let name = if let Some(rest) = raw_name.strip_prefix("#1/") {
            let name_len = rest
                .parse::<usize>()
                .map_err(|_| archive_err(format!("invalid BSD archive extended name length {rest:?}")))?;
            if name_len > payload.len() {
                return Err(archive_err("truncated BSD archive extended name"));
            }
            let name_bytes = &payload[..name_len];
            payload = &payload[name_len..];
            let trimmed = match name_bytes.iter().position(|&b| b == 0) {
                Some(end) => &name_bytes[..end],
                None => name_bytes,
            };
            String::from_utf8_lossy(trimmed).into_owned()
        } else if let Some(rest) = raw_name.strip_prefix('/') {
            let off = rest
                .parse::<usize>()
                .map_err(|_| archive_err(format!("invalid GNU archive name offset {rest:?}")))?;
            if off >= strtab.len() {
                return Err(archive_err("archive name offset past string table"));
            }
            let tail = &strtab[off..];
            let end = tail.iter().position(|&b| b == b'\n' || b == b'/').unwrap_or(tail.len());
            String::from_utf8_lossy(&tail[..end]).into_owned()
        } else {
            raw_name.trim_end_matches('/').to_string()
        };
        members.push(ArchiveMember {
            name,
            header_offset,
            bytes: payload,
        });
    }
    let by_offset: BTreeMap<usize, usize> = members.iter().enumerate().map(|(at, m)| (m.header_offset, at)).collect();
    let (index, indexed) = match symbols {
        Some(SymbolTable::Gnu32(table)) => (decode_symbol_table(table, 4, &by_offset)?, true),
        Some(SymbolTable::Gnu64(table)) => (decode_symbol_table(table, 8, &by_offset)?, true),
        None => (BTreeMap::new(), false),
    };
    Ok(Archive { members, index, indexed })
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
