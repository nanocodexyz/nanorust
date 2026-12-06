use crate::elf;

const MAGIC: &[u8] = b"!<arch>\n";
const THIN_MAGIC: &[u8] = b"!<thin>\n";
const MEMBER_HEADER_BYTES: usize = 60;

pub struct Archive<'a> {
    pub file: u32,
    pub bytes: &'a [u8],
    pub symbols: Vec<(&'a [u8], u32)>,
    long_names: &'a [u8],
    pub has_index: bool,
}

pub fn is_archive(bytes: &[u8]) -> bool {
    bytes.starts_with(MAGIC)
}

pub fn is_thin(bytes: &[u8]) -> bool {
    bytes.starts_with(THIN_MAGIC)
}

pub struct Member<'a> {
    pub offset: u32,
    pub name: &'a [u8],
    pub data: &'a [u8],
    pub next: usize,
}

fn decimal(field: &[u8]) -> Option<u64> {
    let text = std::str::from_utf8(field).ok()?.trim();
    text.parse().ok()
}

impl<'a> Archive<'a> {
    pub fn parse(file: u32, bytes: &'a [u8]) -> Result<Archive<'a>, &'static str> {
        let mut archive = Archive {
            file,
            bytes,
            symbols: Vec::new(),
            long_names: &[],
            has_index: false,
        };
        let mut at = MAGIC.len();
        while at < bytes.len() {
            let member = archive.member_at(at)?;
            match member.name {
                b"/" => {
                    archive.symbols = gnu_index(member.data, 4)?;
                    archive.has_index = true;
                }
                b"/SYM64/" => {
                    archive.symbols = gnu_index(member.data, 8)?;
                    archive.has_index = true;
                }
                b"//" => archive.long_names = member.data,
                _ => break,
            }
            at = member.next;
        }
        Ok(archive)
    }

    pub fn first_member(&self) -> usize {
        MAGIC.len()
    }

    pub fn member_at(&self, at: usize) -> Result<Member<'a>, &'static str> {
        let bytes = self.bytes;
        if at + MEMBER_HEADER_BYTES > bytes.len() {
            return Err("archive member header out of bounds");
        }
        let header = &bytes[at..at + MEMBER_HEADER_BYTES];
        if header[58..60] != *b"\x60\n" {
            return Err("archive member header magic");
        }
        let size = decimal(&header[48..58]).ok_or("archive member size")? as usize;
        let start = at + MEMBER_HEADER_BYTES;
        if start.checked_add(size).is_none_or(|end| end > bytes.len()) {
            return Err("archive member data out of bounds");
        }
        let raw = &header[..16];
        let name = if raw[0] == b'/' && raw.get(1).is_some_and(|byte| byte.is_ascii_digit()) {
            let offset = decimal(&raw[1..]).ok_or("archive long name offset")? as usize;
            let rest = self.long_names.get(offset..).ok_or("archive long name out of range")?;
            let end = rest.iter().position(|&byte| byte == b'\n').unwrap_or(rest.len());
            let name = &rest[..end];
            name.strip_suffix(b"/").unwrap_or(name)
        } else {
            let end = raw.iter().position(|&byte| byte == b' ').unwrap_or(16);
            let name = &raw[..end];
            if name == b"/" || name == b"//" || name == b"/SYM64/" {
                name
            } else {
                name.strip_suffix(b"/").unwrap_or(name)
            }
        };
        let next = start + size + (size & 1);
        Ok(Member {
            offset: at as u32,
            name,
            data: &bytes[start..start + size],
            next,
        })
    }

    pub fn object_members(&self) -> Result<Vec<u32>, &'static str> {
        let mut offsets = Vec::new();
        let mut at = self.first_member();
        while at < self.bytes.len() {
            let member = self.member_at(at)?;
            if elf::is_elf(member.data) {
                offsets.push(member.offset);
            }
            at = member.next;
        }
        Ok(offsets)
    }
}

fn gnu_index(data: &[u8], word_bytes: usize) -> Result<Vec<(&[u8], u32)>, &'static str> {
    let read = |at: usize| -> Option<u64> {
        let field = data.get(at..at + word_bytes)?;
        Some(field.iter().fold(0u64, |value, &byte| (value << 8) | byte as u64))
    };
    let count = read(0).ok_or("archive index truncated")? as usize;
    let names_start = count
        .checked_add(1)
        .and_then(|words| words.checked_mul(word_bytes))
        .ok_or("archive index count overflows")?;
    if names_start > data.len() {
        return Err("archive index truncated");
    }
    let mut symbols = Vec::with_capacity(count);
    let mut at = names_start;
    for index in 0..count {
        let offset = read((index + 1) * word_bytes).ok_or("archive index truncated")?;
        let name = elf::cstr(data, at).ok_or("archive index name out of range")?;
        at += name.len() + 1;
        symbols.push((name, u32::try_from(offset).map_err(|_| "archive member offset exceeds 4 GiB")?));
    }
    Ok(symbols)
}
