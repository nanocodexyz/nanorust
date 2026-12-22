const MAGIC: &[u8] = b"!<arch>\n";
const THIN_MAGIC: &[u8] = b"!<thin>\n";
const MEMBER_HEADER_BYTES: usize = 60;
const BSD_NAME_PREFIX: &[u8] = b"#1/";

#[derive(Clone, Copy)]
pub struct Symtab<'a> {
    bytes: &'a [u8],
    count: usize,
    wide: bool,
    names_start: usize,
}

pub struct SymtabIter<'a> {
    symtab: Symtab<'a>,
    index: usize,
    cursor: usize,
}

#[derive(Clone, Copy)]
pub struct Archive<'a> {
    pub bytes: &'a [u8],
    long_names: &'a [u8],
    symtab: Option<Symtab<'a>>,
}

pub fn is_archive(bytes: &[u8]) -> bool {
    bytes.starts_with(MAGIC)
}

pub fn is_thin(bytes: &[u8]) -> bool {
    bytes.starts_with(THIN_MAGIC)
}

pub fn single_elf_member(bytes: &[u8]) -> Option<&[u8]> {
    if !is_archive(bytes) {
        return None;
    }
    let archive = Archive::parse_headers(bytes).ok()?;
    let mut at = archive.first_member();
    let mut found: Option<&[u8]> = None;
    while at < bytes.len() {
        let member = archive.member_at(at).ok()?;
        at = member.next;
        if member.name == b"/" || member.name == b"/SYM64/" || member.name == b"//" || is_symdef(member.name) {
            continue;
        }
        if crate::elf::kind(member.data) == Some(crate::elf::ET_REL) {
            if found.is_some() {
                return None;
            }
            found = Some(member.data);
        } else if is_archive(member.data) {
            return None;
        }
    }
    found
}

pub struct Member<'a> {
    pub name: &'a [u8],
    pub data: &'a [u8],
    pub next: usize,
}

fn decimal(field: &[u8]) -> Option<u64> {
    let mut i = 0usize;
    while i < field.len() && field[i] == b' ' {
        i += 1;
    }
    if i == field.len() || !field[i].is_ascii_digit() {
        return None;
    }
    let mut value = 0u64;
    while i < field.len() && field[i].is_ascii_digit() {
        value = value.checked_mul(10)?.checked_add((field[i] - b'0') as u64)?;
        i += 1;
    }
    while i < field.len() {
        if field[i] != b' ' {
            return None;
        }
        i += 1;
    }
    Some(value)
}

fn bsd_name_len(raw: &[u8]) -> Option<usize> {
    if !raw.starts_with(BSD_NAME_PREFIX) {
        return None;
    }
    let rest = &raw[BSD_NAME_PREFIX.len()..];
    let end = rest.iter().position(|&byte| byte == b' ').unwrap_or(rest.len());
    decimal(&rest[..end]).map(|v| v as usize)
}

fn is_symdef(name: &[u8]) -> bool {
    name == b"__.SYMDEF" || name == b"__.SYMDEF SORTED" || name.starts_with(b"__.SYMDEF")
}

impl<'a> Archive<'a> {
    pub fn parse_headers(bytes: &'a [u8]) -> Result<Archive<'a>, &'static str> {
        let mut archive = Archive {
            bytes,
            long_names: &[],
            symtab: None,
        };
        let mut at = MAGIC.len();
        while at < bytes.len() {
            let member = archive.member_at(at)?;
            if member.name == b"/" {
                archive.symtab = parse_symtab(member.data, false);
            } else if member.name == b"/SYM64/" {
                archive.symtab = parse_symtab(member.data, true);
            } else if member.name == b"//" {
                archive.long_names = member.data;
            } else if is_symdef(member.name) {
            } else {
                break;
            }
            at = member.next;
        }
        Ok(archive)
    }

    pub fn symtab(&self) -> Option<Symtab<'a>> {
        self.symtab
    }

    pub fn first_member(&self) -> usize {
        MAGIC.len()
    }

    pub fn member_at_offset(&self, offset: u64) -> Result<Member<'a>, &'static str> {
        let at = usize::try_from(offset).map_err(|_| "archive member offset overflow")?;
        if at < MAGIC.len() || at + MEMBER_HEADER_BYTES > self.bytes.len() {
            return Err("archive member offset out of range");
        }
        self.member_at(at)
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
        let (name, data_start) = if raw[0] == b'/' && raw.get(1).is_some_and(|byte| byte.is_ascii_digit()) {
            let offset = decimal(&raw[1..]).ok_or("archive long name offset")? as usize;
            let rest = self.long_names.get(offset..).ok_or("archive long name out of range")?;
            let end = rest.iter().position(|&byte| byte == b'\n').unwrap_or(rest.len());
            let name = &rest[..end];
            (name.strip_suffix(b"/").unwrap_or(name), start)
        } else if let Some(name_len) = bsd_name_len(raw) {
            if name_len > size {
                return Err("BSD archive name length exceeds member size");
            }
            let name_bytes = &bytes[start..start + name_len];
            let trimmed = match name_bytes.iter().rposition(|&byte| byte != 0) {
                Some(end) => &name_bytes[..end + 1],
                None => name_bytes,
            };
            (trimmed, start + name_len)
        } else {
            let end = raw.iter().position(|&byte| byte == b' ').unwrap_or(16);
            let name = &raw[..end];
            let name = if name == b"/" || name == b"//" || name == b"/SYM64/" {
                name
            } else {
                name.strip_suffix(b"/").unwrap_or(name)
            };
            (name, start)
        };
        let next = start + size + (size & 1);
        Ok(Member {
            name,
            data: &bytes[data_start..start + size],
            next,
        })
    }
}

pub struct FlatMember<'a> {
    pub name: &'a [u8],
    pub data: &'a [u8],
    pub outer_offset: u64,
}

pub fn flat_elf_members<'a>(archive: &Archive<'a>) -> Vec<FlatMember<'a>> {
    let mut result = Vec::new();
    collect_elf_members(archive, &mut result, 0);
    result
}

fn collect_elf_members<'a>(archive: &Archive<'a>, out: &mut Vec<FlatMember<'a>>, depth: usize) {
    if depth > 4 {
        return;
    }
    let mut at = archive.first_member();
    while at < archive.bytes.len() {
        let outer_offset = at as u64;
        let member = match archive.member_at(at) {
            Ok(member) => member,
            Err(_) => break,
        };
        at = member.next;
        if is_symdef(member.name) || member.name == b"/" || member.name == b"//" || member.name == b"/SYM64/" {
            continue;
        }
        if crate::elf::is_elf(member.data) {
            out.push(FlatMember {
                name: member.name,
                data: member.data,
                outer_offset,
            });
        } else if is_archive(member.data)
            && let Ok(nested) = Archive::parse_headers(member.data)
        {
            collect_elf_members(&nested, out, depth + 1);
        }
    }
}

pub fn nested_archive_elf_members<'a>(archive: &Archive<'a>) -> Vec<FlatMember<'a>> {
    let mut result = Vec::new();
    let mut at = archive.first_member();
    while at < archive.bytes.len() {
        let container_offset = at as u64;
        let member = match archive.member_at(at) {
            Ok(member) => member,
            Err(_) => break,
        };
        at = member.next;
        if is_symdef(member.name) || member.name == b"/" || member.name == b"//" || member.name == b"/SYM64/" {
            continue;
        }
        if is_archive(member.data)
            && let Ok(nested) = Archive::parse_headers(member.data)
        {
            let start = result.len();
            collect_elf_members(&nested, &mut result, 1);
            for flat in &mut result[start..] {
                flat.outer_offset = container_offset;
            }
        }
    }
    result
}

impl<'a> Symtab<'a> {
    pub fn len(&self) -> usize {
        self.count
    }

    pub fn iter(&self) -> SymtabIter<'a> {
        SymtabIter {
            symtab: *self,
            index: 0,
            cursor: self.names_start,
        }
    }
}

impl<'a> Iterator for SymtabIter<'a> {
    type Item = (u64, &'a [u8]);

    fn next(&mut self) -> Option<Self::Item> {
        if self.index >= self.symtab.count {
            return None;
        }
        let offset = if self.symtab.wide {
            let at = 8 + self.index * 8;
            u64::from_be_bytes(self.symtab.bytes[at..at + 8].try_into().ok()?)
        } else {
            let at = 4 + self.index * 4;
            u64::from(u32::from_be_bytes(self.symtab.bytes[at..at + 4].try_into().ok()?))
        };
        let tail = self.symtab.bytes.get(self.cursor..)?;
        let nul = crate::elf::find_nul(tail)?;
        let name = &tail[..nul];
        self.cursor += nul + 1;
        self.index += 1;
        Some((offset, name))
    }
}

fn parse_symtab(data: &[u8], wide: bool) -> Option<Symtab<'_>> {
    let stride = if wide { 8usize } else { 4usize };
    if data.len() < stride {
        return None;
    }
    let count = if wide {
        usize::try_from(u64::from_be_bytes(data[..8].try_into().ok()?)).ok()?
    } else {
        u32::from_be_bytes(data[..4].try_into().ok()?) as usize
    };
    let names_start = stride.checked_add(count.checked_mul(stride)?)?;
    if names_start > data.len() {
        return None;
    }
    Some(Symtab {
        bytes: data,
        count,
        wide,
        names_start,
    })
}
