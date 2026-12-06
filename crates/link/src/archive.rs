const MAGIC: &[u8] = b"!<arch>\n";
const THIN_MAGIC: &[u8] = b"!<thin>\n";
const MEMBER_HEADER_BYTES: usize = 60;

pub struct Archive<'a> {
    pub bytes: &'a [u8],
    long_names: &'a [u8],
}

pub fn is_archive(bytes: &[u8]) -> bool {
    bytes.starts_with(MAGIC)
}

pub fn is_thin(bytes: &[u8]) -> bool {
    bytes.starts_with(THIN_MAGIC)
}

pub struct Member<'a> {
    pub name: &'a [u8],
    pub data: &'a [u8],
    pub next: usize,
}

fn decimal(field: &[u8]) -> Option<u64> {
    let text = std::str::from_utf8(field).ok()?.trim();
    text.parse().ok()
}

impl<'a> Archive<'a> {
    pub fn parse_headers(bytes: &'a [u8]) -> Result<Archive<'a>, &'static str> {
        let mut archive = Archive { bytes, long_names: &[] };
        let mut at = MAGIC.len();
        while at < bytes.len() {
            let member = archive.member_at(at)?;
            match member.name {
                b"/" | b"/SYM64/" => {}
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
            name,
            data: &bytes[start..start + size],
            next,
        })
    }
}
