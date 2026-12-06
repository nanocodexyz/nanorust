use crate::sha256::Digest;

pub const MAGIC: &[u8; 4] = b"NRJ1";
pub const MISSING: u64 = u64::MAX;
pub const ENTRIES_MAX: usize = 1 << 22;
pub const HEADER_BYTES: usize = 4 + 32 + 4 + 4;
pub const ROW_BYTES: usize = 8 * 4 + 4;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Stamp {
    pub size: u64,
    pub mtime: i64,
    pub ctime: i64,
    pub inode: u64,
}

impl Stamp {
    pub const ABSENT: Stamp = Stamp {
        size: MISSING,
        mtime: 0,
        ctime: 0,
        inode: 0,
    };

    pub fn unchanged(self, current: Stamp) -> bool {
        if nanorust_sim_core::armed(nanorust_sim_core::Canary::JournalIgnoresCtime) {
            return self.size == current.size && self.mtime == current.mtime && self.inode == current.inode;
        }
        self == current
    }
}

pub fn encode(environment: &Digest, entries: &[(String, Stamp)]) -> Vec<u8> {
    assert!(entries.len() <= ENTRIES_MAX);
    assert!(entries.windows(2).all(|pair| pair[0].0 < pair[1].0));
    let paths: usize = entries.iter().map(|(path, _)| path.len()).sum();
    let mut out = Vec::with_capacity(HEADER_BYTES + entries.len() * ROW_BYTES + 4 + paths);
    out.extend_from_slice(MAGIC);
    out.extend_from_slice(&environment.0);
    out.extend_from_slice(&u32::try_from(entries.len()).expect("entry count fits u32").to_le_bytes());
    out.extend_from_slice(&u32::try_from(paths).expect("path bytes fit u32").to_le_bytes());
    for (_, stamp) in entries {
        out.extend_from_slice(&stamp.size.to_le_bytes());
    }
    for (_, stamp) in entries {
        out.extend_from_slice(&stamp.mtime.to_le_bytes());
    }
    for (_, stamp) in entries {
        out.extend_from_slice(&stamp.ctime.to_le_bytes());
    }
    for (_, stamp) in entries {
        out.extend_from_slice(&stamp.inode.to_le_bytes());
    }
    let mut offset = 0u32;
    for (path, _) in entries {
        out.extend_from_slice(&offset.to_le_bytes());
        offset += u32::try_from(path.len()).expect("path fits u32");
    }
    out.extend_from_slice(&offset.to_le_bytes());
    for (path, _) in entries {
        out.extend_from_slice(path.as_bytes());
    }
    out
}

pub struct View<'a> {
    pub environment: Digest,
    count: usize,
    bytes: &'a [u8],
    paths: usize,
}

fn word(bytes: &[u8], at: usize) -> u64 {
    u64::from_le_bytes(bytes[at..at + 8].try_into().expect("8 bytes"))
}

fn half(bytes: &[u8], at: usize) -> u32 {
    u32::from_le_bytes(bytes[at..at + 4].try_into().expect("4 bytes"))
}

impl<'a> View<'a> {
    pub fn open(bytes: &'a [u8]) -> Option<View<'a>> {
        if bytes.len() < HEADER_BYTES || &bytes[..4] != MAGIC {
            return None;
        }
        let environment = Digest(bytes[4..36].try_into().ok()?);
        let count = half(bytes, 36) as usize;
        let path_bytes = half(bytes, 40) as usize;
        if count > ENTRIES_MAX {
            return None;
        }
        let paths = HEADER_BYTES + count * 32 + (count + 1) * 4;
        if bytes.len() != paths + path_bytes {
            return None;
        }
        let view = View {
            environment,
            count,
            bytes,
            paths,
        };
        let offsets_ok = (0..count).all(|index| view.offset(index) <= view.offset(index + 1)) && view.offset(count) as usize == path_bytes;
        offsets_ok.then_some(view)
    }

    pub fn len(&self) -> usize {
        self.count
    }

    pub fn is_empty(&self) -> bool {
        self.count == 0
    }

    fn offset(&self, index: usize) -> u32 {
        half(self.bytes, HEADER_BYTES + self.count * 32 + index * 4)
    }

    pub fn path(&self, index: usize) -> &'a [u8] {
        let start = self.paths + self.offset(index) as usize;
        let end = self.paths + self.offset(index + 1) as usize;
        &self.bytes[start..end]
    }

    pub fn stamp(&self, index: usize) -> Stamp {
        assert!(index < self.count);
        let column = |number: usize| word(self.bytes, HEADER_BYTES + number * self.count * 8 + index * 8);
        Stamp {
            size: column(0),
            mtime: column(1) as i64,
            ctime: column(2) as i64,
            inode: column(3),
        }
    }
}

pub fn rerun_paths(stdout: &str) -> Option<Vec<String>> {
    let mut paths = Vec::new();
    for line in stdout.lines() {
        let rest = line.strip_prefix("cargo::").or_else(|| line.strip_prefix("cargo:"));
        if let Some(path) = rest.and_then(|rest| rest.strip_prefix("rerun-if-changed=")) {
            paths.push(path.to_string());
        }
    }
    (!paths.is_empty()).then_some(paths)
}

pub fn dep_info_beside(output: &str) -> Vec<String> {
    let Some((directory, name)) = output.rsplit_once('/') else {
        return Vec::new();
    };
    let stem = name.split('.').next().unwrap_or(name);
    let mut out = vec![format!("{output}.d"), format!("{directory}/{stem}.d")];
    if let Some(bare) = stem.strip_prefix("lib") {
        out.push(format!("{directory}/{bare}.d"));
    }
    out
}
