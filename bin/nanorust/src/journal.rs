use crate::sha256::Digest;

pub const MAGIC: &[u8; 4] = b"NRJ1";
pub const MISSING: u64 = u64::MAX;
pub const CTIME_ANY: i64 = i64::MIN;
pub const MTIME_ANY: i64 = i64::MIN;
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
        if self.mtime == MTIME_ANY {
            return self.size == current.size && current != Stamp::ABSENT;
        }
        if self.ctime == CTIME_ANY {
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

pub fn encode_arena(environment: &Digest, arena: &[u8], entries: &[(u32, u32, Stamp)]) -> Vec<u8> {
    assert!(entries.len() <= ENTRIES_MAX);
    assert!(entries.windows(2).all(|pair| {
        let left = &arena[pair[0].0 as usize..(pair[0].0 + pair[0].1) as usize];
        let right = &arena[pair[1].0 as usize..(pair[1].0 + pair[1].1) as usize];
        left < right
    }));
    let paths: usize = entries.iter().map(|(_, len, _)| *len as usize).sum();
    let mut out = Vec::with_capacity(HEADER_BYTES + entries.len() * ROW_BYTES + 4 + paths);
    out.extend_from_slice(MAGIC);
    out.extend_from_slice(&environment.0);
    out.extend_from_slice(&u32::try_from(entries.len()).expect("entry count fits u32").to_le_bytes());
    out.extend_from_slice(&u32::try_from(paths).expect("path bytes fit u32").to_le_bytes());
    for (_, _, stamp) in entries {
        out.extend_from_slice(&stamp.size.to_le_bytes());
    }
    for (_, _, stamp) in entries {
        out.extend_from_slice(&stamp.mtime.to_le_bytes());
    }
    for (_, _, stamp) in entries {
        out.extend_from_slice(&stamp.ctime.to_le_bytes());
    }
    for (_, _, stamp) in entries {
        out.extend_from_slice(&stamp.inode.to_le_bytes());
    }
    let mut offset = 0u32;
    for (_, len, _) in entries {
        out.extend_from_slice(&offset.to_le_bytes());
        offset += *len;
    }
    out.extend_from_slice(&offset.to_le_bytes());
    for &(start, len, _) in entries {
        out.extend_from_slice(&arena[start as usize..(start + len) as usize]);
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

pub fn patch_stamp(bytes: &mut [u8], index: usize, stamp: Stamp) {
    assert!(bytes.len() >= HEADER_BYTES && &bytes[..4] == MAGIC);
    let count = half(bytes, 36) as usize;
    assert!(index < count);
    assert!(bytes.len() >= HEADER_BYTES + count * 32);
    let write = |bytes: &mut [u8], number: usize, value: u64| {
        let at = HEADER_BYTES + number * count * 8 + index * 8;
        bytes[at..at + 8].copy_from_slice(&value.to_le_bytes());
    };
    write(bytes, 0, stamp.size);
    write(bytes, 1, stamp.mtime as u64);
    write(bytes, 2, stamp.ctime as u64);
    write(bytes, 3, stamp.inode);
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

pub const TREE_MAGIC: &[u8; 4] = b"NRW1";
pub const KIND_FILE: u8 = 0;
pub const KIND_DIRECTORY: u8 = 1;
pub const KIND_ABSENT: u8 = 2;
pub const KIND_EXTERNAL: u8 = 3;
pub const KIND_OUTPUT: u8 = 4;
pub const KIND_EXECUTABLE: u8 = 5;

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Row {
    pub kind: u8,
    pub path: String,
    pub digest: Digest,
    pub stamp: Stamp,
}

pub fn encode_tree(rows: &[Row]) -> Vec<u8> {
    assert!(rows.len() <= ENTRIES_MAX);
    let paths: usize = rows.iter().map(|row| row.path.len()).sum();
    let padded = rows.len().next_multiple_of(8);
    let mut out = Vec::with_capacity(12 + padded + rows.len() * 64 + (rows.len() + 1) * 4 + paths);
    out.extend_from_slice(TREE_MAGIC);
    out.extend_from_slice(&u32::try_from(rows.len()).expect("row count fits u32").to_le_bytes());
    out.extend_from_slice(&u32::try_from(paths).expect("path bytes fit u32").to_le_bytes());
    out.extend(rows.iter().map(|row| row.kind));
    out.resize(12 + padded, 0);
    for row in rows {
        out.extend_from_slice(&row.digest.0);
    }
    for row in rows {
        out.extend_from_slice(&row.stamp.size.to_le_bytes());
    }
    for row in rows {
        out.extend_from_slice(&row.stamp.mtime.to_le_bytes());
    }
    for row in rows {
        out.extend_from_slice(&row.stamp.ctime.to_le_bytes());
    }
    for row in rows {
        out.extend_from_slice(&row.stamp.inode.to_le_bytes());
    }
    let mut offset = 0u32;
    for row in rows {
        out.extend_from_slice(&offset.to_le_bytes());
        offset += u32::try_from(row.path.len()).expect("path fits u32");
    }
    out.extend_from_slice(&offset.to_le_bytes());
    for row in rows {
        out.extend_from_slice(row.path.as_bytes());
    }
    out
}

pub struct TreeView<'a> {
    count: usize,
    padded: usize,
    bytes: &'a [u8],
    paths: usize,
}

impl<'a> TreeView<'a> {
    pub fn open(bytes: &'a [u8]) -> Option<TreeView<'a>> {
        if bytes.len() < 12 || &bytes[..4] != TREE_MAGIC {
            return None;
        }
        let count = half(bytes, 4) as usize;
        let path_bytes = half(bytes, 8) as usize;
        if count > ENTRIES_MAX {
            return None;
        }
        let padded = count.next_multiple_of(8);
        let paths = 12 + padded + count * 64 + (count + 1) * 4;
        if bytes.len() != paths + path_bytes {
            return None;
        }
        let view = TreeView {
            count,
            padded,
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
        half(self.bytes, 12 + self.padded + self.count * 64 + index * 4)
    }

    pub fn kind(&self, index: usize) -> u8 {
        self.bytes[12 + index]
    }

    pub fn path(&self, index: usize) -> &'a [u8] {
        let start = self.paths + self.offset(index) as usize;
        let end = self.paths + self.offset(index + 1) as usize;
        &self.bytes[start..end]
    }

    pub fn digest(&self, index: usize) -> Digest {
        let at = 12 + self.padded + index * 32;
        Digest(self.bytes[at..at + 32].try_into().expect("32 bytes"))
    }

    pub fn stamp(&self, index: usize) -> Stamp {
        assert!(index < self.count);
        let base = 12 + self.padded + self.count * 32;
        let column = |number: usize| word(self.bytes, base + number * self.count * 8 + index * 8);
        Stamp {
            size: column(0),
            mtime: column(1) as i64,
            ctime: column(2) as i64,
            inode: column(3),
        }
    }
}

pub const TREE_BUNDLE_MAGIC: &[u8; 4] = b"NRW2";
pub const DEP_BUNDLE_MAGIC: &[u8; 4] = b"NRB1";
const TREE_BUNDLE_HEADER: usize = 32;
const DEP_BUNDLE_HEADER: usize = 16;
#[cfg(target_os = "linux")]
const MMAP_MIN_BYTES: u64 = 16 * 1024;
#[cfg(target_os = "linux")]
const MMAP_MAX_BYTES: u64 = 512 * 1024 * 1024;

#[cfg(target_os = "linux")]
const PROT_READ: i32 = 1;
#[cfg(target_os = "linux")]
const MAP_PRIVATE: i32 = 2;

#[cfg(target_os = "linux")]
unsafe extern "C" {
    fn mmap(addr: *mut std::ffi::c_void, length: usize, prot: i32, flags: i32, fd: i32, offset: i64) -> *mut std::ffi::c_void;
    fn munmap(addr: *mut std::ffi::c_void, length: usize) -> i32;
}

pub enum MappedBytes {
    Owned(Vec<u8>),
    #[cfg(target_os = "linux")]
    Mmap {
        ptr: *mut u8,
        len: usize,
    },
}

unsafe impl Send for MappedBytes {}
unsafe impl Sync for MappedBytes {}

impl MappedBytes {
    pub fn open(path: &std::path::Path) -> std::io::Result<MappedBytes> {
        #[cfg(target_os = "linux")]
        {
            use std::os::fd::AsRawFd;
            let file = std::fs::File::open(path)?;
            let len = file.metadata()?.len();
            if (MMAP_MIN_BYTES..=MMAP_MAX_BYTES).contains(&len) {
                let ptr = unsafe { mmap(std::ptr::null_mut(), len as usize, PROT_READ, MAP_PRIVATE, file.as_raw_fd(), 0) };
                if ptr != usize::MAX as *mut std::ffi::c_void {
                    return Ok(MappedBytes::Mmap {
                        ptr: ptr.cast::<u8>(),
                        len: len as usize,
                    });
                }
            }
            drop(file);
        }
        std::fs::read(path).map(MappedBytes::Owned)
    }
}

impl std::ops::Deref for MappedBytes {
    type Target = [u8];

    fn deref(&self) -> &[u8] {
        match self {
            MappedBytes::Owned(buf) => buf.as_slice(),
            #[cfg(target_os = "linux")]
            MappedBytes::Mmap { ptr, len } => unsafe { std::slice::from_raw_parts(*ptr, *len) },
        }
    }
}

#[cfg(target_os = "linux")]
impl Drop for MappedBytes {
    fn drop(&mut self) {
        if let MappedBytes::Mmap { ptr, len } = self {
            unsafe {
                let _ = munmap(ptr.cast::<std::ffi::c_void>(), *len);
            }
        }
    }
}

pub fn row_group(kind: u8) -> u8 {
    match kind {
        KIND_FILE | KIND_DIRECTORY | KIND_ABSENT => 0,
        KIND_EXTERNAL => 1,
        _ => 2,
    }
}

pub fn encode_tree_bundle(rows: &[Row], ws_end: usize, ext_end: usize, reloc_offsets: &[(u32, &[u64])], neutral: &[u8]) -> Vec<u8> {
    assert!(rows.len() <= ENTRIES_MAX);
    assert!(ws_end <= ext_end && ext_end <= rows.len());
    let paths: usize = rows.iter().map(|row| row.path.len()).sum();
    let padded_kinds = rows.len().next_multiple_of(8);
    let path_offsets_bytes = (rows.len() + 1) * 4;
    let paths_start = TREE_BUNDLE_HEADER + padded_kinds + rows.len() * 64 + path_offsets_bytes;
    let reloc_index_start = (paths_start + paths).next_multiple_of(8);
    let reloc_index_bytes = reloc_offsets.len() * 12;
    let reloc_data_start = (reloc_index_start + reloc_index_bytes).next_multiple_of(8);
    let reloc_total_u64s: usize = reloc_offsets.iter().map(|(_, list)| list.len()).sum();
    let neutral_start = reloc_data_start + reloc_total_u64s * 8;
    let total = neutral_start + neutral.len();
    let mut out = Vec::with_capacity(total);
    out.extend_from_slice(TREE_BUNDLE_MAGIC);
    out.extend_from_slice(&u32::try_from(rows.len()).expect("row count fits u32").to_le_bytes());
    out.extend_from_slice(&u32::try_from(paths).expect("path bytes fit u32").to_le_bytes());
    out.extend_from_slice(&u32::try_from(neutral.len()).expect("neutral fits u32").to_le_bytes());
    out.extend_from_slice(&u32::try_from(reloc_offsets.len()).expect("reloc count fits u32").to_le_bytes());
    out.extend_from_slice(&u32::try_from(reloc_total_u64s).expect("reloc offsets fit u32").to_le_bytes());
    out.extend_from_slice(&u32::try_from(ws_end).expect("ws_end fits u32").to_le_bytes());
    out.extend_from_slice(&u32::try_from(ext_end).expect("ext_end fits u32").to_le_bytes());
    out.extend(rows.iter().map(|row| row.kind));
    out.resize(TREE_BUNDLE_HEADER + padded_kinds, 0);
    for row in rows {
        out.extend_from_slice(&row.digest.0);
    }
    for row in rows {
        out.extend_from_slice(&row.stamp.size.to_le_bytes());
    }
    for row in rows {
        out.extend_from_slice(&row.stamp.mtime.to_le_bytes());
    }
    for row in rows {
        out.extend_from_slice(&row.stamp.ctime.to_le_bytes());
    }
    for row in rows {
        out.extend_from_slice(&row.stamp.inode.to_le_bytes());
    }
    let mut offset = 0u32;
    for row in rows {
        out.extend_from_slice(&offset.to_le_bytes());
        offset += u32::try_from(row.path.len()).expect("path fits u32");
    }
    out.extend_from_slice(&offset.to_le_bytes());
    for row in rows {
        out.extend_from_slice(row.path.as_bytes());
    }
    out.resize(reloc_index_start, 0);
    let mut u64_cursor = 0u32;
    for (row_index, list) in reloc_offsets {
        let len = u32::try_from(list.len()).expect("reloc len fits u32");
        out.extend_from_slice(&row_index.to_le_bytes());
        out.extend_from_slice(&u64_cursor.to_le_bytes());
        out.extend_from_slice(&len.to_le_bytes());
        u64_cursor += len;
    }
    out.resize(reloc_data_start, 0);
    for (_, list) in reloc_offsets {
        for value in *list {
            out.extend_from_slice(&value.to_le_bytes());
        }
    }
    out.extend_from_slice(neutral);
    out
}

pub struct TreeBundleView<'a> {
    bytes: &'a [u8],
    header: usize,
    count: usize,
    padded: usize,
    paths: usize,
    ws_end: usize,
    ext_end: usize,
    grouped: bool,
    reloc_index_start: usize,
    reloc_count: usize,
    reloc_data_start: usize,
    neutral_start: usize,
    neutral_len: usize,
}

impl<'a> TreeBundleView<'a> {
    pub fn open(bytes: &'a [u8]) -> Option<TreeBundleView<'a>> {
        if bytes.len() >= TREE_BUNDLE_HEADER && &bytes[..4] == TREE_BUNDLE_MAGIC {
            let count = half(bytes, 4) as usize;
            let path_bytes = half(bytes, 8) as usize;
            let neutral_len = half(bytes, 12) as usize;
            let reloc_count = half(bytes, 16) as usize;
            let reloc_total_u64s = half(bytes, 20) as usize;
            let ws_end = half(bytes, 24) as usize;
            let ext_end = half(bytes, 28) as usize;
            if count > ENTRIES_MAX || ws_end > ext_end || ext_end > count {
                return None;
            }
            let padded = count.next_multiple_of(8);
            let paths = TREE_BUNDLE_HEADER
                .checked_add(padded)?
                .checked_add(count.checked_mul(64)?)?
                .checked_add(count.checked_add(1)?.checked_mul(4)?)?;
            let paths_end = paths.checked_add(path_bytes)?;
            let reloc_index_start = paths_end.checked_next_multiple_of(8)?;
            let reloc_index_end = reloc_index_start.checked_add(reloc_count.checked_mul(12)?)?;
            let reloc_data_start = reloc_index_end.checked_next_multiple_of(8)?;
            let neutral_start = reloc_data_start.checked_add(reloc_total_u64s.checked_mul(8)?)?;
            let total = neutral_start.checked_add(neutral_len)?;
            if bytes.len() != total {
                return None;
            }
            let view = TreeBundleView {
                bytes,
                header: TREE_BUNDLE_HEADER,
                count,
                padded,
                paths,
                ws_end,
                ext_end,
                grouped: true,
                reloc_index_start,
                reloc_count,
                reloc_data_start,
                neutral_start,
                neutral_len,
            };
            let offsets_ok =
                (0..count).all(|index| view.offset(index) <= view.offset(index + 1)) && view.offset(count) as usize == path_bytes;
            if !offsets_ok {
                return None;
            }
            for idx in 0..reloc_count {
                let at = reloc_index_start + idx * 12;
                let row_idx = half(bytes, at) as usize;
                let start = half(bytes, at + 4) as usize;
                let len = half(bytes, at + 8) as usize;
                if row_idx >= count || start.checked_add(len)? > reloc_total_u64s {
                    return None;
                }
            }
            return Some(view);
        }
        let legacy = TreeView::open(bytes)?;
        Some(TreeBundleView {
            bytes: legacy.bytes,
            header: 12,
            count: legacy.count,
            padded: legacy.padded,
            paths: legacy.paths,
            ws_end: 0,
            ext_end: 0,
            grouped: false,
            reloc_index_start: bytes.len(),
            reloc_count: 0,
            reloc_data_start: bytes.len(),
            neutral_start: bytes.len(),
            neutral_len: 0,
        })
    }

    pub fn len(&self) -> usize {
        self.count
    }

    pub fn is_empty(&self) -> bool {
        self.count == 0
    }

    pub fn grouped(&self) -> bool {
        self.grouped
    }

    pub fn ws_range(&self) -> std::ops::Range<usize> {
        0..self.ws_end
    }

    pub fn ext_range(&self) -> std::ops::Range<usize> {
        self.ws_end..self.ext_end
    }

    pub fn out_range(&self) -> std::ops::Range<usize> {
        self.ext_end..self.count
    }

    fn offset(&self, index: usize) -> u32 {
        half(self.bytes, self.header + self.padded + self.count * 64 + index * 4)
    }

    pub fn kind(&self, index: usize) -> u8 {
        self.bytes[self.header + index]
    }

    pub fn path(&self, index: usize) -> &'a [u8] {
        let start = self.paths + self.offset(index) as usize;
        let end = self.paths + self.offset(index + 1) as usize;
        &self.bytes[start..end]
    }

    pub fn digest(&self, index: usize) -> Digest {
        let at = self.header + self.padded + index * 32;
        Digest(self.bytes[at..at + 32].try_into().expect("32 bytes"))
    }

    pub fn stamp(&self, index: usize) -> Stamp {
        assert!(index < self.count);
        let base = self.header + self.padded + self.count * 32;
        let column = |number: usize| word(self.bytes, base + number * self.count * 8 + index * 8);
        Stamp {
            size: column(0),
            mtime: column(1) as i64,
            ctime: column(2) as i64,
            inode: column(3),
        }
    }

    pub fn neutral(&self) -> Option<&'a [u8]> {
        (self.neutral_len > 0).then(|| &self.bytes[self.neutral_start..self.neutral_start + self.neutral_len])
    }

    pub fn reloc_offsets(&self, row_index: usize) -> Option<Vec<u64>> {
        if self.reloc_count == 0 {
            return None;
        }
        let mut lo = 0usize;
        let mut hi = self.reloc_count;
        while lo < hi {
            let mid = lo + (hi - lo) / 2;
            let at = self.reloc_index_start + mid * 12;
            let cur = half(self.bytes, at) as usize;
            match cur.cmp(&row_index) {
                std::cmp::Ordering::Less => lo = mid + 1,
                std::cmp::Ordering::Greater => hi = mid,
                std::cmp::Ordering::Equal => {
                    let start = half(self.bytes, at + 4) as usize;
                    let len = half(self.bytes, at + 8) as usize;
                    let mut out = Vec::with_capacity(len);
                    let base = self.reloc_data_start + start * 8;
                    for i in 0..len {
                        out.push(word(self.bytes, base + i * 8));
                    }
                    return Some(out);
                }
            }
        }
        None
    }

    pub fn find_in_group(&self, group: u8, target: &[u8]) -> Option<usize> {
        if self.grouped {
            let range = match group {
                0 => self.ws_range(),
                1 => self.ext_range(),
                _ => self.out_range(),
            };
            let mut lo = range.start;
            let mut hi = range.end;
            while lo < hi {
                let mid = lo + (hi - lo) / 2;
                match self.path(mid).cmp(target) {
                    std::cmp::Ordering::Less => lo = mid + 1,
                    std::cmp::Ordering::Greater => hi = mid,
                    std::cmp::Ordering::Equal => return Some(mid),
                }
            }
            return None;
        }
        (0..self.count).find(|&index| row_group(self.kind(index)) == group && self.path(index) == target)
    }
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct DepBundleRow {
    pub path: String,
    pub digest: Digest,
    pub size: u64,
    pub executable: bool,
}

pub fn encode_dep_bundle(rows: &[DepBundleRow]) -> Vec<u8> {
    assert!(rows.len() <= ENTRIES_MAX);
    let paths: usize = rows.iter().map(|row| row.path.len()).sum();
    let padded_modes = rows.len().next_multiple_of(8);
    let mut out = Vec::with_capacity(DEP_BUNDLE_HEADER + padded_modes + rows.len() * 40 + (rows.len() + 1) * 4 + paths);
    out.extend_from_slice(DEP_BUNDLE_MAGIC);
    out.extend_from_slice(&u32::try_from(rows.len()).expect("dep count fits u32").to_le_bytes());
    out.extend_from_slice(&u32::try_from(paths).expect("dep path bytes fit u32").to_le_bytes());
    out.extend_from_slice(&0u32.to_le_bytes());
    out.extend(rows.iter().map(|row| u8::from(row.executable)));
    out.resize(DEP_BUNDLE_HEADER + padded_modes, 0);
    for row in rows {
        out.extend_from_slice(&row.digest.0);
    }
    for row in rows {
        out.extend_from_slice(&row.size.to_le_bytes());
    }
    let mut offset = 0u32;
    for row in rows {
        out.extend_from_slice(&offset.to_le_bytes());
        offset += u32::try_from(row.path.len()).expect("dep path fits u32");
    }
    out.extend_from_slice(&offset.to_le_bytes());
    for row in rows {
        out.extend_from_slice(row.path.as_bytes());
    }
    out
}

pub struct DepBundleView<'a> {
    bytes: &'a [u8],
    count: usize,
    padded: usize,
    paths: usize,
}

impl<'a> DepBundleView<'a> {
    pub fn open(bytes: &'a [u8]) -> Option<DepBundleView<'a>> {
        if bytes.len() < DEP_BUNDLE_HEADER || &bytes[..4] != DEP_BUNDLE_MAGIC {
            return None;
        }
        let count = half(bytes, 4) as usize;
        let path_bytes = half(bytes, 8) as usize;
        if count > ENTRIES_MAX {
            return None;
        }
        let padded = count.next_multiple_of(8);
        let paths = DEP_BUNDLE_HEADER
            .checked_add(padded)?
            .checked_add(count.checked_mul(40)?)?
            .checked_add(count.checked_add(1)?.checked_mul(4)?)?;
        if bytes.len() != paths.checked_add(path_bytes)? {
            return None;
        }
        let view = DepBundleView {
            bytes,
            count,
            padded,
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
        half(self.bytes, DEP_BUNDLE_HEADER + self.padded + self.count * 40 + index * 4)
    }

    pub fn executable(&self, index: usize) -> bool {
        self.bytes[DEP_BUNDLE_HEADER + index] != 0
    }

    pub fn digest(&self, index: usize) -> Digest {
        let at = DEP_BUNDLE_HEADER + self.padded + index * 32;
        Digest(self.bytes[at..at + 32].try_into().expect("32 bytes"))
    }

    pub fn size(&self, index: usize) -> u64 {
        let at = DEP_BUNDLE_HEADER + self.padded + self.count * 32 + index * 8;
        word(self.bytes, at)
    }

    pub fn path(&self, index: usize) -> &'a [u8] {
        let start = self.paths + self.offset(index) as usize;
        let end = self.paths + self.offset(index + 1) as usize;
        &self.bytes[start..end]
    }
}
