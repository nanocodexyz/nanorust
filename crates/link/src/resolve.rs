use crate::archive::{self, Archive, Symtab};
use crate::args::{InputKind, Options};
use crate::elf;
use crate::input::{Object, STATE_DISCARDED, STATE_IGNORED, Shared};
use crate::script::{self, ScriptInput};
use crate::state::{Identity, State as LinkState};
use crate::{FastHasher, FastSet, Files, LinkError};
use nanorust_index::GrowableBitSet;
use std::hash::Hasher;
use std::mem::MaybeUninit;

pub const STRONG_REF: u8 = 1;
pub const WEAK_REF: u8 = 2;
pub const EXPORT: u8 = 4;
pub const DSO_REF: u8 = 8;
pub const WEAK_DEF: u8 = 16;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum State {
    Undefined,
    Shared { file: u32, index: u32 },
    Defined { object: u32, index: u32 },
    Synthetic,
}

pub struct Symbol<'a> {
    pub name: &'a [u8],
    pub version: &'a [u8],
    pub state: State,
    pub flags: u8,
}

pub const SYNTHETIC_NAMES: &[&[u8]] = &[
    b"__ehdr_start",
    b"__executable_start",
    b"_GLOBAL_OFFSET_TABLE_",
    b"_DYNAMIC",
    b"__init_array_start",
    b"__init_array_end",
    b"__fini_array_start",
    b"__fini_array_end",
    b"__preinit_array_start",
    b"__preinit_array_end",
    b"_end",
    b"end",
    b"_etext",
    b"etext",
    b"_edata",
    b"edata",
    b"__bss_start",
    b"__GNU_EH_FRAME_HDR",
    b"__rela_iplt_start",
    b"__rela_iplt_end",
    b"__dso_handle",
    b"_TLS_MODULE_BASE_",
];

const SCRIPT_DEPTH_MAX: u32 = 8;
const SHARD_BITS: u32 = 8;
const SHARDS: usize = 1 << SHARD_BITS;
const NONE: u32 = u32::MAX;
const ENTRY_DEFINED: u8 = 1;
const ENTRY_WEAK: u8 = 2;
const ENTRY_SHARED: u8 = 4;
const ENTRY_COMMON: u8 = 8;
const PROBE_SLOTS_MIN: usize = 16;
const PARALLEL_STAT_MIN: usize = 256;
const PARALLEL_PREMAP_MIN: usize = 16;

#[inline]
fn split_version(name: &[u8]) -> (&[u8], &[u8]) {
    match elf::find_byte(name, b'@') {
        Some(at) => {
            let version = &name[at + 1..];
            (&name[..at], version.strip_prefix(b"@").unwrap_or(version))
        }
        None => (name, b""),
    }
}

pub fn c_identifier(name: &[u8]) -> bool {
    !name.is_empty() && !name[0].is_ascii_digit() && name.iter().all(|&byte| byte.is_ascii_alphanumeric() || byte == b'_')
}

#[inline]
fn symbol_hash(name: &[u8], version: &[u8]) -> u64 {
    let mut hasher = FastHasher::default();
    hasher.write(name);
    if !version.is_empty() {
        hasher.write_u8(0xff);
        hasher.write(version);
    }
    let hash = hasher.finish();
    hash ^ (hash >> 31)
}

fn shard_of(hash: u64) -> usize {
    (hash >> (64 - SHARD_BITS)) as usize
}

#[derive(Clone, Copy)]
struct Entry<'a> {
    hash: u64,
    name: &'a [u8],
    version: &'a [u8],
    symbol: u32,
    kind: u8,
}

enum Source<'a> {
    Object { bytes: &'a [u8], member: bool },
    Shared { bytes: &'a [u8], path: String, as_needed: bool },
}

struct Parsed<'a> {
    object: Option<Object<'a>>,
    shared: Option<Shared<'a>>,
    error: Option<LinkError>,
    entries: Vec<Entry<'a>>,
    starts: [u32; SHARDS + 1],
    has_common: bool,
}

const META_SHARED_DEFINED: u8 = 1;
const META_DSO_REF: u8 = 2;
const META_LAZY_PROVIDER: u8 = 4;

#[derive(Clone, Copy)]
struct ShardMeta {
    provider: u32,
    provider_symbol: u32,
    provider_order: u32,
    provider_offset: u64,
    bits: u8,
}

#[derive(Clone, Copy)]
struct ResolveState {
    strong: u32,
    strong_symbol: u32,
    weak: u32,
    weak_symbol: u32,
    flags: u8,
}

const EMPTY_RESOLVE: ResolveState = ResolveState {
    strong: NONE,
    strong_symbol: NONE,
    weak: NONE,
    weak_symbol: NONE,
    flags: 0,
};

#[derive(Clone, Copy)]
struct ShardEntry<'a> {
    hash: u64,
    name: &'a [u8],
    version: &'a [u8],
}

struct Shard<'a> {
    slots: Vec<u64>,
    entries: Vec<ShardEntry<'a>>,
    meta: Vec<ShardMeta>,
    res: Vec<ResolveState>,
    touched: Vec<u32>,
    requests: Vec<u32>,
    lazy_requests: Vec<(u32, u64)>,
    duplicate: Option<(u32, u32, u32)>,
    needed: Vec<u32>,
}

impl<'a> Shard<'a> {
    fn new(capacity: usize) -> Shard<'a> {
        let initial = (capacity / 2).max(PROBE_SLOTS_MIN);
        let slots = (initial * 2).max(PROBE_SLOTS_MIN).next_power_of_two();
        Shard {
            slots: vec![0; slots],
            entries: Vec::with_capacity(initial),
            meta: Vec::with_capacity(initial),
            res: Vec::new(),
            touched: Vec::new(),
            requests: Vec::new(),
            lazy_requests: Vec::new(),
            duplicate: None,
            needed: Vec::new(),
        }
    }

    fn grow(&mut self) {
        let new_len = self.slots.len() * 2;
        let mask = new_len - 1;
        let mut slots = vec![0u64; new_len];
        for (id, entry) in self.entries.iter().enumerate() {
            let mut slot = entry.hash as usize & mask;
            while slots[slot] != 0 {
                slot = (slot + 1) & mask;
            }
            slots[slot] = (entry.hash & !0xffff_ffff) | (id as u64 + 1);
        }
        self.slots = slots;
    }

    #[inline]
    fn find(&self, hash: u64, name: &[u8], version: &[u8]) -> Result<u32, usize> {
        let tag = hash & !0xffff_ffff;
        let mask = self.slots.len() - 1;
        let mut slot = hash as usize & mask;
        loop {
            let value = self.slots[slot];
            if value == 0 {
                return Err(slot);
            }
            if (value & !0xffff_ffff) == tag {
                let id = (value as u32 - 1) as usize;
                let entry = self.entries[id];
                if entry.hash == hash && entry.name == name && entry.version == version {
                    return Ok(id as u32);
                }
            }
            slot = (slot + 1) & mask;
        }
    }

    #[inline]
    fn intern(&mut self, hash: u64, name: &'a [u8], version: &'a [u8]) -> u32 {
        match self.find(hash, name, version) {
            Ok(id) => id,
            Err(mut slot) => {
                if (self.entries.len() + 1) * 2 > self.slots.len() {
                    self.grow();
                    let mask = self.slots.len() - 1;
                    slot = hash as usize & mask;
                    while self.slots[slot] != 0 {
                        slot = (slot + 1) & mask;
                    }
                }
                let id = self.entries.len() as u32;
                self.slots[slot] = (hash & !0xffff_ffff) | (id as u64 + 1);
                self.entries.push(ShardEntry { hash, name, version });
                self.meta.push(ShardMeta {
                    provider: NONE,
                    provider_symbol: NONE,
                    provider_order: u32::MAX,
                    provider_offset: u64::MAX,
                    bits: 0,
                });
                id
            }
        }
    }

    fn reset_resolution(&mut self) {
        let count = self.entries.len();
        self.res.clear();
        self.res.resize(count, EMPTY_RESOLVE);
    }
}

struct LazyArchive<'a> {
    order: u32,
    archive_path: u32,
    archive: Archive<'a>,
    symtab: Symtab<'a>,
}

#[derive(Clone, Copy)]
struct LazyEntry<'a> {
    hash: u64,
    name: &'a [u8],
    offset: u64,
}

struct ParsedLazy<'a> {
    entries: Vec<LazyEntry<'a>>,
    starts: [u32; SHARDS + 1],
}

#[derive(Clone, Copy)]
struct LazyProvider<'a> {
    hash: u64,
    name: &'a [u8],
    archive: u32,
    offset: u64,
    order: u32,
}

struct LazyShard<'a> {
    slots: Vec<u64>,
    entries: Vec<LazyProvider<'a>>,
}

impl<'a> LazyShard<'a> {
    fn new(expected: usize) -> LazyShard<'a> {
        let cap = expected.saturating_mul(2).next_power_of_two().max(16);
        LazyShard {
            slots: vec![0u64; cap],
            entries: Vec::with_capacity(expected.min(1 << 20)),
        }
    }

    #[inline]
    fn insert_first(&mut self, hash: u64, name: &'a [u8], archive: u32, offset: u64, order: u32) {
        if (self.entries.len() + 1) * 2 > self.slots.len() {
            self.grow();
        }
        let tag = hash & !0xffff_ffff;
        let mask = self.slots.len() - 1;
        let mut slot = hash as usize & mask;
        loop {
            let val = self.slots[slot];
            if val == 0 {
                let id = self.entries.len() as u32;
                self.entries.push(LazyProvider {
                    hash,
                    name,
                    archive,
                    offset,
                    order,
                });
                self.slots[slot] = tag | (u64::from(id) + 1);
                return;
            }
            if (val & !0xffff_ffff) == tag {
                let id = (val as u32 - 1) as usize;
                let existing = &mut self.entries[id];
                if existing.hash == hash && existing.name == name {
                    if (order, offset) < (existing.order, existing.offset) {
                        existing.archive = archive;
                        existing.offset = offset;
                        existing.order = order;
                    }
                    return;
                }
            }
            slot = (slot + 1) & mask;
        }
    }

    #[inline]
    fn find(&self, hash: u64, name: &[u8]) -> Option<LazyProvider<'a>> {
        if self.entries.is_empty() {
            return None;
        }
        let tag = hash & !0xffff_ffff;
        let mask = self.slots.len() - 1;
        let mut slot = hash as usize & mask;
        loop {
            let val = self.slots[slot];
            if val == 0 {
                return None;
            }
            if (val & !0xffff_ffff) == tag {
                let id = (val as u32 - 1) as usize;
                let existing = self.entries[id];
                if existing.hash == hash && existing.name == name {
                    return Some(existing);
                }
            }
            slot = (slot + 1) & mask;
        }
    }

    fn grow(&mut self) {
        let cap = (self.slots.len() * 2).max(16);
        let mask = cap - 1;
        let mut slots = vec![0u64; cap];
        for (id, entry) in self.entries.iter().enumerate() {
            let tag = entry.hash & !0xffff_ffff;
            let mut slot = entry.hash as usize & mask;
            while slots[slot] != 0 {
                slot = (slot + 1) & mask;
            }
            slots[slot] = tag | (id as u64 + 1);
        }
        self.slots = slots;
    }
}

struct LoadedLazy<'a> {
    name: Name<'a>,
    bytes: &'a [u8],
    order: (u32, u64),
    item: Parsed<'a>,
    ids: Vec<u32>,
}

type ShardWork<'b, 'a> = (&'b mut Shard<'a>, Vec<(u32, &'b mut [u32])>);
enum PreRead<'a> {
    Object(String, &'a [u8]),
    Shared(String, &'a [u8]),
    Archive(String, Vec<(&'a [u8], &'a [u8], u64)>),
    LazyArchive(String, Archive<'a>, Symtab<'a>, Vec<(&'a [u8], &'a [u8], u64)>),
    Fallback(String),
}

type ArchiveMembers<'a> = Option<Result<PreRead<'a>, LinkError>>;

pub struct LookupShard<'a> {
    slots: Vec<u64>,
    entries: Vec<ShardEntry<'a>>,
}

pub struct Linker<'a> {
    pub options: &'a Options,
    pub files: &'a dyn Files,
    pub names: Vec<Name<'a>>,
    archive_paths: Vec<String>,
    pub objects: Vec<Object<'a>>,
    pub shared: Vec<Shared<'a>>,
    pub symbols: Vec<Symbol<'a>>,
    lookup: Vec<LookupShard<'a>>,
    bases: Vec<u32>,
    sources: Vec<Source<'a>>,
    source_order: Vec<(u32, u64)>,
    lazy_archives: Vec<LazyArchive<'a>>,
    next_order: u32,
    loaded_shared: FastSet<String>,
    pub resolved: Vec<ResolvedInput>,
    pub synthetic_ids: Vec<u32>,
    has_common: bool,
}

pub enum Name<'a> {
    Path(String),
    Member(u32, &'a [u8]),
}

pub struct ResolvedInput {
    pub path: String,
    pub kind: u8,
    pub source: u32,
}

fn object_entries<'a>(object: &Object<'a>) -> Result<Vec<Entry<'a>>, LinkError> {
    let count = object.symbol_count();
    let first = object.first_global as usize;
    let raw_syms = object.symtab.as_chunks::<{ elf::SYM_BYTES }>().0;
    let strtab = object.strtab;
    let mut entries = Vec::with_capacity((count - object.first_global) as usize);
    let local_end = first.min(raw_syms.len());
    if local_end > 1 {
        for (idx, raw) in raw_syms[1..local_end].iter().enumerate() {
            let symbol = (idx + 1) as u32;
            let raw_sh = u16::from_le_bytes([raw[6], raw[7]]) as u32;
            if raw_sh == elf::SHN_UNDEF || raw_sh == (elf::SHN_COMMON & 0xffff) {
                continue;
            }
            let name_off = u32::from_le_bytes([raw[0], raw[1], raw[2], raw[3]]) as usize;
            let name = elf::cstr(strtab, name_off).unwrap_or(b"");
            if name.starts_with(b"__nr_oc_") {
                entries.push(Entry {
                    hash: symbol_hash(name, b""),
                    name,
                    version: b"",
                    symbol,
                    kind: ENTRY_DEFINED | ENTRY_WEAK,
                });
            }
        }
    }
    for (offset, raw) in raw_syms[first..].iter().enumerate() {
        let binding = raw[4] >> 4;
        if binding == elf::STB_LOCAL {
            continue;
        }
        let name_off = u32::from_le_bytes([raw[0], raw[1], raw[2], raw[3]]) as usize;
        let name = elf::cstr(strtab, name_off).unwrap_or(b"");
        let weak = if binding == elf::STB_WEAK { ENTRY_WEAK } else { 0 };
        let raw_sh = u16::from_le_bytes([raw[6], raw[7]]) as u32;
        let symbol = (first + offset) as u32;
        if raw_sh == elf::SHN_UNDEF {
            let (base, version) = split_version(name);
            entries.push(Entry {
                hash: symbol_hash(base, version),
                name: base,
                version,
                symbol,
                kind: weak,
            });
        } else if raw_sh == (elf::SHN_COMMON & 0xffff) {
            entries.push(Entry {
                hash: symbol_hash(name, b""),
                name,
                version: b"",
                symbol,
                kind: ENTRY_DEFINED | ENTRY_WEAK | ENTRY_COMMON,
            });
        } else {
            entries.push(Entry {
                hash: symbol_hash(name, b""),
                name,
                version: b"",
                symbol,
                kind: ENTRY_DEFINED | weak,
            });
        }
    }
    Ok(entries)
}

fn shared_entries<'a>(shared: &Shared<'a>) -> Vec<Entry<'a>> {
    let mut entries = Vec::with_capacity(shared.symbol_count() as usize);
    for index in 1..shared.symbol_count() {
        let sym = shared.symbol(index);
        if sym.binding() == elf::STB_LOCAL {
            continue;
        }
        let Some(name) = elf::cstr(shared.dynstr, sym.name as usize) else {
            continue;
        };
        if sym.shndx == elf::SHN_UNDEF {
            entries.push(Entry {
                hash: symbol_hash(name, b""),
                name,
                version: b"",
                symbol: index,
                kind: ENTRY_SHARED,
            });
            continue;
        }
        let version = shared.version(index);
        let version_index = version & elf::VERSYM_INDEX;
        if version_index == 0 {
            continue;
        }
        let kind = ENTRY_SHARED | ENTRY_DEFINED;
        if version & elf::VERSYM_HIDDEN == 0 {
            entries.push(Entry {
                hash: symbol_hash(name, b""),
                name,
                version: b"",
                symbol: index,
                kind,
            });
        }
        if version_index > elf::VERSION_BASE {
            let version_name = shared.version_name(version);
            entries.push(Entry {
                hash: symbol_hash(name, version_name),
                name,
                version: version_name,
                symbol: index,
                kind,
            });
        }
    }
    entries
}

fn by_shard<'a>(entries: Vec<Entry<'a>>) -> (Vec<Entry<'a>>, [u32; SHARDS + 1]) {
    let count = entries.len();
    let mut starts = [0u32; SHARDS + 1];
    for entry in &entries {
        starts[shard_of(entry.hash) + 1] += 1;
    }
    for shard in 0..SHARDS {
        starts[shard + 1] += starts[shard];
    }
    let mut cursor = starts;
    let mut sorted: Vec<MaybeUninit<Entry<'a>>> = Vec::with_capacity(count);
    unsafe {
        sorted.set_len(count);
    }
    for entry in entries {
        let shard = shard_of(entry.hash);
        let at = cursor[shard] as usize;
        sorted[at].write(entry);
        cursor[shard] += 1;
    }
    let raw = sorted.as_mut_ptr() as *mut Entry<'a>;
    let cap = sorted.capacity();
    std::mem::forget(sorted);
    let sorted = unsafe { Vec::from_raw_parts(raw, count, cap) };
    (sorted, starts)
}

fn lazy_by_shard<'a>(entries: Vec<LazyEntry<'a>>) -> (Vec<LazyEntry<'a>>, [u32; SHARDS + 1]) {
    let count = entries.len();
    let mut starts = [0u32; SHARDS + 1];
    for entry in &entries {
        starts[shard_of(entry.hash) + 1] += 1;
    }
    for shard in 0..SHARDS {
        starts[shard + 1] += starts[shard];
    }
    let mut cursor = starts;
    let mut sorted: Vec<MaybeUninit<LazyEntry<'a>>> = Vec::with_capacity(count);
    unsafe {
        sorted.set_len(count);
    }
    for entry in entries {
        let shard = shard_of(entry.hash);
        let at = cursor[shard] as usize;
        sorted[at].write(entry);
        cursor[shard] += 1;
    }
    let raw = sorted.as_mut_ptr() as *mut LazyEntry<'a>;
    let cap = sorted.capacity();
    std::mem::forget(sorted);
    let sorted = unsafe { Vec::from_raw_parts(raw, count, cap) };
    (sorted, starts)
}

impl<'a> Linker<'a> {
    pub fn new(options: &'a Options, files: &'a dyn Files) -> Linker<'a> {
        Linker {
            options,
            files,
            names: Vec::new(),
            archive_paths: Vec::new(),
            objects: Vec::new(),
            shared: Vec::new(),
            symbols: Vec::new(),
            lookup: Vec::new(),
            bases: Vec::new(),
            sources: Vec::new(),
            source_order: Vec::new(),
            lazy_archives: Vec::new(),
            next_order: 0,
            loaded_shared: FastSet::default(),
            resolved: Vec::new(),
            synthetic_ids: Vec::new(),
            has_common: false,
        }
    }

    fn alloc_order(&mut self) -> u32 {
        let order = self.next_order;
        self.next_order += 1;
        order
    }

    pub fn name(&self, file: u32) -> String {
        match &self.names[file as usize] {
            Name::Path(path) => path.clone(),
            Name::Member(archive, member) => format!("{}({})", self.archive_paths[*archive as usize], String::from_utf8_lossy(member)),
        }
    }

    pub fn lookup(&self, name: &[u8]) -> Option<u32> {
        let hash = symbol_hash(name, b"");
        let shard = shard_of(hash);
        let table = self.lookup.get(shard)?;
        let tag = hash & !0xffff_ffff;
        let mask = table.slots.len() - 1;
        let mut slot = hash as usize & mask;
        loop {
            let value = table.slots[slot];
            if value == 0 {
                return None;
            }
            if (value & !0xffff_ffff) == tag {
                let id = (value as u32 - 1) as usize;
                let entry = table.entries[id];
                if entry.hash == hash && entry.name == name && entry.version.is_empty() {
                    return Some(self.bases[shard] + id as u32);
                }
            }
            slot = (slot + 1) & mask;
        }
    }

    fn find_library(&self, library: &str, static_only: bool, extra: &[String]) -> Result<String, LinkError> {
        let directories = self.options.search.iter().chain(extra.iter());
        if let Some(exact) = library.strip_prefix(':') {
            for directory in directories {
                let path = format!("{directory}/{exact}");
                if self.files.exists(&path) {
                    return Ok(path);
                }
            }
            return Err(LinkError::Missing(format!("-l{library}")));
        }
        for directory in directories {
            if !static_only {
                let path = format!("{directory}/lib{library}.so");
                if self.files.exists(&path) {
                    return Ok(path);
                }
            }
            let path = format!("{directory}/lib{library}.a");
            if self.files.exists(&path) {
                return Ok(path);
            }
        }
        Err(LinkError::Missing(format!("-l{library}")))
    }

    fn script_path(&self, name: &str, extra: &[String]) -> Result<String, LinkError> {
        if self.files.exists(name) {
            return Ok(name.to_string());
        }
        if !name.starts_with('/') {
            for directory in self.options.search.iter().chain(extra.iter()) {
                let path = format!("{directory}/{name}");
                if self.files.exists(&path) {
                    return Ok(path);
                }
            }
        }
        Err(LinkError::Missing(name.to_string()))
    }

    fn malformed(name: &str, what: &str) -> LinkError {
        LinkError::Malformed {
            file: name.to_string(),
            what: what.to_string(),
        }
    }

    fn expand(&mut self, path: &str, as_needed: bool, whole_archive: bool, depth: u32) -> Result<(), LinkError> {
        let files = self.files;
        let bytes: &'a [u8] = files.read(path).ok_or_else(|| LinkError::Missing(path.to_string()))?;
        let command_line_object = elf::kind(bytes) == Some(elf::ET_REL);
        let resolved_index = self.resolved.len();
        self.resolved.push(ResolvedInput {
            path: path.to_string(),
            kind: if command_line_object {
                crate::state::INPUT_OBJECT
            } else {
                crate::state::INPUT_OTHER
            },
            source: if command_line_object { self.sources.len() as u32 } else { NONE },
        });
        if elf::is_elf(bytes) {
            let order = self.alloc_order();
            if elf::kind(bytes) == Some(elf::ET_DYN) {
                if self.loaded_shared.insert(path.to_string()) {
                    self.names.push(Name::Path(path.to_string()));
                    self.sources.push(Source::Shared {
                        bytes,
                        path: path.to_string(),
                        as_needed,
                    });
                    self.source_order.push((order, 0));
                }
            } else {
                self.names.push(Name::Path(path.to_string()));
                self.sources.push(Source::Object { bytes, member: false });
                self.source_order.push((order, 0));
            }
        } else if archive::is_archive(bytes) {
            let archive = Archive::parse_headers(bytes).map_err(|what| Self::malformed(path, what))?;
            let archive_index = self.archive_paths.len() as u32;
            self.archive_paths.push(path.to_string());
            let order = self.alloc_order();
            if !whole_archive && let Some(symtab) = archive.symtab() {
                let nested = archive::nested_archive_elf_members(&archive);
                self.lazy_archives.push(LazyArchive {
                    order,
                    archive_path: archive_index,
                    archive,
                    symtab,
                });
                for flat in nested {
                    self.names.push(Name::Member(archive_index, flat.name));
                    self.sources.push(Source::Object {
                        bytes: flat.data,
                        member: true,
                    });
                    self.source_order.push((order, flat.outer_offset));
                }
            } else {
                for flat in archive::flat_elf_members(&archive) {
                    self.names.push(Name::Member(archive_index, flat.name));
                    self.sources.push(Source::Object {
                        bytes: flat.data,
                        member: !whole_archive,
                    });
                    self.source_order.push((order, flat.outer_offset));
                }
            }
        } else if archive::is_thin(bytes) {
            return Err(LinkError::Unsupported(format!("thin archive {path}")));
        } else {
            self.resolved[resolved_index].kind = crate::state::INPUT_SCRIPT;
            if depth == SCRIPT_DEPTH_MAX {
                return Err(LinkError::Usage(format!("linker scripts nested deeper than {SCRIPT_DEPTH_MAX}")));
            }
            let script = script::parse(bytes).map_err(|what| match what.starts_with("unsupported") {
                true => LinkError::Unsupported(format!("{path}: {what}")),
                false => Self::malformed(path, &what),
            })?;
            for item in &script.items {
                let resolved = match &item.input {
                    ScriptInput::Path(name) => self.script_path(name, &script.search)?,
                    ScriptInput::Library(library) => self.find_library(library, false, &script.search)?,
                };
                self.expand(&resolved, as_needed || item.as_needed, whole_archive, depth + 1)?;
            }
            self.resolved[resolved_index].source = (self.resolved.len() - resolved_index - 1) as u32;
        }
        Ok(())
    }

    fn expand_paths_with_id(
        &mut self,
        path: &str,
        depth: u32,
        known_id: Option<Identity>,
        old: Option<&LinkState>,
        identities: &mut Vec<Option<Identity>>,
    ) -> Result<(), LinkError> {
        let files = self.files;
        let id = known_id.or_else(|| files.identity(path));
        if let Some(old_state) = old {
            let pos = self.resolved.len();
            if pos < old_state.input_count() {
                let record = old_state.input(pos);
                if record.kind != crate::state::INPUT_SCRIPT && id == Some(record.identity) {
                    self.resolved.push(ResolvedInput {
                        path: path.to_string(),
                        kind: record.kind,
                        source: NONE,
                    });
                    identities.push(id);
                    return Ok(());
                }
            }
        }
        let head = files
            .prefix(path, elf::EHDR_BYTES)
            .ok_or_else(|| LinkError::Missing(path.to_string()))?;
        let elf_file = elf::is_elf(&head);
        let object = elf::kind(&head) == Some(elf::ET_REL);
        let resolved_index = self.resolved.len();
        let archive_patchable = archive::is_archive(&head)
            && old.is_some_and(|old_state| {
                resolved_index < old_state.input_count() && old_state.input(resolved_index).kind == crate::state::INPUT_ARCHIVE_OBJ
            });
        self.resolved.push(ResolvedInput {
            path: path.to_string(),
            kind: if object {
                crate::state::INPUT_OBJECT
            } else if archive_patchable {
                crate::state::INPUT_ARCHIVE_OBJ
            } else {
                crate::state::INPUT_OTHER
            },
            source: NONE,
        });
        identities.push(id);
        if elf_file || archive::is_archive(&head) || archive::is_thin(&head) {
            return Ok(());
        }
        self.resolved[resolved_index].kind = crate::state::INPUT_SCRIPT;
        let bytes: &'a [u8] = files.read(path).ok_or_else(|| LinkError::Missing(path.to_string()))?;
        if depth == SCRIPT_DEPTH_MAX {
            return Err(LinkError::Usage(format!("linker scripts nested deeper than {SCRIPT_DEPTH_MAX}")));
        }
        let script = script::parse(bytes).map_err(|what| LinkError::Unsupported(format!("{path}: {what}")))?;
        for item in &script.items {
            let resolved = match &item.input {
                ScriptInput::Path(name) => self.script_path(name, &script.search)?,
                ScriptInput::Library(library) => self.find_library(library, false, &script.search)?,
            };
            self.expand_paths_with_id(&resolved, depth + 1, None, old, identities)?;
        }
        Ok(())
    }

    fn try_reuse_script(
        &mut self,
        old: &LinkState,
        pos: usize,
        path: &str,
        id: Option<Identity>,
        identities: &mut Vec<Option<Identity>>,
    ) -> bool {
        let record = old.input(pos);
        if record.kind != crate::state::INPUT_SCRIPT || id != Some(record.identity) || record.object == NONE {
            return false;
        }
        let child_count = record.object as usize;
        if pos + 1 + child_count > old.input_count() {
            return false;
        }
        let mut children: Vec<(String, u8, Option<Identity>)> = Vec::with_capacity(child_count);
        for offset in 1..=child_count {
            let child_idx = pos + offset;
            let child_rec = old.input(child_idx);
            let Some(child_path) = old.input_path(child_idx) else {
                return false;
            };
            let child_id = self.files.identity(child_path);
            if child_id != Some(child_rec.identity) {
                return false;
            }
            children.push((child_path.to_string(), child_rec.kind, child_id));
        }
        self.resolved.push(ResolvedInput {
            path: path.to_string(),
            kind: crate::state::INPUT_SCRIPT,
            source: record.object,
        });
        identities.push(id);
        for (child_path, kind, child_id) in children {
            self.resolved.push(ResolvedInput {
                path: child_path,
                kind,
                source: NONE,
            });
            identities.push(child_id);
        }
        true
    }

    pub fn patchable_inputs(&self) -> Vec<Option<(u8, u32)>> {
        let mut object_of_source: crate::FastMap<u32, u32> = crate::FastMap::default();
        let mut objects_by_archive: crate::FastMap<&str, Vec<u32>> = crate::FastMap::default();
        for (index, object) in self.objects.iter().enumerate() {
            object_of_source.insert(object.file, index as u32);
            if let Some(Name::Member(archive_index, _)) = self.names.get(object.file as usize)
                && let Some(path) = self.archive_paths.get(*archive_index as usize)
            {
                objects_by_archive.entry(path.as_str()).or_default().push(index as u32);
            }
        }
        let mut claimed: crate::FastSet<u32> = crate::FastSet::default();
        self.resolved
            .iter()
            .map(|input| {
                if input.kind == crate::state::INPUT_OBJECT
                    && let Some(&obj) = object_of_source.get(&input.source)
                    && claimed.insert(obj)
                {
                    return Some((crate::state::INPUT_OBJECT, obj));
                }
                if input.kind == crate::state::INPUT_OTHER
                    && let Some(objs) = objects_by_archive.get(input.path.as_str())
                    && objs.len() == 1
                    && !claimed.contains(&objs[0])
                    && self.files.read(&input.path).and_then(archive::single_elf_member).is_some()
                {
                    claimed.insert(objs[0]);
                    return Some((crate::state::INPUT_ARCHIVE_OBJ, objs[0]));
                }
                None
            })
            .collect()
    }

    pub fn expand_for_patch(&mut self, old: &LinkState) -> Result<Vec<Option<Identity>>, LinkError> {
        let options = self.options;
        let mut identities = Vec::with_capacity(old.input_count());
        if options.inputs.len() >= PARALLEL_STAT_MIN {
            let path_positions: Vec<(usize, &str)> = options
                .inputs
                .iter()
                .enumerate()
                .filter_map(|(index, input)| match &input.kind {
                    InputKind::Path(path) => Some((index, path.as_str())),
                    InputKind::Library(_) => None,
                })
                .collect();
            let pre_ids: Vec<Option<Identity>> = {
                let files = self.files;
                crate::par::map_limited(path_positions.len(), 8, |index| files.identity(path_positions[index].1))
            };
            let mut path_cursor = 0usize;
            for input in &options.inputs {
                let pos = self.resolved.len();
                match &input.kind {
                    InputKind::Path(path) => {
                        let id = pre_ids[path_cursor];
                        path_cursor += 1;
                        if pos < old.input_count() {
                            let record = old.input(pos);
                            if record.kind != crate::state::INPUT_SCRIPT && id == Some(record.identity) {
                                self.resolved.push(ResolvedInput {
                                    path: path.clone(),
                                    kind: record.kind,
                                    source: NONE,
                                });
                                identities.push(id);
                                continue;
                            }
                            if self.try_reuse_script(old, pos, path, id, &mut identities) {
                                continue;
                            }
                        }
                        self.expand_paths_with_id(path, 0, id, Some(old), &mut identities)?;
                    }
                    InputKind::Library(library) => {
                        if pos < old.input_count()
                            && let Some(cached) = old.input_path(pos)
                        {
                            let id = self.files.identity(cached);
                            let record = old.input(pos);
                            if record.kind != crate::state::INPUT_SCRIPT && id == Some(record.identity) {
                                self.resolved.push(ResolvedInput {
                                    path: cached.to_string(),
                                    kind: record.kind,
                                    source: NONE,
                                });
                                identities.push(id);
                                continue;
                            }
                            if self.try_reuse_script(old, pos, cached, id, &mut identities) {
                                continue;
                            }
                        }
                        let path = self.find_library(library, input.static_only, &[])?;
                        let id = self.files.identity(&path);
                        self.expand_paths_with_id(&path, 0, id, Some(old), &mut identities)?;
                    }
                }
            }
            return Ok(identities);
        }
        for input in &options.inputs {
            let pos = self.resolved.len();
            match &input.kind {
                InputKind::Path(path) => {
                    let id = self.files.identity(path);
                    if pos < old.input_count() {
                        let record = old.input(pos);
                        if record.kind != crate::state::INPUT_SCRIPT && id == Some(record.identity) {
                            self.resolved.push(ResolvedInput {
                                path: path.clone(),
                                kind: record.kind,
                                source: NONE,
                            });
                            identities.push(id);
                            continue;
                        }
                        if self.try_reuse_script(old, pos, path, id, &mut identities) {
                            continue;
                        }
                    }
                    self.expand_paths_with_id(path, 0, id, Some(old), &mut identities)?;
                }
                InputKind::Library(library) => {
                    if pos < old.input_count()
                        && let Some(cached) = old.input_path(pos)
                    {
                        let id = self.files.identity(cached);
                        let record = old.input(pos);
                        if record.kind != crate::state::INPUT_SCRIPT && id == Some(record.identity) {
                            self.resolved.push(ResolvedInput {
                                path: cached.to_string(),
                                kind: record.kind,
                                source: NONE,
                            });
                            identities.push(id);
                            continue;
                        }
                        if self.try_reuse_script(old, pos, cached, id, &mut identities) {
                            continue;
                        }
                    }
                    let path = self.find_library(library, input.static_only, &[])?;
                    let id = self.files.identity(&path);
                    self.expand_paths_with_id(&path, 0, id, Some(old), &mut identities)?;
                }
            }
        }
        Ok(identities)
    }

    fn parse_sources(&self) -> Vec<Parsed<'a>> {
        let weights: Vec<u64> = self
            .sources
            .iter()
            .map(|source| match source {
                Source::Object { bytes, .. } | Source::Shared { bytes, .. } => bytes.len() as u64,
            })
            .collect();
        crate::par::map_work_steal_lpt(&weights, |index| {
            let mut parsed = Parsed {
                object: None,
                shared: None,
                error: None,
                entries: Vec::new(),
                starts: [0; SHARDS + 1],
                has_common: false,
            };
            let result = match &self.sources[index] {
                Source::Object { bytes, .. } => match Object::parse(index as u32, bytes) {
                    Ok(object) => object_entries(&object).inspect(|_| parsed.object = Some(object)),
                    Err(what) => Err(Self::malformed(&self.name(index as u32), what)),
                },
                Source::Shared { bytes, path, as_needed } => match Shared::parse(path, bytes, *as_needed) {
                    Ok(shared) => {
                        let entries = shared_entries(&shared);
                        parsed.shared = Some(shared);
                        Ok(entries)
                    }
                    Err(what) => Err(Self::malformed(&self.name(index as u32), what)),
                },
            };
            match result {
                Ok(entries) => {
                    parsed.has_common = entries.iter().any(|entry| entry.kind & ENTRY_COMMON != 0);
                    let (entries, starts) = by_shard(entries);
                    parsed.entries = entries;
                    parsed.starts = starts;
                }
                Err(error) => parsed.error = Some(error),
            }
            parsed
        })
    }

    fn parse_lazy_archives(&self) -> Vec<ParsedLazy<'a>> {
        let weights: Vec<u64> = self.lazy_archives.iter().map(|lazy| lazy.symtab.len() as u64).collect();
        crate::par::map_work_steal_lpt(&weights, |index| {
            let lazy = &self.lazy_archives[index];
            let mut entries = Vec::with_capacity(lazy.symtab.len());
            for (offset, name) in lazy.symtab.iter() {
                entries.push(LazyEntry {
                    hash: symbol_hash(name, b""),
                    name,
                    offset,
                });
            }
            let (entries, starts) = lazy_by_shard(entries);
            ParsedLazy { entries, starts }
        })
    }

    pub(crate) fn is_member(&self, index: u32) -> bool {
        matches!(self.sources[index as usize], Source::Object { member: true, .. })
    }

    pub fn expand_inputs(&mut self) -> Result<(), LinkError> {
        let options = self.options;
        if options.inputs.len() < PARALLEL_PREMAP_MIN {
            for input in &options.inputs {
                match &input.kind {
                    InputKind::Path(path) => self.expand(path, input.as_needed, input.whole_archive, 0)?,
                    InputKind::Library(library) => {
                        let path = self.find_library(library, input.static_only, &[])?;
                        self.expand(&path, input.as_needed, input.whole_archive, 0)?;
                    }
                }
            }
            return Ok(());
        }
        let files = self.files;
        let pre: Vec<ArchiveMembers<'a>> = crate::par::map_work_steal(options.inputs.len(), |index| {
            let input = &options.inputs[index];
            let path = match &input.kind {
                InputKind::Path(path) => path.clone(),
                InputKind::Library(library) => match self.find_library(library, input.static_only, &[]) {
                    Ok(path) => path,
                    Err(error) => return Some(Err(error)),
                },
            };
            let Some(bytes) = files.read(&path) else {
                return Some(Ok(PreRead::Fallback(path)));
            };
            if elf::is_elf(bytes) {
                if elf::kind(bytes) == Some(elf::ET_DYN) {
                    return Some(Ok(PreRead::Shared(path, bytes)));
                }
                return Some(Ok(PreRead::Object(path, bytes)));
            }
            if !archive::is_archive(bytes) {
                return Some(Ok(PreRead::Fallback(path)));
            }
            let parsed = Archive::parse_headers(bytes).map_err(|what| Self::malformed(&path, what));
            let archive = match parsed {
                Ok(archive) => archive,
                Err(error) => return Some(Err(error)),
            };
            if !input.whole_archive
                && let Some(symtab) = archive.symtab()
            {
                let nested: Vec<_> = archive::nested_archive_elf_members(&archive)
                    .into_iter()
                    .map(|flat| (flat.name, flat.data, flat.outer_offset))
                    .collect();
                return Some(Ok(PreRead::LazyArchive(path, archive, symtab, nested)));
            }
            let members: Vec<_> = archive::flat_elf_members(&archive)
                .into_iter()
                .map(|flat| (flat.name, flat.data, flat.outer_offset))
                .collect();
            Some(Ok(PreRead::Archive(path, members)))
        });
        for (input, ready) in options.inputs.iter().zip(pre) {
            match ready {
                Some(ready) => match ready? {
                    PreRead::Object(path, bytes) => {
                        let source = self.sources.len() as u32;
                        self.resolved.push(ResolvedInput {
                            path: path.clone(),
                            kind: crate::state::INPUT_OBJECT,
                            source,
                        });
                        let order = self.alloc_order();
                        self.names.push(Name::Path(path));
                        self.sources.push(Source::Object { bytes, member: false });
                        self.source_order.push((order, 0));
                    }
                    PreRead::Shared(path, bytes) => {
                        self.resolved.push(ResolvedInput {
                            path: path.clone(),
                            kind: crate::state::INPUT_OTHER,
                            source: NONE,
                        });
                        let order = self.alloc_order();
                        if self.loaded_shared.insert(path.clone()) {
                            self.names.push(Name::Path(path.clone()));
                            self.sources.push(Source::Shared {
                                bytes,
                                path,
                                as_needed: input.as_needed,
                            });
                            self.source_order.push((order, 0));
                        }
                    }
                    PreRead::LazyArchive(path, archive, symtab, nested) => {
                        self.resolved.push(ResolvedInput {
                            path: path.clone(),
                            kind: crate::state::INPUT_OTHER,
                            source: NONE,
                        });
                        let archive_index = self.archive_paths.len() as u32;
                        self.archive_paths.push(path);
                        let order = self.alloc_order();
                        self.lazy_archives.push(LazyArchive {
                            order,
                            archive_path: archive_index,
                            archive,
                            symtab,
                        });
                        for (name, data, offset) in nested {
                            self.names.push(Name::Member(archive_index, name));
                            self.sources.push(Source::Object { bytes: data, member: true });
                            self.source_order.push((order, offset));
                        }
                    }
                    PreRead::Archive(path, members) => {
                        self.resolved.push(ResolvedInput {
                            path: path.clone(),
                            kind: crate::state::INPUT_OTHER,
                            source: NONE,
                        });
                        let archive_index = self.archive_paths.len() as u32;
                        self.archive_paths.push(path);
                        let order = self.alloc_order();
                        for (name, data, offset) in members {
                            self.names.push(Name::Member(archive_index, name));
                            self.sources.push(Source::Object {
                                bytes: data,
                                member: !input.whole_archive,
                            });
                            self.source_order.push((order, offset));
                        }
                    }
                    PreRead::Fallback(path) => self.expand(&path, input.as_needed, input.whole_archive, 0)?,
                },
                None => match &input.kind {
                    InputKind::Path(path) => self.expand(path, input.as_needed, input.whole_archive, 0)?,
                    InputKind::Library(library) => {
                        let path = self.find_library(library, input.static_only, &[])?;
                        self.expand(&path, input.as_needed, input.whole_archive, 0)?;
                    }
                },
            }
        }
        Ok(())
    }

    pub fn load(&mut self, mark: &mut dyn FnMut(&'static str)) -> Result<(), LinkError> {
        self.expand_inputs()?;
        let input_bytes: u64 = self
            .sources
            .iter()
            .map(|source| match source {
                Source::Object { bytes, .. } | Source::Shared { bytes, .. } => bytes.len() as u64,
            })
            .sum::<u64>()
            + self.lazy_archives.iter().map(|lazy| lazy.archive.bytes.len() as u64).sum::<u64>();
        crate::par::limit_to_work(input_bytes);
        mark("load_expand");
        let mut parsed = self.parse_sources();
        let lazy_parsed = self.parse_lazy_archives();
        mark("load_parse");
        for (index, source) in self.sources.iter().enumerate() {
            if let Source::Object { member: false, .. } | Source::Shared { .. } = source
                && let Some(error) = parsed[index].error.take()
            {
                return Err(error);
            }
        }
        let mut ids: Vec<Vec<u32>> = crate::par::map(parsed.len(), |index| vec![0u32; parsed[index].entries.len()]);
        let (mut shards, lazy_shards) = self.intern(&parsed, &lazy_parsed, &mut ids);
        drop(lazy_parsed);
        mark("load_intern");
        let mut live = GrowableBitSet::with_capacity(self.sources.len());
        let mut frontier: Vec<u32> = Vec::new();
        for (index, source) in self.sources.iter().enumerate() {
            if let Source::Object { member: false, .. } = source {
                live.insert(index);
                frontier.push(index as u32);
            }
        }
        self.fetch_members(&mut parsed, &mut ids, &mut shards, &lazy_shards, &mut live, frontier);
        drop(lazy_shards);
        mark("load_fetch");
        for (index, file) in parsed.iter_mut().enumerate() {
            if live.contains(index)
                && let Some(error) = file.error.take()
            {
                return Err(error);
            }
        }
        let mut live_files: Vec<u32> = live
            .iter()
            .filter(|&index| parsed[index].object.is_some())
            .map(|index| index as u32)
            .collect();
        live_files.sort_unstable_by_key(|&file| self.source_order[file as usize]);
        self.discard_groups(&mut parsed, &live_files)?;
        mark("load_groups");
        self.finish(parsed, ids, shards, live_files)
    }
}

impl<'a> Linker<'a> {
    fn intern(&self, parsed: &[Parsed<'a>], lazy_parsed: &[ParsedLazy<'a>], ids: &mut [Vec<u32>]) -> (Vec<Shard<'a>>, Vec<LazyShard<'a>>) {
        let undefined = &self.options.undefined;
        let mut capacity = [undefined.len(); SHARDS];
        for file in parsed {
            for (shard, slots) in capacity.iter_mut().enumerate() {
                *slots += (file.starts[shard + 1] - file.starts[shard]) as usize;
            }
        }
        let mut lazy_capacity = [0usize; SHARDS];
        for lazy in lazy_parsed {
            for (shard, slots) in lazy_capacity.iter_mut().enumerate() {
                *slots += (lazy.starts[shard + 1] - lazy.starts[shard]) as usize;
            }
        }
        let mut per_shard: Vec<Vec<(u32, &mut [u32])>> = (0..SHARDS).map(|_| Vec::new()).collect();
        for (file, file_ids) in ids.iter_mut().enumerate() {
            let starts = &parsed[file].starts;
            let mut rest: &mut [u32] = file_ids;
            for (shard, list) in per_shard.iter_mut().enumerate() {
                let count = (starts[shard + 1] - starts[shard]) as usize;
                let (mine, tail) = std::mem::take(&mut rest).split_at_mut(count);
                rest = tail;
                if count > 0 {
                    list.push((file as u32, mine));
                }
            }
        }
        let mut results: Vec<Option<(Shard<'a>, LazyShard<'a>)>> = (0..SHARDS).map(|_| None).collect();
        let mut work: Vec<_> = per_shard.into_iter().zip(results.iter_mut()).collect();
        let shard_weights: Vec<u64> = (0..SHARDS).map(|s| (capacity[s] + lazy_capacity[s]) as u64).collect();
        crate::par::for_each_mut_work_steal_lpt(&mut work, &shard_weights, |shard_index, (files, slot)| {
            let mut shard = Shard::new(capacity[shard_index] + (lazy_capacity[shard_index] >> 3));
            let mut lazy_shard = LazyShard::new(lazy_capacity[shard_index]);
            for (file, out) in files.iter_mut() {
                let file_parsed = &parsed[*file as usize];
                let start = file_parsed.starts[shard_index] as usize;
                let member = self.is_member(*file);
                let (order, file_offset) = self.source_order[*file as usize];
                for (offset, out_id) in out.iter_mut().enumerate() {
                    let entry = file_parsed.entries[start + offset];
                    let id = shard.intern(entry.hash, entry.name, entry.version);
                    *out_id = id;
                    let defined = entry.kind & ENTRY_DEFINED != 0;
                    let shared = entry.kind & ENTRY_SHARED != 0;
                    let m = &mut shard.meta[id as usize];
                    if defined && (member || shared) && (order, file_offset) < (m.provider_order, m.provider_offset) {
                        m.provider = *file;
                        m.provider_symbol = entry.symbol;
                        m.provider_order = order;
                        m.provider_offset = file_offset;
                        m.bits &= !META_LAZY_PROVIDER;
                    }
                    if shared && defined {
                        m.bits |= META_SHARED_DEFINED;
                    } else if shared {
                        m.bits |= META_DSO_REF;
                    }
                }
            }
            for (lazy_index, lazy) in lazy_parsed.iter().enumerate() {
                let start = lazy.starts[shard_index] as usize;
                let end = lazy.starts[shard_index + 1] as usize;
                if start == end {
                    continue;
                }
                let order = self.lazy_archives[lazy_index].order;
                for entry in &lazy.entries[start..end] {
                    lazy_shard.insert_first(entry.hash, entry.name, lazy_index as u32, entry.offset, order);
                }
            }
            for name in undefined {
                let name: &'a [u8] = name.as_bytes();
                let hash = symbol_hash(name, b"");
                if shard_of(hash) == shard_index {
                    shard.intern(hash, name, b"");
                }
            }
            shard.reset_resolution();
            self.mark_undefined_options(shard_index, &mut shard);
            **slot = Some((shard, lazy_shard));
        });
        let mut shards = Vec::with_capacity(SHARDS);
        let mut lazy_shards = Vec::with_capacity(SHARDS);
        for pair in results {
            let (s, l) = pair.expect("shard initialized");
            shards.push(s);
            lazy_shards.push(l);
        }
        (shards, lazy_shards)
    }

    fn mark_undefined_options(&self, shard_index: usize, shard: &mut Shard<'a>) {
        for name in &self.options.undefined {
            let hash = symbol_hash(name.as_bytes(), b"");
            if shard_of(hash) == shard_index
                && let Ok(id) = shard.find(hash, name.as_bytes(), b"")
            {
                shard.res[id as usize].flags |= STRONG_REF;
                shard.touched.push(id);
            }
        }
    }

    fn fetch_members(
        &mut self,
        parsed: &mut Vec<Parsed<'a>>,
        ids: &mut Vec<Vec<u32>>,
        shards: &mut [Shard<'a>],
        lazy_shards: &[LazyShard<'a>],
        live: &mut GrowableBitSet<usize>,
        mut frontier: Vec<u32>,
    ) {
        let mut pulled_lazy: FastSet<(u32, u64)> = FastSet::default();
        let mut first_wave = true;
        while !frontier.is_empty() {
            let current: &GrowableBitSet<usize> = live;
            let sources: &[Source<'a>] = self.sources.as_slice();
            let parsed_ref: &[Parsed<'a>] = parsed.as_slice();
            let ids_ref: &[Vec<u32>] = ids.as_slice();
            if first_wave {
                first_wave = false;
                crate::par::for_each_mut_work_steal(shards, |shard_index, shard| {
                    for &file in &frontier {
                        let file_parsed = &parsed_ref[file as usize];
                        if file_parsed.object.is_none() {
                            continue;
                        }
                        let start = file_parsed.starts[shard_index] as usize;
                        let end = file_parsed.starts[shard_index + 1] as usize;
                        if start == end {
                            continue;
                        }
                        let file_ids = &ids_ref[file as usize];
                        for at in start..end {
                            let entry = file_parsed.entries[at];
                            let id = file_ids[at] as usize;
                            let state = &mut shard.res[id];
                            if entry.kind & ENTRY_DEFINED != 0 {
                                if entry.kind & ENTRY_WEAK != 0 {
                                    if state.weak == NONE {
                                        state.weak = file;
                                    }
                                } else if state.strong == NONE {
                                    state.strong = file;
                                }
                            } else if entry.kind & ENTRY_WEAK != 0 {
                                state.flags |= WEAK_REF;
                            } else if state.flags & STRONG_REF == 0 {
                                state.flags |= STRONG_REF;
                                if state.strong == NONE && state.weak == NONE {
                                    shard.touched.push(id as u32);
                                }
                            }
                        }
                    }
                    let lazy_shard = &lazy_shards[shard_index];
                    let mut touched = std::mem::take(&mut shard.touched);
                    for &id_u32 in &touched {
                        let id = id_u32 as usize;
                        let state = shard.res[id];
                        if state.flags & STRONG_REF == 0 || state.strong != NONE || state.weak != NONE {
                            continue;
                        }
                        let meta = shard.meta[id];
                        let provider = meta.provider;
                        let entry = shard.entries[id];
                        let lazy_hit = if entry.version.is_empty() {
                            lazy_shard.find(entry.hash, entry.name)
                        } else {
                            None
                        };
                        if let Some(lp) = lazy_hit
                            && (provider == NONE || (lp.order, lp.offset) < (meta.provider_order, meta.provider_offset))
                        {
                            shard.lazy_requests.push((lp.archive, lp.offset));
                        } else if provider != NONE
                            && matches!(sources[provider as usize], Source::Object { member: true, .. })
                            && !current.contains(provider as usize)
                        {
                            shard.requests.push(provider);
                        }
                    }
                    touched.clear();
                    shard.touched = touched;
                });
            }
            let mut next: Vec<u32> = shards.iter_mut().flat_map(|shard| shard.requests.drain(..)).collect();
            next.sort_unstable();
            next.dedup();
            for &file in &next {
                live.insert(file as usize);
            }
            let mut lazy_next: Vec<(u32, u64)> = shards.iter_mut().flat_map(|shard| shard.lazy_requests.drain(..)).collect();
            lazy_next.sort_unstable();
            lazy_next.dedup();
            lazy_next.retain(|key| pulled_lazy.insert(*key));
            if next.is_empty() && lazy_next.is_empty() {
                break;
            }
            let eager_count = next.len();
            if !lazy_next.is_empty() {
                let base_file = self.sources.len() as u32;
                let lazy_archives = &self.lazy_archives;
                let archive_paths = &self.archive_paths;
                let mut loaded: Vec<LoadedLazy<'a>> = crate::par::map_work_steal(lazy_next.len(), |index| {
                    let (lazy_idx, offset) = lazy_next[index];
                    let lazy = &lazy_archives[lazy_idx as usize];
                    let file_id = base_file + index as u32;
                    let mut item = Parsed {
                        object: None,
                        shared: None,
                        error: None,
                        entries: Vec::new(),
                        starts: [0; SHARDS + 1],
                        has_common: false,
                    };
                    match lazy.archive.member_at_offset(offset) {
                        Ok(member) => {
                            let name = Name::Member(lazy.archive_path, member.name);
                            if elf::is_elf(member.data) {
                                match Object::parse(file_id, member.data) {
                                    Ok(object) => match object_entries(&object) {
                                        Ok(entries) => {
                                            item.has_common = entries.iter().any(|entry| entry.kind & ENTRY_COMMON != 0);
                                            let (entries, starts) = by_shard(entries);
                                            item.object = Some(object);
                                            item.entries = entries;
                                            item.starts = starts;
                                        }
                                        Err(error) => item.error = Some(error),
                                    },
                                    Err(what) => {
                                        let label = format!(
                                            "{}({})",
                                            archive_paths[lazy.archive_path as usize],
                                            String::from_utf8_lossy(member.name)
                                        );
                                        item.error = Some(Self::malformed(&label, what));
                                    }
                                }
                            }
                            let ids = vec![0u32; item.entries.len()];
                            LoadedLazy {
                                name,
                                bytes: member.data,
                                order: (lazy.order, offset),
                                item,
                                ids,
                            }
                        }
                        Err(what) => {
                            let label = archive_paths[lazy.archive_path as usize].clone();
                            item.error = Some(Self::malformed(&label, what));
                            LoadedLazy {
                                name: Name::Member(lazy.archive_path, b""),
                                bytes: &[][..],
                                order: (lazy.order, offset),
                                item,
                                ids: Vec::new(),
                            }
                        }
                    }
                });
                let new_count = loaded.len();
                let mut new_ids: Vec<Vec<u32>> = Vec::with_capacity(new_count);
                for (
                    index,
                    LoadedLazy {
                        name,
                        bytes,
                        order,
                        item,
                        ids: file_ids,
                    },
                ) in loaded.drain(..).enumerate()
                {
                    let file_id = base_file + index as u32;
                    new_ids.push(file_ids);
                    self.names.push(name);
                    self.sources.push(Source::Object { bytes, member: true });
                    self.source_order.push(order);
                    parsed.push(item);
                    live.insert(file_id as usize);
                    next.push(file_id);
                }
                let eager_files = &next[..eager_count];
                let current_live: &GrowableBitSet<usize> = live;
                let sources_slice: &[Source<'a>] = self.sources.as_slice();
                let parsed_slice: &[Parsed<'a>] = parsed.as_slice();
                let ids_slice: &[Vec<u32>] = ids.as_slice();
                let batch_entries: usize = eager_files.iter().map(|&f| parsed_slice[f as usize].entries.len()).sum::<usize>()
                    + new_ids.iter().map(Vec::len).sum::<usize>();
                if batch_entries < 1024 || crate::par::threads() <= 1 {
                    for &file in eager_files {
                        let file_parsed = &parsed_slice[file as usize];
                        if file_parsed.object.is_none() {
                            continue;
                        }
                        let file_ids = &ids_slice[file as usize];
                        for shard_index in 0..SHARDS {
                            let start = file_parsed.starts[shard_index] as usize;
                            let end = file_parsed.starts[shard_index + 1] as usize;
                            if start == end {
                                continue;
                            }
                            let shard = &mut shards[shard_index];
                            for at in start..end {
                                let entry = file_parsed.entries[at];
                                let id = file_ids[at] as usize;
                                let state = &mut shard.res[id];
                                if entry.kind & ENTRY_DEFINED != 0 {
                                    if entry.kind & ENTRY_WEAK != 0 {
                                        if state.weak == NONE {
                                            state.weak = file;
                                        }
                                    } else if state.strong == NONE {
                                        state.strong = file;
                                    }
                                } else if entry.kind & ENTRY_WEAK != 0 {
                                    state.flags |= WEAK_REF;
                                } else if state.flags & STRONG_REF == 0 {
                                    state.flags |= STRONG_REF;
                                    if state.strong == NONE && state.weak == NONE {
                                        shard.touched.push(id as u32);
                                    }
                                }
                            }
                        }
                    }
                    for (offset, file_ids) in new_ids.iter_mut().enumerate() {
                        let file = base_file + offset as u32;
                        let file_parsed = &parsed_slice[file as usize];
                        if file_parsed.object.is_none() {
                            continue;
                        }
                        for shard_index in 0..SHARDS {
                            let start = file_parsed.starts[shard_index] as usize;
                            let end = file_parsed.starts[shard_index + 1] as usize;
                            if start == end {
                                continue;
                            }
                            let shard = &mut shards[shard_index];
                            for at in start..end {
                                let entry = file_parsed.entries[at];
                                let id = shard.intern(entry.hash, entry.name, entry.version);
                                file_ids[at] = id;
                                if id as usize >= shard.res.len() {
                                    shard.res.resize(shard.entries.len(), EMPTY_RESOLVE);
                                }
                                let state = &mut shard.res[id as usize];
                                if entry.kind & ENTRY_DEFINED != 0 {
                                    if entry.kind & ENTRY_WEAK != 0 {
                                        if state.weak == NONE {
                                            state.weak = file;
                                        }
                                    } else if state.strong == NONE {
                                        state.strong = file;
                                    }
                                } else if entry.kind & ENTRY_WEAK != 0 {
                                    state.flags |= WEAK_REF;
                                } else if state.flags & STRONG_REF == 0 {
                                    state.flags |= STRONG_REF;
                                    if state.strong == NONE && state.weak == NONE {
                                        shard.touched.push(id);
                                    }
                                }
                            }
                        }
                    }
                    for shard_index in 0..SHARDS {
                        if shards[shard_index].touched.is_empty() {
                            continue;
                        }
                        let shard = &mut shards[shard_index];
                        let lazy_shard = &lazy_shards[shard_index];
                        let mut touched = std::mem::take(&mut shard.touched);
                        for &id_u32 in &touched {
                            let id = id_u32 as usize;
                            let state = shard.res[id];
                            if state.flags & STRONG_REF == 0 || state.strong != NONE || state.weak != NONE {
                                continue;
                            }
                            let meta = shard.meta[id];
                            let provider = meta.provider;
                            let entry = shard.entries[id];
                            let lazy_hit = if entry.version.is_empty() {
                                lazy_shard.find(entry.hash, entry.name)
                            } else {
                                None
                            };
                            if let Some(lp) = lazy_hit
                                && (provider == NONE || (lp.order, lp.offset) < (meta.provider_order, meta.provider_offset))
                            {
                                shard.lazy_requests.push((lp.archive, lp.offset));
                            } else if provider != NONE
                                && matches!(sources_slice[provider as usize], Source::Object { member: true, .. })
                                && !current_live.contains(provider as usize)
                            {
                                shard.requests.push(provider);
                            }
                        }
                        touched.clear();
                        shard.touched = touched;
                    }
                } else {
                    let mut per_shard: Vec<Vec<(u32, &mut [u32])>> = (0..SHARDS).map(|_| Vec::new()).collect();
                    for (offset, file_ids) in new_ids.iter_mut().enumerate() {
                        let file_id = base_file + offset as u32;
                        let starts = &parsed_slice[file_id as usize].starts;
                        let mut rest: &mut [u32] = file_ids;
                        for (shard, list) in per_shard.iter_mut().enumerate() {
                            let count = (starts[shard + 1] - starts[shard]) as usize;
                            let (mine, tail) = std::mem::take(&mut rest).split_at_mut(count);
                            rest = tail;
                            if count > 0 {
                                list.push((file_id, mine));
                            }
                        }
                    }
                    let mut work: Vec<ShardWork<'_, 'a>> = shards.iter_mut().zip(per_shard).collect();
                    crate::par::for_each_mut_work_steal(&mut work, |shard_index, (shard, files)| {
                        for &file in eager_files {
                            let file_parsed = &parsed_slice[file as usize];
                            if file_parsed.object.is_none() {
                                continue;
                            }
                            let start = file_parsed.starts[shard_index] as usize;
                            let end = file_parsed.starts[shard_index + 1] as usize;
                            if start == end {
                                continue;
                            }
                            let file_ids = &ids_slice[file as usize];
                            for at in start..end {
                                let entry = file_parsed.entries[at];
                                let id = file_ids[at] as usize;
                                let state = &mut shard.res[id];
                                if entry.kind & ENTRY_DEFINED != 0 {
                                    if entry.kind & ENTRY_WEAK != 0 {
                                        if state.weak == NONE {
                                            state.weak = file;
                                        }
                                    } else if state.strong == NONE {
                                        state.strong = file;
                                    }
                                } else if entry.kind & ENTRY_WEAK != 0 {
                                    state.flags |= WEAK_REF;
                                } else if state.flags & STRONG_REF == 0 {
                                    state.flags |= STRONG_REF;
                                    if state.strong == NONE && state.weak == NONE {
                                        shard.touched.push(id as u32);
                                    }
                                }
                            }
                        }
                        for (file, out) in files.iter_mut() {
                            let file_parsed = &parsed_slice[*file as usize];
                            if file_parsed.object.is_none() {
                                continue;
                            }
                            let start = file_parsed.starts[shard_index] as usize;
                            for (offset, slot) in out.iter_mut().enumerate() {
                                let entry = file_parsed.entries[start + offset];
                                let id = shard.intern(entry.hash, entry.name, entry.version);
                                *slot = id;
                                if id as usize >= shard.res.len() {
                                    shard.res.resize(shard.entries.len(), EMPTY_RESOLVE);
                                }
                                let state = &mut shard.res[id as usize];
                                if entry.kind & ENTRY_DEFINED != 0 {
                                    if entry.kind & ENTRY_WEAK != 0 {
                                        if state.weak == NONE {
                                            state.weak = *file;
                                        }
                                    } else if state.strong == NONE {
                                        state.strong = *file;
                                    }
                                } else if entry.kind & ENTRY_WEAK != 0 {
                                    state.flags |= WEAK_REF;
                                } else if state.flags & STRONG_REF == 0 {
                                    state.flags |= STRONG_REF;
                                    if state.strong == NONE && state.weak == NONE {
                                        shard.touched.push(id);
                                    }
                                }
                            }
                        }
                        let lazy_shard = &lazy_shards[shard_index];
                        let mut touched = std::mem::take(&mut shard.touched);
                        for &id_u32 in &touched {
                            let id = id_u32 as usize;
                            let state = shard.res[id];
                            if state.flags & STRONG_REF == 0 || state.strong != NONE || state.weak != NONE {
                                continue;
                            }
                            let meta = shard.meta[id];
                            let provider = meta.provider;
                            let entry = shard.entries[id];
                            let lazy_hit = if entry.version.is_empty() {
                                lazy_shard.find(entry.hash, entry.name)
                            } else {
                                None
                            };
                            if let Some(lp) = lazy_hit
                                && (provider == NONE || (lp.order, lp.offset) < (meta.provider_order, meta.provider_offset))
                            {
                                shard.lazy_requests.push((lp.archive, lp.offset));
                            } else if provider != NONE
                                && matches!(sources_slice[provider as usize], Source::Object { member: true, .. })
                                && !current_live.contains(provider as usize)
                            {
                                shard.requests.push(provider);
                            }
                        }
                        touched.clear();
                        shard.touched = touched;
                    });
                }
                ids.extend(new_ids);
            } else {
                first_wave = true;
            }
            frontier = next;
        }
    }

    fn group_records(&self, index: usize, object: &Object<'a>) -> Result<Vec<(&'a [u8], u32)>, LinkError> {
        let mut records = Vec::new();
        for section in 0..object.sections.len() as u32 {
            if object.sections[section as usize].kind != elf::SHT_GROUP {
                continue;
            }
            let data = object.data(section);
            if data.len() < 4 || data.len() % 4 != 0 {
                return Err(Self::malformed(&self.name(index as u32), "group section size"));
            }
            if elf::u32_at(data, 0) & elf::GRP_COMDAT == 0 {
                continue;
            }
            let signature_index = object.sections[section as usize].info;
            if signature_index >= object.symbol_count() {
                return Err(Self::malformed(&self.name(index as u32), "group signature index out of range"));
            }
            for at in (4..data.len()).step_by(4) {
                if elf::u32_at(data, at) as usize >= object.sections.len() {
                    return Err(Self::malformed(&self.name(index as u32), "group member index out of range"));
                }
            }
            records.push((object.group_signature(signature_index), section));
        }
        Ok(records)
    }

    fn discard_groups(&self, parsed: &mut [Parsed<'a>], live_files: &[u32]) -> Result<(), LinkError> {
        let group_weights: Vec<u64> = live_files
            .iter()
            .map(|&idx| {
                parsed[idx as usize]
                    .object
                    .as_ref()
                    .map_or(0, |object| object.sections.len() as u64)
            })
            .collect();
        let records = crate::par::map_work_steal_lpt(&group_weights, |pos| {
            let index = live_files[pos] as usize;
            match &parsed[index].object {
                Some(object) => self.group_records(index, object),
                None => Ok(Vec::new()),
            }
        });
        let mut extracted: Vec<Vec<(&'a [u8], u32)>> = Vec::with_capacity(live_files.len());
        let mut total_groups = 0usize;
        for item in records {
            let groups = item?;
            total_groups += groups.len();
            extracted.push(groups);
        }
        if total_groups == 0 {
            return Ok(());
        }
        if total_groups < 256 || crate::par::threads() <= 1 {
            let mut winners: FastSet<&'a [u8]> = FastSet::default();
            winners.reserve(total_groups);
            for (&file, groups) in live_files.iter().zip(extracted) {
                let Some(object) = parsed[file as usize].object.as_mut() else {
                    continue;
                };
                for (signature, section) in groups {
                    if winners.insert(signature) {
                        continue;
                    }
                    let data = object.data(section);
                    for at in (4..data.len()).step_by(4) {
                        object.state[elf::u32_at(data, at) as usize] = STATE_DISCARDED;
                    }
                }
            }
            return Ok(());
        }
        let workers = crate::par::threads().min(live_files.len()).max(1);
        let chunk = live_files.len().div_ceil(workers).max(1);
        let chunks = live_files.len().div_ceil(chunk);
        let extracted_ref: &[Vec<(&'a [u8], u32)>] = &extracted;
        type GroupEntry<'b> = (u32, u32, &'b [u8]);
        type GroupBuckets<'b> = Vec<Vec<GroupEntry<'b>>>;
        let tiled: Vec<GroupBuckets<'a>> = crate::par::map(chunks, |worker| {
            let start = (worker * chunk).min(live_files.len());
            let end = (start + chunk).min(live_files.len());
            let mut buckets: GroupBuckets<'a> = (0..SHARDS).map(|_| Vec::new()).collect();
            for pos in start..end {
                let file = live_files[pos];
                for &(signature, section) in &extracted_ref[pos] {
                    let shard = shard_of(symbol_hash(signature, b""));
                    buckets[shard].push((file, section, signature));
                }
            }
            buckets
        });
        let tiled_ref: &[GroupBuckets<'a>] = &tiled;
        let loser_parts: Vec<Vec<(u32, u32)>> = crate::par::map_work_steal(SHARDS, |shard| {
            let mut winners: FastSet<&'a [u8]> = FastSet::default();
            let mut losers = Vec::new();
            for worker in tiled_ref {
                for &(file, section, signature) in &worker[shard] {
                    if !winners.insert(signature) {
                        losers.push((file, section));
                    }
                }
            }
            losers
        });
        for part in loser_parts {
            for (file, section) in part {
                let Some(object) = parsed[file as usize].object.as_mut() else {
                    continue;
                };
                let data = object.data(section);
                for at in (4..data.len()).step_by(4) {
                    object.state[elf::u32_at(data, at) as usize] = STATE_DISCARDED;
                }
            }
        }
        Ok(())
    }

    fn final_pass(&self, shard_index: usize, shard: &mut Shard<'a>, parsed: &[Parsed<'a>], ids: &[Vec<u32>], live_files: &[u32]) {
        shard.reset_resolution();
        self.mark_undefined_options(shard_index, shard);
        shard.touched.clear();
        for &file in live_files {
            let file_parsed = &parsed[file as usize];
            let start = file_parsed.starts[shard_index] as usize;
            let end = file_parsed.starts[shard_index + 1] as usize;
            if start == end {
                continue;
            }
            let object = file_parsed.object.as_ref().expect("live files are parsed objects");
            let file_ids = &ids[file as usize];
            for at in start..end {
                let entry = file_parsed.entries[at];
                let id = file_ids[at] as usize;
                let weak = entry.kind & ENTRY_WEAK != 0;
                let mut defined = entry.kind & ENTRY_DEFINED != 0;
                if defined {
                    let sym = object.symbol(entry.symbol);
                    if sym.regular() && object.state[sym.shndx as usize] == STATE_DISCARDED {
                        defined = false;
                    }
                }
                let state = &mut shard.res[id];
                if !defined {
                    state.flags |= if weak { WEAK_REF } else { STRONG_REF };
                } else if weak {
                    if state.weak == NONE {
                        state.weak = file;
                        state.weak_symbol = entry.symbol;
                    }
                } else if state.strong == NONE {
                    state.strong = file;
                    state.strong_symbol = entry.symbol;
                } else if shard.duplicate.is_none() {
                    shard.duplicate = Some((id as u32, state.strong, file));
                }
            }
        }
        for id in 0..shard.entries.len() {
            let state = shard.res[id];
            let meta = shard.meta[id];
            let provider = meta.provider;
            let is_lazy = meta.bits & META_LAZY_PROVIDER != 0;
            if state.strong == NONE
                && state.weak == NONE
                && provider != NONE
                && !is_lazy
                && !self.is_member(provider)
                && state.flags & STRONG_REF != 0
            {
                shard.needed.push(provider);
            }
        }
    }

    fn finish(
        &mut self,
        mut parsed: Vec<Parsed<'a>>,
        ids: Vec<Vec<u32>>,
        mut shards: Vec<Shard<'a>>,
        live_files: Vec<u32>,
    ) -> Result<(), LinkError> {
        let count = parsed.len();
        let mut object_index = vec![NONE; count];
        for (position, &file) in live_files.iter().enumerate() {
            object_index[file as usize] = position as u32;
        }
        let mut shared_index = vec![NONE; count];
        let mut shared_count = 0u32;
        for (index, file) in parsed.iter().enumerate() {
            if file.shared.is_some() {
                shared_index[index] = shared_count;
                shared_count += 1;
            }
        }
        crate::par::for_each_mut_work_steal(&mut shards, |shard_index, shard| {
            self.final_pass(shard_index, shard, &parsed, &ids, &live_files)
        });
        if let Some((id, first, second)) = shards.iter().find_map(|shard| {
            shard
                .duplicate
                .map(|(id, first, second)| (shard.entries[id as usize].name, first, second))
        }) {
            return Err(LinkError::Duplicate(format!(
                "{} in {} and {}",
                String::from_utf8_lossy(id),
                self.name(first),
                self.name(second)
            )));
        }
        for shard in &shards {
            for &file in &shard.needed {
                if let Some(shared) = parsed[file as usize].shared.as_mut() {
                    shared.needed = true;
                }
            }
        }
        let mut bases = Vec::with_capacity(SHARDS);
        let mut total = 0u32;
        for shard in &shards {
            bases.push(total);
            total += shard.entries.len() as u32;
        }
        let mut symbols: Vec<MaybeUninit<Symbol<'a>>> = Vec::with_capacity(total as usize);
        unsafe {
            symbols.set_len(total as usize);
        }
        let mut slices: Vec<(usize, &mut [MaybeUninit<Symbol<'a>>])> = Vec::with_capacity(SHARDS);
        let mut rest: &mut [MaybeUninit<Symbol<'a>>] = &mut symbols;
        for (shard_index, shard) in shards.iter().enumerate() {
            let (mine, tail) = rest.split_at_mut(shard.entries.len());
            slices.push((shard_index, mine));
            rest = tail;
        }
        let shared_shards: &[Shard<'a>] = &shards;
        let obj_idx: &[u32] = &object_index;
        let sh_idx: &[u32] = &shared_index;
        let sources: &[Source<'a>] = &self.sources;
        let mat_weights: Vec<u64> = slices
            .iter()
            .map(|(shard_index, _)| shards[*shard_index].entries.len() as u64)
            .collect();
        crate::par::for_each_mut_work_steal_lpt(&mut slices, &mat_weights, |_, (shard_index, out)| {
            let shard = &shared_shards[*shard_index];
            for (id, slot) in out.iter_mut().enumerate() {
                let res = shard.res[id];
                let meta = shard.meta[id];
                let mut flags = res.flags;
                let provider = meta.provider;
                let state = if res.strong != NONE {
                    State::Defined {
                        object: obj_idx[res.strong as usize],
                        index: res.strong_symbol,
                    }
                } else if res.weak != NONE {
                    flags |= WEAK_DEF;
                    State::Defined {
                        object: obj_idx[res.weak as usize],
                        index: res.weak_symbol,
                    }
                } else if provider != NONE
                    && meta.bits & META_LAZY_PROVIDER == 0
                    && !matches!(sources[provider as usize], Source::Object { member: true, .. })
                    && flags & (STRONG_REF | WEAK_REF) != 0
                {
                    State::Shared {
                        file: sh_idx[provider as usize],
                        index: meta.provider_symbol,
                    }
                } else {
                    State::Undefined
                };
                if meta.bits & META_DSO_REF != 0 {
                    flags |= DSO_REF;
                }
                if matches!(state, State::Defined { .. }) && meta.bits & (META_DSO_REF | META_SHARED_DEFINED) != 0 {
                    flags |= EXPORT;
                }
                let entry = shard.entries[id];
                slot.write(Symbol {
                    name: entry.name,
                    version: entry.version,
                    state,
                    flags,
                });
            }
        });
        drop(slices);
        let raw = symbols.as_mut_ptr() as *mut Symbol<'a>;
        let cap = symbols.capacity();
        std::mem::forget(symbols);
        let symbols = unsafe { Vec::from_raw_parts(raw, total as usize, cap) };
        self.has_common = live_files.iter().any(|&file| parsed[file as usize].has_common);
        let mut objects: Vec<Object<'a>> = live_files
            .iter()
            .map(|&file| parsed[file as usize].object.take().expect("live object parsed once"))
            .collect();
        let obj_weights: Vec<u64> = objects.iter().map(|object| object.symbol_count() as u64).collect();
        crate::par::for_each_mut_work_steal_lpt(&mut objects, &obj_weights, |_, object| {
            let file = object.file as usize;
            let file_parsed = &parsed[file];
            let mut globals = vec![u32::MAX; (object.symbol_count() - object.first_global) as usize];
            for (at, entry) in file_parsed.entries.iter().enumerate() {
                if entry.symbol >= object.first_global {
                    globals[(entry.symbol - object.first_global) as usize] = bases[shard_of(entry.hash)] + ids[file][at];
                }
            }
            object.globals = globals;
        });
        self.shared = parsed.iter_mut().filter_map(|file| file.shared.take()).collect();
        self.objects = objects;
        self.symbols = symbols;
        self.bases = bases;
        self.lookup = shards
            .into_iter()
            .map(|shard| LookupShard {
                slots: shard.slots,
                entries: shard.entries,
            })
            .collect();
        Ok(())
    }

    pub fn materialize_commons(&mut self) {
        if !self.has_common {
            return;
        }
        let mut common_bounds: crate::FastMap<u32, (u64, u64)> = crate::FastMap::default();
        for (sym_index, symbol) in self.symbols.iter().enumerate() {
            let State::Defined { object, index } = symbol.state else {
                continue;
            };
            let sym = self.objects[object as usize].symbol(index);
            if sym.shndx == elf::SHN_COMMON {
                common_bounds.insert(sym_index as u32, (sym.size, sym.value.max(1)));
            }
        }
        if common_bounds.is_empty() {
            return;
        }
        for obj in &self.objects {
            let first = obj.first_global;
            for (slot, &global_id) in obj.globals.iter().enumerate() {
                if global_id == u32::MAX {
                    continue;
                }
                if let Some((max_size, max_align)) = common_bounds.get_mut(&global_id) {
                    let sym = obj.symbol(first + slot as u32);
                    if sym.shndx == elf::SHN_COMMON {
                        *max_size = (*max_size).max(sym.size);
                        *max_align = (*max_align).max(sym.value.max(1));
                    }
                }
            }
        }
        for sym_index in 0..self.symbols.len() {
            let Some(&(size, align)) = common_bounds.get(&(sym_index as u32)) else {
                continue;
            };
            let State::Defined { object, index } = self.symbols[sym_index].state else {
                continue;
            };
            let section = elf::Section {
                name: 0,
                kind: elf::SHT_NOBITS,
                flags: elf::SHF_ALLOC | elf::SHF_WRITE,
                offset: 0,
                size,
                link: 0,
                info: 0,
                align,
                entsize: 0,
                relocations: 0,
            };
            let obj = &mut self.objects[object as usize];
            let section_index = obj.sections.len() as u32;
            obj.sections.push(section);
            obj.state.push(STATE_IGNORED);
            obj.common_syms.push((index, section_index));
        }
    }

    pub fn define_synthetic(&mut self) {
        let sym_count = self.symbols.len();
        let workers = crate::par::threads().max(1);
        let undef_parts: Vec<Vec<u32>> = if sym_count >= 4096 && workers > 1 {
            let chunk = sym_count.div_ceil(workers * 4).max(1);
            let chunks = sym_count.div_ceil(chunk);
            let syms_ref: &[Symbol<'a>] = &self.symbols;
            crate::par::map(chunks, |c| {
                let start = (c * chunk).min(sym_count);
                let end = (start + chunk).min(sym_count);
                let mut found = Vec::new();
                for (offset, symbol) in syms_ref[start..end].iter().enumerate() {
                    if symbol.state == State::Undefined && symbol.version.is_empty() {
                        found.push((start + offset) as u32);
                    }
                }
                found
            })
        } else {
            let mut found = Vec::new();
            for (id, symbol) in self.symbols.iter().enumerate() {
                if symbol.state == State::Undefined && symbol.version.is_empty() {
                    found.push(id as u32);
                }
            }
            vec![found]
        };
        let mut wanted: Vec<&'a [u8]> = Vec::new();
        for part in &undef_parts {
            for &id in part {
                let symbol = &self.symbols[id as usize];
                if let Some(name) = symbol
                    .name
                    .strip_prefix(b"__start_")
                    .or_else(|| symbol.name.strip_prefix(b"__stop_"))
                    && c_identifier(name)
                {
                    wanted.push(name);
                }
            }
        }
        wanted.sort_unstable();
        wanted.dedup();
        let mut section_names: FastSet<&'a [u8]> = FastSet::default();
        if !wanted.is_empty() {
            let found = crate::par::map(self.objects.len(), |object_index| {
                let object = &self.objects[object_index];
                let mut found: Vec<&'a [u8]> = Vec::new();
                for index in 0..object.sections.len() as u32 {
                    if object.sections[index as usize].flags & elf::SHF_ALLOC == 0 {
                        continue;
                    }
                    if let Some(&name) = wanted.iter().find(|name| object.name_is(index, name)) {
                        found.push(name);
                    }
                }
                found
            });
            section_names.extend(found.into_iter().flatten());
        }
        self.synthetic_ids.clear();
        for part in undef_parts {
            for id in part {
                let symbol = &mut self.symbols[id as usize];
                let bounded = symbol
                    .name
                    .strip_prefix(b"__start_")
                    .or_else(|| symbol.name.strip_prefix(b"__stop_"));
                if SYNTHETIC_NAMES.contains(&symbol.name) || bounded.is_some_and(|name| section_names.contains(name)) {
                    symbol.state = State::Synthetic;
                    self.synthetic_ids.push(id);
                }
            }
        }
    }
}
