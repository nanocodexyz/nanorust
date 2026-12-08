use nanorust::derive::{Facts, Kind, under};
use nanorust::sha256::{Digest, Sha256};
use nanorust_syntax::crate_table::{self, Sources};
use nanorust_syntax::{Edition, Tokens, lex};
use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::Path;

pub const SCHEMA: &str = "nanorust-neutral-v1";
pub const JOURNAL_SCHEMA: &str = "nanorust-neutral-journal-v1";
pub const SOURCE_BYTES_MAX: u64 = 64 * 1024 * 1024;
pub const ANALYZE_BYTES_MAX: u64 = 256 * 1024;
pub const SOURCES_MAX: usize = 65536;
pub const COLLECT_THREADS_MAX: usize = 16;

pub fn enabled() -> bool {
    std::env::var("NANORUST_NEUTRAL_EDITS").map_or(true, |value| value != "0")
}

fn has_structural_tokens(bytes: &[u8]) -> bool {
    bytes.windows(7).any(|window| window == b"include") || bytes.windows(4).any(|window| window == b"mod ")
}

struct Disk {
    tainted: bool,
}

impl Sources for Disk {
    fn read(&mut self, path: &str) -> Option<Vec<u8>> {
        if self.tainted {
            return None;
        }
        let metadata = fs::metadata(path).ok()?;
        if metadata.len() > ANALYZE_BYTES_MAX {
            self.tainted = true;
            return None;
        }
        fs::read(path).ok()
    }

    fn exists(&mut self, path: &str) -> bool {
        !self.tainted && Path::new(path).exists()
    }
}

fn parent(path: &str) -> &str {
    path.rfind('/').map_or("", |at| &path[..at])
}

pub fn edition_of(args: &[String]) -> Edition {
    let mut found = None;
    for (index, arg) in args.iter().enumerate() {
        if let Some(value) = arg.strip_prefix("--edition=") {
            found = Some(value);
        } else if arg == "--edition" {
            found = args.get(index + 1).map(String::as_str);
        }
    }
    found.and_then(Edition::parse).unwrap_or(Edition::E2015)
}

#[derive(Default)]
pub struct Syntax {
    pub eligible: BTreeSet<String>,
    pub record: Vec<u8>,
}

pub fn analyze(root_file: &str, edition: Edition, workspace: &str) -> Syntax {
    let mut disk = Disk { tainted: false };
    let Ok(table) = crate_table::build(root_file, edition, "", &mut disk) else {
        return Syntax::default();
    };
    if disk.tainted {
        return Syntax::default();
    }
    let mut record = Vec::new();
    crate_table::encode(&table, &mut record);
    let eligible = if enabled() { eligible(&table, workspace) } else { BTreeSet::new() };
    Syntax { eligible, record }
}

#[derive(Debug, PartialEq, Eq)]
pub enum EditClass {
    Unchanged,
    Functions(usize),
    Other(usize),
}

pub const POSITIONLESS: [&str; 8] = ["impl ", "trait ", "mod ", "struct ", "enum ", "union ", "type ", "use "];

fn last_segment(key: &str) -> &str {
    key.rsplit("::").next().unwrap_or("")
}

impl EditClass {
    pub fn name(&self) -> String {
        match self {
            EditClass::Unchanged => "unchanged".to_string(),
            EditClass::Functions(count) => format!("functions:{count}"),
            EditClass::Other(count) => format!("other:{count}"),
        }
    }
}

pub fn changed_functions(previous: &[u8], current: &[u8]) -> Vec<String> {
    let (Ok(old), Ok(new)) = (crate_table::Record::parse(previous), crate_table::Record::parse(current)) else {
        return Vec::new();
    };
    let mut changes = Vec::new();
    crate_table::diff(&old, &new, &mut changes);
    let mut names: Vec<String> = changes
        .iter()
        .filter(|(_, change)| {
            matches!(
                change,
                nanorust_syntax::identity::Change::Body | nanorust_syntax::identity::Change::Layout
            )
        })
        .filter_map(|(key, _)| last_segment(key).strip_prefix("fn ").map(str::to_string))
        .collect();
    names.sort();
    names.dedup();
    names
}

pub fn classify(previous: &[u8], current: &[u8]) -> Option<EditClass> {
    let old = crate_table::Record::parse(previous).ok()?;
    let new = crate_table::Record::parse(current).ok()?;
    let mut changes = Vec::new();
    crate_table::diff(&old, &new, &mut changes);
    let changed: Vec<&(&str, nanorust_syntax::identity::Change)> = changes
        .iter()
        .filter(|(_, change)| *change != nanorust_syntax::identity::Change::Unchanged)
        .collect();
    if changed.is_empty() {
        return Some(EditClass::Unchanged);
    }
    let function = |key: &str| last_segment(key).starts_with("fn ");
    let positionless = |key: &str| POSITIONLESS.iter().any(|prefix| last_segment(key).starts_with(prefix));
    let functions = crate_table::body_only(&changes)
        && changed.iter().all(|(key, change)| {
            function(key)
                || *change == nanorust_syntax::identity::Change::Moved
                || (positionless(key) && *change == nanorust_syntax::identity::Change::Layout)
        });
    let recompiled = changed.iter().filter(|(key, _)| function(key)).count();
    Some(if functions {
        EditClass::Functions(recompiled)
    } else {
        EditClass::Other(changed.len())
    })
}

fn eligible(table: &crate_table::Table, workspace: &str) -> BTreeSet<String> {
    let mut chosen = BTreeSet::new();
    let mut included: BTreeSet<String> = BTreeSet::new();
    for entry in &table.entries {
        let Some(at) = entry.key.find("#include ") else { continue };
        let Some(from) = table.files.get(entry.file as usize) else {
            return chosen;
        };
        let include = &entry.key[at + "#include ".len()..];
        included.insert(crate_table::normalize(&format!("{}/{include}", parent(&from.path))));
    }
    for file in &table.files {
        if file.present && file.path.ends_with(".rs") && under(&file.path, workspace) && !included.contains(&file.path) {
            chosen.insert(file.path.clone());
        }
    }
    chosen
}

pub fn digest_of(source: &[u8]) -> Option<Digest> {
    let text = std::str::from_utf8(source).ok()?;
    let mut tokens = Tokens::default();
    lex(text, Edition::E2024, &mut tokens);
    if !tokens.errors.is_empty() {
        return None;
    }
    let mut hasher = Sha256::new();
    hasher.field("schema", SCHEMA.as_bytes());
    hasher.field("bom", &[u8::from(source.starts_with("\u{feff}".as_bytes()))]);
    let mut line = 1u64;
    let mut column = 0u64;
    let mut scanned = 0usize;
    let mut advance = |until: usize, line: &mut u64, column: &mut u64| {
        for byte in &source[scanned..until] {
            if *byte == b'\n' {
                *line += 1;
                *column = 0;
            } else if (*byte & 0xC0) != 0x80 {
                *column += 1;
            }
        }
        scanned = until;
    };
    for index in 0..tokens.kind.len() {
        if tokens.kind[index] == nanorust_syntax::T::Eof {
            continue;
        }
        let start = tokens.start[index] as usize;
        let end = tokens.end[index] as usize;
        assert!(start <= end && end <= source.len());
        advance(start, &mut line, &mut column);
        let mut header = [0u8; 24];
        header[..8].copy_from_slice(&line.to_le_bytes());
        header[8..16].copy_from_slice(&column.to_le_bytes());
        header[16..24].copy_from_slice(&((end - start) as u64).to_le_bytes());
        hasher.update(&header);
        if !nanorust_sim_core::armed(nanorust_sim_core::Canary::NeutralDigestIgnoresText) {
            hasher.update(&source[start..end]);
        }
        advance(end, &mut line, &mut column);
    }
    Some(hasher.finish())
}

pub struct Neutral<'a> {
    inner: &'a dyn Facts,
    eligible: &'a BTreeSet<String>,
    seen: RefCell<BTreeMap<String, Option<Digest>>>,
}

impl<'a> Neutral<'a> {
    pub fn new(inner: &'a dyn Facts, eligible: &'a BTreeSet<String>) -> Neutral<'a> {
        Neutral {
            inner,
            eligible,
            seen: RefCell::new(BTreeMap::new()),
        }
    }

    fn neutral(&self, path: &str) -> Option<Digest> {
        let path = crate_table::normalize(path);
        if !self.eligible.contains(&path) {
            return None;
        }
        if let Some(found) = self.seen.borrow().get(&path) {
            return *found;
        }
        let found = fs::metadata(&path)
            .ok()
            .filter(|metadata| metadata.len() <= SOURCE_BYTES_MAX)
            .and_then(|_| fs::read(&path).ok())
            .and_then(|bytes| digest_of(&bytes));
        self.seen.borrow_mut().insert(path, found);
        found
    }
}

impl Facts for Neutral<'_> {
    fn variables(&self) -> Vec<(String, String)> {
        self.inner.variables()
    }

    fn variable(&self, name: &str) -> Option<String> {
        self.inner.variable(name)
    }

    fn digest(&self, path: &str) -> Result<Digest, String> {
        match self.neutral(path) {
            Some(digest) => Ok(digest),
            None => self.inner.digest(path),
        }
    }

    fn kind(&self, path: &str) -> Kind {
        self.inner.kind(path)
    }

    fn list(&self, directory: &str) -> Vec<(String, u64)> {
        self.inner.list(directory)
    }

    fn modified_nanos(&self, path: &str) -> Result<i128, String> {
        self.inner.modified_nanos(path)
    }

    fn walk(&self, directory: &str, skip: &[&str]) -> Result<Vec<String>, String> {
        self.inner.walk(directory, skip)
    }

    fn identity(&self, digest: &Digest) -> Digest {
        self.inner.identity(digest)
    }
}

struct CachingDisk {
    read: BTreeMap<String, Vec<u8>>,
    skipped: BTreeSet<String>,
    tainted: bool,
}

impl Sources for CachingDisk {
    fn read(&mut self, path: &str) -> Option<Vec<u8>> {
        if self.tainted {
            return None;
        }
        let normalized = crate_table::normalize(path);
        if self.skipped.contains(&normalized) {
            return Some(Vec::new());
        }
        if let Some(bytes) = self.read.get(&normalized) {
            return Some(bytes.clone());
        }
        let metadata = fs::metadata(&normalized).ok()?;
        if metadata.len() > SOURCE_BYTES_MAX {
            self.tainted = true;
            return None;
        }
        let bytes = fs::read(&normalized).ok()?;
        if metadata.len() > ANALYZE_BYTES_MAX {
            if has_structural_tokens(&bytes) {
                self.tainted = true;
                return None;
            }
            self.skipped.insert(normalized);
            return Some(Vec::new());
        }
        self.read.insert(normalized, bytes.clone());
        Some(bytes)
    }

    fn exists(&mut self, path: &str) -> bool {
        !self.tainted && Path::new(path).exists()
    }
}

fn collect_one(root_file: &str, edition: Edition, workspace: &str) -> (BTreeMap<String, Digest>, BTreeSet<String>) {
    let mut disk = CachingDisk {
        read: BTreeMap::new(),
        skipped: BTreeSet::new(),
        tainted: false,
    };
    let Ok(table) = crate_table::build(root_file, edition, "", &mut disk) else {
        return (BTreeMap::new(), BTreeSet::new());
    };
    if disk.tainted {
        return (BTreeMap::new(), BTreeSet::new());
    }
    let mut included = BTreeSet::new();
    for entry in &table.entries {
        let Some(at) = entry.key.find("#include ") else { continue };
        let Some(from) = table.files.get(entry.file as usize) else {
            return (BTreeMap::new(), included);
        };
        let include = &entry.key[at + "#include ".len()..];
        included.insert(crate_table::normalize(&format!("{}/{include}", parent(&from.path))));
    }
    let mut digests = BTreeMap::new();
    for file in &table.files {
        if file.present && file.path.ends_with(".rs") && under(&file.path, workspace) && !included.contains(&file.path) {
            let normalized = crate_table::normalize(&file.path);
            if disk.skipped.contains(&normalized) {
                continue;
            }
            let bytes = disk.read.get(&normalized).map(Vec::as_slice);
            let found = match bytes {
                Some(bytes) => digest_of(bytes),
                None => fs::metadata(&normalized)
                    .ok()
                    .filter(|metadata| metadata.len() <= SOURCE_BYTES_MAX)
                    .and_then(|_| fs::read(&normalized).ok())
                    .and_then(|bytes| digest_of(&bytes)),
            };
            if let Some(digest) = found {
                digests.insert(normalized, digest);
            }
        }
    }
    (digests, included)
}

pub fn collect_workspace_digests(
    crates: &[(String, Edition)],
    workspace: &str,
    excluded_dirs: &[String],
    excluded_files: &BTreeSet<String>,
) -> (BTreeMap<String, Digest>, BTreeSet<String>) {
    let workspace = crate_table::normalize(workspace);
    let mut unique: Vec<(String, Edition)> = crates
        .iter()
        .map(|(path, edition)| (crate_table::normalize(path), *edition))
        .filter(|(path, _)| under(path, &workspace))
        .collect();
    unique.sort_by(|left, right| left.0.cmp(&right.0));
    unique.dedup_by(|left, right| left.0 == right.0);
    if unique.is_empty() {
        return (BTreeMap::new(), BTreeSet::new());
    }
    let threads = std::thread::available_parallelism()
        .map_or(1, |cores| cores.get())
        .min(COLLECT_THREADS_MAX)
        .min(unique.len())
        .max(1);
    let chunk = unique.len().div_ceil(threads);
    let parts: Vec<(BTreeMap<String, Digest>, BTreeSet<String>)> = std::thread::scope(|scope| {
        let handles: Vec<_> = unique
            .chunks(chunk)
            .map(|slice| {
                let workspace = &workspace;
                scope.spawn(move || {
                    let mut digests = BTreeMap::new();
                    let mut included = BTreeSet::new();
                    for (root_file, edition) in slice {
                        let (found, inc) = collect_one(root_file, *edition, workspace);
                        digests.extend(found);
                        included.extend(inc);
                    }
                    (digests, included)
                })
            })
            .collect();
        handles.into_iter().map(|handle| handle.join().unwrap_or_default()).collect()
    });
    let mut digests = BTreeMap::new();
    let mut included = BTreeSet::new();
    for (part_digests, part_included) in parts {
        digests.extend(part_digests);
        included.extend(part_included);
    }
    digests
        .retain(|path, _| !included.contains(path) && !excluded_files.contains(path) && !excluded_dirs.iter().any(|dir| under(path, dir)));
    (digests, included)
}

pub fn encode_journal(digests: &BTreeMap<String, Digest>) -> Vec<u8> {
    let mut out = Vec::with_capacity(JOURNAL_SCHEMA.len() + 1 + digests.len() * 128);
    out.extend_from_slice(JOURNAL_SCHEMA.as_bytes());
    out.push(b'\n');
    for (path, digest) in digests {
        if path.contains('\n') {
            continue;
        }
        out.extend_from_slice(digest.hex().as_bytes());
        out.push(b' ');
        out.extend_from_slice(path.as_bytes());
        out.push(b'\n');
    }
    out
}

pub fn expand_relative_journal(bytes: &[u8], ws_norm: &str) -> Option<Vec<u8>> {
    let text = std::str::from_utf8(bytes).ok()?;
    let (first, rest) = text.split_once('\n')?;
    if first.trim_end_matches('\r') != JOURNAL_SCHEMA {
        return None;
    }
    let lines_est = rest.as_bytes().iter().filter(|&&b| b == b'\n').count() + 1;
    let mut out = Vec::with_capacity(bytes.len() + lines_est * (ws_norm.len() + 1));
    out.extend_from_slice(JOURNAL_SCHEMA.as_bytes());
    out.push(b'\n');
    let ws_bytes = ws_norm.as_bytes();
    for line in rest.lines() {
        if line.is_empty() {
            continue;
        }
        let (hex, rel) = line.split_once(' ')?;
        if hex.len() != 64 || !hex.bytes().all(|b| b.is_ascii_hexdigit()) || rel.is_empty() || rel.contains('\n') {
            return None;
        }
        out.extend_from_slice(hex.as_bytes());
        out.push(b' ');
        out.extend_from_slice(ws_bytes);
        out.push(b'/');
        out.extend_from_slice(rel.as_bytes());
        out.push(b'\n');
    }
    Some(out)
}

pub fn patch_journal_bytes(bytes: &[u8], updates: &[(String, Option<Digest>)]) -> Option<Vec<u8>> {
    let text = std::str::from_utf8(bytes).ok()?;
    let (first, rest) = text.split_once('\n')?;
    if first.trim_end_matches('\r') != JOURNAL_SCHEMA {
        return None;
    }
    let mut out = Vec::with_capacity(bytes.len() + updates.len() * 128);
    out.extend_from_slice(JOURNAL_SCHEMA.as_bytes());
    out.push(b'\n');
    for line in rest.lines() {
        if line.is_empty() {
            continue;
        }
        let (hex, path) = line.split_once(' ')?;
        if hex.len() != 64 || !hex.bytes().all(|b| b.is_ascii_hexdigit()) {
            return None;
        }
        if let Some((_, replacement)) = updates.iter().find(|(p, _)| p == path) {
            if let Some(digest) = replacement {
                out.extend_from_slice(digest.hex().as_bytes());
                out.push(b' ');
                out.extend_from_slice(path.as_bytes());
                out.push(b'\n');
            }
        } else {
            out.extend_from_slice(line.as_bytes());
            out.push(b'\n');
        }
    }
    Some(out)
}

pub fn decode_journal(bytes: &[u8]) -> Option<BTreeMap<String, Digest>> {
    let text = std::str::from_utf8(bytes).ok()?;
    let mut lines = text.lines();
    if lines.next()? != JOURNAL_SCHEMA {
        return None;
    }
    let mut out = BTreeMap::new();
    for line in lines {
        let (hex, path) = line.split_once(' ')?;
        let digest = Digest::from_hex(hex)?;
        out.insert(path.to_string(), digest);
    }
    Some(out)
}

pub fn lookup_journal(bytes: &[u8], target: &str) -> Option<Digest> {
    let rest = bytes.strip_prefix(JOURNAL_SCHEMA.as_bytes())?.strip_prefix(b"\n")?;
    let target = target.as_bytes();
    for line in rest.split(|byte| *byte == b'\n') {
        if line.len() <= 65 || line[64] != b' ' {
            continue;
        }
        if &line[65..] == target {
            let hex = std::str::from_utf8(&line[..64]).ok()?;
            return Digest::from_hex(hex);
        }
    }
    None
}

pub fn find_journal_offset(bytes: &[u8], target: &str) -> Option<u64> {
    let prefix_len = JOURNAL_SCHEMA.len() + 1;
    if bytes.len() < prefix_len || &bytes[..JOURNAL_SCHEMA.len()] != JOURNAL_SCHEMA.as_bytes() || bytes[JOURNAL_SCHEMA.len()] != b'\n' {
        return None;
    }
    let target = target.as_bytes();
    let mut pos = prefix_len;
    while pos < bytes.len() {
        let end = bytes[pos..]
            .iter()
            .position(|byte| *byte == b'\n')
            .map_or(bytes.len(), |offset| pos + offset);
        let line_len = end - pos;
        if line_len > 65 && bytes[pos + 64] == b' ' && &bytes[pos + 65..end] == target {
            return Some(pos as u64);
        }
        pos = end + 1;
    }
    None
}

pub fn patch_journal_file_inplace(path: &Path, writes: &[(u64, Digest)]) -> bool {
    use std::os::unix::fs::FileExt;
    if writes.is_empty() {
        return true;
    }
    let Ok(file) = fs::OpenOptions::new().write(true).open(path) else {
        return false;
    };
    for (offset, digest) in writes {
        let hex = digest.hex();
        if file.write_all_at(hex.as_bytes(), *offset).is_err() {
            return false;
        }
    }
    true
}
