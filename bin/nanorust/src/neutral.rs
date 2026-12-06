use nanorust::derive::{Facts, Kind, under};
use nanorust::sha256::{Digest, Sha256};
use nanorust_syntax::crate_table::{self, Sources};
use nanorust_syntax::{Edition, Tokens, lex};
use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::Path;

pub const SCHEMA: &str = "nanorust-neutral-v1";
pub const SOURCE_BYTES_MAX: u64 = 64 * 1024 * 1024;
pub const SOURCES_MAX: usize = 65536;

pub fn enabled() -> bool {
    std::env::var("NANORUST_NEUTRAL_EDITS").map_or(true, |value| value != "0")
}

struct Disk;

impl Sources for Disk {
    fn read(&mut self, path: &str) -> Option<Vec<u8>> {
        fs::read(path).ok()
    }

    fn exists(&mut self, path: &str) -> bool {
        Path::new(path).exists()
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
    let Ok(table) = crate_table::build(root_file, edition, "", &mut Disk) else {
        return Syntax::default();
    };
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
    let mut line_start = 0usize;
    let mut scanned = 0usize;
    let mut advance = |until: usize, line: &mut u64, line_start: &mut usize| {
        for (offset, byte) in source[scanned..until].iter().enumerate() {
            if *byte == b'\n' {
                *line += 1;
                *line_start = scanned + offset + 1;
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
        advance(start, &mut line, &mut line_start);
        let column = text.get(line_start..start)?.chars().count() as u64;
        hasher.update(&line.to_le_bytes());
        hasher.update(&column.to_le_bytes());
        hasher.update(&((end - start) as u64).to_le_bytes());
        if !nanorust_sim_core::armed(nanorust_sim_core::Canary::NeutralDigestIgnoresText) {
            hasher.update(&source[start..end]);
        }
        advance(end, &mut line, &mut line_start);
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
