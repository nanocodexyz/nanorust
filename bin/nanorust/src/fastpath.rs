use nanorust_front::splice::{DiskSources, Target, compile_bodies};
use nanorust_ir::Signature;
use nanorust_syntax::Edition;
use nanorust_syntax::crate_table;
use std::collections::{HashMap, HashSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::time::Instant;

pub const EXPORT_DIRECTORY: &str = "nanorust-export";
pub const SESSION_RECORD: &str = "nanorust-export.bin";
pub const PANICS_FILE: &str = "nanorust-panics.txt";
pub const RECORD_BYTES_MAX: u64 = 1 << 31;
pub const REASONS_SHOWN_MAX: usize = 8;

pub fn enabled() -> bool {
    std::env::var("NANORUST_FASTPATH").is_ok_and(|value| value == "1")
}

pub fn export_directory(target: &str) -> PathBuf {
    Path::new(target).join(EXPORT_DIRECTORY)
}

pub struct DryRun {
    pub accepted: usize,
    pub refused: usize,
    pub changed: usize,
    pub changed_refused: Vec<String>,
    pub millis: u128,
}

fn leak(path: &Path) -> Result<&'static [u8], String> {
    let metadata = fs::metadata(path).map_err(|error| format!("{}: {error}", path.display()))?;
    if metadata.len() > RECORD_BYTES_MAX {
        return Err(format!("{} is too large", path.display()));
    }
    let bytes = fs::read(path).map_err(|error| format!("{}: {error}", path.display()))?;
    Ok(Box::leak(bytes.into_boxed_slice()))
}

fn panics(session: &Path) -> Result<HashMap<String, (String, Signature)>, String> {
    let path = session.join(PANICS_FILE);
    let text = fs::read_to_string(&path).map_err(|error| format!("{}: {error}", path.display()))?;
    let mut table = HashMap::new();
    for line in text.lines() {
        let mut parts = line.splitn(3, '\t');
        let (Some(name), Some(symbol), Some(sig)) = (parts.next(), parts.next(), parts.next()) else {
            return Err("malformed panic table".to_string());
        };
        let sig = nanorust_front::import::parse_sig(sig).ok_or("malformed panic signature")?;
        table.insert(name.to_string(), (symbol.to_string(), sig));
    }
    Ok(table)
}

pub fn latest_session(incremental: &Path, crate_name: &str) -> Option<PathBuf> {
    let prefix = format!("{crate_name}-");
    let mut newest: Option<(std::time::SystemTime, PathBuf)> = None;
    for crate_directory in fs::read_dir(incremental).ok()?.filter_map(Result::ok) {
        if !crate_directory.file_name().to_string_lossy().starts_with(&prefix) {
            continue;
        }
        let Ok(sessions) = fs::read_dir(crate_directory.path()) else {
            continue;
        };
        for session in sessions.filter_map(Result::ok) {
            let name = session.file_name().to_string_lossy().into_owned();
            if !name.starts_with("s-") || name.ends_with("-working") || name.ends_with(".lock") {
                continue;
            }
            let path = session.path();
            if !path.join(SESSION_RECORD).is_file() {
                continue;
            }
            let modified = session
                .metadata()
                .and_then(|metadata| metadata.modified())
                .unwrap_or(std::time::SystemTime::UNIX_EPOCH);
            if newest.as_ref().is_none_or(|(seen, _)| modified > *seen) {
                newest = Some((modified, path));
            }
        }
    }
    newest.map(|(_, path)| path)
}

pub fn dry_run(session: &Path, exports: &Path, root_file: &str, changed: &[String], overflow_checks: bool) -> Result<DryRun, String> {
    let clock = Instant::now();
    let record = leak(&session.join(SESSION_RECORD))?;
    let local = nanorust_export::Record::parse(record)
        .map_err(|error| format!("session record: {error:?}"))?
        .stable_crate_id();
    let mut names: Vec<PathBuf> = fs::read_dir(exports)
        .map_err(|error| format!("{}: {error}", exports.display()))?
        .filter_map(Result::ok)
        .map(|entry| entry.path())
        .filter(|path| path.extension().is_some_and(|extension| extension == "nrx"))
        .collect();
    names.sort();
    let mut deps = Vec::with_capacity(names.len());
    for name in names {
        let bytes = leak(&name)?;
        if nanorust_export::Record::parse(bytes).is_ok_and(|record| record.stable_crate_id() != local) {
            deps.push(bytes);
        }
    }
    let panics = panics(session)?;
    let table = crate_table::build(root_file, Edition::E2024, "", &mut DiskSources).map_err(|error| format!("crate table: {error:?}"))?;
    let only: HashSet<String> = changed.iter().cloned().collect();
    let target = Target {
        record,
        deps,
        panic_symbols: panics,
        overflow_checks,
        cfg: None,
    };
    let splice =
        compile_bodies(&table, &mut DiskSources, target, Some(&only)).map_err(|error| format!("crate refused: {}", error.what()))?;
    let changed_refused: Vec<String> = splice
        .refused
        .iter()
        .map(|(path, error)| format!("{path}: {}", error.what()))
        .collect();
    Ok(DryRun {
        accepted: splice.bodies.len(),
        refused: splice.refused.len(),
        changed: changed.len(),
        changed_refused,
        millis: clock.elapsed().as_millis(),
    })
}
