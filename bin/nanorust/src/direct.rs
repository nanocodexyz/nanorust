use crate::noop::{Plan, stamp};
use crate::wrapper::{UNIT_FIELD, UNIT_RECORD};
use nanorust::journal::{self, Stamp, View};
use nanorust_syntax::identity::Change;
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::io::{BufRead, Read, Seek, SeekFrom, Write};
use std::os::unix::fs::MetadataExt;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::time::Instant;

const BIN_MAGIC: &[u8; 8] = b"NRU2\0\0\0\0";
const IDX_MAGIC: &[u8; 8] = b"NRI1\0\0\0\0";
pub const DROPPED: [&str; 14] = [
    "NANORUST_UNITS_DIR",
    "NANORUST_BUILD_LOG",
    "CARGO_MAKEFLAGS",
    "MAKEFLAGS",
    "NANORUST_CACHED_RUSTC",
    "NANORUST_CACHED_SYSROOT",
    "NANORUST_CACHED_VERSION",
    "NANORUST_CACHED_BACKEND_PATH",
    "NANORUST_CACHED_BACKEND_DIGEST",
    "NANORUST_CACHED_LINKER_KEY",
    "NANORUST_CACHED_LINKER_ID",
    "NANORUST_DRIVER_RETRY",
    "NANORUST_RETRY_LLVM_CRATES",
    "NANORUST_RECORD_SPOOL",
];
pub const JOBS_MAX: usize = 256;

#[derive(Clone, Debug, Default)]
pub struct Unit {
    pub cwd: String,
    pub argv: Vec<String>,
    pub env: Vec<(String, String)>,
    pub outputs: Vec<String>,
    pub uplifts: Vec<(String, String)>,
}

impl Unit {
    fn key(&self) -> String {
        self.outputs.join(&UNIT_FIELD.to_string())
    }

    pub(crate) fn dep_info(&self) -> Option<&String> {
        self.outputs.iter().find(|output| output.ends_with(".d"))
    }

    pub(crate) fn is_build_script(&self) -> bool {
        self.build_script()
    }

    fn build_script(&self) -> bool {
        self.argv
            .windows(2)
            .any(|pair| pair[0] == "--crate-name" && pair[1].starts_with("build_script_"))
    }

    fn externs(&self) -> Vec<&str> {
        let mut out = Vec::new();
        for pair in self.argv.windows(2) {
            if pair[0] == "--extern"
                && let Some((_, path)) = pair[1].split_once('=')
            {
                out.push(path);
            }
        }
        out
    }
}

pub fn units_path(plan: &Plan) -> PathBuf {
    plan.path.with_extension("units")
}

pub fn index_path(units_file: &Path) -> PathBuf {
    units_file.with_extension("units-idx")
}

fn split(text: &str, separator: char) -> Vec<String> {
    if text.is_empty() {
        Vec::new()
    } else {
        text.split(separator).map(str::to_string).collect()
    }
}

fn pairs_str(text: &str) -> Vec<(String, String)> {
    if text.is_empty() {
        return Vec::new();
    }
    text.split(UNIT_FIELD)
        .filter_map(|field| field.split_once('=').map(|(name, value)| (name.to_string(), value.to_string())))
        .collect()
}

fn parse_unit(text: &str) -> Option<Unit> {
    let mut parts = text.split(UNIT_RECORD);
    let cwd = parts.next()?.to_string();
    let argv = split(parts.next()?, UNIT_FIELD);
    let env = pairs_str(parts.next()?);
    let outputs = split(parts.next()?, UNIT_FIELD);
    let mut uplifts = Vec::new();
    if let Some(raw) = parts.next()
        && !raw.is_empty()
    {
        let mut iter = raw.split(UNIT_FIELD);
        while let (Some(from), Some(to)) = (iter.next(), iter.next()) {
            uplifts.push((from.to_string(), to.to_string()));
        }
    }
    Some(Unit {
        cwd,
        argv,
        env,
        outputs,
        uplifts,
    })
}

pub struct Units {
    pub driver_env: Vec<(String, String)>,
    pub units: Vec<Unit>,
}

fn put_u32(out: &mut Vec<u8>, value: u32) {
    out.extend_from_slice(&value.to_le_bytes());
}

fn put_u64(out: &mut Vec<u8>, value: u64) {
    out.extend_from_slice(&value.to_le_bytes());
}

fn put_i64(out: &mut Vec<u8>, value: i64) {
    out.extend_from_slice(&value.to_le_bytes());
}

fn put_str(out: &mut Vec<u8>, s: &str) {
    let bytes = s.as_bytes();
    put_u32(out, bytes.len() as u32);
    out.extend_from_slice(bytes);
}

fn put_stamp(out: &mut Vec<u8>, s: Stamp) {
    put_u64(out, s.size);
    put_i64(out, s.mtime);
    put_i64(out, s.ctime);
    put_u64(out, s.inode);
}

fn take_u32(bytes: &[u8], pos: &mut usize) -> Option<u32> {
    let slice = bytes.get(*pos..*pos + 4)?;
    *pos += 4;
    Some(u32::from_le_bytes(slice.try_into().ok()?))
}

fn take_u64(bytes: &[u8], pos: &mut usize) -> Option<u64> {
    let slice = bytes.get(*pos..*pos + 8)?;
    *pos += 8;
    Some(u64::from_le_bytes(slice.try_into().ok()?))
}

fn take_i64(bytes: &[u8], pos: &mut usize) -> Option<i64> {
    let slice = bytes.get(*pos..*pos + 8)?;
    *pos += 8;
    Some(i64::from_le_bytes(slice.try_into().ok()?))
}

fn take_stamp(bytes: &[u8], pos: &mut usize) -> Option<Stamp> {
    Some(Stamp {
        size: take_u64(bytes, pos)?,
        mtime: take_i64(bytes, pos)?,
        ctime: take_i64(bytes, pos)?,
        inode: take_u64(bytes, pos)?,
    })
}

fn take_bytes<'a>(bytes: &'a [u8], pos: &mut usize) -> Option<&'a [u8]> {
    let len = take_u32(bytes, pos)? as usize;
    let slice = bytes.get(*pos..*pos + len)?;
    *pos += len;
    Some(slice)
}

fn take_str(bytes: &[u8], pos: &mut usize) -> Option<String> {
    let slice = take_bytes(bytes, pos)?;
    std::str::from_utf8(slice).ok().map(str::to_string)
}

pub fn encode_bytes(units: &Units) -> Vec<u8> {
    let mut out = Vec::with_capacity(64 + units.units.len() * 512);
    out.extend_from_slice(BIN_MAGIC);
    put_u32(&mut out, units.driver_env.len() as u32);
    for (k, v) in &units.driver_env {
        put_str(&mut out, k);
        put_str(&mut out, v);
    }
    put_u32(&mut out, units.units.len() as u32);
    for unit in &units.units {
        put_str(&mut out, &unit.cwd);
        put_u32(&mut out, unit.argv.len() as u32);
        for a in &unit.argv {
            put_str(&mut out, a);
        }
        put_u32(&mut out, unit.env.len() as u32);
        for (k, v) in &unit.env {
            put_str(&mut out, k);
            put_str(&mut out, v);
        }
        put_u32(&mut out, unit.outputs.len() as u32);
        for o in &unit.outputs {
            put_str(&mut out, o);
        }
        put_u32(&mut out, unit.uplifts.len() as u32);
        for (from, to) in &unit.uplifts {
            put_str(&mut out, from);
            put_str(&mut out, to);
        }
    }
    out
}

pub fn decode_bytes(bytes: &[u8]) -> Option<Units> {
    if bytes.starts_with(BIN_MAGIC) {
        let mut pos = BIN_MAGIC.len();
        let env_len = take_u32(bytes, &mut pos)? as usize;
        let mut driver_env = Vec::with_capacity(env_len);
        for _ in 0..env_len {
            let k = take_str(bytes, &mut pos)?;
            let v = take_str(bytes, &mut pos)?;
            driver_env.push((k, v));
        }
        let unit_len = take_u32(bytes, &mut pos)? as usize;
        let mut units = Vec::with_capacity(unit_len);
        for _ in 0..unit_len {
            let cwd = take_str(bytes, &mut pos)?;
            let argv_len = take_u32(bytes, &mut pos)? as usize;
            let mut argv = Vec::with_capacity(argv_len);
            for _ in 0..argv_len {
                argv.push(take_str(bytes, &mut pos)?);
            }
            let uenv_len = take_u32(bytes, &mut pos)? as usize;
            let mut env = Vec::with_capacity(uenv_len);
            for _ in 0..uenv_len {
                let k = take_str(bytes, &mut pos)?;
                let v = take_str(bytes, &mut pos)?;
                env.push((k, v));
            }
            let out_len = take_u32(bytes, &mut pos)? as usize;
            let mut outputs = Vec::with_capacity(out_len);
            for _ in 0..out_len {
                outputs.push(take_str(bytes, &mut pos)?);
            }
            let up_len = take_u32(bytes, &mut pos)? as usize;
            let mut uplifts = Vec::with_capacity(up_len);
            for _ in 0..up_len {
                let from = take_str(bytes, &mut pos)?;
                let to = take_str(bytes, &mut pos)?;
                uplifts.push((from, to));
            }
            units.push(Unit {
                cwd,
                argv,
                env,
                outputs,
                uplifts,
            });
        }
        return Some(Units { driver_env, units });
    }
    None
}

pub fn write_index(units_file: &Path, units: &Units) {
    let units_stamp = stamp(units_file);
    if units_stamp == Stamp::ABSENT || units.units.is_empty() {
        return;
    }
    let unit_count = units.units.len();
    let threads = crate::noop::max_workers().min(unit_count.div_ceil(4)).max(1);
    let chunk = unit_count.div_ceil(threads);
    type IndexPart = (Vec<(String, Stamp)>, Vec<(String, u32)>);
    let parts: Vec<Option<IndexPart>> = std::thread::scope(|scope| {
        let mut handles = Vec::with_capacity(threads);
        for (part, slice) in units.units.chunks(chunk).enumerate() {
            let base = part * chunk;
            handles.push(scope.spawn(move || {
                let mut deps = Vec::with_capacity(slice.len());
                let mut pairs = Vec::new();
                for (offset, unit) in slice.iter().enumerate() {
                    let index = (base + offset) as u32;
                    let dep_info = unit.dep_info()?;
                    let d_stamp = stamp(Path::new(dep_info));
                    if d_stamp == Stamp::ABSENT {
                        return None;
                    }
                    deps.push((dep_info.clone(), d_stamp));
                    let raw = fs::read(dep_info).ok()?;
                    let text = std::str::from_utf8(&raw).ok()?;
                    let parsed = nanorust::depinfo::parse(text).ok()?;
                    for file in &parsed.files {
                        pairs.push((resolve(file, &unit.cwd), index));
                    }
                }
                Some((deps, pairs))
            }));
        }
        handles.into_iter().map(|h| h.join().ok().flatten()).collect()
    });
    let mut all_deps: Vec<(String, Stamp)> = Vec::with_capacity(unit_count);
    let mut all_pairs: Vec<(String, u32)> = Vec::new();
    for part in parts {
        let Some((deps, pairs)) = part else {
            return;
        };
        all_deps.extend(deps);
        all_pairs.extend(pairs);
    }
    all_pairs.sort_unstable();
    all_pairs.dedup();
    let mut grouped: Vec<(&str, Vec<u32>)> = Vec::new();
    for (path, unit_idx) in &all_pairs {
        if let Some(last) = grouped.last_mut()
            && last.0 == path.as_str()
        {
            last.1.push(*unit_idx);
        } else {
            grouped.push((path.as_str(), vec![*unit_idx]));
        }
    }
    let mut out = Vec::with_capacity(64 + all_deps.len() * 96 + grouped.len() * 96);
    out.extend_from_slice(IDX_MAGIC);
    put_stamp(&mut out, units_stamp);
    put_u32(&mut out, all_deps.len() as u32);
    for (path, s) in &all_deps {
        put_str(&mut out, path);
        put_stamp(&mut out, *s);
    }
    put_u32(&mut out, grouped.len() as u32);
    let offsets_pos = out.len();
    out.resize(offsets_pos + grouped.len() * 4, 0);
    let data_base = out.len();
    for (i, (path, idxs)) in grouped.iter().enumerate() {
        let rel = (out.len() - data_base) as u32;
        out[offsets_pos + i * 4..offsets_pos + (i + 1) * 4].copy_from_slice(&rel.to_le_bytes());
        put_str(&mut out, path);
        put_u32(&mut out, idxs.len() as u32);
        for &u in idxs {
            put_u32(&mut out, u);
        }
    }
    let _ = crate::store::write_atomic(&index_path(units_file), &out, 0o644);
}

fn lookup_index(units_file: &Path, changes: &[String], trust_dep_stamps: bool) -> Option<BTreeMap<String, Vec<usize>>> {
    let bytes = fs::read(index_path(units_file)).ok()?;
    if !bytes.starts_with(IDX_MAGIC) {
        return None;
    }
    let mut pos = IDX_MAGIC.len();
    let recorded_units = take_stamp(&bytes, &mut pos)?;
    if !recorded_units.unchanged(stamp(units_file)) {
        return None;
    }
    let dep_count = take_u32(&bytes, &mut pos)? as usize;
    if trust_dep_stamps {
        for _ in 0..dep_count {
            let _ = take_bytes(&bytes, &mut pos)?;
            let _ = take_stamp(&bytes, &mut pos)?;
        }
    } else {
        let mut dep_entries: Vec<(&[u8], Stamp)> = Vec::with_capacity(dep_count);
        for _ in 0..dep_count {
            let p = take_bytes(&bytes, &mut pos)?;
            let s = take_stamp(&bytes, &mut pos)?;
            dep_entries.push((p, s));
        }
        use std::os::unix::ffi::OsStrExt;
        let threads = crate::noop::max_workers().min(dep_count.div_ceil(16)).max(1);
        let chunk = dep_count.div_ceil(threads);
        let ok = std::thread::scope(|scope| {
            let mut handles = Vec::with_capacity(threads);
            for slice in dep_entries.chunks(chunk) {
                handles.push(scope.spawn(move || {
                    for (raw, recorded) in slice {
                        let path = Path::new(std::ffi::OsStr::from_bytes(raw));
                        if !recorded.unchanged(stamp(path)) {
                            return false;
                        }
                    }
                    true
                }));
            }
            handles.into_iter().all(|h| h.join().unwrap_or(false))
        });
        if !ok {
            return None;
        }
    }
    let source_count = take_u32(&bytes, &mut pos)? as usize;
    let offsets_start = pos;
    let data_base = offsets_start.checked_add(source_count.checked_mul(4)?)?;
    if data_base > bytes.len() {
        return None;
    }
    let entry_at = |i: usize| -> Option<(&[u8], usize)> {
        let off_slice = bytes.get(offsets_start + i * 4..offsets_start + (i + 1) * 4)?;
        let rel = u32::from_le_bytes(off_slice.try_into().ok()?) as usize;
        let mut p = data_base + rel;
        let path_bytes = take_bytes(&bytes, &mut p)?;
        Some((path_bytes, p))
    };
    let mut readers: BTreeMap<String, Vec<usize>> = BTreeMap::new();
    for change in changes {
        let target = change.as_bytes();
        let mut lo = 0usize;
        let mut hi = source_count;
        while lo < hi {
            let mid = lo + (hi - lo) / 2;
            let (path_bytes, mut after_path) = entry_at(mid)?;
            match path_bytes.cmp(target) {
                std::cmp::Ordering::Less => lo = mid + 1,
                std::cmp::Ordering::Greater => hi = mid,
                std::cmp::Ordering::Equal => {
                    let count = take_u32(&bytes, &mut after_path)? as usize;
                    let mut list = Vec::with_capacity(count);
                    for _ in 0..count {
                        list.push(take_u32(&bytes, &mut after_path)? as usize);
                    }
                    readers.insert(change.clone(), list);
                    break;
                }
            }
        }
    }
    Some(readers)
}

fn inode(path: &str) -> Option<(u64, u64)> {
    fs::metadata(path).ok().map(|metadata| (metadata.dev(), metadata.ino()))
}

fn modified(path: &Path) -> i128 {
    fs::metadata(path).map_or(i128::MIN, |metadata| {
        i128::from(metadata.mtime()) * 1_000_000_000 + i128::from(metadata.mtime_nsec())
    })
}

fn covered(by_key: &BTreeMap<String, Unit>, json_outputs: &BTreeSet<String>) -> bool {
    let known: BTreeSet<&String> = by_key.values().flat_map(|unit| unit.outputs.iter()).collect();
    let uplifted: BTreeSet<&String> = by_key.values().flat_map(|unit| unit.uplifts.iter().map(|(_, dst)| dst)).collect();
    let produced: BTreeSet<(u64, u64)> = known.iter().filter_map(|output| inode(output)).collect();
    json_outputs.iter().all(|output| {
        known.contains(output)
            || (uplifted.contains(output) && Path::new(output).exists())
            || inode(output).is_some_and(|id| produced.contains(&id))
    })
}

fn borrow(by_key: &mut BTreeMap<String, Unit>, siblings: &Path, own: &Path) {
    let Ok(entries) = fs::read_dir(siblings) else { return };
    let held = own.with_extension("units-held");
    let mut files: Vec<(i128, PathBuf)> = entries
        .filter_map(Result::ok)
        .map(|entry| entry.path())
        .filter(|path| (path.extension().is_some_and(|extension| extension == "units") && path != own) || path == &held)
        .map(|path| (modified(&path), path))
        .collect();
    files.sort_by_key(|file| std::cmp::Reverse(file.0));
    for (recorded, path) in files {
        let Some(units) = fs::read(&path).ok().and_then(|bytes| decode_bytes(&bytes)) else {
            continue;
        };
        for unit in units.units {
            let current = unit
                .outputs
                .iter()
                .all(|output| Path::new(output).is_file() && modified(Path::new(output)) <= recorded);
            if current {
                by_key.entry(unit.key()).or_insert(unit);
            }
        }
    }
}

pub fn collect(
    directory: &Path,
    previous: Option<Units>,
    driver_env: Vec<(String, String)>,
    json_outputs: &BTreeSet<String>,
    own: &Path,
) -> Result<Units, String> {
    let mut by_key: BTreeMap<String, Unit> = BTreeMap::new();
    if let Some(previous) = previous {
        for unit in previous.units {
            by_key.insert(unit.key(), unit);
        }
    }
    let process: BTreeMap<String, String> = std::env::vars().collect();
    let driver: BTreeMap<&str, &str> = driver_env.iter().map(|(name, value)| (name.as_str(), value.as_str())).collect();
    if let Ok(entries) = fs::read_dir(directory) {
        for entry in entries.filter_map(Result::ok) {
            let Ok(text) = fs::read_to_string(entry.path()) else { continue };
            let Some(mut unit) = parse_unit(&text) else { continue };
            unit.env.retain(|(name, value)| {
                !DROPPED.contains(&name.as_str()) && driver.get(name.as_str()) != Some(&value.as_str()) && process.get(name) != Some(value)
            });
            by_key.insert(unit.key(), unit);
        }
    }
    if !covered(&by_key, json_outputs)
        && let Some(siblings) = own.parent()
    {
        borrow(&mut by_key, siblings, own);
    }
    let known: BTreeSet<String> = by_key.values().flat_map(|unit| unit.outputs.iter().cloned()).collect();
    let mut produced: BTreeMap<(u64, u64), String> = BTreeMap::new();
    for unit in by_key.values() {
        for output in &unit.outputs {
            if let Some(id) = inode(output) {
                produced.insert(id, output.clone());
            }
        }
    }
    let mut prior_uplifts: BTreeMap<String, String> = BTreeMap::new();
    for unit in by_key.values() {
        for (src, dst) in &unit.uplifts {
            if known.contains(src) {
                prior_uplifts.entry(dst.clone()).or_insert_with(|| src.clone());
            }
        }
    }
    let mut uplifts: BTreeMap<String, Vec<(String, String)>> = BTreeMap::new();
    for output in json_outputs {
        if known.contains(output) {
            continue;
        }
        let from = inode(output)
            .and_then(|id| produced.get(&id))
            .or_else(|| prior_uplifts.get(output).filter(|_| Path::new(output).exists()))
            .ok_or_else(|| format!("no recorded rustc invocation produced {output}"))?;
        uplifts.entry(from.clone()).or_default().push((from.clone(), output.clone()));
    }
    let mut units: Vec<Unit> = by_key
        .into_values()
        .filter(|unit| {
            unit.outputs
                .iter()
                .any(|output| json_outputs.contains(output) || uplifts.contains_key(output))
        })
        .collect();
    for unit in &mut units {
        unit.uplifts = unit
            .outputs
            .iter()
            .flat_map(|output| uplifts.get(output).cloned().unwrap_or_default())
            .collect();
    }
    Ok(Units { driver_env, units })
}

fn resolve(path: &str, cwd: &str) -> String {
    if path.starts_with('/') {
        path.to_string()
    } else {
        format!("{cwd}/{path}")
    }
}

fn changed(plan: &Plan) -> Option<Vec<String>> {
    use std::os::unix::ffi::OsStrExt;
    let bytes = fs::read(&plan.path).ok()?;
    let view = View::open(crate::noop::check_env(&bytes)?.0)?;
    if view.environment != plan.environment {
        return None;
    }
    let count = view.len();
    if count < 128 {
        let mut out = Vec::new();
        for index in 0..count {
            let path = Path::new(std::ffi::OsStr::from_bytes(view.path(index)));
            if !crate::noop::check_entry_stamp(path, view.stamp(index), false).1 {
                out.push(path.to_string_lossy().into_owned());
            }
        }
        return Some(out);
    }
    let threads = crate::noop::max_workers().min(count.div_ceil(64)).max(1);
    let chunk = count.div_ceil(threads);
    let parts: Vec<Vec<String>> = std::thread::scope(|scope| {
        let mut handles = Vec::with_capacity(threads);
        for part in 0..threads {
            let view = &view;
            handles.push(scope.spawn(move || {
                let mut local = Vec::new();
                for index in part * chunk..((part + 1) * chunk).min(count) {
                    let path = Path::new(std::ffi::OsStr::from_bytes(view.path(index)));
                    if !crate::noop::check_entry_stamp(path, view.stamp(index), false).1 {
                        local.push(path.to_string_lossy().into_owned());
                    }
                }
                local
            }));
        }
        handles.into_iter().map(|h| h.join().unwrap_or_default()).collect()
    });
    let mut out = Vec::new();
    for part in parts {
        out.extend(part);
    }
    Some(out)
}

fn render_stderr(stderr: &[u8]) {
    let mut out = std::io::stderr().lock();
    for line in stderr.split(|byte| *byte == b'\n') {
        if line.first() == Some(&b'{')
            && let Ok(text) = std::str::from_utf8(line)
            && let Ok(message) = nanorust::json::parse(text)
        {
            if let Some(rendered) = message.get("rendered").and_then(nanorust::json::Value::text) {
                let _ = out.write_all(rendered.as_bytes());
            }
            continue;
        }
        if !line.is_empty() {
            let _ = out.write_all(line);
            let _ = out.write_all(b"\n");
        }
    }
}

pub enum Outcome {
    Cargo(String),
    Built(String),
    Failed(i32),
}

fn infer_target_dir(units: &Units) -> Option<PathBuf> {
    if let Some(found) = units.units.iter().find_map(|unit| {
        unit.outputs.first().and_then(|output| {
            Path::new(output)
                .ancestors()
                .find(|directory| directory.join("CACHEDIR.TAG").is_file())
                .map(Path::to_path_buf)
        })
    }) {
        return Some(found);
    }
    if let Some((_, dir)) = units
        .driver_env
        .iter()
        .find(|(name, value)| name == "CARGO_TARGET_DIR" && !value.is_empty())
    {
        let path = PathBuf::from(dir);
        if path.is_dir() {
            return Some(path);
        }
    }
    units.units.iter().find_map(|unit| {
        unit.outputs.first().and_then(|output| {
            Path::new(output).ancestors().find_map(|directory| {
                let is_profile = directory.join(".cargo-lock").is_file()
                    || directory.join("incremental").is_dir()
                    || directory.join("deps").is_dir()
                    || directory.join("build").is_dir();
                if is_profile {
                    directory.parent().map(Path::to_path_buf)
                } else {
                    None
                }
            })
        })
    })
}

fn metadata_artifact(unit: &Unit, line: &[u8]) -> bool {
    let marker = br#""emit":"metadata""#;
    if line.first() != Some(&b'{') || !line.windows(marker.len()).any(|window| window == marker) {
        return false;
    }
    let Ok(text) = std::str::from_utf8(line) else {
        return false;
    };
    let Ok(message) = nanorust::json::parse(text.trim_end()) else {
        return false;
    };
    let Some(artifact) = message.get("artifact").and_then(nanorust::json::Value::text) else {
        return false;
    };
    let resolved = resolve(artifact, &unit.cwd);
    unit.outputs
        .iter()
        .any(|output| output.ends_with(".rmeta") && resolve(output, &unit.cwd) == resolved)
}

struct DirectRunCtx {
    no_store: bool,
    config: crate::config::Config,
    rustc: Option<String>,
    toolchain: Option<crate::toolchain::Toolchain>,
    backend_argument: Option<String>,
    cached_env: Vec<(String, String)>,
    spool_dir: Option<PathBuf>,
}

impl DirectRunCtx {
    fn build(plan: &Plan, units: &Units, log: &Path, spool_dir: Option<PathBuf>) -> Self {
        let mut config = crate::config::Config::from_env();
        config.build_log = Some(log.to_path_buf());
        if plan.llvm {
            config.mode = nanorust::policy::Mode::Llvm;
        }
        if plan.no_store {
            config.store = None;
        }
        let rustc = units.units.iter().find_map(|u| u.argv.first().cloned());
        let toolchain = rustc
            .as_deref()
            .and_then(|r| crate::toolchain::identify(&config.home, Path::new(r)).ok());
        let store = (!plan.no_store)
            .then_some(config.store.as_deref())
            .flatten()
            .and_then(|root| crate::store::Store::open(root).ok());
        let backend_argument = config
            .backend
            .as_deref()
            .map(|path| crate::toolchain::backend_argument(store.as_ref(), toolchain.as_ref(), path));
        let mut cached_env = Vec::new();
        if let (Some(r), Some(tc)) = (&rustc, &toolchain) {
            cached_env.push(("NANORUST_CACHED_RUSTC".to_string(), r.clone()));
            cached_env.push(("NANORUST_CACHED_SYSROOT".to_string(), tc.sysroot.clone()));
            cached_env.push(("NANORUST_CACHED_VERSION".to_string(), tc.version.clone()));
        }
        if let Some(st) = store.as_ref() {
            if let Some(backend) = &config.backend
                && let Ok(digest) = st.file_digest(backend)
            {
                cached_env.push(("NANORUST_CACHED_BACKEND_PATH".to_string(), backend.to_string_lossy().into_owned()));
                cached_env.push(("NANORUST_CACHED_BACKEND_DIGEST".to_string(), digest.hex()));
            }
            if let Ok(linker_id) = crate::toolchain::linker_identity(st, None) {
                cached_env.push(("NANORUST_CACHED_LINKER_KEY".to_string(), "cc".to_string()));
                cached_env.push(("NANORUST_CACHED_LINKER_ID".to_string(), linker_id));
            }
        }
        Self {
            no_store: plan.no_store || config.store.is_none(),
            config,
            rustc,
            toolchain,
            backend_argument,
            cached_env,
            spool_dir,
        }
    }
}

fn try_run_rustc_direct(
    unit: &Unit,
    invocation: &nanorust::invocation::Invocation,
    ctx: &DirectRunCtx,
    log: &Path,
    driver_env: &[(String, String)],
    skip_api_digest: bool,
    on_metadata: &dyn Fn(),
) -> Option<Option<i32>> {
    if !ctx.no_store || ctx.config.no_rustc || ctx.config.trace_rustc || unit.argv.len() < 2 {
        return None;
    }
    if ctx.rustc.as_deref() != Some(unit.argv[0].as_str()) {
        return None;
    }
    let tc = ctx.toolchain.as_ref()?;
    let crate::wrapper::DirectRustcExtra {
        extra,
        extra_env,
        backend: backend_kind,
        strip_lto,
    } = crate::wrapper::direct_rustc_extra(&ctx.config, tc, invocation, ctx.backend_argument.as_deref())?;
    let start = Instant::now();
    let mut command = Command::new(&unit.argv[0]);
    if strip_lto && backend_kind == nanorust::key::Backend::Llvm {
        let stripped = nanorust::invocation::without_lto(&unit.argv[1..]);
        command.args(&stripped);
    } else {
        command.args(&unit.argv[1..]);
    }
    command
        .args(&extra)
        .current_dir(&unit.cwd)
        .stdin(Stdio::null())
        .stdout(Stdio::inherit())
        .stderr(Stdio::piped());
    for (name, value) in driver_env.iter().chain(unit.env.iter()) {
        if !DROPPED.contains(&name.as_str()) {
            command.env(name, value);
        }
    }
    let has_export_env = driver_env
        .iter()
        .chain(unit.env.iter())
        .any(|(name, value)| name == "NANORUST_EXPORT" && !value.is_empty())
        || std::env::var_os("NANORUST_EXPORT").is_some_and(|value| !value.is_empty());
    if !has_export_env {
        command.env("NANORUST_EXPORT", "").env_remove("NANORUST_EXPORT_EXTERN");
    }
    if skip_api_digest && std::env::var_os("NANORUST_API_DIGEST").is_none() {
        command.env("NANORUST_API_DIGEST", "0");
    }
    for (name, value) in &extra_env {
        command.env(name, value);
    }
    command
        .env("NANORUST_BUILD_LOG", log)
        .env_remove("NANORUST_UNITS_DIR")
        .env_remove("CARGO_MAKEFLAGS");
    let mut child = command.spawn().ok()?;
    let mut stderr = Vec::new();
    if let Some(pipe) = child.stderr.take() {
        let mut reader = std::io::BufReader::new(pipe);
        let mut line = Vec::new();
        let mut announced = false;
        loop {
            line.clear();
            match reader.read_until(b'\n', &mut line) {
                Ok(0) | Err(_) => break,
                Ok(_) => {}
            }
            if !announced && metadata_artifact(unit, &line) {
                announced = true;
                on_metadata();
            }
            stderr.extend_from_slice(&line);
        }
    }
    let status = child.wait().ok()?;
    if status.success() {
        render_stderr(&stderr);
        let unit_tag = crate::wrapper::unit_id(invocation)
            .map(|id| format!("store disabled  unit={id}"))
            .unwrap_or_else(|| "store disabled".to_string());
        crate::wrapper::log_event_backend(
            &ctx.config,
            None,
            "uncacheable",
            &invocation.crate_name,
            backend_kind.name(),
            start.elapsed().as_millis(),
            &unit_tag,
        );
        return Some(None);
    }
    if backend_kind == nanorust::key::Backend::Llvm || crate::wrapper::is_source_failure(status.code(), &stderr) {
        render_stderr(&stderr);
        return Some(Some(status.code().unwrap_or(101)));
    }
    None
}

fn run_unit(
    unit: &Unit,
    wrapper: &str,
    ctx: &DirectRunCtx,
    log: &Path,
    driver_env: &[(String, String)],
    skip_api_digest: bool,
    on_metadata: &dyn Fn(),
) -> Option<i32> {
    for out in &unit.outputs {
        if let Ok(meta) = fs::metadata(out)
            && meta.nlink() > 1
        {
            let _ = fs::remove_file(out);
        }
    }
    let mut cold_tried = false;
    let parsed_invocation = (unit.argv.len() >= 2)
        .then(|| nanorust::invocation::parse(&unit.argv[1..]).ok())
        .flatten();
    if let Some(invocation) = &parsed_invocation
        && invocation.generates_code()
    {
        let skip_large_cold_front = !ctx.config.no_rustc
            && !ctx.config.trace_rustc
            && !ctx.config.cold_front
            && invocation.incremental.is_some()
            && invocation.externs.len() >= crate::wrapper::SMALL_CRATE_EXTERNS_MAX;
        if skip_large_cold_front {
            cold_tried = true;
        } else if crate::wrapper::should_try_cold_front(&ctx.config, invocation) {
            cold_tried = true;
            match crate::wrapper::try_cold_front(&ctx.config, invocation, &unit.argv[1..], &unit.cwd, &unit.argv[0]) {
                crate::wrapper::ColdFrontOutcome::Compiled {
                    elapsed_ms,
                    bodies,
                    lowered,
                    monomorphized,
                    ..
                } => {
                    let detail = format!("cold-front bodies={bodies} lowered={lowered} mono={monomorphized}");
                    crate::wrapper::log_event_backend(
                        &ctx.config,
                        None,
                        "direct",
                        &invocation.crate_name,
                        "cold-front",
                        elapsed_ms,
                        &detail,
                    );
                    return None;
                }
                crate::wrapper::ColdFrontOutcome::Skipped {
                    crate_name,
                    source,
                    reason,
                } => {
                    crate::wrapper::enforce_rustc_policy(&ctx.config, &crate_name, &source, &reason);
                }
            }
        }
    }
    if let Some(invocation) = &parsed_invocation
        && let Some(outcome) = try_run_rustc_direct(unit, invocation, ctx, log, driver_env, skip_api_digest, on_metadata)
    {
        return outcome;
    }
    let mut command = Command::new(wrapper);
    command
        .args(&unit.argv)
        .current_dir(&unit.cwd)
        .stdin(Stdio::null())
        .stdout(Stdio::inherit())
        .stderr(Stdio::piped());
    for (name, value) in driver_env.iter().chain(unit.env.iter()) {
        if !DROPPED.contains(&name.as_str()) {
            command.env(name, value);
        }
    }
    for (name, value) in &ctx.cached_env {
        command.env(name, value);
    }
    if let Some(spool_dir) = &ctx.spool_dir {
        command.env(crate::wrapper::ENV_RECORD_SPOOL, spool_dir);
    }
    let has_export_env = driver_env
        .iter()
        .chain(unit.env.iter())
        .any(|(name, value)| name == "NANORUST_EXPORT" && !value.is_empty())
        || std::env::var_os("NANORUST_EXPORT").is_some_and(|value| !value.is_empty());
    if !has_export_env {
        command.env("NANORUST_EXPORT", "").env_remove("NANORUST_EXPORT_EXTERN");
    }
    if skip_api_digest && std::env::var_os("NANORUST_API_DIGEST").is_none() {
        command.env("NANORUST_API_DIGEST", "0");
    }
    command
        .env("NANORUST_BUILD_LOG", log)
        .env_remove("NANORUST_UNITS_DIR")
        .env_remove("CARGO_MAKEFLAGS");
    if cold_tried {
        command.env("NANORUST_COLD_FRONT", "0").env("NANORUST_TRACE_RUSTC", "0");
    }
    let mut child = match command.spawn() {
        Ok(child) => child,
        Err(error) => {
            eprintln!("nanorust: cannot run {wrapper}: {error}");
            return Some(1);
        }
    };
    let mut stderr = Vec::new();
    if let Some(pipe) = child.stderr.take() {
        let mut reader = std::io::BufReader::new(pipe);
        let mut line = Vec::new();
        let mut announced = false;
        loop {
            line.clear();
            match reader.read_until(b'\n', &mut line) {
                Ok(0) | Err(_) => break,
                Ok(_) => {}
            }
            if !announced && metadata_artifact(unit, &line) {
                announced = true;
                on_metadata();
            }
            stderr.extend_from_slice(&line);
        }
    }
    let status = child.wait();
    render_stderr(&stderr);
    match status {
        Ok(status) if status.success() => None,
        Ok(status) => Some(status.code().unwrap_or(101)),
        Err(error) => {
            eprintln!("nanorust: cannot run {wrapper}: {error}");
            Some(1)
        }
    }
}

pub fn rebuild_with_hint(plan: &Plan, hint: Option<&crate::noop::StaleInfo>, defer_store_restore: bool) -> Outcome {
    let clock = Instant::now();
    let u_path = units_path(plan);
    let Ok(unit_bytes) = fs::read(&u_path) else {
        return Outcome::Cargo("no unit record".to_string());
    };
    let Some(units) = decode_bytes(&unit_bytes) else {
        return Outcome::Cargo("unit record unreadable".to_string());
    };
    let only_rs_changed = hint.and_then(|info| info.changed_rs.as_ref()).is_some();
    let changes = match hint.and_then(|info| info.changed_rs.as_ref()) {
        Some(list) => list.iter().map(|(_, path, _, _)| path.clone()).collect(),
        None => {
            let Some(changes) = changed(plan) else {
                return Outcome::Cargo("no journal".to_string());
            };
            changes
        }
    };
    let missing_output_units: Vec<usize> = if changes.is_empty() {
        if units.units.len() < 16 {
            units
                .units
                .iter()
                .enumerate()
                .filter(|(_, unit)| {
                    unit.outputs.iter().any(|out| !Path::new(out).exists()) || unit.uplifts.iter().any(|(_, to)| !Path::new(to).exists())
                })
                .map(|(index, _)| index)
                .collect()
        } else {
            let unit_count = units.units.len();
            let threads = crate::noop::max_workers().min(unit_count.div_ceil(8)).max(1);
            let chunk = unit_count.div_ceil(threads);
            let parts: Vec<Vec<usize>> = std::thread::scope(|scope| {
                let mut handles = Vec::with_capacity(threads);
                for (part, slice) in units.units.chunks(chunk).enumerate() {
                    let base = part * chunk;
                    handles.push(scope.spawn(move || {
                        let mut local = Vec::new();
                        for (offset, unit) in slice.iter().enumerate() {
                            if unit.outputs.iter().any(|out| !Path::new(out).exists())
                                || unit.uplifts.iter().any(|(_, to)| !Path::new(to).exists())
                            {
                                local.push(base + offset);
                            }
                        }
                        local
                    }));
                }
                handles.into_iter().map(|h| h.join().unwrap_or_default()).collect()
            });
            let mut merged = Vec::new();
            for part in parts {
                merged.extend(part);
            }
            merged
        }
    } else {
        Vec::new()
    };
    if changes.is_empty() && missing_output_units.is_empty() {
        return Outcome::Cargo("nothing changed".to_string());
    }
    let readers: BTreeMap<String, Vec<usize>> = if changes.is_empty() {
        BTreeMap::new()
    } else if let Some(indexed) = lookup_index(&u_path, &changes, only_rs_changed) {
        indexed
    } else {
        let change_set: BTreeSet<&str> = changes.iter().map(String::as_str).collect();
        let change_names: Vec<&str> = changes
            .iter()
            .filter_map(|p| Path::new(p).file_name().and_then(|n| n.to_str()))
            .collect();
        let skip_registry = changes.iter().all(|p| p.ends_with(".rs") && !p.contains("/registry/src/"));
        let mut readers: BTreeMap<String, Vec<usize>> = BTreeMap::new();
        if units.units.len() < 16 {
            for (index, unit) in units.units.iter().enumerate() {
                let Some(dep_info) = unit.dep_info() else {
                    return Outcome::Cargo("a unit has no dep-info".to_string());
                };
                let Ok(raw) = fs::read(dep_info) else {
                    return Outcome::Cargo(format!("{dep_info} unreadable"));
                };
                if !change_names.iter().any(|name| crate::store::contains_bytes(&raw, name.as_bytes())) {
                    continue;
                }
                let Ok(text) = std::str::from_utf8(&raw) else {
                    return Outcome::Cargo(format!("{dep_info} unreadable"));
                };
                let Ok(parsed) = nanorust::depinfo::parse(text) else {
                    return Outcome::Cargo(format!("{dep_info} unparsable"));
                };
                for file in &parsed.files {
                    let resolved = resolve(file, &unit.cwd);
                    if change_set.contains(resolved.as_str()) {
                        readers.entry(resolved).or_default().push(index);
                    }
                }
            }
        } else {
            let unit_count = units.units.len();
            let threads = crate::noop::max_workers().min(unit_count.div_ceil(4)).max(1);
            let chunk = unit_count.div_ceil(threads);
            let scan_results: Vec<Result<Vec<(String, usize)>, String>> = std::thread::scope(|scope| {
                let mut handles = Vec::with_capacity(threads);
                for (part, slice) in units.units.chunks(chunk).enumerate() {
                    let (change_names, change_set) = (&change_names, &change_set);
                    let base = part * chunk;
                    handles.push(scope.spawn(move || {
                        let mut local = Vec::new();
                        for (offset, unit) in slice.iter().enumerate() {
                            let index = base + offset;
                            let Some(dep_info) = unit.dep_info() else {
                                return Err("a unit has no dep-info".to_string());
                            };
                            if skip_registry && unit.argv.iter().any(|a| a.ends_with(".rs") && a.contains("/registry/src/")) {
                                continue;
                            }
                            let Ok(raw) = fs::read(dep_info) else {
                                return Err(format!("{dep_info} unreadable"));
                            };
                            if !change_names.iter().any(|name| crate::store::contains_bytes(&raw, name.as_bytes())) {
                                continue;
                            }
                            let Ok(text) = std::str::from_utf8(&raw) else {
                                return Err(format!("{dep_info} unreadable"));
                            };
                            let Ok(parsed) = nanorust::depinfo::parse(text) else {
                                return Err(format!("{dep_info} unparsable"));
                            };
                            for file in &parsed.files {
                                let resolved = resolve(file, &unit.cwd);
                                if change_set.contains(resolved.as_str()) {
                                    local.push((resolved, index));
                                }
                            }
                        }
                        Ok(local)
                    }));
                }
                handles
                    .into_iter()
                    .map(|h| h.join().unwrap_or_else(|_| Err("dep-info scan panicked".to_string())))
                    .collect()
            });
            for result in scan_results {
                match result {
                    Ok(list) => {
                        for (resolved, index) in list {
                            readers.entry(resolved).or_default().push(index);
                        }
                    }
                    Err(reason) => return Outcome::Cargo(reason),
                }
            }
        }
        readers
    };
    let producer: std::collections::HashMap<&str, usize> = units
        .units
        .iter()
        .enumerate()
        .flat_map(|(index, unit)| unit.outputs.iter().map(move |output| (output.as_str(), index)))
        .collect();
    let mut root_dirty: BTreeSet<usize> = missing_output_units.into_iter().collect();
    let dep_infos: BTreeSet<&str> = units.units.iter().filter_map(|unit| unit.dep_info().map(String::as_str)).collect();
    for path in &changes {
        if path.ends_with(".d") && !dep_infos.contains(path.as_str()) && !readers.contains_key(path) {
            continue;
        }
        let artifact = path.ends_with(".rlib") || path.ends_with(".rmeta") || path.ends_with(".so") || path.ends_with(".dylib");
        match readers.get(path) {
            Some(list) if !artifact => root_dirty.extend(list.iter().copied()),
            _ => {
                if let Some(&owner) = producer.get(path.as_str()) {
                    root_dirty.insert(owner);
                } else {
                    return Outcome::Cargo(format!("{path} is not a source of any unit"));
                }
            }
        }
    }
    let mut dirty = root_dirty.clone();
    let deps: Vec<Vec<usize>> = units
        .units
        .iter()
        .map(|unit| unit.externs().iter().filter_map(|path| producer.get(path).copied()).collect())
        .collect();
    let mut dependents: Vec<Vec<usize>> = vec![Vec::new(); units.units.len()];
    for (index, list) in deps.iter().enumerate() {
        for &dep in list {
            dependents[dep].push(index);
        }
    }
    if !nanorust_sim_core::armed(nanorust_sim_core::Canary::DirectSkipsDependents) {
        let mut queue: Vec<usize> = dirty.iter().copied().collect();
        while let Some(node) = queue.pop() {
            for &next in &dependents[node] {
                if dirty.insert(next) {
                    queue.push(next);
                }
            }
        }
    }
    if dirty.iter().any(|index| units.units[*index].build_script()) {
        return Outcome::Cargo("a build script changed".to_string());
    }
    if plan.is_check()
        && dirty.iter().any(|index| {
            units.units[*index].argv.len() >= 2
                && nanorust::invocation::parse(&units.units[*index].argv[1..]).is_ok_and(|inv| inv.is_proc_macro())
        })
    {
        return Outcome::Cargo("a proc-macro changed".to_string());
    }
    let target = infer_target_dir(&units);
    let live_sidecar = plan.path.with_extension("live");
    let live_dirty = if !plan.is_check()
        && only_rs_changed
        && !nanorust_sim_core::armed(nanorust_sim_core::Canary::DirectSkipsDependents)
        && root_dirty.len() <= 4
        && root_dirty
            .iter()
            .all(|idx| unit_is_rlib_only(&units.units[*idx]) && !units.units[*idx].build_script())
    {
        let mut pruned = root_dirty.clone();
        for &idx in &dirty {
            if root_dirty.contains(&idx) {
                continue;
            }
            if !unit_is_rlib_only(&units.units[idx]) || unit_is_optimized(&units.units[idx]) {
                pruned.insert(idx);
            }
        }
        pruned
    } else {
        dirty.clone()
    };
    if !plan.is_check()
        && !nanorust_sim_core::armed(nanorust_sim_core::Canary::DirectSkipsDependents)
        && let Some(target_dir) = target.as_deref()
        && let Some((report, is_lib_edit)) = crate::fastpath::try_live_patch(&units, &deps, &root_dirty, &live_dirty, &changes, target_dir)
    {
        if is_lib_edit {
            let mut patched_libs: BTreeSet<usize> = fs::read_to_string(&live_sidecar)
                .ok()
                .map(|text| text.lines().filter_map(|line| line.parse::<usize>().ok()).collect())
                .unwrap_or_default();
            patched_libs.extend(root_dirty.iter().copied());
            let body: String = patched_libs
                .iter()
                .map(|idx| {
                    format!(
                        "{idx}
"
                    )
                })
                .collect();
            let _ = crate::store::write_atomic(&live_sidecar, body.as_bytes(), 0o644);
        }
        update_journals_live(plan, &changes, &report.patched_paths, target.as_deref(), hint);
        let elapsed_ms = clock.elapsed().as_secs_f64() * 1000.0;
        let line = format!(
            "    Finished nanorust: {} units rebuilt without cargo ({:.1} ms, live-patched {} symbols, {} bytes)
nanorust: 1 crates: 0 restored, 1 compiled and stored, 0 not cacheable; compiled: 1 nanorust ({:.3}s summed)",
            report.units,
            elapsed_ms,
            report.symbols,
            report.bytes,
            report.elapsed_ms / 1000.0
        );
        return Outcome::Built(line);
    }
    if defer_store_restore && let Some(line) = crate::noop::restore_with_hint(plan, hint.and_then(|info| info.first_stale.as_deref())) {
        if only_rs_changed
            && !u_path.is_file()
            && u_path.with_extension("units-held").is_file()
            && units.units.iter().all(|unit| {
                unit.outputs.iter().all(|out| Path::new(out).is_file()) && unit.dep_info().is_some_and(|dep| Path::new(dep).is_file())
            })
        {
            let _ = fs::rename(u_path.with_extension("units-held"), &u_path);
        }
        return Outcome::Built(line);
    }
    let mut sidecar_added: BTreeSet<usize> = BTreeSet::new();
    if let Ok(text) = fs::read_to_string(&live_sidecar) {
        let mut added = false;
        for idx in text.lines().filter_map(|line| line.parse::<usize>().ok()) {
            if idx < units.units.len() {
                sidecar_added.insert(idx);
                if dirty.insert(idx) {
                    added = true;
                }
            }
        }
        if added && !nanorust_sim_core::armed(nanorust_sim_core::Canary::DirectSkipsDependents) {
            let mut queue: Vec<usize> = dirty.iter().copied().collect();
            while let Some(node) = queue.pop() {
                for &next in &dependents[node] {
                    if dirty.insert(next) {
                        queue.push(next);
                    }
                }
            }
        }
    }
    let Some(wrapper) = units
        .driver_env
        .iter()
        .find(|(name, _)| name == "RUSTC_WRAPPER")
        .map(|(_, value)| value.clone())
    else {
        return Outcome::Cargo("no wrapper recorded".to_string());
    };
    let log = crate::config::nanorust_home()
        .join("logs")
        .join(format!("direct-{}.log", std::process::id()));
    let max_jobs = crate::noop::max_workers().clamp(1, JOBS_MAX);
    let jobs = parse_jobs_arg(&plan.args).map_or(max_jobs, |requested| requested.clamp(1, max_jobs));
    let debug = std::env::var("NANORUST_DEBUG").is_ok_and(|value| value == "1");
    let skip_dependents_canary = nanorust_sim_core::armed(nanorust_sim_core::Canary::DirectSkipsDependents);
    let mut gates: BTreeMap<usize, Vec<(usize, bool)>> = BTreeMap::new();
    for &index in &dirty {
        let unit = &units.units[index];
        let externs = unit.externs();
        let non_rmeta_externs: BTreeSet<String> = externs
            .iter()
            .filter(|path| !path.ends_with(".rmeta"))
            .map(|path| resolve(path, &unit.cwd))
            .collect();
        let needs_full_closure = !unit_is_rlib_only(unit)
            || deps[index]
                .iter()
                .any(|&dep| dirty.contains(&dep) && units.units[dep].outputs.iter().any(|o| non_rmeta_externs.contains(o)));
        let gate: Vec<(usize, bool)> = if !needs_full_closure {
            deps[index]
                .iter()
                .copied()
                .filter(|dep| dirty.contains(dep))
                .collect::<BTreeSet<usize>>()
                .into_iter()
                .map(|dep| (dep, false))
                .collect()
        } else {
            let mut closure: BTreeSet<usize> = BTreeSet::new();
            let mut stack: Vec<usize> = deps[index].clone();
            while let Some(node) = stack.pop() {
                if closure.insert(node) {
                    stack.extend(deps[node].iter().copied());
                }
            }
            closure
                .into_iter()
                .filter(|dep| dirty.contains(dep))
                .map(|dep| (dep, true))
                .collect()
        };
        gates.insert(index, gate);
    }
    let unit_weight: BTreeMap<usize, u64> = dirty
        .iter()
        .map(|&index| {
            let bytes: u64 = units.units[index]
                .outputs
                .iter()
                .filter(|o| !o.ends_with(".d"))
                .filter_map(|o| fs::metadata(o).ok().map(|m| m.len()))
                .sum();
            let dep_bonus = (dependents[index].len() as u64) * 16_384;
            (index, bytes.max(65_536).saturating_add(dep_bonus))
        })
        .collect();
    let mut crit_path: BTreeMap<usize, u64> = BTreeMap::new();
    let mut remaining_children: BTreeMap<usize, usize> = dirty
        .iter()
        .map(|&u| (u, dependents[u].iter().filter(|d| dirty.contains(d)).count()))
        .collect();
    let mut cp_queue: std::collections::VecDeque<usize> =
        remaining_children.iter().filter_map(|(&u, &cnt)| (cnt == 0).then_some(u)).collect();
    while let Some(u) = cp_queue.pop_front() {
        let child_max = dependents[u]
            .iter()
            .filter(|d| dirty.contains(d))
            .filter_map(|d| crit_path.get(d).copied())
            .max()
            .unwrap_or(0);
        crit_path.insert(u, unit_weight.get(&u).copied().unwrap_or(65_536).saturating_add(child_max));
        for &p in &deps[u] {
            if let Some(cnt) = remaining_children.get_mut(&p) {
                *cnt = cnt.saturating_sub(1);
                if *cnt == 0 {
                    cp_queue.push_back(p);
                }
            }
        }
    }
    let mut dirty_order: Vec<usize> = dirty.iter().copied().collect();
    dirty_order.sort_by(|a, b| {
        let ca = crit_path
            .get(a)
            .copied()
            .unwrap_or_else(|| unit_weight.get(a).copied().unwrap_or(0));
        let cb = crit_path
            .get(b)
            .copied()
            .unwrap_or_else(|| unit_weight.get(b).copied().unwrap_or(0));
        cb.cmp(&ca).then_with(|| a.cmp(b))
    });
    let spool = (!plan.no_store)
        .then(|| crate::config::Config::from_env().store)
        .flatten()
        .and_then(|root| crate::wrapper::start_spool_worker(&root));
    let run_ctx = DirectRunCtx::build(plan, &units, &log, spool.as_ref().map(|s| s.dir().to_path_buf()));
    let mut done: BTreeSet<usize> = BTreeSet::new();
    let mut rebuilt: BTreeSet<usize> = BTreeSet::new();
    let mut rmeta_propagates_change: BTreeSet<usize> = BTreeSet::new();
    let mut metadata_ready: BTreeSet<usize> = BTreeSet::new();
    let mut started: BTreeSet<usize> = BTreeSet::new();
    let mut before: BTreeMap<usize, BeforeSnapshot> = BTreeMap::new();
    let mut body_only_units: BTreeSet<usize> = BTreeSet::new();
    let mut body_only_checked: BTreeSet<usize> = BTreeSet::new();
    if only_rs_changed {
        for &idx in &root_dirty {
            let unit = &units.units[idx];
            if unit_is_rlib_only(unit) && !unit.build_script() && !dependents[idx].is_empty() {
                body_only_checked.insert(idx);
                if unit_source_body_only(unit, &changes, debug) {
                    body_only_units.insert(idx);
                }
            }
        }
    }
    let mut failure: Option<i32> = None;
    let scheduled: Result<(), String> = std::thread::scope(|scope| {
        let (sender, receiver) = std::sync::mpsc::channel::<(usize, Option<Option<i32>>)>();
        let mut running = 0usize;
        loop {
            let mut progressed = failure.is_none();
            while progressed {
                progressed = false;
                for &index in &dirty_order {
                    if started.contains(&index) || done.contains(&index) {
                        continue;
                    }
                    let direct: Vec<usize> = deps[index].iter().copied().filter(|dep| dirty.contains(dep)).collect();
                    let all_done = direct.iter().all(|dep| done.contains(dep));
                    let any_propagates = direct.iter().any(|dep| rmeta_propagates_change.contains(dep));
                    if all_done
                        && !any_propagates
                        && !skip_dependents_canary
                        && !root_dirty.contains(&index)
                        && !sidecar_added.contains(&index)
                        && unit_is_rlib_only(&units.units[index])
                    {
                        if debug {
                            eprintln!("nanorust: debug: direct skipped unit {} (unchanged upstream rmeta)", index);
                        }
                        done.insert(index);
                        progressed = true;
                        continue;
                    }
                    if running >= jobs || (!all_done && !any_propagates) {
                        continue;
                    }
                    let ready = gates[&index]
                        .iter()
                        .all(|(dep, full)| done.contains(dep) || (!*full && metadata_ready.contains(dep)));
                    if !ready {
                        continue;
                    }
                    let unit = &units.units[index];
                    let can_cutoff = !skip_dependents_canary
                        && !any_propagates
                        && !sidecar_added.contains(&index)
                        && !dependents[index].is_empty()
                        && unit_is_rlib_only(unit);
                    let snap = if can_cutoff {
                        snapshot_before_unit(unit, target.as_deref())
                    } else {
                        BeforeSnapshot::default()
                    };
                    if can_cutoff
                        && root_dirty.contains(&index)
                        && !body_only_checked.contains(&index)
                        && unit_source_body_only(unit, &changes, debug)
                    {
                        body_only_units.insert(index);
                    }
                    before.insert(index, snap);
                    started.insert(index);
                    running += 1;
                    let (wrapper, run_ctx, log, driver_env) = (&wrapper, &run_ctx, &log, &units.driver_env);
                    let skip_api_digest = dependents[index].is_empty();
                    let finished = sender.clone();
                    let announce = sender.clone();
                    scope.spawn(move || {
                        let result = run_unit(unit, wrapper, run_ctx, log, driver_env, skip_api_digest, &|| {
                            let _ = announce.send((index, None));
                        });
                        let _ = finished.send((index, Some(result)));
                    });
                }
            }
            if running == 0 {
                if failure.is_some() || done.len() >= dirty.len() {
                    return Ok(());
                }
                return Err("unit graph has a cycle".to_string());
            }
            let Ok((index, event)) = receiver.recv() else {
                return Err("direct scheduler lost its workers".to_string());
            };
            let unit = &units.units[index];
            match event {
                None => {
                    metadata_ready.insert(index);
                    let snap = before.get(&index);
                    let full_before = snap.and_then(|s| s.full_rmeta);
                    let file_before = snap.and_then(|s| s.file_rmeta);
                    let has_api = snap.is_some_and(|s| s.api.is_some());
                    let changed = full_before.is_none() || (file_before.is_some() && file_before != rmeta_file_digest(unit));
                    if changed && !body_only_units.contains(&index) && !has_api {
                        rmeta_propagates_change.insert(index);
                    }
                }
                Some(Some(code)) => {
                    running -= 1;
                    failure.get_or_insert(code);
                }
                Some(None) => {
                    running -= 1;
                    done.insert(index);
                    rebuilt.insert(index);
                    let snap = before.remove(&index).unwrap_or_default();
                    let raw_unchanged = snap.full_rmeta.is_some() && snap.full_rmeta == unit_rmeta_digest(unit);
                    let api_unchanged = if raw_unchanged {
                        false
                    } else if let Some((before_api, before_stamp)) = snap.api {
                        matches!(
                            unit_public_api_digest(unit, target.as_deref()),
                            Some((after_api, after_stamp))
                                if api_stamp_fresh(before_stamp, after_stamp)
                                    && after_api == before_api
                                    && restore_rmeta_snapshot(&snap)
                        )
                    } else {
                        false
                    };
                    if !raw_unchanged && !api_unchanged {
                        rmeta_propagates_change.insert(index);
                    } else if debug {
                        if api_unchanged {
                            eprintln!("nanorust: debug: direct unit {} public API unchanged (rmeta grafted)", index);
                        } else {
                            eprintln!("nanorust: debug: direct unit {} rmeta unchanged", index);
                        }
                    }
                }
            }
        }
    });
    if let Some(spool_handle) = spool {
        spool_handle.finish();
    }
    if let Err(reason) = scheduled {
        let _ = fs::remove_file(&log);
        return Outcome::Cargo(reason);
    }
    if let Some(code) = failure {
        let _ = fs::remove_file(&log);
        return Outcome::Failed(code);
    }
    let summary = crate::driver::summarize(&log);
    let _ = fs::remove_file(&log);
    for index in &rebuilt {
        for (from, to) in &units.units[*index].uplifts {
            let _ = fs::remove_file(to);
            if fs::hard_link(from, to).is_err() && fs::copy(from, to).is_err() {
                return Outcome::Cargo(format!("cannot place {to}"));
            }
        }
    }
    let _ = fs::remove_file(&live_sidecar);
    update_journals(plan, &units, &rebuilt, &changes, target.as_deref());
    let mut line = format!(
        "    Finished nanorust: {} units rebuilt without cargo ({:.1} ms)",
        rebuilt.len(),
        clock.elapsed().as_secs_f64() * 1000.0
    );
    if let Some(summary) = summary {
        line.push('\n');
        line.push_str(&summary);
    }
    Outcome::Built(line)
}

fn update_journals_live(
    plan: &Plan,
    changes: &[String],
    patched_paths: &[PathBuf],
    target: Option<&Path>,
    hint: Option<&crate::noop::StaleInfo>,
) {
    use std::os::unix::ffi::OsStrExt;
    let mut journal_patched = false;
    if patched_paths.is_empty()
        && let Some(info) = hint
        && let Some(list) = &info.changed_rs
        && info.journal_count > 0
    {
        let mut patches: Vec<(usize, Stamp)> = Vec::with_capacity(list.len());
        for (index, path_str, current, _) in list {
            let path = Path::new(path_str);
            let mut s = *current;
            if s != Stamp::ABSENT && target.is_some_and(|t| path.starts_with(t)) {
                s.ctime = journal::CTIME_ANY;
            }
            patches.push((*index, s));
        }
        journal_patched = crate::noop::patch_stamps_in_place(&plan.path, info.journal_count, &patches);
    }
    std::thread::scope(|scope| {
        let neutral_handle = scope.spawn(|| {
            let neutral_file = crate::noop::neutral_path(plan);
            if let Ok(mut existing_bytes) = fs::read(&neutral_file) {
                let mut precomputed: BTreeMap<String, nanorust::sha256::Digest> = BTreeMap::new();
                if let Some(list) = hint.and_then(|info| info.changed_rs.as_ref()) {
                    for (_, path, _, digest) in list {
                        if let Some(digest) = digest {
                            precomputed.insert(nanorust_syntax::crate_table::normalize(path), *digest);
                        }
                    }
                }
                let mut all_patched = true;
                let mut writes: Vec<(u64, nanorust::sha256::Digest)> = Vec::new();
                for path in changes {
                    let normalized = nanorust_syntax::crate_table::normalize(path);
                    if !Path::new(&normalized).is_file() {
                        all_patched = false;
                        break;
                    }
                    let digest = precomputed.get(&normalized).copied().or_else(|| {
                        let src = fs::read(&normalized).ok()?;
                        crate::neutral::digest_of(&src)
                    });
                    if let Some(digest) = digest
                        && let Some(offset) = crate::neutral::find_journal_offset(&existing_bytes, &normalized)
                    {
                        writes.push((offset, digest));
                    }
                }
                if all_patched {
                    if !writes.is_empty() && !crate::neutral::patch_journal_file_inplace(&neutral_file, &writes) {
                        for (offset, digest) in writes {
                            let pos = offset as usize;
                            let hex = digest.hex();
                            existing_bytes[pos..pos + 64].copy_from_slice(hex.as_bytes());
                        }
                        let _ = crate::store::write_atomic(&neutral_file, &existing_bytes, 0o644);
                    }
                } else {
                    let mut updates: Vec<(String, Option<nanorust::sha256::Digest>)> = Vec::with_capacity(changes.len());
                    for path in changes {
                        let normalized = nanorust_syntax::crate_table::normalize(path);
                        if !Path::new(&normalized).is_file() {
                            updates.push((normalized, None));
                        } else if let Some(digest) = precomputed.get(&normalized).copied().or_else(|| {
                            let src = fs::read(&normalized).ok()?;
                            crate::neutral::digest_of(&src)
                        }) {
                            updates.push((normalized, Some(digest)));
                        }
                    }
                    if let Some(patched) = crate::neutral::patch_journal_bytes(&existing_bytes, &updates) {
                        let _ = crate::store::write_atomic(&neutral_file, &patched, 0o644);
                    }
                }
            }
        });
        if !journal_patched && let Ok(mut bytes) = fs::read(&plan.path) {
            let mut patches: Vec<(usize, Stamp)> = Vec::with_capacity(changes.len() + patched_paths.len());
            let mut count = 0usize;
            if let Some(view) = crate::noop::check_env(&bytes).and_then(|(data, _)| View::open(data)) {
                count = view.len();
                let hint_used = if let Some(info) = hint
                    && let Some(list) = &info.changed_rs
                    && info.journal_count == count
                {
                    for (index, path_str, current, _) in list {
                        let path = Path::new(path_str);
                        let mut s = *current;
                        if s != Stamp::ABSENT && target.is_some_and(|t| path.starts_with(t)) {
                            s.ctime = journal::CTIME_ANY;
                        }
                        if !patches.iter().any(|(existing, _)| *existing == *index) {
                            patches.push((*index, s));
                        }
                    }
                    true
                } else {
                    false
                };
                let lookup = |needle: &[u8]| -> Option<usize> {
                    let mut lo = 0usize;
                    let mut hi = count;
                    while lo < hi {
                        let mid = lo + (hi - lo) / 2;
                        match view.path(mid).cmp(needle) {
                            std::cmp::Ordering::Equal => return Some(mid),
                            std::cmp::Ordering::Less => lo = mid + 1,
                            std::cmp::Ordering::Greater => hi = mid,
                        }
                    }
                    None
                };
                let mut add = |raw: &[u8]| {
                    if let Some(index) = lookup(raw)
                        && !patches.iter().any(|(existing, _)| *existing == index)
                    {
                        let path = Path::new(std::ffi::OsStr::from_bytes(raw));
                        let mut s = stamp(path);
                        if s != Stamp::ABSENT && target.is_some_and(|t| path.starts_with(t)) {
                            s.ctime = journal::CTIME_ANY;
                        }
                        patches.push((index, s));
                    }
                };
                if !hint_used {
                    for path in changes {
                        add(path.as_bytes());
                    }
                }
                for path in patched_paths {
                    add(path.as_os_str().as_bytes());
                }
            }
            if !patches.is_empty() && !crate::noop::patch_stamps_in_place(&plan.path, count, &patches) {
                for (index, current) in patches {
                    journal::patch_stamp(&mut bytes, index, current);
                }
                let _ = crate::store::write_atomic(&plan.path, &bytes, 0o644);
            }
        }
        let _ = neutral_handle.join();
    });
}

fn unit_is_optimized(unit: &Unit) -> bool {
    let args = &unit.argv[1..];
    let mut i = 0;
    while i < args.len() {
        let arg = args[i].as_str();
        if arg == "-O" {
            return true;
        } else if arg == "-C" {
            if let Some(next) = args.get(i + 1) {
                if let Some(val) = next.strip_prefix("opt-level=")
                    && !val.is_empty()
                    && val != "0"
                {
                    return true;
                }
                i += 2;
                continue;
            }
        } else if let Some(val) = arg.strip_prefix("-Copt-level=")
            && !val.is_empty()
            && val != "0"
        {
            return true;
        }
        i += 1;
    }
    false
}

fn unit_is_rlib_only(unit: &Unit) -> bool {
    if unit.outputs.is_empty() {
        return false;
    }
    let Ok(inv) = nanorust::invocation::parse(&unit.argv[1..]) else {
        return false;
    };
    if inv.crate_name == "build_script_build" || inv.crate_name == "build-script-build" {
        return false;
    }
    if inv.args.iter().any(|arg| arg == "--test") {
        return false;
    }
    let mut saw_crate_type = false;
    let mut i = 0;
    while i < inv.args.len() {
        let arg = &inv.args[i];
        let val = if let Some(rest) = arg.strip_prefix("--crate-type=") {
            Some(rest)
        } else if arg == "--crate-type" {
            i += 1;
            inv.args.get(i).map(String::as_str)
        } else {
            None
        };
        if let Some(types) = val {
            for ct in types.split(',') {
                if ct.is_empty() {
                    continue;
                }
                saw_crate_type = true;
                if ct != "lib" && ct != "rlib" {
                    return false;
                }
            }
        }
        i += 1;
    }
    if !saw_crate_type {
        return false;
    }
    unit.outputs.iter().all(|path| Path::new(path).is_file())
}

fn read_ar_rmeta_member_file(path: &str) -> Option<Vec<u8>> {
    let mut file = fs::File::open(path).ok()?;
    let file_len = file.metadata().ok()?.len();
    if file_len < 8 {
        return None;
    }
    let mut magic = [0u8; 8];
    file.read_exact(&mut magic).ok()?;
    if &magic != b"!<arch>\n" {
        return None;
    }
    let mut pos = 8u64;
    let mut strtab: Vec<u8> = Vec::new();
    let mut hdr = [0u8; 60];
    while pos + 60 <= file_len {
        file.read_exact(&mut hdr).ok()?;
        if hdr[58] != b'`' || hdr[59] != b'\n' {
            return None;
        }
        let size_str = std::str::from_utf8(&hdr[48..58]).ok()?.trim();
        let size: u64 = size_str.parse().ok()?;
        let data_start = pos + 60;
        let data_end = data_start.checked_add(size)?;
        if data_end > file_len {
            return None;
        }
        let raw_name = &hdr[0..16];
        let is_strtab = raw_name[0] == b'/' && raw_name[1] == b'/' && raw_name[2] == b' ';
        let is_rmeta = if is_strtab {
            false
        } else if raw_name.starts_with(b"/") && raw_name[1].is_ascii_digit() {
            let off_str = std::str::from_utf8(&raw_name[1..]).ok()?.trim();
            let off: usize = off_str.parse().ok()?;
            let tail = strtab.get(off..)?;
            let end = tail.iter().position(|&b| b == b'/' || b == b'\n' || b == 0).unwrap_or(tail.len());
            &tail[..end] == b"lib.rmeta"
        } else {
            let trimmed = raw_name.iter().position(|&b| b == b'/').unwrap_or(raw_name.len());
            let mut slice = &raw_name[..trimmed];
            while slice.last() == Some(&b' ') {
                slice = &slice[..slice.len() - 1];
            }
            slice == b"lib.rmeta"
        };
        let step = size + (size & 1);
        if is_strtab {
            strtab.resize(size as usize, 0);
            file.read_exact(&mut strtab).ok()?;
            if (size & 1) != 0 {
                file.seek(SeekFrom::Current(1)).ok()?;
            }
        } else if is_rmeta {
            let mut out = vec![0u8; size as usize];
            file.read_exact(&mut out).ok()?;
            return Some(out);
        } else {
            file.seek(SeekFrom::Current(step as i64)).ok()?;
        }
        pos = data_start + step;
    }
    None
}

fn rmeta_file_digest(unit: &Unit) -> Option<nanorust::sha256::Digest> {
    let mut rmeta_paths: Vec<&str> = unit
        .outputs
        .iter()
        .map(String::as_str)
        .filter(|out| out.ends_with(".rmeta"))
        .collect();
    rmeta_paths.sort_unstable();
    if rmeta_paths.is_empty() {
        return None;
    }
    let mut hasher = nanorust::sha256::Sha256::new();
    for path in rmeta_paths {
        let bytes = fs::read(path).ok()?;
        hasher.update(&(bytes.len() as u64).to_le_bytes());
        hasher.update(&bytes);
    }
    Some(hasher.finish())
}

fn unit_source_body_only(unit: &Unit, changes: &[String], debug: bool) -> bool {
    let dep_info_path = match unit.dep_info() {
        Some(path) => path.clone(),
        None => return false,
    };
    let text = match fs::read_to_string(&dep_info_path) {
        Ok(text) => text,
        Err(_) => return false,
    };
    let parsed = match nanorust::depinfo::parse(&text) {
        Ok(parsed) => parsed,
        Err(_) => return false,
    };
    let inv = match nanorust::invocation::parse(&unit.argv[1..]) {
        Ok(inv) => inv,
        Err(_) => return false,
    };
    let mut lto_on = false;
    let mut prev_was_c = false;
    for arg in &inv.args {
        if prev_was_c {
            prev_was_c = false;
            if arg.starts_with("lto") || arg.starts_with("linker-plugin-lto") || arg == "embed-bitcode=yes" {
                lto_on = true;
            }
            continue;
        }
        if arg == "-C" {
            prev_was_c = true;
            continue;
        }
        if let Some(rest) = arg.strip_prefix("-Clto")
            && (rest.is_empty() || rest.starts_with('='))
        {
            lto_on = true;
        }
        if arg.starts_with("-Clinker-plugin-lto") {
            lto_on = true;
        }
    }
    if lto_on {
        return false;
    }
    if inv.args.iter().any(|arg| arg == "--test") {
        return false;
    }
    let change_set: BTreeSet<&str> = changes.iter().map(String::as_str).collect();
    let mut dep_files: BTreeSet<String> = BTreeSet::new();
    for file in &parsed.files {
        dep_files.insert(resolve(file, &unit.cwd));
    }
    let changed_files: Vec<String> = dep_files
        .iter()
        .filter(|path| change_set.contains(path.as_str()))
        .cloned()
        .collect();
    if changed_files.is_empty() {
        return false;
    }
    for changed in &changed_files {
        if !changed.ends_with(".rs") || !Path::new(changed).is_file() {
            return false;
        }
    }
    let edition = crate::neutral::edition_of(&inv.args);
    if inv.source.is_empty() {
        return false;
    }
    let root_norm = nanorust_syntax::crate_table::normalize(&resolve(&inv.source, &unit.cwd));
    let incremental = unit
        .argv
        .iter()
        .find_map(|arg| arg.strip_prefix("-Cincremental=").or_else(|| arg.strip_prefix("incremental=")));
    let session_dir = incremental.and_then(|dir| {
        let inc_path = PathBuf::from(resolve(dir, &unit.cwd));
        crate::fastpath::latest_session(&inc_path, &inv.crate_name).or_else(|| {
            let key_file = inc_path.join(format!("{}.seed-key", inv.crate_name));
            let hex = fs::read_to_string(&key_file).ok()?;
            let key = nanorust::sha256::Digest::from_hex(hex.trim())?;
            let store_path = crate::config::Config::from_env().store?;
            let store = crate::store::Store::open_existing(&store_path).ok()?;
            let ok = crate::incremental::seed_by_key(&store, &key, &inc_path, &inv.crate_name).ok()?;
            ok.then(|| crate::fastpath::latest_session(&inc_path, &inv.crate_name)).flatten()
        })
    });
    let syntax_path = session_dir.map(|dir| dir.join(crate::fastpath::SYNTAX_TABLE));
    let old_syntax = syntax_path.and_then(|p| fs::read(p).ok());
    let old_rec = match old_syntax
        .as_deref()
        .and_then(|bytes| nanorust_syntax::crate_table::Record::parse(bytes).ok())
    {
        Some(rec) => rec,
        None => return false,
    };
    let Ok(new_table) = nanorust_syntax::crate_table::build(&root_norm, edition, "", &mut nanorust_front::splice::DiskSources) else {
        return false;
    };
    let mut new_syntax = Vec::new();
    nanorust_syntax::crate_table::encode(&new_table, &mut new_syntax);
    let Ok(new_rec) = nanorust_syntax::crate_table::Record::parse(&new_syntax) else {
        return false;
    };
    let mut diff_changes = Vec::new();
    nanorust_syntax::crate_table::diff(&old_rec, &new_rec, &mut diff_changes);
    if !nanorust_syntax::crate_table::body_only(&diff_changes) {
        if debug {
            let sample: Vec<String> = diff_changes
                .iter()
                .filter(|(k, c)| {
                    !matches!(c, Change::Unchanged | Change::Moved | Change::Layout)
                        && !(*c == Change::Body && !k.ends_with(nanorust_syntax::crate_table::FILE_KEY))
                })
                .take(3)
                .map(|(k, c)| format!("{c:?}:{k}"))
                .collect();
            eprintln!("nanorust: debug: direct body-only rejected: {:?}", sample);
        }
        return false;
    }
    let mut changed_fn_names: BTreeSet<String> = BTreeSet::new();
    for (key, change) in &diff_changes {
        if *change != Change::Body {
            continue;
        }
        if key.ends_with(nanorust_syntax::crate_table::FILE_KEY) {
            return false;
        }
        let seg = key.rsplit("::").next().unwrap_or(key);
        let Some(fn_name) = seg.strip_prefix("fn ") else {
            return false;
        };
        let base_name = fn_name.split_once('#').map_or(fn_name, |(name, _)| name);
        changed_fn_names.insert(base_name.to_string());
    }
    let mut matched_fn_names: BTreeSet<String> = BTreeSet::new();
    for changed in &changed_files {
        let Ok(src_bytes) = fs::read(changed) else {
            return false;
        };
        let Ok(source) = String::from_utf8(src_bytes) else {
            return false;
        };
        let mut file = nanorust_syntax::File::default();
        if file.parse(&source, edition).is_some() {
            return false;
        }
        let mut items = Vec::new();
        nanorust_syntax::identity::items(&source, &file.tokens, &file.ast, &mut items);
        for (item_idx, item) in items.iter().enumerate() {
            if matches!(
                item.kind,
                nanorust_syntax::ast::N::ItemMacroRules | nanorust_syntax::ast::N::ItemMacCall
            ) {
                return false;
            }
            let seg = item.key.rsplit("::").next().unwrap_or(item.key.as_str());
            if let Some(fn_name) = seg.strip_prefix("fn ") {
                let base_name = fn_name.split_once('#').map_or(fn_name, |(name, _)| name);
                if changed_fn_names.contains(base_name) {
                    if !crate::fastpath::is_rlib_safe_fn(&source, &file.tokens, &items, item_idx) {
                        return false;
                    }
                    matched_fn_names.insert(base_name.to_string());
                }
            }
        }
    }
    if matched_fn_names.len() < changed_fn_names.len() {
        return false;
    }
    if debug {
        eprintln!(
            "nanorust: debug: direct unit body-only source check passed for {} files",
            changed_files.len()
        );
    }
    true
}

fn unit_rmeta_digest(unit: &Unit) -> Option<nanorust::sha256::Digest> {
    let mut rmeta_paths: Vec<&str> = Vec::new();
    let mut rlib_paths: Vec<&str> = Vec::new();
    for out in &unit.outputs {
        if out.ends_with(".rmeta") {
            rmeta_paths.push(out.as_str());
        } else if out.ends_with(".rlib") {
            rlib_paths.push(out.as_str());
        }
    }
    rmeta_paths.sort_unstable();
    rlib_paths.sort_unstable();
    let mut hasher = nanorust::sha256::Sha256::new();
    let mut count = 0usize;
    for path in rmeta_paths {
        let bytes = fs::read(path).ok()?;
        hasher.update(b"rmeta:");
        hasher.update(&(bytes.len() as u64).to_le_bytes());
        hasher.update(&bytes);
        count += 1;
    }
    for path in rlib_paths {
        if let Some(rmeta) = read_ar_rmeta_member_file(path) {
            hasher.update(b"rlib_rmeta:");
            hasher.update(&(rmeta.len() as u64).to_le_bytes());
            hasher.update(&rmeta);
            count += 1;
        }
    }
    (count > 0).then(|| hasher.finish())
}

const NRAPI_MAGIC: &[u8; 8] = b"NRAPI01 ";

#[derive(Clone, Copy, PartialEq, Eq)]
enum ApiStamp {
    Nrapi(u128),
    NrxMtime(i128),
}

fn api_stamp_fresh(before: ApiStamp, after: ApiStamp) -> bool {
    match (before, after) {
        (ApiStamp::Nrapi(b), ApiStamp::Nrapi(a)) => a != b,
        (ApiStamp::NrxMtime(b), ApiStamp::NrxMtime(a)) => a > b,
        _ => false,
    }
}

fn parse_jobs_arg(args: &[String]) -> Option<usize> {
    let mut found = None;
    let mut i = 0usize;
    while i < args.len() {
        let arg = args[i].as_str();
        if arg == "--" {
            break;
        }
        if arg == "-j" || arg == "--jobs" {
            if let Some(next) = args.get(i + 1)
                && let Ok(n) = next.parse::<usize>()
                && n > 0
            {
                found = Some(n);
            }
            i += 2;
            continue;
        }
        if let Some(rest) = arg.strip_prefix("-j").or_else(|| arg.strip_prefix("--jobs="))
            && let Ok(n) = rest.parse::<usize>()
            && n > 0
        {
            found = Some(n);
        }
        i += 1;
    }
    found
}

#[derive(Default)]
struct BeforeSnapshot {
    full_rmeta: Option<nanorust::sha256::Digest>,
    file_rmeta: Option<nanorust::sha256::Digest>,
    api: Option<([u8; 32], ApiStamp)>,
    rmeta_files: Vec<(String, Vec<u8>)>,
    rlib_rmeta: Vec<(String, Vec<u8>, Option<Vec<u8>>)>,
}

fn snapshot_before_unit(unit: &Unit, target: Option<&Path>) -> BeforeSnapshot {
    let full_rmeta = unit_rmeta_digest(unit);
    let file_rmeta = rmeta_file_digest(unit);
    let api = unit_public_api_digest(unit, target);
    let mut rmeta_files = Vec::new();
    let mut rlib_rmeta = Vec::new();
    if api.is_some() {
        for out in &unit.outputs {
            if out.ends_with(".rmeta") {
                if let Ok(bytes) = fs::read(out) {
                    rmeta_files.push((out.clone(), bytes));
                }
            } else if out.ends_with(".rlib")
                && let Some((rmeta, rmeta_link)) = read_ar_rmeta_members(out)
            {
                rlib_rmeta.push((out.clone(), rmeta, rmeta_link));
            }
        }
    }
    BeforeSnapshot {
        full_rmeta,
        file_rmeta,
        api: if api.is_some() && (!rmeta_files.is_empty() || !rlib_rmeta.is_empty()) {
            api
        } else {
            None
        },
        rmeta_files,
        rlib_rmeta,
    }
}

fn restore_rmeta_snapshot(snap: &BeforeSnapshot) -> bool {
    if snap.rmeta_files.is_empty() && snap.rlib_rmeta.is_empty() {
        return false;
    }
    for (rlib_path, old_rmeta, old_link) in &snap.rlib_rmeta {
        if !graft_ar_rmeta(rlib_path, old_rmeta, old_link.as_deref()) {
            return false;
        }
    }
    for (rmeta_path, bytes) in &snap.rmeta_files {
        if crate::store::write_atomic(Path::new(rmeta_path), bytes, 0o644).is_err() {
            return false;
        }
    }
    true
}

fn unit_crate_name(unit: &Unit) -> Option<&str> {
    let mut i = 1usize;
    while i < unit.argv.len() {
        let arg = unit.argv[i].as_str();
        if arg == "--crate-name" && i + 1 < unit.argv.len() {
            return Some(unit.argv[i + 1].as_str());
        }
        if let Some(name) = arg.strip_prefix("--crate-name=") {
            return Some(name);
        }
        i += 1;
    }
    None
}

fn read_nrapi_digest(unit: &Unit) -> Option<([u8; 32], ApiStamp)> {
    for out in &unit.outputs {
        if !out.ends_with(".rlib") && !out.ends_with(".rmeta") {
            continue;
        }
        let path = Path::new(out).with_extension("nrapi");
        let Ok(bytes) = fs::read(&path) else {
            continue;
        };
        if bytes.len() != 56 || &bytes[..8] != NRAPI_MAGIC {
            continue;
        }
        let digest: [u8; 32] = bytes[8..40].try_into().ok()?;
        let stamp = u128::from_le_bytes(bytes[40..56].try_into().ok()?);
        return Some((digest, ApiStamp::Nrapi(stamp)));
    }
    None
}

fn unit_public_api_digest(unit: &Unit, target: Option<&Path>) -> Option<([u8; 32], ApiStamp)> {
    if let Some(found) = read_nrapi_digest(unit) {
        return Some(found);
    }
    let target = target?;
    let crate_name = unit_crate_name(unit)?;
    let export_dir = target.join(crate::fastpath::EXPORT_DIRECTORY);
    let prefix = format!("{crate_name}-");
    let mut best: Option<(i128, PathBuf)> = None;
    for entry in fs::read_dir(&export_dir).ok()?.flatten() {
        let file_name = entry.file_name();
        let Some(name) = file_name.to_str() else { continue };
        let Some(rest) = name.strip_prefix(&prefix) else { continue };
        let Some(hex) = rest.strip_suffix(".nrx") else { continue };
        if hex.len() != 16 || !hex.bytes().all(|b| b.is_ascii_hexdigit()) {
            continue;
        }
        let Ok(meta) = entry.metadata() else { continue };
        if !meta.is_file() {
            continue;
        }
        let mtime = crate::store::mtime_nanos(&meta);
        if best.as_ref().is_none_or(|(best_mtime, _)| mtime > *best_mtime) {
            best = Some((mtime, entry.path()));
        }
    }
    let (mtime, path) = best?;
    let bytes = fs::read(&path).ok()?;
    let record = nanorust_export::Record::parse(&bytes).ok()?;
    if record.krate() != crate_name {
        return None;
    }
    let digest = record.public_api_digest()?;
    Some((digest, ApiStamp::NrxMtime(mtime)))
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum ArKind {
    Sym32Be,
    Sym64Be,
    BsdSym32Le(usize),
    StrTab,
    Rmeta,
    RmetaLink,
    Other,
}

struct ArMember {
    old_offset: usize,
    hdr: [u8; 60],
    data: Vec<u8>,
    kind: ArKind,
}

fn parse_ar_members(bytes: &[u8]) -> Option<Vec<ArMember>> {
    if bytes.len() < 8
        || &bytes[..8]
            != b"!<arch>
"
    {
        return None;
    }
    let mut pos = 8usize;
    let mut strtab: &[u8] = &[];
    let mut members = Vec::new();
    while pos + 60 <= bytes.len() {
        let mut hdr = [0u8; 60];
        hdr.copy_from_slice(&bytes[pos..pos + 60]);
        if hdr[58] != b'`' || hdr[59] != b'\n' {
            return None;
        }
        let size: usize = std::str::from_utf8(&hdr[48..58]).ok()?.trim().parse().ok()?;
        let data_start = pos + 60;
        let data_end = data_start.checked_add(size)?;
        if data_end > bytes.len() {
            return None;
        }
        let data = &bytes[data_start..data_end];
        let raw_name = &hdr[0..16];
        let kind = if raw_name[0] == b'/' && raw_name[1] == b'/' && raw_name[2] == b' ' {
            strtab = data;
            ArKind::StrTab
        } else if raw_name[0] == b'/' && raw_name[1] == b' ' {
            ArKind::Sym32Be
        } else if raw_name.starts_with(b"/SYM64/") && raw_name[7] == b' ' {
            ArKind::Sym64Be
        } else if raw_name.starts_with(b"#1/") {
            let name_len: usize = std::str::from_utf8(&raw_name[3..]).ok()?.trim().parse().ok()?;
            if name_len > data.len() {
                return None;
            }
            let name_bytes = &data[..name_len];
            let end = name_bytes.iter().position(|&b| b == 0).unwrap_or(name_bytes.len());
            match &name_bytes[..end] {
                b"__.SYMDEF" | b"__.SYMDEF SORTED" => ArKind::BsdSym32Le(name_len),
                b"lib.rmeta" => ArKind::Rmeta,
                b"lib.rmeta-link" => ArKind::RmetaLink,
                _ => ArKind::Other,
            }
        } else if raw_name[0] == b'/' && raw_name[1].is_ascii_digit() {
            let off: usize = std::str::from_utf8(&raw_name[1..]).ok()?.trim().parse().ok()?;
            let tail = strtab.get(off..)?;
            let end = tail.iter().position(|&b| b == b'/' || b == b'\n' || b == 0).unwrap_or(tail.len());
            match &tail[..end] {
                b"lib.rmeta" => ArKind::Rmeta,
                b"lib.rmeta-link" => ArKind::RmetaLink,
                _ => ArKind::Other,
            }
        } else {
            let trimmed = raw_name.iter().position(|&b| b == b'/').unwrap_or(raw_name.len());
            let mut slice = &raw_name[..trimmed];
            while slice.last() == Some(&b' ') {
                slice = &slice[..slice.len() - 1];
            }
            match slice {
                b"__.SYMDEF" | b"__.SYMDEF SORTED" => ArKind::BsdSym32Le(0),
                b"lib.rmeta" => ArKind::Rmeta,
                b"lib.rmeta-link" => ArKind::RmetaLink,
                _ => ArKind::Other,
            }
        };
        members.push(ArMember {
            old_offset: pos,
            hdr,
            data: data.to_vec(),
            kind,
        });
        pos = data_end + (size & 1);
    }
    Some(members)
}

fn read_ar_rmeta_members(path: &str) -> Option<(Vec<u8>, Option<Vec<u8>>)> {
    let bytes = fs::read(path).ok()?;
    let members = parse_ar_members(&bytes)?;
    let mut rmeta = None;
    let mut rmeta_link = None;
    for member in members {
        match member.kind {
            ArKind::Rmeta => rmeta = Some(member.data),
            ArKind::RmetaLink => rmeta_link = Some(member.data),
            _ => {}
        }
    }
    Some((rmeta?, rmeta_link))
}

fn write_ar_size(hdr: &mut [u8; 60], size: usize) -> bool {
    let text = size.to_string();
    if text.len() > 10 {
        return false;
    }
    hdr[48..58].fill(b' ');
    hdr[48..48 + text.len()].copy_from_slice(text.as_bytes());
    true
}

fn graft_ar_rmeta(rlib_path: &str, old_rmeta: &[u8], old_rmeta_link: Option<&[u8]>) -> bool {
    let Ok(bytes) = fs::read(rlib_path) else {
        return false;
    };
    let Some(mut members) = parse_ar_members(&bytes) else {
        return false;
    };
    let mut replaced_rmeta = false;
    for member in &mut members {
        match member.kind {
            ArKind::Rmeta => {
                if !write_ar_size(&mut member.hdr, old_rmeta.len()) {
                    return false;
                }
                member.data = old_rmeta.to_vec();
                replaced_rmeta = true;
            }
            ArKind::RmetaLink => {
                if let Some(link) = old_rmeta_link {
                    if !write_ar_size(&mut member.hdr, link.len()) {
                        return false;
                    }
                    member.data = link.to_vec();
                }
            }
            _ => {}
        }
    }
    if !replaced_rmeta {
        return false;
    }
    let mut new_offsets: BTreeMap<usize, usize> = BTreeMap::new();
    let mut pos = 8usize;
    for member in &members {
        new_offsets.insert(member.old_offset, pos);
        pos = pos.saturating_add(60 + member.data.len() + (member.data.len() & 1));
    }
    for member in &mut members {
        match member.kind {
            ArKind::Sym32Be => {
                if member.data.len() < 4 {
                    return false;
                }
                let count = u32::from_be_bytes([member.data[0], member.data[1], member.data[2], member.data[3]]) as usize;
                let end = match count.checked_mul(4).and_then(|n| n.checked_add(4)) {
                    Some(end) if end <= member.data.len() => end,
                    _ => return false,
                };
                for chunk in member.data[4..end].as_chunks_mut::<4>().0 {
                    let old_off = u32::from_be_bytes(*chunk) as usize;
                    let Some(&new_off) = new_offsets.get(&old_off) else {
                        return false;
                    };
                    let Ok(new_u32) = u32::try_from(new_off) else {
                        return false;
                    };
                    *chunk = new_u32.to_be_bytes();
                }
            }
            ArKind::Sym64Be => {
                if member.data.len() < 8 {
                    return false;
                }
                let count = u64::from_be_bytes(member.data[0..8].try_into().expect("8 bytes")) as usize;
                let end = match count.checked_mul(8).and_then(|n| n.checked_add(8)) {
                    Some(end) if end <= member.data.len() => end,
                    _ => return false,
                };
                for chunk in member.data[8..end].as_chunks_mut::<8>().0 {
                    let old_off = u64::from_be_bytes(*chunk) as usize;
                    let Some(&new_off) = new_offsets.get(&old_off) else {
                        return false;
                    };
                    *chunk = (new_off as u64).to_be_bytes();
                }
            }
            ArKind::BsdSym32Le(prefix) => {
                if member.data.len() < prefix + 4 {
                    return false;
                }
                let ran_bytes = u32::from_le_bytes(member.data[prefix..prefix + 4].try_into().expect("4 bytes")) as usize;
                if !ran_bytes.is_multiple_of(8) || prefix + 4 + ran_bytes > member.data.len() {
                    return false;
                }
                for entry in member.data[prefix + 4..prefix + 4 + ran_bytes].as_chunks_mut::<8>().0 {
                    let old_off = u32::from_le_bytes(entry[4..8].try_into().expect("4 bytes")) as usize;
                    let Some(&new_off) = new_offsets.get(&old_off) else {
                        return false;
                    };
                    let Ok(new_u32) = u32::try_from(new_off) else {
                        return false;
                    };
                    entry[4..8].copy_from_slice(&new_u32.to_le_bytes());
                }
            }
            _ => {}
        }
    }
    let mut out = Vec::with_capacity(pos);
    out.extend_from_slice(
        b"!<arch>
",
    );
    for member in &members {
        out.extend_from_slice(&member.hdr);
        out.extend_from_slice(&member.data);
        if (member.data.len() & 1) != 0 {
            out.push(b'\n');
        }
    }
    crate::store::write_atomic(Path::new(rlib_path), &out, 0o644).is_ok()
}

fn update_journals(plan: &Plan, units: &Units, dirty: &BTreeSet<usize>, changes: &[String], target: Option<&Path>) {
    let bytes = fs::read(&plan.path).unwrap_or_default();
    let Some((bytes, env)) = crate::noop::check_env(&bytes) else {
        return;
    };
    let mut dep_paths: BTreeSet<String> = BTreeSet::new();
    let mut refresh_paths: BTreeSet<String> = changes.iter().cloned().collect();
    for index in dirty {
        let unit = &units.units[*index];
        for out in &unit.outputs {
            refresh_paths.insert(out.clone());
        }
        for (src, dst) in &unit.uplifts {
            refresh_paths.insert(src.clone());
            refresh_paths.insert(dst.clone());
        }
        let Some(dep_info) = unit.dep_info() else {
            crate::noop::forget(plan);
            return;
        };
        refresh_paths.insert(dep_info.to_string());
        let Some(parsed) = fs::read_to_string(dep_info)
            .ok()
            .and_then(|text| nanorust::depinfo::parse(&text).ok())
        else {
            crate::noop::forget(plan);
            return;
        };
        if parsed
            .env
            .iter()
            .any(|(name, _)| crate::noop::volatile(name) && !env.split_terminator('\0').any(|tracked| tracked == name))
        {
            crate::noop::forget(plan);
            return;
        }
        for file in &parsed.files {
            let resolved = resolve(file, &unit.cwd);
            if target.is_some_and(|t| Path::new(&resolved).starts_with(t)) {
                refresh_paths.insert(resolved.clone());
            }
            dep_paths.insert(resolved);
        }
    }
    let mut patched_in_place = false;
    if let Some(view) = View::open(bytes)
        && view.len() >= 128
    {
        let mut dep_hits = 0usize;
        let mut updates: Vec<(usize, Stamp)> = Vec::new();
        for index in 0..view.len() {
            let Ok(path_str) = std::str::from_utf8(view.path(index)) else {
                continue;
            };
            if dep_paths.contains(path_str) {
                dep_hits += 1;
            }
            if refresh_paths.contains(path_str) {
                let mut current = stamp(Path::new(path_str));
                if current != Stamp::ABSENT && target.is_some_and(|t| Path::new(path_str).starts_with(t)) {
                    current.ctime = journal::CTIME_ANY;
                }
                updates.push((index, current));
            }
        }
        if dep_hits == dep_paths.len() && crate::noop::patch_stamps_in_place(&plan.path, view.len(), &updates) {
            patched_in_place = true;
        }
    }
    if !patched_in_place {
        let mut paths: BTreeSet<String> = BTreeSet::new();
        if let Some(view) = View::open(bytes) {
            for index in 0..view.len() {
                paths.insert(String::from_utf8_lossy(view.path(index)).into_owned());
            }
        }
        paths.extend(dep_paths);
        let path_list: Vec<String> = paths.into_iter().collect();
        let entries: Vec<(String, Stamp)> = if path_list.len() < 256 {
            path_list
                .into_iter()
                .map(|path| {
                    let mut current = stamp(Path::new(&path));
                    if current != Stamp::ABSENT && target.is_some_and(|target| Path::new(&path).starts_with(target)) {
                        current.ctime = journal::CTIME_ANY;
                    }
                    (path, current)
                })
                .collect()
        } else {
            let count = path_list.len();
            let threads = crate::noop::max_workers().min(count.div_ceil(128)).max(1);
            let chunk = count.div_ceil(threads);
            let stamps: Vec<Stamp> = std::thread::scope(|scope| {
                let mut handles = Vec::with_capacity(threads);
                for part in 0..threads {
                    let start = part * chunk;
                    let end = ((part + 1) * chunk).min(count);
                    let slice = &path_list[start..end];
                    handles.push(scope.spawn(move || {
                        slice
                            .iter()
                            .map(|path| {
                                let mut current = stamp(Path::new(path));
                                if current != Stamp::ABSENT && target.is_some_and(|target| Path::new(path).starts_with(target)) {
                                    current.ctime = journal::CTIME_ANY;
                                }
                                current
                            })
                            .collect::<Vec<Stamp>>()
                    }));
                }
                let mut merged = Vec::with_capacity(count);
                for h in handles {
                    merged.extend(h.join().unwrap_or_default());
                }
                merged
            });
            path_list.into_iter().zip(stamps).collect()
        };
        let mut updated = journal::encode(&plan.environment, &entries);
        crate::noop::append_env(&mut updated, env);
        let _ = crate::store::write_atomic(&plan.path, &updated, 0o644);
    }
    let neutral_file = crate::noop::neutral_path(plan);
    if let Ok(existing_bytes) = fs::read(&neutral_file)
        && let Some(mut digests) = crate::neutral::decode_journal(&existing_bytes)
        && let Some(ws_path) = plan
            .worktree()
            .map(|(ws, _, _)| ws.clone())
            .or_else(|| std::env::current_dir().ok().and_then(|cwd| crate::worktree::workspace_root(&cwd)))
        && let Some(ws_str) = ws_path.to_str()
    {
        let mut dirty_crates = Vec::new();
        for index in dirty {
            let unit = &units.units[*index];
            if let Ok(parsed) = nanorust::invocation::parse(&unit.argv[1..]) {
                let source = resolve(&parsed.source, &unit.cwd);
                let edition = crate::neutral::edition_of(&parsed.args);
                dirty_crates.push((source, edition));
            }
        }
        let Some((updated, included)) = crate::neutral::collect_workspace_digests(&dirty_crates, ws_str, &[], &BTreeSet::new()) else {
            let _ = fs::remove_file(neutral_file);
            return;
        };
        for path in &included {
            digests.remove(path);
        }
        for (path, digest) in updated {
            if digests.contains_key(&path) {
                digests.insert(path, digest);
            }
        }
        for path in changes {
            let normalized = nanorust_syntax::crate_table::normalize(path);
            if !Path::new(&normalized).is_file() {
                digests.remove(&normalized);
            }
        }
        let _ = crate::store::write_atomic(&neutral_file, &crate::neutral::encode_journal(&digests), 0o644);
    }
}

const CHECK_UNITS_MAX: usize = 4096;

pub fn companion_build_newer(plan: &Plan) -> bool {
    let check_mtime = modified(&plan.path);
    plan.companion_build_plans()
        .iter()
        .any(|build_plan| build_plan.path.is_file() && modified(&build_plan.path) > check_mtime)
}

enum CheckUnitRole {
    BuildScript,
    HostDep,
    ProcMacro {
        dst_lib: PathBuf,
    },
    CheckTarget {
        invocation: Box<nanorust::invocation::Invocation>,
        check_out_dir: PathBuf,
        check_rmeta: PathBuf,
        check_dep: PathBuf,
        build_rmeta: Option<String>,
        build_dep: Option<String>,
    },
}

struct VerifiedCheckUnit {
    crate_name: String,
    backend_name: &'static str,
    unit_id: Option<String>,
    elapsed_ms: u128,
    stdout: Vec<u8>,
    stderr: Vec<u8>,
}

fn rewrite_unit_for_check(
    unit: &Unit,
    check_out_dir: &Path,
    check_deps: &Path,
    check_inc: &Path,
    extern_remap: &BTreeMap<String, String>,
    replaced_dep_dirs: &BTreeSet<String>,
    outputs: Vec<String>,
) -> Unit {
    let mut new_argv: Vec<String> = Vec::with_capacity(unit.argv.len() + 2);
    if let Some(rustc) = unit.argv.first() {
        new_argv.push(rustc.clone());
    }
    let check_out_str = check_out_dir.to_string_lossy().into_owned();
    let check_deps_str = check_deps.to_string_lossy().into_owned();
    let check_inc_str = check_inc.to_string_lossy().into_owned();
    let mut seen_externs: BTreeSet<(String, String)> = BTreeSet::new();
    let mut added_dep_dir = false;
    let mut i = 1usize;
    while i < unit.argv.len() {
        let arg = unit.argv[i].as_str();
        if arg == "--emit" && i + 1 < unit.argv.len() {
            new_argv.push("--emit=dep-info,metadata".to_string());
            i += 2;
            continue;
        }
        if arg.starts_with("--emit=") {
            new_argv.push("--emit=dep-info,metadata".to_string());
            i += 1;
            continue;
        }
        if arg == "--out-dir" && i + 1 < unit.argv.len() {
            new_argv.push("--out-dir".to_string());
            new_argv.push(check_out_str.clone());
            i += 2;
            continue;
        }
        if arg.starts_with("--out-dir=") {
            new_argv.push(format!("--out-dir={check_out_str}"));
            i += 1;
            continue;
        }
        if arg == "-Z" && i + 1 < unit.argv.len() && unit.argv[i + 1].starts_with("embed-metadata") {
            i += 2;
            continue;
        }
        if arg.starts_with("-Zembed-metadata") {
            i += 1;
            continue;
        }
        if arg == "-C" && i + 1 < unit.argv.len() && unit.argv[i + 1].starts_with("incremental=") {
            new_argv.push("-C".to_string());
            new_argv.push(format!("incremental={check_inc_str}"));
            i += 2;
            continue;
        }
        if arg.starts_with("-Cincremental=") {
            new_argv.push(format!("-Cincremental={check_inc_str}"));
            i += 1;
            continue;
        }
        if arg == "-L" && i + 1 < unit.argv.len() {
            if let Some(dir) = unit.argv[i + 1].strip_prefix("dependency=") {
                let abs = resolve(dir, &unit.cwd);
                if replaced_dep_dirs.contains(&abs) {
                    if !added_dep_dir {
                        new_argv.push("-L".to_string());
                        new_argv.push(format!("dependency={check_deps_str}"));
                        added_dep_dir = true;
                    }
                    i += 2;
                    continue;
                }
            }
            new_argv.push(unit.argv[i].clone());
            new_argv.push(unit.argv[i + 1].clone());
            i += 2;
            continue;
        }
        if let Some(dir) = arg.strip_prefix("-Ldependency=") {
            let abs = resolve(dir, &unit.cwd);
            if replaced_dep_dirs.contains(&abs) {
                if !added_dep_dir {
                    new_argv.push("-L".to_string());
                    new_argv.push(format!("dependency={check_deps_str}"));
                    added_dep_dir = true;
                }
                i += 1;
                continue;
            }
        }
        if arg == "--extern" && i + 1 < unit.argv.len() {
            let spec = unit.argv[i + 1].as_str();
            let (mods, rest) = spec
                .split_once(':')
                .filter(|(m, _)| !m.contains('='))
                .map_or(("", spec), |(m, r)| (m, r));
            if let Some((name, path)) = rest.split_once('=') {
                let abs = resolve(path, &unit.cwd);
                if let Some(mapped) = extern_remap.get(&abs) {
                    if seen_externs.insert((mods.to_string(), name.to_string())) {
                        new_argv.push("--extern".to_string());
                        if mods.is_empty() {
                            new_argv.push(format!("{name}={mapped}"));
                        } else {
                            new_argv.push(format!("{mods}:{name}={mapped}"));
                        }
                    }
                    i += 2;
                    continue;
                }
            }
            new_argv.push(unit.argv[i].clone());
            new_argv.push(unit.argv[i + 1].clone());
            i += 2;
            continue;
        }
        if let Some(spec) = arg.strip_prefix("--extern=") {
            let (mods, rest) = spec
                .split_once(':')
                .filter(|(m, _)| !m.contains('='))
                .map_or(("", spec), |(m, r)| (m, r));
            if let Some((name, path)) = rest.split_once('=') {
                let abs = resolve(path, &unit.cwd);
                if let Some(mapped) = extern_remap.get(&abs) {
                    if seen_externs.insert((mods.to_string(), name.to_string())) {
                        if mods.is_empty() {
                            new_argv.push(format!("--extern={name}={mapped}"));
                        } else {
                            new_argv.push(format!("--extern={mods}:{name}={mapped}"));
                        }
                    }
                    i += 1;
                    continue;
                }
            }
        }
        new_argv.push(unit.argv[i].clone());
        i += 1;
    }
    if !added_dep_dir {
        new_argv.push("-L".to_string());
        new_argv.push(format!("dependency={check_deps_str}"));
    }
    Unit {
        cwd: unit.cwd.clone(),
        argv: new_argv,
        env: unit.env.clone(),
        outputs,
        uplifts: Vec::new(),
    }
}

struct PrecomputedNeutral<'a> {
    inner: &'a dyn nanorust::derive::Facts,
    digests: &'a BTreeMap<String, nanorust::sha256::Digest>,
}

impl nanorust::derive::Facts for PrecomputedNeutral<'_> {
    fn variables(&self) -> Vec<(String, String)> {
        self.inner.variables()
    }

    fn variable(&self, name: &str) -> Option<String> {
        self.inner.variable(name)
    }

    fn digest(&self, path: &str) -> Result<nanorust::sha256::Digest, String> {
        let normalized = nanorust_syntax::crate_table::normalize(path);
        if let Some(&digest) = self.digests.get(&normalized) {
            return Ok(digest);
        }
        self.inner.digest(path)
    }

    fn kind(&self, path: &str) -> nanorust::derive::Kind {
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

    fn identity(&self, digest: &nanorust::sha256::Digest) -> nanorust::sha256::Digest {
        self.inner.identity(digest)
    }

    fn rlib_rmeta_digest(&self, path: &str) -> Option<nanorust::sha256::Digest> {
        self.inner.rlib_rmeta_digest(path)
    }
}

#[allow(clippy::too_many_arguments)]
fn verify_and_materialize_check_unit(
    store: &crate::store::Store,
    toolchain: &crate::toolchain::Toolchain,
    unit: &Unit,
    invocation: &nanorust::invocation::Invocation,
    base_env: &BTreeMap<String, String>,
    cached_backend: Option<(&str, nanorust::sha256::Digest)>,
    precomputed_neutral: Option<&BTreeMap<String, nanorust::sha256::Digest>>,
    check_out_dir: &Path,
    check_rmeta: &Path,
    check_dep: &Path,
    build_rmeta: Option<&str>,
) -> Result<VerifiedCheckUnit, String> {
    use nanorust::derive::{self, Facts};
    let unit_clock = Instant::now();
    let roots = crate::wrapper::discover_roots_with_env(invocation, toolchain, &unit.cwd, base_env, &unit.env)?;
    let machine = crate::wrapper::EnvMachine::for_roots(store, &roots, base_env, &unit.env, cached_backend);
    let check_key = derive::check_reuse_key(invocation, &roots, &unit.cwd, &toolchain.version, &machine)?;
    let index_text = fs::read_to_string(crate::wrapper::check_index_path(store, &check_key))
        .map_err(|_| format!("no check index for {}", invocation.crate_name))?;
    let entry = nanorust::key::CheckIndexEntry::decode(&index_text).map_err(|error| format!("check index: {error:?}"))?;
    let manifest_path = store.layout.manifest(&entry.pre_key, &entry.manifest);
    let manifest = store.read_manifest(&manifest_path).map_err(|error| error.to_string())?;
    if manifest.digest() != entry.manifest {
        return Err(format!("check manifest digest mismatch for {}", invocation.crate_name));
    }
    let matched = if let Some(digests) = precomputed_neutral
        && !digests.is_empty()
        && derive::matches(&manifest, &roots, &unit.cwd, &PrecomputedNeutral { inner: &machine, digests })
    {
        true
    } else if derive::matches(&manifest, &roots, &unit.cwd, &machine) {
        true
    } else {
        let root_file = nanorust_syntax::crate_table::normalize(&derive::absolute(&unit.cwd, &invocation.source));
        let neutral = match roots.get(nanorust::roots::Root::Ws) {
            Some(ws) if derive::under(&root_file, ws) => {
                crate::neutral::analyze(&root_file, crate::neutral::edition_of(&invocation.args), ws).eligible
            }
            _ => BTreeSet::new(),
        };
        if neutral.is_empty() {
            false
        } else {
            let facts = crate::neutral::Neutral::new(&machine, &neutral);
            derive::matches(&manifest, &roots, &unit.cwd, &facts)
        }
    };
    if !matched {
        return Err(format!("check manifest stale for {}", invocation.crate_name));
    }
    let Some(action) = store.read_action(&entry.action_key).map_err(|error| error.to_string())? else {
        return Err(format!("check action missing for {}", invocation.crate_name));
    };
    let stored_rmeta = action.outputs.iter().find(|output| output.name.ends_with(".rmeta"));
    let bin_mode = stored_rmeta.is_none();
    if let Some(stored) = stored_rmeta {
        if !store.has_blob(&stored.digest) {
            return Err(format!("rmeta blob {} missing", stored.digest));
        }
    } else if !crate::wrapper::is_pure_bin(invocation) || action.outputs.is_empty() {
        return Err(format!("action lacks rmeta for {}", invocation.crate_name));
    }
    let Some(dep_digest) = &action.dep_info else {
        return Err(format!("action lacks dep-info for {}", invocation.crate_name));
    };
    if !store.has_blob(dep_digest) {
        return Err(format!("dep-info blob {dep_digest} missing"));
    }
    fs::create_dir_all(check_out_dir).map_err(|error| format!("{}: {error}", check_out_dir.display()))?;
    if let Some(stored) = stored_rmeta {
        let linked = build_rmeta
            .filter(|src| Path::new(src).is_file() && machine.digest(src).ok() == Some(stored.digest))
            .is_some_and(|src| {
                let _ = fs::remove_file(check_rmeta);
                fs::hard_link(src, check_rmeta).is_ok()
            });
        if !linked {
            store
                .restore_blob_for_ws(
                    &stored.digest,
                    stored.bytes,
                    check_rmeta,
                    stored.executable,
                    roots.get(nanorust::roots::Root::Ws),
                )
                .map_err(|error| error.to_string())?;
        }
    } else {
        crate::store::write_atomic(check_rmeta, b"", 0o644).map_err(|error| error.to_string())?;
    }
    let build_out_dir = roots
        .expand(&entry.build_out_dir)
        .map_err(|root| format!("check-index out-dir names {root}"))?;
    let check_out_str = check_out_dir.to_string_lossy().into_owned();
    let check_stem = invocation.stem();
    let check_rmeta_name = format!("lib{check_stem}.rmeta");
    let raw_dep = String::from_utf8(store.read_blob(dep_digest).map_err(|error| error.to_string())?)
        .map_err(|_| "dep-info is not UTF-8".to_string())?;
    let expanded_dep = roots.expand(&raw_dep).map_err(|root| format!("dep-info names {root}"))?;
    let rewritten_dep = crate::wrapper::rewrite_check_dep_info(
        &expanded_dep,
        &build_out_dir,
        &check_out_str,
        &entry.build_stem,
        &check_stem,
        &check_rmeta_name,
        bin_mode,
    );
    crate::store::write_atomic(check_dep, rewritten_dep.as_bytes(), 0o644).map_err(|error| error.to_string())?;
    let build_dep_path = format!("{build_out_dir}/{}.d", entry.build_stem);
    let check_dep_path = format!("{check_out_str}/{check_stem}.d");
    let build_rmeta_path = format!("{build_out_dir}/lib{}.rmeta", entry.build_stem);
    let check_rmeta_path = format!("{check_out_str}/{check_rmeta_name}");
    let raw_stdout = std::str::from_utf8(&action.stdout).map_err(|_| "stored stdout is not UTF-8".to_string())?;
    let expanded_stdout = roots.expand(raw_stdout).map_err(|root| format!("stdout names {root}"))?;
    let stdout = expanded_stdout
        .replace(&build_dep_path, &check_dep_path)
        .replace(&build_rmeta_path, &check_rmeta_path)
        .into_bytes();
    let raw_stderr = std::str::from_utf8(&action.stderr).map_err(|_| "stored stderr is not UTF-8".to_string())?;
    let expanded_stderr = roots.expand(raw_stderr).map_err(|root| format!("stderr names {root}"))?;
    let stderr = crate::wrapper::rewrite_check_stderr(
        &expanded_stderr,
        &build_out_dir,
        &check_out_str,
        &entry.build_stem,
        &check_stem,
        &check_rmeta_name,
        bin_mode,
    )
    .into_bytes();
    store.touch_action(&entry.action_key);
    Ok(VerifiedCheckUnit {
        crate_name: invocation.crate_name.clone(),
        backend_name: action.backend.name(),
        unit_id: crate::wrapper::unit_id(invocation),
        elapsed_ms: unit_clock.elapsed().as_millis(),
        stdout,
        stderr,
    })
}

pub fn check_from_build(plan: &Plan) -> Outcome {
    if !plan.is_check() {
        return Outcome::Cargo("not a check plan".to_string());
    }
    let clock = Instant::now();
    let mut candidates: Vec<(i128, Plan)> = plan
        .companion_build_plans()
        .into_iter()
        .filter(|bp| bp.path.is_file() && units_path(bp).is_file())
        .map(|bp| (modified(&bp.path), bp))
        .collect();
    candidates.sort_by_key(|(ts, _)| std::cmp::Reverse(*ts));
    let Some((_, build_plan)) = candidates.into_iter().next() else {
        return Outcome::Cargo("no companion build record".to_string());
    };
    let build_stale = match crate::noop::fresh_with_hint(&build_plan) {
        Ok(_) => None,
        Err(info) => {
            if info.changed_rs.is_some() && !units_path(plan).is_file() {
                Some(info)
            } else {
                return Outcome::Cargo("companion build journal stale".to_string());
            }
        }
    };
    let build_u_path = units_path(&build_plan);
    let Ok(unit_bytes) = fs::read(&build_u_path) else {
        return Outcome::Cargo("companion unit record unreadable".to_string());
    };
    let Some(build_units) = decode_bytes(&unit_bytes) else {
        return Outcome::Cargo("companion unit record corrupt".to_string());
    };
    if build_units.units.is_empty() || build_units.units.len() > CHECK_UNITS_MAX {
        return Outcome::Cargo("companion unit count out of bounds".to_string());
    }
    let config = crate::config::Config::from_env();
    let Some(store_root) = &config.store else {
        return Outcome::Cargo("no store configured".to_string());
    };
    let Ok(store) = crate::store::Store::open_existing(store_root) else {
        return Outcome::Cargo("store unavailable".to_string());
    };
    let Some(rustc_path) = build_units
        .driver_env
        .iter()
        .find(|(name, _)| name == "RUSTC")
        .map(|(_, value)| value.as_str())
        .or_else(|| build_units.units.first().and_then(|u| u.argv.first().map(String::as_str)))
    else {
        return Outcome::Cargo("no rustc recorded".to_string());
    };
    let Ok(toolchain) = crate::toolchain::identify(&config.home, Path::new(rustc_path)) else {
        return Outcome::Cargo("toolchain unavailable".to_string());
    };
    let Some(target) = infer_target_dir(&build_units) else {
        return Outcome::Cargo("target directory unknown".to_string());
    };
    let check_root = target.join("nanorust-check").join(plan.key_prefix());
    let check_deps = check_root.join("deps");
    let check_inc = check_root.join("incremental");
    if fs::create_dir_all(&check_deps).is_err() {
        return Outcome::Cargo("cannot create check deps directory".to_string());
    }

    let mut parsed_invocations: Vec<Option<nanorust::invocation::Invocation>> = Vec::with_capacity(build_units.units.len());
    for unit in &build_units.units {
        if unit.build_script() {
            if unit.dep_info().is_none() {
                return Outcome::Cargo("build script lacks dep-info".to_string());
            }
            parsed_invocations.push(None);
            continue;
        }
        if unit.argv.len() < 2 {
            return Outcome::Cargo("unit argv too short".to_string());
        }
        let Ok(invocation) = nanorust::invocation::parse(&unit.argv[1..]) else {
            return Outcome::Cargo("unit invocation unparsable".to_string());
        };
        if invocation.uncacheable.is_some() || nanorust::policy::untracked_proc_macro(&invocation).is_some() {
            return Outcome::Cargo("unit not cacheable".to_string());
        }
        parsed_invocations.push(Some(invocation));
    }

    let mut producer: std::collections::HashMap<String, usize> = std::collections::HashMap::new();
    for (idx, unit) in build_units.units.iter().enumerate() {
        for out in &unit.outputs {
            producer.insert(out.clone(), idx);
            producer.insert(resolve(out, &unit.cwd), idx);
        }
    }
    let mut dependents: Vec<Vec<usize>> = vec![Vec::new(); build_units.units.len()];
    for (idx, unit) in build_units.units.iter().enumerate() {
        for ext in unit.externs() {
            if let Some(&dep) = producer.get(ext).or_else(|| producer.get(&resolve(ext, &unit.cwd))) {
                dependents[dep].push(idx);
            }
        }
    }
    let ws_norm = plan
        .worktree()
        .map(|(ws, _, _)| nanorust_syntax::crate_table::normalize(&ws.to_string_lossy()));
    let mut host_set: Vec<bool> = build_units
        .units
        .iter()
        .enumerate()
        .map(|(idx, unit)| {
            unit.build_script()
                || parsed_invocations[idx]
                    .as_ref()
                    .is_some_and(nanorust::invocation::Invocation::is_proc_macro)
        })
        .collect();
    let mut is_host_dep: Vec<bool> = vec![false; build_units.units.len()];
    loop {
        let mut progressed = false;
        for (idx, unit) in build_units.units.iter().enumerate() {
            if host_set[idx] || dependents[idx].is_empty() {
                continue;
            }
            if !dependents[idx].iter().all(|&dep| host_set[dep]) {
                continue;
            }
            let Some(inv) = parsed_invocations[idx].as_ref() else {
                continue;
            };
            let source_abs = nanorust_syntax::crate_table::normalize(&nanorust::derive::absolute(&unit.cwd, &inv.source));
            let in_ws = ws_norm.as_deref().is_some_and(|ws| nanorust::derive::under(&source_abs, ws));
            if !in_ws {
                host_set[idx] = true;
                is_host_dep[idx] = true;
                progressed = true;
            }
        }
        if !progressed {
            break;
        }
    }

    let mut roles: Vec<CheckUnitRole> = Vec::with_capacity(build_units.units.len());
    let mut extern_remap: BTreeMap<String, String> = BTreeMap::new();
    let mut replaced_dep_dirs: BTreeSet<String> = BTreeSet::new();
    let mut used_lib_stems: BTreeSet<String> = BTreeSet::new();
    let mut build_only_outputs: BTreeSet<String> = BTreeSet::new();
    let mut proc_macro_pairs: Vec<(String, PathBuf)> = Vec::new();
    let mut check_indices: Vec<usize> = Vec::new();

    for (index, (unit, inv_opt)) in build_units.units.iter().zip(parsed_invocations).enumerate() {
        let Some(invocation) = inv_opt else {
            roles.push(CheckUnitRole::BuildScript);
            continue;
        };
        if is_host_dep[index] {
            roles.push(CheckUnitRole::HostDep);
            continue;
        }
        let old_out_dir = nanorust::derive::absolute(&unit.cwd, &invocation.out_dir);
        if invocation.is_proc_macro() {
            let Some(src_lib) = unit
                .outputs
                .iter()
                .find(|out| out.ends_with(".so") || out.ends_with(".dylib"))
                .cloned()
            else {
                return Outcome::Cargo("proc-macro lacks shared library".to_string());
            };
            let Some(fname) = Path::new(&src_lib).file_name().and_then(|n| n.to_str()) else {
                return Outcome::Cargo("proc-macro filename invalid".to_string());
            };
            let dst_lib = check_deps.join(fname);
            replaced_dep_dirs.insert(old_out_dir);
            extern_remap.insert(resolve(&src_lib, &unit.cwd), dst_lib.to_string_lossy().into_owned());
            proc_macro_pairs.push((src_lib.clone(), dst_lib.clone()));
            roles.push(CheckUnitRole::ProcMacro { dst_lib });
            continue;
        }
        if !crate::wrapper::check_index_eligible(&invocation) {
            return Outcome::Cargo("unit not check-index eligible".to_string());
        }
        let supported_types = !invocation.crate_types.is_empty()
            && invocation.crate_types.iter().all(|kind| {
                matches!(
                    kind,
                    nanorust::invocation::CrateType::Lib
                        | nanorust::invocation::CrateType::Rlib
                        | nanorust::invocation::CrateType::Bin
                        | nanorust::invocation::CrateType::Cdylib
                        | nanorust::invocation::CrateType::Dylib
                        | nanorust::invocation::CrateType::Staticlib
                )
            });
        if !supported_types {
            return Outcome::Cargo("unsupported crate-type for direct check".to_string());
        }
        let stem = invocation.stem();
        let is_bin = crate::wrapper::is_pure_bin(&invocation);
        let check_out_dir = if is_bin {
            check_root.join("bins").join(format!("u{index}"))
        } else if used_lib_stems.insert(stem.clone()) {
            check_deps.clone()
        } else {
            return Outcome::Cargo("duplicate library stem".to_string());
        };
        let check_rmeta = check_out_dir.join(format!("lib{stem}.rmeta"));
        let check_dep = check_out_dir.join(format!("{stem}.d"));
        let check_rmeta_str = check_rmeta.to_string_lossy().into_owned();
        replaced_dep_dirs.insert(old_out_dir);
        for out in &unit.outputs {
            build_only_outputs.insert(out.clone());
            if out.ends_with(".rlib") || out.ends_with(".rmeta") {
                extern_remap.insert(resolve(out, &unit.cwd), check_rmeta_str.clone());
            }
        }
        for (_, to) in &unit.uplifts {
            build_only_outputs.insert(to.clone());
        }
        let build_rmeta = unit.outputs.iter().find(|out| out.ends_with(".rmeta")).cloned();
        let build_dep = unit.dep_info().cloned();
        check_indices.push(index);
        roles.push(CheckUnitRole::CheckTarget {
            invocation: Box::new(invocation),
            check_out_dir,
            check_rmeta,
            check_dep,
            build_rmeta,
            build_dep,
        });
    }

    if check_indices.is_empty() {
        return Outcome::Cargo("no check target units".to_string());
    }

    let mut dirty_set: BTreeSet<usize> = BTreeSet::new();
    if let Some(info) = &build_stale {
        let Some(rs_list) = &info.changed_rs else {
            return Outcome::Cargo("non-source change".to_string());
        };
        let changes: Vec<String> = rs_list.iter().map(|(_, path, _, _)| path.clone()).collect();
        let Some(readers) = lookup_index(&build_u_path, &changes, true) else {
            return Outcome::Cargo("no companion unit index".to_string());
        };
        for path in &changes {
            match readers.get(path) {
                Some(list) => dirty_set.extend(list.iter().copied()),
                None => return Outcome::Cargo(format!("{path} is not a source of any unit")),
            }
        }
        let mut queue: Vec<usize> = dirty_set.iter().copied().collect();
        while let Some(node) = queue.pop() {
            for &next in &dependents[node] {
                if dirty_set.insert(next) {
                    queue.push(next);
                }
            }
        }
        for &idx in &dirty_set {
            if !matches!(roles[idx], CheckUnitRole::CheckTarget { .. }) {
                return Outcome::Cargo("dirty build script or proc-macro".to_string());
            }
        }
    }

    for (src_lib, dst_lib) in &proc_macro_pairs {
        let _ = fs::remove_file(dst_lib);
        if fs::hard_link(src_lib, dst_lib).is_err() && fs::copy(src_lib, dst_lib).is_err() {
            return Outcome::Cargo(format!("cannot place proc-macro {}", dst_lib.display()));
        }
    }

    let mut base_env: BTreeMap<String, String> = std::env::vars().collect();
    for (k, v) in &build_units.driver_env {
        if !DROPPED.contains(&k.as_str()) {
            base_env.insert(k.clone(), v.clone());
        }
    }

    let cached_backend_owned: Option<(String, nanorust::sha256::Digest)> = config.backend.as_deref().and_then(|path| {
        let text = path.to_str()?.to_string();
        let digest = store.file_digest(path).ok()?;
        Some((text, digest))
    });
    let cached_backend = cached_backend_owned.as_ref().map(|(p, d)| (p.as_str(), *d));
    let precomputed_neutral_owned: Option<BTreeMap<String, nanorust::sha256::Digest>> =
        if build_stale.is_none() && crate::neutral::enabled() {
            fs::read(crate::noop::neutral_path(&build_plan))
                .ok()
                .and_then(|bytes| crate::neutral::decode_journal(&bytes))
        } else {
            None
        };
    let precomputed_neutral = precomputed_neutral_owned.as_ref();
    let clean_targets: Vec<usize> = check_indices.iter().copied().filter(|idx| !dirty_set.contains(idx)).collect();
    let mut verified: Vec<Option<Result<VerifiedCheckUnit, String>>> = (0..build_units.units.len()).map(|_| None).collect();
    let aborted = std::sync::atomic::AtomicBool::new(false);
    let next_slot = std::sync::atomic::AtomicUsize::new(0);
    let threads = crate::noop::max_workers().min(clean_targets.len()).max(1);
    let worker_results: Vec<Vec<(usize, Result<VerifiedCheckUnit, String>)>> = std::thread::scope(|scope| {
        let mut handles = Vec::with_capacity(threads);
        for _ in 0..threads {
            let (store_ref, tc_ref, units_ref, roles_ref, base_env_ref, targets_ref, next_ref, abort_ref) = (
                &store,
                &toolchain,
                &build_units.units,
                &roles,
                &base_env,
                &clean_targets,
                &next_slot,
                &aborted,
            );
            handles.push(scope.spawn(move || {
                let mut local = Vec::new();
                loop {
                    if abort_ref.load(std::sync::atomic::Ordering::Relaxed) {
                        return local;
                    }
                    let pos = next_ref.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                    let Some(&unit_idx) = targets_ref.get(pos) else {
                        return local;
                    };
                    if let CheckUnitRole::CheckTarget {
                        invocation,
                        check_out_dir,
                        check_rmeta,
                        check_dep,
                        build_rmeta,
                        ..
                    } = &roles_ref[unit_idx]
                    {
                        let res = verify_and_materialize_check_unit(
                            store_ref,
                            tc_ref,
                            &units_ref[unit_idx],
                            invocation,
                            base_env_ref,
                            cached_backend,
                            precomputed_neutral,
                            check_out_dir,
                            check_rmeta,
                            check_dep,
                            build_rmeta.as_deref(),
                        );
                        if res.is_err() {
                            abort_ref.store(true, std::sync::atomic::Ordering::Relaxed);
                        }
                        local.push((unit_idx, res));
                    }
                }
            }));
        }
        handles.into_iter().map(|h| h.join().unwrap_or_default()).collect()
    });
    for part in worker_results {
        for (unit_idx, res) in part {
            verified[unit_idx] = Some(res);
        }
    }
    for &unit_idx in &clean_targets {
        match verified[unit_idx].as_ref() {
            Some(Ok(_)) => {}
            Some(Err(reason)) => return Outcome::Cargo(reason.clone()),
            None => return Outcome::Cargo("check verification aborted".to_string()),
        }
    }

    for &unit_idx in &dirty_set {
        if let CheckUnitRole::CheckTarget {
            check_out_dir,
            check_dep,
            build_dep,
            ..
        } = &roles[unit_idx]
        {
            if fs::create_dir_all(check_out_dir).is_err() {
                return Outcome::Cargo("cannot create dirty check dir".to_string());
            }
            if let Some(src_dep) = build_dep
                && let Ok(dep_bytes) = fs::read(src_dep)
            {
                let _ = crate::store::write_atomic(check_dep, &dep_bytes, 0o644);
            }
        }
    }

    let mut projected_units: Vec<Unit> = Vec::with_capacity(build_units.units.len());
    let mut check_output_paths: Vec<String> = Vec::new();
    for (index, unit) in build_units.units.iter().enumerate() {
        match &roles[index] {
            CheckUnitRole::BuildScript | CheckUnitRole::HostDep => {
                projected_units.push(unit.clone());
            }
            CheckUnitRole::ProcMacro { dst_lib, .. } => {
                let dst_str = dst_lib.to_string_lossy().into_owned();
                check_output_paths.push(dst_str.clone());
                let mut cloned = unit.clone();
                cloned.outputs.push(dst_str);
                projected_units.push(cloned);
            }
            CheckUnitRole::CheckTarget {
                check_out_dir,
                check_rmeta,
                check_dep,
                ..
            } => {
                let rmeta_str = check_rmeta.to_string_lossy().into_owned();
                let dep_str = check_dep.to_string_lossy().into_owned();
                if !dirty_set.contains(&index) {
                    check_output_paths.push(rmeta_str.clone());
                    check_output_paths.push(dep_str.clone());
                }
                let projected = rewrite_unit_for_check(
                    unit,
                    check_out_dir,
                    &check_deps,
                    &check_inc,
                    &extern_remap,
                    &replaced_dep_dirs,
                    vec![rmeta_str, dep_str],
                );
                projected_units.push(projected);
            }
        }
    }

    let check_units = Units {
        driver_env: build_units.driver_env,
        units: projected_units,
    };
    let check_u_path = units_path(plan);
    std::thread::scope(|scope| {
        let units_handle = scope.spawn(|| {
            if crate::store::write_atomic(&check_u_path, &encode_bytes(&check_units), 0o644).is_ok() {
                write_index(&check_u_path, &check_units);
            }
        });
        let neutral_handle = scope.spawn(|| {
            let build_neutral = crate::noop::neutral_path(&build_plan);
            let check_neutral = crate::noop::neutral_path(plan);
            if let Ok(neutral_bytes) = fs::read(&build_neutral) {
                let _ = crate::store::write_atomic(&check_neutral, &neutral_bytes, 0o644);
            }
        });
        if let Ok(build_journal_bytes) = fs::read(&build_plan.path)
            && let Some((data, env_trailer)) = crate::noop::check_env(&build_journal_bytes)
            && let Some(view) = View::open(data)
        {
            let mut entries: BTreeMap<String, Stamp> = BTreeMap::new();
            for index in 0..view.len() {
                let Ok(path_str) = std::str::from_utf8(view.path(index)) else {
                    continue;
                };
                if build_only_outputs.contains(path_str) {
                    continue;
                }
                entries.insert(path_str.to_string(), view.stamp(index));
            }
            for out_path in &check_output_paths {
                let mut s = stamp(Path::new(out_path));
                if s != Stamp::ABSENT {
                    s.ctime = journal::CTIME_ANY;
                    if out_path.ends_with(".d") {
                        s.mtime = journal::MTIME_ANY;
                    }
                }
                entries.insert(out_path.clone(), s);
            }
            let sorted: Vec<(String, Stamp)> = entries.into_iter().collect();
            let mut encoded = journal::encode(&plan.environment, &sorted);
            crate::noop::append_env(&mut encoded, env_trailer);
            let _ = crate::store::write_atomic(&plan.path, &encoded, 0o644);
        }
        let _ = units_handle.join();
        let _ = neutral_handle.join();
    });

    if !dirty_set.is_empty() {
        return rebuild_with_hint(plan, None, false);
    }

    for &unit_idx in &clean_targets {
        if let Some(Ok(v)) = verified[unit_idx].as_ref() {
            if !v.stdout.is_empty() {
                let _ = std::io::stdout().write_all(&v.stdout);
            }
            if !v.stderr.is_empty() {
                render_stderr(&v.stderr);
            }
            if config.debug {
                match &v.unit_id {
                    Some(uid) => eprintln!(
                        "nanorust: debug: hit {} {} {} check-reuse unit={uid}",
                        v.crate_name, v.backend_name, v.elapsed_ms
                    ),
                    None => eprintln!(
                        "nanorust: debug: hit {} {} {} check-reuse",
                        v.crate_name, v.backend_name, v.elapsed_ms
                    ),
                }
            }
        }
    }
    Outcome::Built(format!(
        "    Finished nanorust: {} units checked from store without cargo ({:.1} ms)",
        clean_targets.len(),
        clock.elapsed().as_secs_f64() * 1000.0
    ))
}
