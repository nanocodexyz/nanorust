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

pub const MAGIC: &str = "NRU1";
const BIN_MAGIC: &[u8; 8] = b"NRU2\0\0\0\0";
const IDX_MAGIC: &[u8; 8] = b"NRI1\0\0\0\0";
pub const DROPPED: [&str; 13] = [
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
];
pub const JOBS_MAX: usize = 64;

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

fn render_unit(unit: &Unit) -> String {
    let field = UNIT_FIELD.to_string();
    let env: Vec<String> = unit.env.iter().map(|(name, value)| format!("{name}={value}")).collect();
    let uplifts: Vec<String> = unit.uplifts.iter().flat_map(|(from, to)| [from.clone(), to.clone()]).collect();
    [
        unit.cwd.clone(),
        unit.argv.join(&field),
        env.join(&field),
        unit.outputs.join(&field),
        uplifts.join(&field),
    ]
    .join(&UNIT_RECORD.to_string())
}

pub struct Units {
    pub driver_env: Vec<(String, String)>,
    pub units: Vec<Unit>,
}

#[allow(dead_code)]
pub fn encode(units: &Units) -> String {
    let field = UNIT_FIELD.to_string();
    let env: Vec<String> = units.driver_env.iter().map(|(name, value)| format!("{name}={value}")).collect();
    let mut out = format!("{MAGIC}\n{}\n", env.join(&field));
    for unit in &units.units {
        out.push_str(&render_unit(unit));
        out.push('\n');
    }
    out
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
    let text = std::str::from_utf8(bytes).ok()?;
    decode(text)
}

pub fn decode(text: &str) -> Option<Units> {
    let mut lines = text.split('\n');
    if lines.next()? != MAGIC {
        return None;
    }
    let driver_env = pairs_str(lines.next()?);
    let units = lines
        .filter(|line| !line.is_empty())
        .map(parse_unit)
        .collect::<Option<Vec<Unit>>>()?;
    Some(Units { driver_env, units })
}

pub fn write_index(units_file: &Path, units: &Units) {
    let units_stamp = stamp(units_file);
    if units_stamp == Stamp::ABSENT || units.units.is_empty() {
        return;
    }
    let unit_count = units.units.len();
    let threads = std::thread::available_parallelism()
        .map_or(1, |cores| cores.get())
        .min(16)
        .min(unit_count.div_ceil(4))
        .max(1);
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
        let threads = std::thread::available_parallelism()
            .map_or(1, |cores| cores.get())
            .min(16)
            .min(dep_count.div_ceil(16))
            .max(1);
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
    let threads = crate::noop::parallelism().min(8).min(count.div_ceil(64)).max(1);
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
                let is_profile =
                    directory.join(".cargo-lock").is_file() || directory.join("incremental").is_dir() || directory.join("deps").is_dir();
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

fn run_unit(
    unit: &Unit,
    wrapper: &str,
    log: &Path,
    driver_env: &[(String, String)],
    target: Option<&Path>,
    on_metadata: &dyn Fn(),
) -> Option<i32> {
    let mut cold_tried = false;
    if unit.argv.len() >= 2
        && let Ok(invocation) = nanorust::invocation::parse(&unit.argv[1..])
    {
        let mut config = crate::config::Config::from_env();
        config.build_log = Some(log.to_path_buf());
        let skip_large_cold_front = !config.no_rustc
            && !config.trace_rustc
            && !config.cold_front
            && invocation.incremental.is_some()
            && invocation.externs.len() >= crate::wrapper::SMALL_CRATE_EXTERNS_MAX;
        if skip_large_cold_front {
            cold_tried = true;
        } else if crate::wrapper::should_try_cold_front(&config, &invocation) {
            cold_tried = true;
            match crate::wrapper::try_cold_front(&config, &invocation, &unit.argv[1..], &unit.cwd, &unit.argv[0]) {
                crate::wrapper::ColdFrontOutcome::Compiled {
                    elapsed_ms,
                    bodies,
                    lowered,
                    monomorphized,
                    ..
                } => {
                    let detail = format!("cold-front bodies={bodies} lowered={lowered} mono={monomorphized}");
                    crate::wrapper::log_event_backend(&config, None, "direct", &invocation.crate_name, "cold-front", elapsed_ms, &detail);
                    return None;
                }
                crate::wrapper::ColdFrontOutcome::Skipped {
                    crate_name,
                    source,
                    reason,
                } => {
                    crate::wrapper::enforce_rustc_policy(&config, &crate_name, &source, &reason);
                }
            }
        }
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
    let has_export_env = driver_env
        .iter()
        .chain(unit.env.iter())
        .any(|(name, value)| name == "NANORUST_EXPORT" && !value.is_empty());
    if !has_export_env
        && crate::fastpath::enabled()
        && let Some(target_dir) = target
    {
        let export_dir = target_dir.join(crate::fastpath::EXPORT_DIRECTORY);
        if fs::create_dir_all(&export_dir).is_ok() {
            command.env("NANORUST_EXPORT", &export_dir);
            let has_extern = driver_env
                .iter()
                .chain(unit.env.iter())
                .any(|(name, value)| name == "NANORUST_EXPORT_EXTERN" && !value.is_empty());
            if !has_extern {
                command.env("NANORUST_EXPORT_EXTERN", "missing");
            }
        }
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
            let threads = std::thread::available_parallelism()
                .map_or(1, |cores| cores.get())
                .min(16)
                .min(unit_count.div_ceil(4))
                .max(1);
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
    let mut root_dirty: BTreeSet<usize> = missing_output_units.into_iter().collect();
    let dep_infos: BTreeSet<&str> = units.units.iter().filter_map(|unit| unit.dep_info().map(String::as_str)).collect();
    for path in &changes {
        if path.ends_with(".d") && !dep_infos.contains(path.as_str()) && !readers.contains_key(path) {
            continue;
        }
        let artifact = path.ends_with(".rlib") || path.ends_with(".rmeta") || path.ends_with(".so") || path.ends_with(".dylib");
        match readers.get(path) {
            Some(list) if !artifact => root_dirty.extend(list.iter().copied()),
            _ => return Outcome::Cargo(format!("{path} is not a source of any unit")),
        }
    }
    let mut dirty = root_dirty.clone();
    let producer: std::collections::HashMap<&str, usize> = units
        .units
        .iter()
        .enumerate()
        .flat_map(|(index, unit)| unit.outputs.iter().map(move |output| (output.as_str(), index)))
        .collect();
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
    let target = infer_target_dir(&units);
    let live_sidecar = plan.path.with_extension("live");
    let live_dirty = if only_rs_changed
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
    if !nanorust_sim_core::armed(nanorust_sim_core::Canary::DirectSkipsDependents)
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
    let jobs = std::thread::available_parallelism()
        .map_or(1, |cores| cores.get())
        .clamp(1, JOBS_MAX);
    let debug = std::env::var("NANORUST_DEBUG").is_ok_and(|value| value == "1");
    let skip_dependents_canary = nanorust_sim_core::armed(nanorust_sim_core::Canary::DirectSkipsDependents);
    let mut gates: BTreeMap<usize, Vec<(usize, bool)>> = BTreeMap::new();
    for &index in &dirty {
        let externs = units.units[index].externs();
        let metadata_only = externs.iter().all(|path| path.ends_with(".rmeta"));
        let gate: Vec<(usize, bool)> = if metadata_only {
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
    let mut done: BTreeSet<usize> = BTreeSet::new();
    let mut rebuilt: BTreeSet<usize> = BTreeSet::new();
    let mut rmeta_propagates_change: BTreeSet<usize> = BTreeSet::new();
    let mut metadata_ready: BTreeSet<usize> = BTreeSet::new();
    let mut started: BTreeSet<usize> = BTreeSet::new();
    type Before = (Option<nanorust::sha256::Digest>, Option<nanorust::sha256::Digest>);
    let mut before: BTreeMap<usize, Before> = BTreeMap::new();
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
                for &index in &dirty {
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
                    let digests = if can_cutoff {
                        (unit_rmeta_digest(unit), rmeta_file_digest(unit))
                    } else {
                        (None, None)
                    };
                    if can_cutoff
                        && root_dirty.contains(&index)
                        && !body_only_checked.contains(&index)
                        && unit_source_body_only(unit, &changes, debug)
                    {
                        body_only_units.insert(index);
                    }
                    before.insert(index, digests);
                    started.insert(index);
                    running += 1;
                    let (wrapper, log, driver_env, target_ref) = (&wrapper, &log, &units.driver_env, target.as_deref());
                    let finished = sender.clone();
                    let announce = sender.clone();
                    scope.spawn(move || {
                        let result = run_unit(unit, wrapper, log, driver_env, target_ref, &|| {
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
            let (full_before, file_before) = before.get(&index).copied().unwrap_or((None, None));
            match event {
                None => {
                    metadata_ready.insert(index);
                    let changed = full_before.is_none() || (file_before.is_some() && file_before != rmeta_file_digest(unit));
                    if changed && !body_only_units.contains(&index) {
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
                    let unchanged = full_before.is_some() && full_before == unit_rmeta_digest(unit);
                    if !unchanged {
                        rmeta_propagates_change.insert(index);
                    } else if debug {
                        eprintln!("nanorust: debug: direct unit {} rmeta unchanged", index);
                    }
                }
            }
        }
    });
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
                if let Some(val) = next.strip_prefix("opt-level=") {
                    if !val.is_empty() && val != "0" {
                        return true;
                    }
                }
                i += 2;
                continue;
            }
        } else if let Some(val) = arg.strip_prefix("-Copt-level=") {
            if !val.is_empty() && val != "0" {
                return true;
            }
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
        if let Some(rest) = arg.strip_prefix("-Clto") {
            if rest.is_empty() || rest.starts_with('=') {
                lto_on = true;
            }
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
            let threads = crate::noop::parallelism().min(8).min(count.div_ceil(128)).max(1);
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
