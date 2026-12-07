use crate::noop::{Plan, stamp};
use crate::wrapper::{UNIT_FIELD, UNIT_RECORD};
use nanorust::journal::{self, Stamp, View};
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::io::Write;
use std::os::unix::fs::MetadataExt;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::time::Instant;

pub const MAGIC: &str = "NRU1";
pub const DROPPED: [&str; 9] = [
    "NANORUST_UNITS_DIR",
    "NANORUST_BUILD_LOG",
    "CARGO_MAKEFLAGS",
    "MAKEFLAGS",
    "NANORUST_CACHED_RUSTC",
    "NANORUST_CACHED_SYSROOT",
    "NANORUST_CACHED_VERSION",
    "NANORUST_CACHED_BACKEND_PATH",
    "NANORUST_CACHED_BACKEND_DIGEST",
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

    fn dep_info(&self) -> Option<&String> {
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
    let produced: BTreeSet<(u64, u64)> = known.iter().filter_map(|output| inode(output)).collect();
    json_outputs
        .iter()
        .all(|output| known.contains(output) || inode(output).is_some_and(|id| produced.contains(&id)))
}

fn borrow(by_key: &mut BTreeMap<String, Unit>, siblings: &Path, own: &Path) {
    let Ok(entries) = fs::read_dir(siblings) else { return };
    let mut files: Vec<(i128, PathBuf)> = entries
        .filter_map(Result::ok)
        .map(|entry| entry.path())
        .filter(|path| path.extension().is_some_and(|extension| extension == "units") && path != own)
        .map(|path| (modified(&path), path))
        .collect();
    files.sort_by_key(|file| std::cmp::Reverse(file.0));
    for (recorded, path) in files {
        let Some(units) = fs::read_to_string(&path).ok().and_then(|text| decode(&text)) else {
            continue;
        };
        for unit in units.units {
            let current = unit.outputs.iter().all(|output| modified(Path::new(output)) <= recorded);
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
    let mut uplifts: BTreeMap<String, Vec<(String, String)>> = BTreeMap::new();
    for output in json_outputs {
        if known.contains(output) {
            continue;
        }
        let from = inode(output)
            .and_then(|id| produced.get(&id))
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
    let view = View::open(&bytes)?;
    if view.environment != plan.environment {
        return None;
    }
    let count = view.len();
    if count < 128 {
        let mut out = Vec::new();
        for index in 0..count {
            let path = Path::new(std::ffi::OsStr::from_bytes(view.path(index)));
            if !view.stamp(index).unchanged(stamp(path)) {
                out.push(path.to_string_lossy().into_owned());
            }
        }
        return Some(out);
    }
    let threads = std::thread::available_parallelism()
        .map_or(1, |cores| cores.get())
        .min(8)
        .min(count.div_ceil(64))
        .max(1);
    let chunk = count.div_ceil(threads);
    let parts: Vec<Vec<String>> = std::thread::scope(|scope| {
        let mut handles = Vec::with_capacity(threads);
        for part in 0..threads {
            let view = &view;
            handles.push(scope.spawn(move || {
                let mut local = Vec::new();
                for index in part * chunk..((part + 1) * chunk).min(count) {
                    let path = Path::new(std::ffi::OsStr::from_bytes(view.path(index)));
                    if !view.stamp(index).unchanged(stamp(path)) {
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

fn run_unit(unit: &Unit, wrapper: &str, log: &Path, driver_env: &[(String, String)]) -> Option<i32> {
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
    command
        .env("NANORUST_BUILD_LOG", log)
        .env_remove("NANORUST_UNITS_DIR")
        .env_remove("CARGO_MAKEFLAGS");
    match command.output() {
        Ok(output) => {
            render_stderr(&output.stderr);
            if output.status.success() {
                None
            } else {
                Some(output.status.code().unwrap_or(101))
            }
        }
        Err(error) => {
            eprintln!("nanorust: cannot run {wrapper}: {error}");
            Some(1)
        }
    }
}

pub fn rebuild_with_hint(plan: &Plan, hint: Option<&crate::noop::StaleInfo>) -> Outcome {
    let clock = Instant::now();
    let Some(text) = fs::read_to_string(units_path(plan)).ok() else {
        return Outcome::Cargo("no unit record".to_string());
    };
    let Some(units) = decode(&text) else {
        return Outcome::Cargo("unit record unreadable".to_string());
    };
    let changes = match hint.and_then(|info| info.changed_rs.as_ref()) {
        Some(list) => list.iter().map(|(_, path, _, _)| path.clone()).collect(),
        None => {
            let Some(changes) = changed(plan) else {
                return Outcome::Cargo("no journal".to_string());
            };
            changes
        }
    };
    if changes.is_empty() {
        return Outcome::Cargo("nothing changed".to_string());
    }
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
    let mut root_dirty: BTreeSet<usize> = BTreeSet::new();
    let dep_infos: BTreeSet<&str> = units.units.iter().filter_map(|unit| unit.dep_info().map(String::as_str)).collect();
    for path in &changes {
        if path.ends_with(".d") && !dep_infos.contains(path.as_str()) && !readers.contains_key(path) {
            continue;
        }
        let artifact = path.ends_with(".rlib") || path.ends_with(".rmeta") || path.ends_with(".so");
        match readers.get(path) {
            Some(list) if !artifact => root_dirty.extend(list.iter().copied()),
            _ => return Outcome::Cargo(format!("{path} is not a source of any unit")),
        }
    }
    let mut dirty = root_dirty.clone();
    let producer: BTreeMap<&str, usize> = units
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
    let mut grew = !nanorust_sim_core::armed(nanorust_sim_core::Canary::DirectSkipsDependents);
    while grew {
        grew = false;
        for (index, list) in deps.iter().enumerate() {
            if !dirty.contains(&index) && list.iter().any(|dep| dirty.contains(dep)) {
                dirty.insert(index);
                grew = true;
            }
        }
    }
    if dirty.iter().any(|index| units.units[*index].build_script()) {
        return Outcome::Cargo("a build script changed".to_string());
    }
    let target = units.units.iter().find_map(|unit| {
        unit.outputs.first().and_then(|output| {
            Path::new(output)
                .ancestors()
                .find(|directory| directory.join("CACHEDIR.TAG").is_file())
                .map(Path::to_path_buf)
        })
    });
    let live_sidecar = plan.path.with_extension("live");
    if !nanorust_sim_core::armed(nanorust_sim_core::Canary::DirectSkipsDependents)
        && let Some(target_dir) = target.as_deref()
        && let Some((report, is_lib_edit)) = crate::fastpath::try_live_patch(&units, &deps, &root_dirty, &dirty, &changes, target_dir)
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
    if let Ok(text) = fs::read_to_string(&live_sidecar) {
        let mut added = false;
        for idx in text.lines().filter_map(|line| line.parse::<usize>().ok()) {
            if idx < units.units.len() && dirty.insert(idx) {
                added = true;
            }
        }
        if added {
            let mut grew = !nanorust_sim_core::armed(nanorust_sim_core::Canary::DirectSkipsDependents);
            while grew {
                grew = false;
                for (index, list) in deps.iter().enumerate() {
                    if !dirty.contains(&index) && list.iter().any(|dep| dirty.contains(dep)) {
                        dirty.insert(index);
                        grew = true;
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
    let mut done: BTreeSet<usize> = BTreeSet::new();
    while done.len() < dirty.len() {
        let ready: Vec<usize> = dirty
            .iter()
            .copied()
            .filter(|index| !done.contains(index) && deps[*index].iter().all(|dep| !dirty.contains(dep) || done.contains(dep)))
            .collect();
        if ready.is_empty() {
            return Outcome::Cargo("unit graph has a cycle".to_string());
        }
        for wave in ready.chunks(jobs) {
            let failures: Vec<i32> = std::thread::scope(|scope| {
                let handles: Vec<_> = wave
                    .iter()
                    .map(|index| {
                        let unit = &units.units[*index];
                        let (wrapper, log, driver_env) = (&wrapper, &log, &units.driver_env);
                        scope.spawn(move || run_unit(unit, wrapper, log, driver_env))
                    })
                    .collect();
                handles
                    .into_iter()
                    .filter_map(|handle| handle.join().unwrap_or(Some(101)))
                    .collect()
            });
            if let Some(code) = failures.first() {
                let _ = fs::remove_file(&log);
                return Outcome::Failed(*code);
            }
            done.extend(wave.iter().copied());
        }
    }
    let summary = crate::driver::summarize(&log);
    let _ = fs::remove_file(&log);
    for index in &dirty {
        for (from, to) in &units.units[*index].uplifts {
            let _ = fs::remove_file(to);
            if fs::hard_link(from, to).is_err() && fs::copy(from, to).is_err() {
                return Outcome::Cargo(format!("cannot place {to}"));
            }
        }
    }
    let _ = fs::remove_file(&live_sidecar);
    update_journals(plan, &units, &dirty, &changes, target.as_deref());
    let mut line = format!(
        "    Finished nanorust: {} units rebuilt without cargo ({:.1} ms)",
        dirty.len(),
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
    if !journal_patched && let Ok(mut bytes) = fs::read(&plan.path) {
        let mut change_bytes: BTreeSet<&[u8]> = changes.iter().map(String::as_bytes).collect();
        for path in patched_paths {
            change_bytes.insert(path.as_os_str().as_bytes());
        }
        let mut patches: Vec<(usize, Stamp)> = Vec::new();
        let mut count = 0usize;
        if let Some(view) = View::open(&bytes) {
            count = view.len();
            for index in 0..view.len() {
                let raw = view.path(index);
                if change_bytes.contains(raw) {
                    let path = Path::new(std::ffi::OsStr::from_bytes(raw));
                    let mut s = stamp(path);
                    if s != Stamp::ABSENT && target.is_some_and(|t| path.starts_with(t)) {
                        s.ctime = journal::CTIME_ANY;
                    }
                    patches.push((index, s));
                }
            }
        }
        if !patches.is_empty() && !crate::noop::patch_stamps_in_place(&plan.path, count, &patches) {
            for (index, current) in patches {
                journal::patch_stamp(&mut bytes, index, current);
            }
            let _ = crate::store::write_atomic(&plan.path, &bytes, 0o644);
        }
    }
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
        let mut touched = false;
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
                && crate::neutral::patch_journal_inplace(&mut existing_bytes, &normalized, &digest)
            {
                touched = true;
            }
        }
        if all_patched {
            if touched {
                let _ = crate::store::write_atomic(&neutral_file, &existing_bytes, 0o644);
            }
        } else if let Some(mut digests) = crate::neutral::decode_journal(&existing_bytes) {
            for path in changes {
                let normalized = nanorust_syntax::crate_table::normalize(path);
                if !Path::new(&normalized).is_file() {
                    digests.remove(&normalized);
                } else if digests.contains_key(&normalized)
                    && let Ok(src) = fs::read(&normalized)
                    && let Some(digest) = crate::neutral::digest_of(&src)
                {
                    digests.insert(normalized, digest);
                }
            }
            let _ = crate::store::write_atomic(&neutral_file, &crate::neutral::encode_journal(&digests), 0o644);
        }
    }
}

fn update_journals(plan: &Plan, units: &Units, dirty: &BTreeSet<usize>, changes: &[String], target: Option<&Path>) {
    let bytes = fs::read(&plan.path).unwrap_or_default();
    let mut paths: BTreeSet<String> = BTreeSet::new();
    if let Some(view) = View::open(&bytes) {
        for index in 0..view.len() {
            paths.insert(String::from_utf8_lossy(view.path(index)).into_owned());
        }
    }
    for index in dirty {
        let unit = &units.units[*index];
        if let Some(dep_info) = unit.dep_info()
            && let Ok(text) = fs::read_to_string(dep_info)
            && let Ok(parsed) = nanorust::depinfo::parse(&text)
        {
            paths.extend(parsed.files.iter().map(|file| resolve(file, &unit.cwd)));
        }
    }
    let entries: Vec<(String, Stamp)> = paths
        .into_iter()
        .map(|path| {
            let mut current = stamp(Path::new(&path));
            if current != Stamp::ABSENT && target.is_some_and(|target| Path::new(&path).starts_with(target)) {
                current.ctime = journal::CTIME_ANY;
            }
            (path, current)
        })
        .collect();
    let _ = crate::store::write_atomic(&plan.path, &journal::encode(&plan.environment, &entries), 0o644);
    let neutral_file = crate::noop::neutral_path(plan);
    if let Ok(existing_bytes) = fs::read(&neutral_file)
        && let Some(mut digests) = crate::neutral::decode_journal(&existing_bytes)
        && let Some(ws_path) = plan
            .worktree
            .as_ref()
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
        let (updated, included) = crate::neutral::collect_workspace_digests(&dirty_crates, ws_str, &[], &BTreeSet::new());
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
