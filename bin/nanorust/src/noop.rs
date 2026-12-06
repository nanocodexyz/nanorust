use crate::config::{Config, nanorust_home};
use nanorust::journal::{self, Stamp, View};
use nanorust::json::{self, Value};
use nanorust::sha256::{Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::os::unix::fs::MetadataExt;
use std::path::{Path, PathBuf};
use std::time::Instant;

pub const STAT_THREADS_MAX: usize = 16;
pub const STAT_CHUNK_MIN: usize = 256;
pub const WALK_FILES_MAX: usize = 50_000;
pub const VOLATILE: [&str; 25] = [
    "_",
    "OLDPWD",
    "PWD",
    "SHLVL",
    "TERM",
    "COLUMNS",
    "LINES",
    "SSH_CLIENT",
    "SSH_CONNECTION",
    "SSH_TTY",
    "SSH_AUTH_SOCK",
    "TMUX",
    "TMUX_PANE",
    "WINDOWID",
    "DISPLAY",
    "PS1",
    "HISTFILE",
    "LS_COLORS",
    "NANORUST_DEBUG",
    "NANORUST_QUIET",
    "NANORUST_COMPONENTS",
    "NANORUST_TIMING",
    "NANORUST_DEBUG_KEYS",
    "NANORUST_JOURNAL",
    "XDG_SESSION_ID",
];
pub const PROJECT_FILES: [&str; 6] = [
    "Cargo.toml",
    "Cargo.lock",
    ".cargo/config.toml",
    ".cargo/config",
    "rust-toolchain",
    "rust-toolchain.toml",
];
pub const TARGET_DIRS: [&str; 6] = ["", "src", "src/bin", "examples", "tests", "benches"];

pub struct Plan {
    pub path: PathBuf,
    pub environment: Digest,
    pub worktree: Option<(PathBuf, String)>,
}

fn subcommand(args: &[String]) -> Option<&str> {
    args.iter()
        .map(String::as_str)
        .find(|arg| !arg.starts_with('-') && !arg.starts_with('+'))
}

pub fn environment_digest_without(skip: &[&str]) -> Digest {
    let mut variables: Vec<(String, String)> = std::env::vars_os()
        .filter_map(|(name, value)| Some((name.into_string().ok()?, value.into_string().ok()?)))
        .filter(|(name, _)| !VOLATILE.contains(&name.as_str()) && !name.starts_with("PYRAMID_") && !skip.contains(&name.as_str()))
        .collect();
    variables.sort();
    let mut hasher = Sha256::new();
    for (name, value) in &variables {
        hasher.field("name", name.as_bytes());
        hasher.field("value", value.as_bytes());
    }
    hasher.finish()
}

fn environment_digest() -> Digest {
    let mut variables: Vec<(String, String)> = std::env::vars_os()
        .filter_map(|(name, value)| Some((name.into_string().ok()?, value.into_string().ok()?)))
        .filter(|(name, _)| !VOLATILE.contains(&name.as_str()) && !name.starts_with("PYRAMID_"))
        .collect();
    variables.sort();
    let mut hasher = Sha256::new();
    for (name, value) in &variables {
        hasher.field("name", name.as_bytes());
        hasher.field("value", value.as_bytes());
    }
    hasher.finish()
}

pub fn plan(args: &[String], llvm: bool, no_store: bool) -> Option<Plan> {
    if std::env::var("NANORUST_JOURNAL").is_ok_and(|value| value == "0") {
        return None;
    }
    let tests = matches!(subcommand(args), Some("test" | "t")) && args.iter().any(|arg| arg == "--no-run");
    if !matches!(subcommand(args), Some("build" | "b")) && !tests {
        return None;
    }
    if args
        .iter()
        .any(|arg| arg == "--" || arg.starts_with("--message-format") || arg == "--help" || arg == "-h")
    {
        return None;
    }
    let cwd = std::env::current_dir().ok()?;
    let home = nanorust_home();
    let mut hasher = Sha256::new();
    hasher.field("cwd", cwd.as_os_str().as_encoded_bytes());
    for arg in args {
        hasher.field("arg", arg.as_bytes());
    }
    hasher.field("llvm", &[u8::from(llvm), u8::from(no_store)]);
    hasher.field("toolchain", crate::driver::chosen_toolchain().as_bytes());
    let environment = environment_digest();
    hasher.field("environment", &environment.0);
    let key = hasher.finish().hex();
    let custom_target = args.iter().any(|arg| arg.starts_with("--target-dir"));
    let worktree = crate::worktree::workspace_root(&cwd).filter(|_| !custom_target).and_then(|ws| {
        let relative = cwd.strip_prefix(&ws).ok()?.to_string_lossy().into_owned();
        let movable = environment_digest_without(&["CARGO_TARGET_DIR"]);
        let key = crate::worktree::key(&relative, args, llvm, no_store, &movable);
        Some((ws, key))
    });
    Some(Plan {
        path: home.join("journal").join(&key[..32]),
        environment,
        worktree,
    })
}

pub const STAT_US: u128 = 1;

pub fn component(name: &str, wall_us: u128, bound_us: u128) {
    if std::env::var("NANORUST_COMPONENTS").is_ok_and(|value| value == "1") {
        eprintln!("nanorust-component name={name} wall_us={wall_us} bound_us={}", bound_us.max(1));
    }
}

pub fn listing(directory: &Path) -> Digest {
    let mut names: Vec<Vec<u8>> = fs::read_dir(directory)
        .map(|entries| {
            entries
                .filter_map(Result::ok)
                .map(|entry| entry.file_name().into_encoded_bytes())
                .filter(|name| name.as_slice() != b"target")
                .collect()
        })
        .unwrap_or_default();
    names.sort();
    let mut hasher = Sha256::new();
    for name in &names {
        hasher.field("name", name);
    }
    hasher.finish()
}

pub fn stamp(path: &Path) -> Stamp {
    match fs::metadata(path) {
        Ok(metadata) if metadata.is_dir() => {
            let digest = listing(path);
            Stamp {
                size: u64::from_le_bytes(digest.0[..8].try_into().expect("8 bytes")),
                mtime: 0,
                ctime: 0,
                inode: metadata.ino(),
            }
        }
        Ok(metadata) => Stamp {
            size: metadata.size(),
            mtime: metadata.mtime() * 1_000_000_000 + metadata.mtime_nsec(),
            ctime: metadata.ctime() * 1_000_000_000 + metadata.ctime_nsec(),
            inode: metadata.ino(),
        },
        Err(_) => Stamp::ABSENT,
    }
}

fn path_of(bytes: &[u8]) -> &Path {
    use std::os::unix::ffi::OsStrExt;
    Path::new(std::ffi::OsStr::from_bytes(bytes))
}

pub fn fresh(plan: &Plan) -> Option<String> {
    let clock = Instant::now();
    let bytes = fs::read(&plan.path).ok()?;
    let view = View::open(&bytes)?;
    if view.environment != plan.environment || view.is_empty() {
        return None;
    }
    let count = view.len();
    let threads = std::thread::available_parallelism()
        .map_or(1, |cores| cores.get())
        .min(STAT_THREADS_MAX)
        .min(count.div_ceil(STAT_CHUNK_MIN))
        .max(1);
    let chunk = count.div_ceil(threads);
    let stale = std::sync::atomic::AtomicBool::new(false);
    std::thread::scope(|scope| {
        for part in 0..threads {
            let (view, stale) = (&view, &stale);
            scope.spawn(move || {
                for index in part * chunk..((part + 1) * chunk).min(count) {
                    if stale.load(std::sync::atomic::Ordering::Relaxed) {
                        return;
                    }
                    let recorded = view.stamp(index);
                    let current = stamp(path_of(view.path(index)));
                    let unchanged = if nanorust_sim_core::armed(nanorust_sim_core::Canary::NoopIgnoresTimes) {
                        recorded.size == current.size && recorded.inode == current.inode
                    } else {
                        recorded.unchanged(current)
                    };
                    if !unchanged {
                        if std::env::var("NANORUST_DEBUG").is_ok_and(|value| value == "1") {
                            eprintln!("nanorust: debug: journal stale at {}", String::from_utf8_lossy(view.path(index)));
                        }
                        stale.store(true, std::sync::atomic::Ordering::Relaxed);
                        return;
                    }
                }
            });
        }
    });
    if stale.load(std::sync::atomic::Ordering::Relaxed) {
        return None;
    }
    component("journal", clock.elapsed().as_micros(), (count / threads) as u128 * STAT_US);
    Some(format!(
        "    Finished nanorust: {count} inputs and outputs unchanged since the last build ({:.1} ms)",
        clock.elapsed().as_secs_f64() * 1000.0
    ))
}

#[derive(Default)]
pub struct Units {
    pub candidates: Vec<(Vec<String>, String)>,
    pub outputs: BTreeSet<String>,
    pub manifests: BTreeMap<String, String>,
    pub scripts: Vec<(String, String)>,
}

impl Units {
    pub fn take(&mut self, line: &str) {
        let Ok(message) = json::parse(line) else { return };
        let text = |value: &Value, key: &str| value.get(key).and_then(Value::text).map(str::to_string);
        match message.get("reason").and_then(Value::text) {
            Some("compiler-artifact") => {
                let manifest = text(&message, "manifest_path").unwrap_or_default();
                if let Some(package) = text(&message, "package_id") {
                    self.manifests.insert(package, manifest.clone());
                }
                let mut files: Vec<String> = message
                    .get("filenames")
                    .map_or(&[][..], Value::list)
                    .iter()
                    .filter_map(Value::text)
                    .map(str::to_string)
                    .collect();
                files.extend(text(&message, "executable"));
                let mut candidates = Vec::new();
                for file in &files {
                    candidates.extend(journal::dep_info_beside(file));
                    self.outputs.insert(file.clone());
                }
                self.candidates.push((candidates, manifest));
            }
            Some("build-script-executed") => {
                if let (Some(package), Some(out_dir)) = (text(&message, "package_id"), text(&message, "out_dir")) {
                    self.scripts.push((package, out_dir));
                }
            }
            _ => {}
        }
    }
}

fn walk(directory: &Path, into: &mut BTreeSet<String>) -> Result<(), String> {
    let mut stack = vec![directory.to_path_buf()];
    while let Some(current) = stack.pop() {
        into.insert(current.to_string_lossy().into_owned());
        let entries = fs::read_dir(&current).map_err(|error| format!("{}: {error}", current.display()))?;
        for entry in entries.filter_map(Result::ok) {
            let path = entry.path();
            let name = entry.file_name();
            if name == "target" || name == ".git" {
                continue;
            }
            if entry.file_type().is_ok_and(|kind| kind.is_dir()) {
                stack.push(path);
            } else {
                into.insert(path.to_string_lossy().into_owned());
            }
            if into.len() > WALK_FILES_MAX {
                return Err(format!("{} has over {WALK_FILES_MAX} files", directory.display()));
            }
        }
    }
    Ok(())
}

fn resolve(relative: &str, package: &Path) -> String {
    if relative.starts_with('/') {
        return relative.to_string();
    }
    for base in package.ancestors() {
        let candidate = base.join(relative);
        if candidate.exists() {
            return candidate.to_string_lossy().into_owned();
        }
    }
    package.join(relative).to_string_lossy().into_owned()
}

pub fn record(
    plan: &Plan,
    units: &Units,
    started_nanos: i64,
    units_dir: Option<&Path>,
    driver_env: Vec<(String, String)>,
) -> Result<usize, String> {
    let units_file = crate::direct::units_path(plan);
    let held = units_file.with_extension("units-held");
    let previous = fs::read_to_string(&units_file)
        .or_else(|_| fs::read_to_string(&held))
        .ok()
        .and_then(|text| crate::direct::decode(&text));
    let _ = fs::remove_file(&units_file);
    let _ = fs::remove_file(&held);
    let mut dep_infos: BTreeMap<String, String> = BTreeMap::new();
    for (candidates, manifest) in &units.candidates {
        let found = candidates
            .iter()
            .find(|candidate| Path::new(candidate).is_file())
            .ok_or_else(|| format!("no dep-info among {candidates:?}"))?;
        dep_infos.insert(found.clone(), manifest.clone());
    }
    let config = Config::from_env();
    let cargo_home = PathBuf::from(crate::wrapper::cargo_home());
    let mut paths: BTreeSet<String> = BTreeSet::new();
    let mut packages: BTreeSet<PathBuf> = BTreeSet::new();
    for manifest in units.manifests.values() {
        paths.insert(manifest.clone());
        if let Some(directory) = Path::new(manifest).parent() {
            packages.insert(directory.to_path_buf());
        }
    }
    let local: Vec<PathBuf> = packages
        .iter()
        .filter(|directory| !directory.starts_with(&cargo_home))
        .cloned()
        .collect();
    for (dep_info, manifest) in &dep_infos {
        let text = fs::read_to_string(dep_info).map_err(|error| format!("{dep_info}: {error}"))?;
        let parsed = nanorust::depinfo::parse(&text).map_err(|error| format!("{dep_info}: {error}"))?;
        paths.insert(dep_info.clone());
        let base = Path::new(manifest).parent().map_or_else(|| PathBuf::from("/"), Path::to_path_buf);
        for file in parsed.files {
            paths.insert(resolve(&file, &base));
        }
    }
    for (package, out_dir) in &units.scripts {
        let directory = units
            .manifests
            .get(package)
            .and_then(|manifest| Path::new(manifest).parent().map(Path::to_path_buf))
            .ok_or_else(|| format!("build script of {package} has no manifest"))?;
        let out = Path::new(out_dir);
        let stdout = [out.with_file_name("run").join("stdout"), out.with_file_name("output")]
            .into_iter()
            .find_map(|path| fs::read_to_string(path).ok())
            .ok_or_else(|| format!("no recorded output for the build script of {package}"))?;
        match journal::rerun_paths(&stdout) {
            Some(watched) => {
                for path in watched {
                    let full = directory.join(&path);
                    if full.is_dir() {
                        walk(&full, &mut paths)?;
                    } else {
                        paths.insert(full.to_string_lossy().into_owned());
                    }
                }
            }
            None => walk(&directory, &mut paths)?,
        }
    }
    let cwd = std::env::current_dir().map_err(|error| error.to_string())?;
    let mut roots: BTreeSet<PathBuf> = cwd.ancestors().map(Path::to_path_buf).collect();
    for directory in &local {
        roots.extend(directory.ancestors().map(Path::to_path_buf));
        for sub in TARGET_DIRS {
            paths.insert(directory.join(sub).to_string_lossy().trim_end_matches('/').to_string());
        }
    }
    for root in &roots {
        for file in PROJECT_FILES {
            paths.insert(root.join(file).to_string_lossy().into_owned());
        }
    }
    for file in ["config.toml", "config"] {
        paths.insert(cargo_home.join(file).to_string_lossy().into_owned());
    }
    paths.extend(units.outputs.iter().cloned());
    if let Ok(exe) = std::env::current_exe() {
        paths.insert(exe.to_string_lossy().into_owned());
    }
    if let Some(backend) = &config.backend {
        paths.insert(backend.to_string_lossy().into_owned());
    }
    let target = units.outputs.iter().next().and_then(|output| {
        Path::new(output)
            .ancestors()
            .find(|directory| directory.join("CACHEDIR.TAG").is_file())
            .map(Path::to_path_buf)
    });
    let mut entries: Vec<(String, Stamp)> = Vec::with_capacity(paths.len());
    for path in paths {
        let stamp = stamp(Path::new(&path));
        let produced = target.as_ref().is_some_and(|target| Path::new(&path).starts_with(target));
        if stamp != Stamp::ABSENT
            && (stamp.mtime >= started_nanos || stamp.ctime >= started_nanos)
            && !produced
            && !Path::new(&path).is_dir()
        {
            return Err(format!("{path} changed while the build ran"));
        }
        let mut stamp = stamp;
        if produced && stamp != Stamp::ABSENT {
            stamp.ctime = journal::CTIME_ANY;
            if path.ends_with(".d") {
                stamp.mtime = journal::MTIME_ANY;
            }
        }
        entries.push((path, stamp));
    }
    let count = entries.len();
    let bytes = journal::encode(&plan.environment, &entries);
    crate::store::write_atomic(&plan.path, &bytes, 0o644).map_err(|error| error.to_string())?;
    if let Some(directory) = units_dir {
        match crate::direct::collect(directory, previous, driver_env, &units.outputs, &units_file) {
            Ok(recorded) => {
                let _ = crate::store::write_atomic(&units_file, crate::direct::encode(&recorded).as_bytes(), 0o644);
            }
            Err(reason) if config.debug => eprintln!("nanorust: debug: no unit record: {reason}"),
            Err(_) => {}
        }
    }
    if let (Some((ws, key)), Some(target), Some(root)) = (&plan.worktree, &target, &config.store)
        && let Ok(store) = crate::store::Store::open(root)
    {
        let all: BTreeSet<String> = entries.iter().map(|(path, _)| path.clone()).collect();
        let outcome = crate::worktree::record(&store, ws, key, &all, &units.outputs, target);
        if config.debug {
            match outcome {
                Ok(rows) => eprintln!("nanorust: debug: worktree record of {rows} rows"),
                Err(reason) => eprintln!("nanorust: debug: no worktree record: {reason}"),
            }
        }
    }
    Ok(count)
}

pub fn restore(plan: &Plan) -> Option<String> {
    let (ws, key) = plan.worktree.as_ref()?;
    let root = Config::from_env().store?;
    let store = crate::store::Store::open(&root).ok()?;
    crate::worktree::restore(plan, &store, ws, key)
}

pub fn forget(plan: &Plan) {
    let _ = fs::remove_file(&plan.path);
}
