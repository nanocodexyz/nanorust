use crate::config::{Config, nanorust_home};
use nanorust::journal::{self, MappedBytes, Stamp, View};
use nanorust::json::{self, Value};
use nanorust::sha256::{DIGEST_BYTES, Digest, Sha256};
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::os::unix::fs::FileExt;
use std::os::unix::fs::MetadataExt;
use std::path::{Path, PathBuf};
use std::sync::OnceLock;
use std::time::Instant;

pub const STAT_THREADS_MAX: usize = 256;
pub const STAT_CHUNK_MIN: usize = 128;
pub const MAX_WORKERS_CAP: usize = 256;

static PARALLELISM: OnceLock<usize> = OnceLock::new();
static MAX_WORKERS: OnceLock<usize> = OnceLock::new();

pub fn parallelism() -> usize {
    *PARALLELISM.get_or_init(|| std::thread::available_parallelism().map_or(1, |cores| cores.get()))
}

pub fn max_workers() -> usize {
    *MAX_WORKERS.get_or_init(|| {
        std::env::var("NANORUST_MAX_THREADS")
            .ok()
            .and_then(|value| value.parse::<usize>().ok())
            .unwrap_or_else(parallelism)
            .clamp(1, MAX_WORKERS_CAP)
    })
}
pub const WALK_FILES_MAX: usize = 50_000;
pub const VOLATILE: [&str; 44] = [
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
    "NANORUST_FASTPATH_TRACE",
    "NANORUST_CACHED_RUSTC",
    "NANORUST_CACHED_SYSROOT",
    "NANORUST_CACHED_VERSION",
    "NANORUST_CACHED_BACKEND_PATH",
    "NANORUST_CACHED_BACKEND_DIGEST",
    "NANORUST_TELEMETRY_JSON",
    "NANORUST_TELEMETRY",
    "NANORUST_SHIM_ACTIVE",
    "NANORUST_REAL_CARGO",
    "NANORUST_RESPECT_FOREIGN_WRAPPER",
    "NANORUST_ENV_PASSTHROUGH",
    "NANORUST_LLVM_LINKER",
    "NANORUST_REMOTE_TOKEN",
    "NANORUST_REMOTE_TOKEN_FILE",
    "NANORUST_REMOTE_PUSH",
    "NANORUST_MAX_THREADS",
    "NANORUST_EXPORT_TIMING",
    "NANORUST_MONO_CACHE_LOG",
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

pub const NEUTRAL_STALE_MAX: usize = 64;
const INPLACE_PATCH_MAX: usize = 256;

pub type StaleRsEntry = (usize, String, Stamp, Option<Digest>);

#[derive(Default)]
pub struct StaleInfo {
    pub first_stale: Option<PathBuf>,
    pub changed_rs: Option<Vec<StaleRsEntry>>,
    pub journal_count: usize,
}

pub fn patch_stamps_in_place(path: &Path, count: usize, updates: &[(usize, Stamp)]) -> bool {
    if updates.is_empty() || updates.len() > INPLACE_PATCH_MAX {
        return false;
    }
    let Ok(file) = fs::OpenOptions::new().write(true).open(path) else {
        return false;
    };
    let stride = (count as u64).saturating_mul(8);
    let header = journal::HEADER_BYTES as u64;
    for &(index, current) in updates {
        if index >= count {
            return false;
        }
        let idx_off = (index as u64).saturating_mul(8);
        let values = [current.size, current.mtime as u64, current.ctime as u64, current.inode];
        for (col, value) in values.into_iter().enumerate() {
            let at = header + (col as u64) * stride + idx_off;
            if file.write_all_at(&value.to_le_bytes(), at).is_err() {
                return false;
            }
        }
    }
    true
}

fn clean_path_buf(path: &Path) -> PathBuf {
    let mut out = PathBuf::new();
    for component in path.components() {
        match component {
            std::path::Component::CurDir => {}
            std::path::Component::ParentDir => {
                out.pop();
            }
            other => out.push(other),
        }
    }
    out
}

fn build_script_reads_files(directory: &Path) -> bool {
    let Ok(manifest) = fs::read_to_string(directory.join("Cargo.toml")) else {
        return true;
    };
    let mut in_package = false;
    for raw in manifest.lines() {
        let line = raw.split('#').next().unwrap_or("").trim();
        if line.starts_with('[') {
            let section = line.trim_matches(|ch| ch == '[' || ch == ']').trim();
            if section == "build-dependencies" || section.ends_with(".build-dependencies") {
                return true;
            }
            in_package = section == "package";
            continue;
        }
        if in_package
            && let Some(rest) = line.strip_prefix("build")
            && let Some(rhs) = rest.trim_start().strip_prefix('=')
        {
            let value = rhs.trim().trim_matches(|ch| ch == '"' || ch == '\'');
            if value != "build.rs" {
                return true;
            }
        }
    }
    let Ok(script) = fs::read_to_string(directory.join("build.rs")) else {
        return true;
    };
    const IO_MARKERS: [&str; 17] = [
        "fs::",
        "std::fs",
        "File",
        "Path",
        "read_to_string",
        "read_dir",
        "read_link",
        "open(",
        "metadata(",
        "symlink",
        "include_str",
        "include_bytes",
        "include!",
        "Command",
        "mod ",
        "extern crate",
        "current_dir",
    ];
    IO_MARKERS.iter().any(|marker| script.contains(marker))
}

pub struct Plan {
    pub path: PathBuf,
    pub environment: Digest,
    pub movable_environment: Digest,
    cwd: PathBuf,
    pub args: Vec<String>,
    pub llvm: bool,
    pub no_store: bool,
    pub toolchain: String,
    worktree_cache: OnceLock<Option<(PathBuf, PathBuf, String)>>,
}

impl Plan {
    pub fn is_check(&self) -> bool {
        matches!(subcommand(&self.args), Some("check" | "c"))
    }

    pub fn key_prefix(&self) -> &str {
        self.path.file_name().and_then(|name| name.to_str()).unwrap_or("check")
    }

    pub fn companion_build_plans(&self) -> Vec<Plan> {
        if !self.is_check() {
            return Vec::new();
        }
        let Some(pos) = subcommand_index(&self.args) else {
            return Vec::new();
        };
        let mut out = Vec::with_capacity(2);
        for replacement in ["build", "b"] {
            let mut args = self.args.clone();
            args[pos] = replacement.to_string();
            let mut hasher = Sha256::new();
            hasher.field("cwd", self.cwd.as_os_str().as_encoded_bytes());
            for arg in &args {
                hasher.field("arg", arg.as_bytes());
            }
            hasher.field("llvm", &[u8::from(self.llvm), u8::from(self.no_store)]);
            hasher.field("toolchain", self.toolchain.as_bytes());
            hasher.field("environment", &self.environment.0);
            let key = hasher.finish().hex();
            let journal_dir = self
                .path
                .parent()
                .map(Path::to_path_buf)
                .unwrap_or_else(|| nanorust_home().join("journal"));
            out.push(Plan {
                path: journal_dir.join(&key[..32]),
                environment: self.environment,
                movable_environment: self.movable_environment,
                cwd: self.cwd.clone(),
                args,
                llvm: self.llvm,
                no_store: self.no_store,
                toolchain: self.toolchain.clone(),
                worktree_cache: OnceLock::new(),
            });
        }
        out
    }

    pub fn target_root(&self, manifest: &Path) -> PathBuf {
        crate::worktree::target_root_for(manifest, &self.cwd, &self.args)
    }

    pub fn worktree(&self) -> Option<&(PathBuf, PathBuf, String)> {
        self.worktree_cache
            .get_or_init(|| {
                let manifest = crate::worktree::manifest_root(&self.cwd)?;
                let manifest_bytes = fs::read(manifest.join("Cargo.toml")).ok();
                let ws = crate::worktree::workspace_scope_with_manifest(&manifest, manifest_bytes.as_deref());
                let relative = self.cwd.strip_prefix(&ws).ok()?.to_string_lossy().into_owned();
                let mut manifest_hasher = Sha256::new();
                if manifest == ws {
                    if let Some(bytes) = &manifest_bytes {
                        manifest_hasher.field("ws_manifest", bytes);
                    }
                } else {
                    if let Ok(bytes) = fs::read(ws.join("Cargo.toml")) {
                        manifest_hasher.field("ws_manifest", &bytes);
                    }
                    if let Some(bytes) = &manifest_bytes {
                        manifest_hasher.field("pkg_manifest", bytes);
                    }
                }
                let manifest_digest = manifest_hasher.finish();
                let key = crate::worktree::key(
                    &relative,
                    &self.args,
                    self.llvm,
                    self.no_store,
                    &self.toolchain,
                    &self.movable_environment,
                    &manifest_digest,
                );
                Some((ws, manifest, key))
            })
            .as_ref()
    }
}

pub fn neutral_path(plan: &Plan) -> PathBuf {
    plan.path.with_extension("neutral")
}

fn subcommand_index(args: &[String]) -> Option<usize> {
    let mut index = 0usize;
    if args.first().is_some_and(|first| first.len() > 1 && first.starts_with('+')) {
        index = 1;
    }
    while index < args.len() {
        let arg = args[index].as_str();
        if arg == "--" {
            return None;
        }
        if matches!(arg, "-C" | "--config" | "-Z" | "--color" | "--manifest-path") {
            index += 2;
            continue;
        }
        if arg.starts_with('-') {
            index += 1;
            continue;
        }
        return Some(index);
    }
    None
}

fn subcommand(args: &[String]) -> Option<&str> {
    subcommand_index(args).map(|pos| args[pos].as_str())
}

pub fn volatile(name: &str) -> bool {
    VOLATILE.contains(&name) || name.starts_with("PYRAMID_")
}

fn volatile_digest(names: &str) -> Digest {
    let mut hasher = Sha256::new();
    for name in names.split_terminator('\0') {
        hasher.field("name", name.as_bytes());
        if let Some(value) = std::env::var_os(name) {
            hasher.field("value", value.as_encoded_bytes());
        }
    }
    hasher.finish()
}

pub fn append_env(bytes: &mut Vec<u8>, names: &str) {
    let len = u32::try_from(names.len()).expect("environment names fit u32");
    bytes.extend_from_slice(names.as_bytes());
    bytes.extend_from_slice(&volatile_digest(names).0);
    bytes.extend_from_slice(&len.to_le_bytes());
}

pub fn check_env(bytes: &[u8]) -> Option<(&[u8], &str)> {
    let (body, len) = bytes.split_last_chunk::<4>()?;
    let (body, digest) = body.split_last_chunk::<DIGEST_BYTES>()?;
    let (data, names) = body.split_at(body.len().checked_sub(u32::from_le_bytes(*len) as usize)?);
    let names = std::str::from_utf8(names).ok()?;
    (volatile_digest(names).0 == *digest).then_some((data, names))
}

fn environment_digests() -> (Digest, Digest) {
    let mut variables: Vec<_> = std::env::vars_os()
        .filter(|(name, _)| !name.to_str().is_some_and(volatile))
        .collect();
    variables.sort();
    let mut full = Sha256::new();
    let mut movable = Sha256::new();
    full.field("env-dep", b"v1");
    movable.field("env-dep", b"v1");
    for (name, value) in &variables {
        full.field("name", name.as_encoded_bytes());
        full.field("value", value.as_encoded_bytes());
        if name != "CARGO_TARGET_DIR" && name != "NANORUST_HOME" && name != "NANORUST_STORE" {
            movable.field("name", name.as_encoded_bytes());
            movable.field("value", value.as_encoded_bytes());
        }
    }
    (full.finish(), movable.finish())
}

pub fn plan(args: &[String], llvm: bool, no_store: bool) -> Option<Plan> {
    plan_with_toolchain(args, llvm, no_store, &crate::driver::chosen_toolchain())
}

pub fn plan_with_toolchain(args: &[String], llvm: bool, no_store: bool, selected_toolchain: &str) -> Option<Plan> {
    if std::env::var("NANORUST_JOURNAL").is_ok_and(|value| value == "0") {
        return None;
    }
    let tests = matches!(subcommand(args), Some("test" | "t")) && args.iter().any(|arg| arg == "--no-run");
    if !matches!(subcommand(args), Some("build" | "b" | "check" | "c")) && !tests {
        return None;
    }
    if args
        .iter()
        .any(|arg| arg == "--" || arg.starts_with("--message-format") || arg == "--help" || arg == "-h")
    {
        return None;
    }
    let cwd = std::env::current_dir().ok().map(|p| crate::worktree::canonical_path(&p))?;
    let home = nanorust_home();
    let mut hasher = Sha256::new();
    hasher.field("cwd", cwd.as_os_str().as_encoded_bytes());
    for arg in args {
        hasher.field("arg", arg.as_bytes());
    }
    hasher.field("llvm", &[u8::from(llvm), u8::from(no_store)]);
    let toolchain = selected_toolchain.to_string();
    hasher.field("toolchain", toolchain.as_bytes());
    let (environment, movable_environment) = environment_digests();
    hasher.field("environment", &environment.0);
    let key = hasher.finish().hex();
    Some(Plan {
        path: home.join("journal").join(&key[..32]),
        environment,
        movable_environment,
        cwd,
        args: args.to_vec(),
        llvm,
        no_store,
        toolchain,
        worktree_cache: OnceLock::new(),
    })
}

pub const STAT_US: u128 = 1;

pub fn component(name: &str, wall_us: u128, bound_us: u128) {
    if std::env::var("NANORUST_COMPONENTS").is_ok_and(|value| value == "1") {
        eprintln!("nanorust-component name={name} wall_us={wall_us} bound_us={}", bound_us.max(1));
    }
}

#[derive(Default)]
pub struct ListingScratch {
    arena: Vec<u8>,
    spans: Vec<(u32, u32)>,
}

pub fn listing_with_scratch(directory: &Path, scratch: &mut ListingScratch) -> Digest {
    use std::os::unix::ffi::OsStrExt;
    scratch.arena.clear();
    scratch.spans.clear();
    if let Ok(entries) = fs::read_dir(directory) {
        for entry in entries.filter_map(Result::ok) {
            let name = entry.file_name();
            let bytes = name.as_bytes();
            if bytes == b"target" {
                continue;
            }
            let start = scratch.arena.len() as u32;
            scratch.arena.extend_from_slice(bytes);
            scratch.spans.push((start, bytes.len() as u32));
        }
    }
    let arena = &scratch.arena;
    scratch.spans.sort_unstable_by(|a, b| {
        let la = &arena[a.0 as usize..(a.0 + a.1) as usize];
        let lb = &arena[b.0 as usize..(b.0 + b.1) as usize];
        la.cmp(lb)
    });
    let mut hasher = Sha256::new();
    for &(start, len) in &scratch.spans {
        hasher.field("name", &scratch.arena[start as usize..(start + len) as usize]);
    }
    hasher.finish()
}

pub fn listing(directory: &Path) -> Digest {
    let mut scratch = ListingScratch::default();
    listing_with_scratch(directory, &mut scratch)
}

pub fn listing_excluding(directory: &Path, skip_name: &[u8]) -> Digest {
    use std::os::unix::ffi::OsStrExt;
    let mut names: Vec<Vec<u8>> = Vec::new();
    if let Ok(entries) = fs::read_dir(directory) {
        for entry in entries.filter_map(Result::ok) {
            let name = entry.file_name();
            let bytes = name.as_bytes();
            if bytes == b"target" || bytes == skip_name {
                continue;
            }
            names.push(bytes.to_vec());
        }
    }
    names.sort_unstable();
    let mut hasher = Sha256::new();
    for name in &names {
        hasher.field("name", name);
    }
    hasher.finish()
}

pub fn stamp_from_file_meta(metadata: &fs::Metadata) -> Stamp {
    Stamp {
        size: metadata.size(),
        mtime: metadata.mtime() * 1_000_000_000 + metadata.mtime_nsec(),
        ctime: metadata.ctime() * 1_000_000_000 + metadata.ctime_nsec(),
        inode: metadata.ino(),
    }
}

pub fn stamp(path: &Path) -> Stamp {
    match fs::metadata(path) {
        Ok(metadata) if metadata.is_dir() => {
            let digest = listing(path);
            Stamp {
                size: u64::from_le_bytes(digest.0[..8].try_into().expect("8 bytes")),
                mtime: metadata.mtime() * 1_000_000_000 + metadata.mtime_nsec(),
                ctime: metadata.ctime() * 1_000_000_000 + metadata.ctime_nsec(),
                inode: metadata.ino(),
            }
        }
        Ok(metadata) => stamp_from_file_meta(&metadata),
        Err(_) => Stamp::ABSENT,
    }
}

pub fn check_entry_stamp(path: &Path, recorded: Stamp, ignore_times: bool) -> (Stamp, bool) {
    match fs::metadata(path) {
        Ok(metadata) if metadata.is_dir() => {
            let cur_mtime = metadata.mtime() * 1_000_000_000 + metadata.mtime_nsec();
            let cur_ctime = metadata.ctime() * 1_000_000_000 + metadata.ctime_nsec();
            let cur_ino = metadata.ino();
            if !ignore_times
                && recorded != Stamp::ABSENT
                && recorded.mtime != 0
                && cur_ino == recorded.inode
                && cur_mtime == recorded.mtime
                && cur_ctime == recorded.ctime
            {
                return (recorded, true);
            }
            let digest = listing(path);
            let current = Stamp {
                size: u64::from_le_bytes(digest.0[..8].try_into().expect("8 bytes")),
                mtime: cur_mtime,
                ctime: cur_ctime,
                inode: cur_ino,
            };
            let unchanged = current.size == recorded.size && current.inode == recorded.inode;
            (current, unchanged)
        }
        Ok(metadata) => {
            let current = stamp_from_file_meta(&metadata);
            let unchanged = if ignore_times {
                recorded.size == current.size && recorded.inode == current.inode
            } else {
                recorded.unchanged(current)
            };
            (current, unchanged)
        }
        Err(_) => {
            let current = Stamp::ABSENT;
            let unchanged = if ignore_times {
                recorded.size == current.size && recorded.inode == current.inode
            } else {
                recorded.unchanged(current)
            };
            (current, unchanged)
        }
    }
}

fn path_of(bytes: &[u8]) -> &Path {
    use std::os::unix::ffi::OsStrExt;
    Path::new(std::ffi::OsStr::from_bytes(bytes))
}

#[cfg(target_os = "linux")]
struct CachedStatScratch {
    cbuf: Vec<u8>,
    dir_raw: Vec<u8>,
    dir_spans: Vec<(usize, usize)>,
}

#[cfg(target_os = "linux")]
impl CachedStatScratch {
    fn new() -> Self {
        Self {
            cbuf: Vec::with_capacity(128),
            dir_raw: Vec::new(),
            dir_spans: Vec::new(),
        }
    }
}

#[cfg(target_os = "linux")]
fn check_entry_stamp_cached(
    raw: &[u8],
    ws_prefix: &[u8],
    cache: &mut crate::store::ParentFdCache<'_>,
    scratch: &mut CachedStatScratch,
    recorded: Stamp,
    ignore_times: bool,
) -> (Stamp, bool) {
    let rel = if raw.len() > ws_prefix.len() && raw.starts_with(ws_prefix) && raw[ws_prefix.len()] == b'/' {
        &raw[ws_prefix.len() + 1..]
    } else if raw == ws_prefix {
        b"." as &[u8]
    } else {
        return check_entry_stamp(path_of(raw), recorded, ignore_times);
    };
    match cache.stat(rel, &mut scratch.cbuf) {
        Some(st) if st.is_dir() => {
            if !ignore_times
                && recorded != Stamp::ABSENT
                && recorded.mtime != 0
                && st.ino == recorded.inode
                && st.mtime_ns == recorded.mtime
                && st.ctime_ns == recorded.ctime
            {
                return (recorded, true);
            }
            let dir_rel = if rel == b"." { b"" as &[u8] } else { rel };
            let Some(digest) = cache.listing_sha256(dir_rel, &mut scratch.cbuf, &mut scratch.dir_raw, &mut scratch.dir_spans) else {
                return check_entry_stamp(path_of(raw), recorded, ignore_times);
            };
            let current = Stamp {
                size: u64::from_le_bytes(digest.0[..8].try_into().expect("8 bytes")),
                mtime: st.mtime_ns,
                ctime: st.ctime_ns,
                inode: st.ino,
            };
            let unchanged = current.size == recorded.size && current.inode == recorded.inode;
            (current, unchanged)
        }
        Some(st) => {
            let current = Stamp {
                size: st.size,
                mtime: st.mtime_ns,
                ctime: st.ctime_ns,
                inode: st.ino,
            };
            let unchanged = if ignore_times {
                recorded.size == current.size && recorded.inode == current.inode
            } else {
                recorded.unchanged(current)
            };
            (current, unchanged)
        }
        None => {
            let current = Stamp::ABSENT;
            let unchanged = if ignore_times {
                recorded.size == current.size && recorded.inode == current.inode
            } else {
                recorded.unchanged(current)
            };
            (current, unchanged)
        }
    }
}

#[cfg(target_os = "linux")]
fn stamp_cached(
    raw: &[u8],
    ws_prefix: &[u8],
    cache: &mut crate::store::ParentFdCache<'_>,
    scratch: &mut CachedStatScratch,
) -> (Stamp, bool) {
    let rel = if raw.len() > ws_prefix.len() && raw.starts_with(ws_prefix) && raw[ws_prefix.len()] == b'/' {
        &raw[ws_prefix.len() + 1..]
    } else if raw == ws_prefix {
        b"." as &[u8]
    } else {
        let p = path_of(raw);
        let is_dir = p.is_dir();
        return (stamp(p), is_dir);
    };
    match cache.stat(rel, &mut scratch.cbuf) {
        Some(st) if st.is_dir() => {
            let dir_rel = if rel == b"." { b"" as &[u8] } else { rel };
            if let Some(digest) = cache.listing_sha256(dir_rel, &mut scratch.cbuf, &mut scratch.dir_raw, &mut scratch.dir_spans) {
                return (
                    Stamp {
                        size: u64::from_le_bytes(digest.0[..8].try_into().expect("8 bytes")),
                        mtime: st.mtime_ns,
                        ctime: st.ctime_ns,
                        inode: st.ino,
                    },
                    true,
                );
            }
            let p = path_of(raw);
            (stamp(p), true)
        }
        Some(st) => (
            Stamp {
                size: st.size,
                mtime: st.mtime_ns,
                ctime: st.ctime_ns,
                inode: st.ino,
            },
            false,
        ),
        None => (Stamp::ABSENT, false),
    }
}

pub fn fresh_with_hint(plan: &Plan) -> Result<String, StaleInfo> {
    let clock = Instant::now();
    let Ok(bytes) = MappedBytes::open(&plan.path) else {
        return Err(StaleInfo::default());
    };
    let Some(view) = check_env(&bytes).and_then(|(data, _)| View::open(data)) else {
        return Err(StaleInfo::default());
    };
    if view.environment != plan.environment || view.is_empty() {
        return Err(StaleInfo::default());
    }
    let count = view.len();
    let threads = max_workers().min(STAT_THREADS_MAX).min(count.div_ceil(STAT_CHUNK_MIN)).max(1);
    let neutral_enabled = crate::neutral::enabled();
    let ignore_times = nanorust_sim_core::armed(nanorust_sim_core::Canary::NoopIgnoresTimes);
    let debug = std::env::var("NANORUST_DEBUG").is_ok_and(|value| value == "1");
    #[cfg(target_os = "linux")]
    let (ws_prefix_bytes, ws_fd) = {
        use std::os::unix::ffi::OsStrExt;
        let root_path = plan.worktree().map(|(ws, _, _)| ws.as_path()).unwrap_or(plan.cwd.as_path());
        let raw_prefix = root_path.as_os_str().as_bytes();
        let trimmed = raw_prefix.strip_suffix(b"/").unwrap_or(raw_prefix).to_vec();
        let fd = if trimmed.len() > 1 {
            crate::store::DirFd::open(root_path)
        } else {
            None
        };
        (trimmed, fd)
    };
    let stale_rs: Vec<(usize, Stamp)> = if threads == 1 {
        let mut local_rs: Vec<(usize, Stamp)> = Vec::new();
        #[cfg(target_os = "linux")]
        let mut scratch = CachedStatScratch::new();
        #[cfg(target_os = "linux")]
        let mut cache = ws_fd.as_ref().map(crate::store::ParentFdCache::new);
        for index in 0..count {
            let raw = view.path(index);
            let recorded = view.stamp(index);
            #[cfg(target_os = "linux")]
            let (current, unchanged) = if let Some(ref mut c) = cache {
                check_entry_stamp_cached(raw, &ws_prefix_bytes, c, &mut scratch, recorded, ignore_times)
            } else {
                check_entry_stamp(path_of(raw), recorded, ignore_times)
            };
            #[cfg(not(target_os = "linux"))]
            let (current, unchanged) = check_entry_stamp(path_of(raw), recorded, ignore_times);
            if !unchanged {
                let candidate =
                    raw.ends_with(b".rs") && recorded != Stamp::ABSENT && current != Stamp::ABSENT && recorded.ctime != journal::CTIME_ANY;
                if candidate && local_rs.len() < NEUTRAL_STALE_MAX {
                    local_rs.push((index, current));
                    continue;
                }
                if debug {
                    eprintln!("nanorust: debug: journal stale at {}", String::from_utf8_lossy(raw));
                }
                return Err(StaleInfo {
                    first_stale: Some(path_of(raw).to_path_buf()),
                    changed_rs: None,
                    journal_count: count,
                });
            }
        }
        local_rs
    } else {
        let chunk = count.div_ceil(threads);
        let aborted = std::sync::atomic::AtomicBool::new(false);
        let first_stale: std::sync::Mutex<Option<PathBuf>> = std::sync::Mutex::new(None);
        let stale_rs_box: std::sync::Mutex<Vec<(usize, Stamp)>> = std::sync::Mutex::new(Vec::new());
        std::thread::scope(|scope| {
            for part in 0..threads {
                let (view, aborted, first_stale, stale_rs_box) = (&view, &aborted, &first_stale, &stale_rs_box);
                #[cfg(target_os = "linux")]
                let (ws_prefix_ref, ws_fd_ref) = (&ws_prefix_bytes, ws_fd.as_ref());
                scope.spawn(move || {
                    #[cfg(target_os = "linux")]
                    let mut scratch = CachedStatScratch::new();
                    #[cfg(target_os = "linux")]
                    let mut cache = ws_fd_ref.map(crate::store::ParentFdCache::new);
                    for index in part * chunk..((part + 1) * chunk).min(count) {
                        if aborted.load(std::sync::atomic::Ordering::Relaxed) {
                            return;
                        }
                        let raw = view.path(index);
                        let recorded = view.stamp(index);
                        #[cfg(target_os = "linux")]
                        let (current, unchanged) = if let Some(ref mut c) = cache {
                            check_entry_stamp_cached(raw, ws_prefix_ref, c, &mut scratch, recorded, ignore_times)
                        } else {
                            check_entry_stamp(path_of(raw), recorded, ignore_times)
                        };
                        #[cfg(not(target_os = "linux"))]
                        let (current, unchanged) = check_entry_stamp(path_of(raw), recorded, ignore_times);
                        if !unchanged {
                            let candidate = raw.ends_with(b".rs")
                                && recorded != Stamp::ABSENT
                                && current != Stamp::ABSENT
                                && recorded.ctime != journal::CTIME_ANY;
                            if candidate
                                && let Ok(mut list) = stale_rs_box.lock()
                                && list.len() < NEUTRAL_STALE_MAX
                            {
                                list.push((index, current));
                                continue;
                            }
                            if debug {
                                eprintln!("nanorust: debug: journal stale at {}", String::from_utf8_lossy(raw));
                            }
                            if let Ok(mut slot) = first_stale.lock()
                                && slot.is_none()
                            {
                                *slot = Some(path_of(raw).to_path_buf());
                            }
                            aborted.store(true, std::sync::atomic::Ordering::Relaxed);
                            return;
                        }
                    }
                });
            }
        });
        if aborted.load(std::sync::atomic::Ordering::Relaxed) {
            return Err(StaleInfo {
                first_stale: first_stale.into_inner().ok().flatten(),
                changed_rs: None,
                journal_count: count,
            });
        }
        match stale_rs_box.into_inner() {
            Ok(list) => list,
            Err(_) => return Err(StaleInfo::default()),
        }
    };
    if !stale_rs.is_empty() {
        let first_rs_hint = Some(path_of(view.path(stale_rs[0].0)).to_path_buf());
        let build_stale = |first: Option<PathBuf>, digests: Vec<(usize, Stamp, Option<Digest>)>| -> StaleInfo {
            let mut list = Vec::with_capacity(digests.len());
            for (index, current, digest) in digests {
                let path_str = path_of(view.path(index)).to_string_lossy().into_owned();
                list.push((index, path_str, current, digest));
            }
            StaleInfo {
                first_stale: first,
                changed_rs: Some(list),
                journal_count: count,
            }
        };
        if !neutral_enabled {
            let digests = stale_rs.into_iter().map(|(i, s)| (i, s, None)).collect();
            return Err(build_stale(first_rs_hint, digests));
        }
        let Ok(sidecar) = fs::read(neutral_path(plan)) else {
            let digests = stale_rs.into_iter().map(|(i, s)| (i, s, None)).collect();
            return Err(build_stale(first_rs_hint, digests));
        };
        let mut updates: Vec<(usize, Stamp)> = Vec::with_capacity(stale_rs.len());
        let mut computed: Vec<(usize, Stamp, Option<Digest>)> = Vec::with_capacity(stale_rs.len());
        let mut token_changed: Option<PathBuf> = None;
        for &(index, current) in &stale_rs {
            let path_bytes = view.path(index);
            let Ok(path_str) = std::str::from_utf8(path_bytes) else {
                token_changed = Some(path_of(path_bytes).to_path_buf());
                computed.push((index, current, None));
                continue;
            };
            let normalized = nanorust_syntax::crate_table::normalize(path_str);
            let Some(expected) = crate::neutral::lookup_journal(&sidecar, &normalized) else {
                token_changed = Some(path_of(path_bytes).to_path_buf());
                computed.push((index, current, None));
                continue;
            };
            if current.size > crate::neutral::SOURCE_BYTES_MAX {
                token_changed = Some(path_of(path_bytes).to_path_buf());
                computed.push((index, current, None));
                continue;
            }
            let Ok(file_bytes) = fs::read(path_of(path_bytes)) else {
                token_changed = Some(path_of(path_bytes).to_path_buf());
                computed.push((index, current, None));
                continue;
            };
            if stamp(path_of(path_bytes)) != current {
                token_changed = Some(path_of(path_bytes).to_path_buf());
                computed.push((index, current, None));
                continue;
            }
            let Some(actual) = crate::neutral::digest_of(&file_bytes) else {
                token_changed = Some(path_of(path_bytes).to_path_buf());
                computed.push((index, current, None));
                continue;
            };
            computed.push((index, current, Some(actual)));
            if actual != expected {
                if std::env::var("NANORUST_DEBUG").is_ok_and(|value| value == "1") {
                    eprintln!("nanorust: debug: journal token-changed at {path_str}");
                }
                token_changed = Some(path_of(path_bytes).to_path_buf());
                continue;
            }
            updates.push((index, current));
        }
        if let Some(hint) = token_changed {
            return Err(build_stale(Some(hint), computed));
        }
        if !patch_stamps_in_place(&plan.path, count, &updates) {
            let mut updated = bytes.to_vec();
            for (index, current) in updates {
                journal::patch_stamp(&mut updated, index, current);
            }
            let _ = crate::store::write_atomic(&plan.path, &updated, 0o644);
        }
        component("journal", clock.elapsed().as_micros(), (count / threads) as u128 * STAT_US);
        return Ok(format!(
            "    Finished nanorust: {count} inputs and outputs unchanged (comment-neutral, {:.1} ms)",
            clock.elapsed().as_secs_f64() * 1000.0
        ));
    }
    component("journal", clock.elapsed().as_micros(), (count / threads) as u128 * STAT_US);
    let verb = if plan.is_check() { "check" } else { "build" };
    Ok(format!(
        "    Finished nanorust: {count} inputs and outputs unchanged since the last {verb} ({:.1} ms)",
        clock.elapsed().as_secs_f64() * 1000.0
    ))
}

#[derive(Default)]
pub struct Units {
    pub candidates: Vec<(Vec<String>, String, bool)>,
    pub outputs: BTreeSet<String>,
    pub manifests: BTreeMap<String, String>,
    pub scripts: Vec<(String, String)>,
    pub crates: Vec<(String, nanorust_syntax::Edition)>,
    pub artifacts: Vec<(String, Vec<String>)>,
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
                let custom_build = message
                    .get("target")
                    .and_then(|target| target.get("kind"))
                    .map_or(&[][..], Value::list)
                    .iter()
                    .filter_map(Value::text)
                    .any(|kind| kind == "custom-build");
                if !custom_build {
                    if let Some(target) = message.get("target")
                        && let Some(src_path) = text(target, "src_path")
                    {
                        let edition = text(target, "edition")
                            .as_deref()
                            .and_then(nanorust_syntax::Edition::parse)
                            .unwrap_or(nanorust_syntax::Edition::E2015);
                        self.crates.push((src_path, edition));
                    }
                    if !manifest.is_empty() && !files.is_empty() {
                        self.artifacts.push((manifest.clone(), files));
                    }
                }
                self.candidates.push((candidates, manifest, custom_build));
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

fn rewrite_alias_prefix(path: &str, alias_rewrite: Option<(&str, &str)>) -> String {
    if let Some((alias, ws)) = alias_rewrite
        && let Some(tail) = path.strip_prefix(alias)
        && (tail.is_empty() || tail.starts_with('/'))
    {
        return format!("{ws}{tail}");
    }
    path.to_string()
}

fn resolve(relative: &str, package: &Path, manifest_root: Option<&Path>, alias_rewrite: Option<(&str, &str)>) -> String {
    if relative.starts_with('/') {
        let rewritten = rewrite_alias_prefix(relative, alias_rewrite);
        return clean_path_buf(Path::new(&rewritten)).to_string_lossy().into_owned();
    }
    for base in package.ancestors() {
        let candidate = clean_path_buf(&base.join(relative));
        if candidate.exists() {
            return candidate.to_string_lossy().into_owned();
        }
    }
    if let Some(root) = manifest_root {
        let candidate = clean_path_buf(&root.join(relative));
        if candidate.exists() {
            return candidate.to_string_lossy().into_owned();
        }
    }
    clean_path_buf(&package.join(relative)).to_string_lossy().into_owned()
}

fn intermediate_reads(path: &Path, package: &str, deps: &mut nanorust::depinfo::DepInfo) -> Result<(), String> {
    let directory = path.parent().ok_or("missing profile directory")?;
    let profile = if directory.ends_with("examples") {
        directory.parent().ok_or("missing profile directory")?
    } else {
        directory
    };
    let build = profile.join("build").join(package);
    let name = path
        .file_name()
        .and_then(|name| name.to_str())
        .ok_or("missing dep-info name")?
        .replace('-', "_");
    let stem = name.strip_suffix(".d").unwrap_or(&name);
    let bare = stem.strip_prefix("lib");
    let mut found = false;
    for entry in fs::read_dir(&build).map_err(|error| format!("{}: {error}", build.display()))? {
        let entry = entry.map_err(|error| error.to_string())?;
        let hash = entry.file_name();
        let hash_str = hash.to_str();
        let out_dir = entry.path().join("out");
        let mut candidates = vec![out_dir.join(&name)];
        if let Some(h) = hash_str {
            candidates.push(out_dir.join(format!("{stem}-{h}.d")));
        }
        if let Some(b) = bare {
            candidates.push(out_dir.join(format!("{b}.d")));
            if let Some(h) = hash_str {
                candidates.push(out_dir.join(format!("{b}-{h}.d")));
            }
        }
        for candidate in candidates {
            let text = match fs::read_to_string(&candidate) {
                Ok(text) => text,
                Err(error) if error.kind() == std::io::ErrorKind::NotFound => continue,
                Err(error) => return Err(format!("{}: {error}", candidate.display())),
            };
            let parsed = nanorust::depinfo::parse(&text).map_err(|error| format!("{}: {error}", candidate.display()))?;
            deps.env.extend(parsed.env);
            found = true;
        }
    }
    if !found {
        return Err(format!("no rustc dep-info for {}", path.display()));
    }
    Ok(())
}

pub fn record(
    plan: &Plan,
    units: &Units,
    started_nanos: i64,
    units_dir: Option<&Path>,
    driver_env: Vec<(String, String)>,
    generated_lock: Option<&Path>,
) -> Result<usize, String> {
    let units_file = crate::direct::units_path(plan);
    let held = units_file.with_extension("units-held");
    let previous = fs::read(&units_file)
        .or_else(|_| fs::read(&held))
        .ok()
        .and_then(|bytes| crate::direct::decode_bytes(&bytes));
    let _ = fs::remove_file(&units_file);
    let _ = fs::remove_file(crate::direct::index_path(&units_file));
    let _ = fs::remove_file(&held);
    let mut dep_infos: BTreeMap<String, (String, bool)> = BTreeMap::new();
    for (candidates, manifest, custom_build) in &units.candidates {
        let found = candidates
            .iter()
            .find(|candidate| Path::new(candidate).is_file())
            .ok_or_else(|| format!("no dep-info among {candidates:?}"))?;
        let entry = dep_infos.entry(found.clone()).or_insert_with(|| (manifest.clone(), *custom_build));
        entry.1 |= *custom_build;
    }
    let config = Config::from_env();
    let cargo_home = crate::worktree::canonical_path(Path::new(&crate::wrapper::cargo_home()));
    let manifest_root_ref = plan.worktree().map(|(_, manifest, _)| manifest.as_path());
    let alias_pair: Option<(String, String)> = plan.worktree().and_then(|(ws, _, _)| {
        let root = config.store.as_ref()?;
        let store = crate::store::Store::open_existing(root).ok()?;
        let ws_plain = nanorust::roots::plain(&ws.to_string_lossy());
        Some((store.ws_alias_path(&ws_plain), ws_plain))
    });
    let alias_rewrite = alias_pair.as_ref().map(|(a, w)| (a.as_str(), w.as_str()));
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
    let mut script_excluded_files: BTreeSet<String> = BTreeSet::new();
    let mut script_excluded_dirs: Vec<String> = Vec::new();
    let mut reads = BTreeSet::new();
    for (dep_info, (manifest, custom_build)) in &dep_infos {
        let text = fs::read_to_string(dep_info).map_err(|error| format!("{dep_info}: {error}"))?;
        let mut parsed = nanorust::depinfo::parse(&text).map_err(|error| format!("{dep_info}: {error}"))?;
        let dep_path = Path::new(dep_info);
        let is_intermediate = dep_path
            .parent()
            .is_some_and(|parent| parent.ends_with("out") || parent.ends_with("deps"));
        if !is_intermediate && text.lines().nth(1).is_none() {
            let (id, _) = units
                .manifests
                .iter()
                .find(|(_, path)| *path == manifest)
                .ok_or("missing package")?;
            intermediate_reads(dep_path, &crate::runfast::package_name(id, manifest), &mut parsed)?;
        }
        for (name, _) in parsed.env {
            if volatile(&name) {
                if name.contains('\\') {
                    return Err("escaped volatile variable name".to_string());
                }
                reads.insert(name);
            }
        }
        paths.insert(dep_info.clone());
        let base = Path::new(manifest).parent().map_or_else(|| PathBuf::from("/"), Path::to_path_buf);
        for file in parsed.files {
            let resolved = resolve(&file, &base, manifest_root_ref, alias_rewrite);
            if *custom_build {
                script_excluded_files.insert(nanorust_syntax::crate_table::normalize(&resolved));
            }
            paths.insert(resolved);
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
        let directives = nanorust::derive::directives(&stdout);
        reads.extend(directives.env.into_iter().filter(|name| volatile(name)));
        if directives.changed.is_empty() {
            if build_script_reads_files(&directory) {
                script_excluded_dirs.push(nanorust_syntax::crate_table::normalize(&directory.to_string_lossy()));
            }
            walk(&directory, &mut paths)?;
        } else {
            for path in directives.changed {
                let full = clean_path_buf(&directory.join(&path));
                if full.is_dir() {
                    script_excluded_dirs.push(nanorust_syntax::crate_table::normalize(&full.to_string_lossy()));
                    walk(&full, &mut paths)?;
                } else {
                    let text = full.to_string_lossy().into_owned();
                    script_excluded_files.insert(nanorust_syntax::crate_table::normalize(&text));
                    paths.insert(text);
                }
            }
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
    let target = units
        .outputs
        .iter()
        .next()
        .and_then(|output| {
            Path::new(output)
                .ancestors()
                .find(|directory| directory.join("CACHEDIR.TAG").is_file())
                .map(Path::to_path_buf)
        })
        .or_else(|| plan.worktree().map(|(_, manifest, _)| plan.target_root(manifest)));
    let path_vec: Vec<String> = paths.into_iter().collect();
    let rec_threads = max_workers()
        .min(STAT_THREADS_MAX)
        .min(path_vec.len().div_ceil(STAT_CHUNK_MIN))
        .max(1);
    #[cfg(target_os = "linux")]
    let (rec_ws_prefix, rec_ws_fd) = {
        use std::os::unix::ffi::OsStrExt;
        let root_path = plan.worktree().map(|(ws, _, _)| ws.as_path()).unwrap_or(cwd.as_path());
        let raw_prefix = root_path.as_os_str().as_bytes();
        let trimmed = raw_prefix.strip_suffix(b"/").unwrap_or(raw_prefix).to_vec();
        let fd = if trimmed.len() > 1 {
            crate::store::DirFd::open(root_path)
        } else {
            None
        };
        (trimmed, fd)
    };
    let target_ref = target.as_deref();
    let mut stamps: Vec<Stamp> = vec![Stamp::ABSENT; path_vec.len()];
    let changed_err: std::sync::Mutex<Option<String>> = std::sync::Mutex::new(None);
    let aborted = std::sync::atomic::AtomicBool::new(false);
    if rec_threads == 1 {
        #[cfg(target_os = "linux")]
        let mut scratch = CachedStatScratch::new();
        #[cfg(target_os = "linux")]
        let mut cache = rec_ws_fd.as_ref().map(crate::store::ParentFdCache::new);
        for (idx, path) in path_vec.iter().enumerate() {
            #[cfg(target_os = "linux")]
            let (mut s, is_dir) = if let Some(ref mut c) = cache {
                stamp_cached(path.as_bytes(), &rec_ws_prefix, c, &mut scratch)
            } else {
                let p = Path::new(path);
                (stamp(p), p.is_dir())
            };
            #[cfg(not(target_os = "linux"))]
            let (mut s, is_dir) = {
                let p = Path::new(path);
                (stamp(p), p.is_dir())
            };
            let produced = target_ref.is_some_and(|t| Path::new(path).starts_with(t));
            if s != Stamp::ABSENT && (s.mtime >= started_nanos || s.ctime >= started_nanos) && !produced && !is_dir {
                return Err(format!("{path} changed while the build ran"));
            }
            if produced && s != Stamp::ABSENT {
                s.ctime = journal::CTIME_ANY;
                if path.ends_with(".d") {
                    s.mtime = journal::MTIME_ANY;
                }
            }
            stamps[idx] = s;
        }
    } else {
        let chunk = path_vec.len().div_ceil(rec_threads);
        std::thread::scope(|scope| {
            let mut offset = 0usize;
            for slice in stamps.chunks_mut(chunk) {
                let start = offset;
                let end = start + slice.len();
                offset = end;
                let (path_vec, changed_err, aborted) = (&path_vec, &changed_err, &aborted);
                #[cfg(target_os = "linux")]
                let (ws_prefix_ref, ws_fd_ref) = (&rec_ws_prefix, rec_ws_fd.as_ref());
                scope.spawn(move || {
                    #[cfg(target_os = "linux")]
                    let mut scratch = CachedStatScratch::new();
                    #[cfg(target_os = "linux")]
                    let mut cache = ws_fd_ref.map(crate::store::ParentFdCache::new);
                    for (local_i, path) in path_vec[start..end].iter().enumerate() {
                        if aborted.load(std::sync::atomic::Ordering::Relaxed) {
                            return;
                        }
                        #[cfg(target_os = "linux")]
                        let (mut s, is_dir) = if let Some(ref mut c) = cache {
                            stamp_cached(path.as_bytes(), ws_prefix_ref, c, &mut scratch)
                        } else {
                            let p = Path::new(path);
                            (stamp(p), p.is_dir())
                        };
                        #[cfg(not(target_os = "linux"))]
                        let (mut s, is_dir) = {
                            let p = Path::new(path);
                            (stamp(p), p.is_dir())
                        };
                        let produced = target_ref.is_some_and(|t| Path::new(path).starts_with(t));
                        if s != Stamp::ABSENT && (s.mtime >= started_nanos || s.ctime >= started_nanos) && !produced && !is_dir {
                            if let Ok(mut slot) = changed_err.lock()
                                && slot.is_none()
                            {
                                *slot = Some(format!("{path} changed while the build ran"));
                            }
                            aborted.store(true, std::sync::atomic::Ordering::Relaxed);
                            return;
                        }
                        if produced && s != Stamp::ABSENT {
                            s.ctime = journal::CTIME_ANY;
                            if path.ends_with(".d") {
                                s.mtime = journal::MTIME_ANY;
                            }
                        }
                        slice[local_i] = s;
                    }
                });
            }
        });
        if let Ok(mut slot) = changed_err.into_inner()
            && let Some(err) = slot.take()
        {
            return Err(err);
        }
    }
    let entries: Vec<(String, Stamp)> = path_vec.into_iter().zip(stamps).collect();
    let count = entries.len();
    let mut env = String::new();
    for name in reads {
        env.push_str(&name);
        env.push('\0');
    }
    let mut bytes = journal::encode(&plan.environment, &entries);
    append_env(&mut bytes, &env);
    crate::store::write_atomic(&plan.path, &bytes, 0o644).map_err(|error| error.to_string())?;
    let neutral_file = neutral_path(plan);
    let mut neutral_digests: BTreeMap<String, Digest> = BTreeMap::new();
    if crate::neutral::enabled()
        && let Some(ws_path) = plan
            .worktree()
            .map(|(ws, _, _)| ws.clone())
            .or_else(|| crate::worktree::workspace_root(&cwd))
        && let Some(ws_str) = ws_path.to_str()
    {
        if let Some(target) = &target {
            script_excluded_dirs.push(nanorust_syntax::crate_table::normalize(&target.to_string_lossy()));
        }
        let (digests, _) = crate::neutral::collect_workspace_digests(&units.crates, ws_str, &script_excluded_dirs, &script_excluded_files)
            .unwrap_or_default();
        if digests.is_empty() {
            let _ = fs::remove_file(&neutral_file);
        } else {
            let _ = crate::store::write_atomic(&neutral_file, &crate::neutral::encode_journal(&digests), 0o644);
        }
        neutral_digests = digests;
    } else {
        let _ = fs::remove_file(&neutral_file);
    }
    if let Some(directory) = units_dir {
        match crate::direct::collect(directory, previous, driver_env, &units.outputs, &units_file) {
            Ok(recorded) => {
                if crate::store::write_atomic(&units_file, &crate::direct::encode_bytes(&recorded), 0o644).is_ok() {
                    crate::direct::write_index(&units_file, &recorded);
                }
            }
            Err(reason) if config.debug => eprintln!("nanorust: debug: no unit record: {reason}"),
            Err(_) => {}
        }
    }
    if !plan.no_store
        && let (Some((ws, manifest, key)), Some(target), Some(root)) = (plan.worktree(), &target, &config.store)
        && let Ok(store) = crate::store::Store::open(root)
    {
        let all: BTreeSet<String> = entries.iter().map(|(path, _)| path.clone()).collect();
        let mut fallback_outputs: BTreeSet<String> = units
            .artifacts
            .iter()
            .filter(|(pkg_manifest, _)| !Path::new(pkg_manifest).starts_with(&cargo_home))
            .flat_map(|(_, files)| files.iter().cloned())
            .collect();
        if fallback_outputs.is_empty() {
            fallback_outputs = units.artifacts.iter().flat_map(|(_, files)| files.iter().cloned()).collect();
        }
        let dep_outputs: Vec<String> = units
            .artifacts
            .iter()
            .filter(|(pkg_manifest, _)| Path::new(pkg_manifest).starts_with(&cargo_home))
            .flat_map(|(_, files)| files.iter().cloned())
            .collect();
        let (outcome, dep_outcome) = std::thread::scope(|scope| {
            let wt_handle = scope.spawn(|| {
                crate::worktree::record(
                    &store,
                    ws,
                    key,
                    &all,
                    &units.outputs,
                    &fallback_outputs,
                    target,
                    &neutral_digests,
                    &env,
                    generated_lock,
                )
            });
            let dep_res = if dep_outputs.is_empty() {
                None
            } else {
                crate::worktree::record_dep_bundle(plan, &store, ws, manifest, target, &dep_outputs, &env)
            };
            let wt_res = wt_handle.join().unwrap_or_else(|_| Err("worktree record panicked".to_string()));
            (wt_res, dep_res)
        });
        if config.debug {
            match outcome {
                Ok(rows) => eprintln!("nanorust: debug: worktree record of {rows} rows"),
                Err(reason) => eprintln!("nanorust: debug: no worktree record: {reason}"),
            }
            if let Some(count) = dep_outcome {
                eprintln!("nanorust: debug: dep bundle recorded ({count} artifacts)");
            }
        }
    }
    Ok(count)
}

pub fn restore_with_hint(plan: &Plan, hint: Option<&Path>) -> Option<String> {
    let (ws, manifest, key) = plan.worktree()?;
    let root = Config::from_env().store?;
    let store = crate::store::Store::open_existing(&root).ok()?;
    crate::worktree::restore_with_hint(plan, &store, ws, manifest, key, hint)
}

pub fn forget(plan: &Plan) {
    let _ = fs::remove_file(&plan.path);
    let _ = fs::remove_file(neutral_path(plan));
}
