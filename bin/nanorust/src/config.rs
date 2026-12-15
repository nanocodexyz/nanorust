use nanorust::policy::Mode;
use std::env;
use std::path::{Path, PathBuf};
use std::sync::{Arc, Mutex};

pub const PINNED_TOOLCHAIN: &str = "nightly-2026-11-13";
#[cfg(target_os = "macos")]
pub const BACKEND_FILE: &str = "librustc_codegen_nanorust.dylib";
#[cfg(target_os = "windows")]
pub const BACKEND_FILE: &str = "rustc_codegen_nanorust.dll";
#[cfg(all(not(target_os = "macos"), not(target_os = "windows")))]
pub const BACKEND_FILE: &str = "librustc_codegen_nanorust.so";

#[derive(Clone, Debug)]
pub struct Config {
    pub home: PathBuf,
    pub store: Option<PathBuf>,
    pub mode: Mode,
    pub backend: Option<PathBuf>,
    pub backend_commit: Option<String>,
    pub llvm_crates: Vec<String>,
    pub build_log: Option<PathBuf>,
    pub debug: bool,
    pub host_units_llvm: bool,
    pub cold_front: bool,
    pub no_rustc: bool,
    pub trace_rustc: bool,
    pub test_jit: bool,
    pub native: bool,
    pub standalone: bool,
}

pub fn home_dir() -> PathBuf {
    env::var_os("HOME").map(PathBuf::from).unwrap_or_else(|| PathBuf::from("/"))
}

pub fn nanorust_home() -> PathBuf {
    match env::var_os("NANORUST_HOME") {
        Some(home) if !home.is_empty() => PathBuf::from(home),
        _ => home_dir().join(".nanorust"),
    }
}

pub fn installed_backend(home: &Path) -> Option<PathBuf> {
    let pointer = home.join("backend").join("current");
    let text = std::fs::read_to_string(pointer).ok()?;
    let path = PathBuf::from(text.lines().next()?.trim());
    path.is_file().then_some(path)
}

pub fn sibling_backend() -> Option<PathBuf> {
    let exe = env::current_exe().ok()?;
    if let Some(dir) = exe.parent() {
        let candidate = dir.join(BACKEND_FILE);
        if candidate.is_file() {
            return Some(candidate);
        }
    }
    let resolved = std::fs::canonicalize(&exe).ok()?;
    let candidate = resolved.parent()?.join(BACKEND_FILE);
    candidate.is_file().then_some(candidate)
}

pub fn installed_commit(home: &Path) -> Option<String> {
    let pointer = home.join("backend").join("current");
    let text = std::fs::read_to_string(pointer).ok()?;
    text.lines()
        .nth(2)
        .map(|line| line.trim().to_string())
        .filter(|commit| !commit.is_empty())
}

pub fn commit_of(version: &str) -> Option<&str> {
    version.lines().find_map(|line| line.strip_prefix("commit-hash: ")).map(str::trim)
}

pub fn is_nightly_rustc(version: &str) -> bool {
    version.lines().any(|line| {
        line.strip_prefix("release: ")
            .is_some_and(|release| release.contains("-nightly") || release.contains("-dev"))
    })
}

pub fn installed_toolchain(home: &Path) -> String {
    let pointer = home.join("backend").join("current");
    std::fs::read_to_string(pointer)
        .ok()
        .and_then(|text| text.lines().nth(1).map(|line| line.trim().to_string()))
        .filter(|name| !name.is_empty())
        .unwrap_or_else(|| PINNED_TOOLCHAIN.to_string())
}

pub fn env_flag(name: &str) -> bool {
    env::var(name).is_ok_and(|value| {
        let trimmed = value.trim();
        trimmed == "1" || trimmed.eq_ignore_ascii_case("true") || trimmed.eq_ignore_ascii_case("yes") || trimmed.eq_ignore_ascii_case("on")
    })
}

fn flag(name: &str) -> bool {
    env_flag(name)
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FileStamp {
    pub dev: u64,
    pub ino: u64,
    pub size: u64,
    pub mtime: i64,
    pub mtime_nsec: i64,
}

#[cfg(unix)]
pub fn file_stamp(path: &Path) -> Option<FileStamp> {
    use std::os::unix::fs::MetadataExt;
    let metadata = std::fs::metadata(path).ok()?;
    Some(FileStamp {
        dev: metadata.dev(),
        ino: metadata.ino(),
        size: metadata.size(),
        mtime: metadata.mtime(),
        mtime_nsec: metadata.mtime_nsec(),
    })
}

#[cfg(not(unix))]
pub fn file_stamp(path: &Path) -> Option<FileStamp> {
    let metadata = std::fs::metadata(path).ok()?;
    let modified = metadata
        .modified()
        .ok()
        .and_then(|time| time.duration_since(std::time::UNIX_EPOCH).ok())
        .map_or((0, 0), |duration| (duration.as_secs() as i64, i64::from(duration.subsec_nanos())));
    Some(FileStamp {
        dev: 0,
        ino: 0,
        size: metadata.len(),
        mtime: modified.0,
        mtime_nsec: modified.1,
    })
}

#[derive(Default)]
struct TokenFileCache {
    stamp: Option<FileStamp>,
    token: Option<String>,
}

pub struct TokenFile {
    path: PathBuf,
    cache: Mutex<TokenFileCache>,
}

impl TokenFile {
    pub fn new(path: PathBuf) -> TokenFile {
        let file = TokenFile {
            path,
            cache: Mutex::new(TokenFileCache::default()),
        };
        let _ = file.current();
        file
    }

    pub fn path(&self) -> &Path {
        &self.path
    }

    pub fn current(&self) -> Option<String> {
        let stamp = file_stamp(&self.path);
        let mut cache = self.cache.lock().unwrap_or_else(|poisoned| poisoned.into_inner());
        if stamp.is_none() {
            cache.stamp = None;
            cache.token = None;
            return None;
        }
        if cache.stamp != stamp {
            cache.token = std::fs::read_to_string(&self.path)
                .ok()
                .and_then(|text| nanorust::remote::parse_token(&text));
            cache.stamp = stamp;
        }
        cache.token.clone()
    }
}

#[derive(Clone)]
pub enum TokenSource {
    Static(String),
    File(Arc<TokenFile>),
}

impl TokenSource {
    pub fn from_env() -> Option<TokenSource> {
        if let Ok(token) = env::var(nanorust::remote::ENV_TOKEN)
            && !token.is_empty()
        {
            return Some(TokenSource::Static(token));
        }
        let path = env::var_os(nanorust::remote::ENV_TOKEN_FILE).filter(|value| !value.is_empty())?;
        Some(TokenSource::File(Arc::new(TokenFile::new(PathBuf::from(path)))))
    }

    pub fn current(&self) -> Option<String> {
        match self {
            TokenSource::Static(token) => Some(token.clone()),
            TokenSource::File(file) => file.current(),
        }
    }

    pub fn set_key(&self) -> String {
        match self {
            TokenSource::Static(token) => token.clone(),
            TokenSource::File(file) => format!("file:{}", file.path().display()),
        }
    }
}

impl Config {
    pub fn from_env() -> Config {
        let home = nanorust_home();
        let store = if flag("NANORUST_NO_STORE") {
            None
        } else {
            Some(
                env::var_os("NANORUST_STORE")
                    .filter(|value| !value.is_empty())
                    .map(PathBuf::from)
                    .unwrap_or_else(|| home.join("store")),
            )
        };
        let mode = match env::var("NANORUST_MODE").as_deref() {
            Ok("llvm") => Mode::Llvm,
            _ => Mode::Auto,
        };
        let (backend, backend_commit) = match env::var_os("NANORUST_BACKEND") {
            Some(path) if !path.is_empty() => (Some(PathBuf::from(path)), None),
            _ => match installed_backend(&home) {
                Some(path) => (Some(path), installed_commit(&home)),
                None => (sibling_backend(), None),
            },
        };
        let llvm_crates = env::var("NANORUST_LLVM_CRATES")
            .unwrap_or_default()
            .split(',')
            .map(str::trim)
            .filter(|name| !name.is_empty())
            .map(|name| name.replace('-', "_"))
            .collect();
        let build_log = env::var_os("NANORUST_BUILD_LOG")
            .filter(|value| !value.is_empty())
            .map(PathBuf::from);
        let no_rustc = flag("NANORUST_NO_RUSTC");
        let cold_front = no_rustc || flag("NANORUST_COLD_FRONT");
        let trace_rustc = flag("NANORUST_TRACE_RUSTC");
        let test_jit = flag("NANORUST_TEST_JIT");
        let standalone = flag("NANORUST_STANDALONE");
        let native = standalone || flag("NANORUST_NATIVE");
        Config {
            home,
            store,
            mode,
            backend,
            backend_commit,
            llvm_crates,
            build_log,
            debug: flag("NANORUST_DEBUG"),
            host_units_llvm: env::var("NANORUST_HOST_UNITS").is_ok_and(|value| value == "llvm"),
            cold_front,
            no_rustc,
            trace_rustc,
            test_jit,
            native,
            standalone,
        }
    }
}
