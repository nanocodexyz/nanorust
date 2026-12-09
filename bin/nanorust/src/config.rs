use nanorust::policy::Mode;
use std::env;
use std::path::{Path, PathBuf};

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
            _ => (installed_backend(&home), installed_commit(&home)),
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
        }
    }
}
