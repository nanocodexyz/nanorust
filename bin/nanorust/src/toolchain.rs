use crate::store::{Store, io_at, temporary_name, write_atomic};
use nanorust::sha256::Sha256;
use std::fs;
use std::os::unix::fs::MetadataExt;
use std::path::{Path, PathBuf};
use std::process::Command;

#[derive(Clone, Debug)]
pub struct Toolchain {
    pub version: String,
    pub sysroot: String,
}

#[derive(Debug)]
pub enum ToolchainError {
    Spawn(PathBuf, std::io::Error),
    Failed(PathBuf, String),
}

impl std::fmt::Display for ToolchainError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            ToolchainError::Spawn(path, error) => write!(formatter, "cannot run {}: {error}", path.display()),
            ToolchainError::Failed(path, what) => write!(formatter, "{} failed: {what}", path.display()),
        }
    }
}

fn ask(rustc: &Path, args: &[&str]) -> Result<String, ToolchainError> {
    let output = Command::new(rustc)
        .args(args)
        .output()
        .map_err(|error| ToolchainError::Spawn(rustc.to_path_buf(), error))?;
    if !output.status.success() {
        return Err(ToolchainError::Failed(
            rustc.to_path_buf(),
            String::from_utf8_lossy(&output.stderr).trim().to_string(),
        ));
    }
    String::from_utf8(output.stdout).map_err(|_| ToolchainError::Failed(rustc.to_path_buf(), "output is not UTF-8".to_string()))
}

pub fn identify(store_home: &Path, rustc: &Path) -> Result<Toolchain, ToolchainError> {
    if let (Ok(cached_rustc), Ok(cached_sysroot), Ok(cached_version)) = (
        std::env::var("NANORUST_CACHED_RUSTC"),
        std::env::var("NANORUST_CACHED_SYSROOT"),
        std::env::var("NANORUST_CACHED_VERSION"),
    ) && Path::new(&cached_rustc) == rustc
        && !cached_sysroot.is_empty()
        && !cached_version.is_empty()
    {
        return Ok(Toolchain {
            version: cached_version,
            sysroot: cached_sysroot,
        });
    }
    let resolved = fs::canonicalize(rustc).unwrap_or_else(|_| rustc.to_path_buf());
    let stamp = fs::metadata(&resolved).ok().map(|metadata| {
        let mut hasher = Sha256::new();
        hasher.field("path", resolved.as_os_str().as_encoded_bytes());
        hasher.field("given", rustc.as_os_str().as_encoded_bytes());
        hasher.field("device", &metadata.dev().to_le_bytes());
        hasher.field("inode", &metadata.ino().to_le_bytes());
        hasher.field("size", &metadata.size().to_le_bytes());
        hasher.field("mtime", &crate::store::mtime_nanos(&metadata).to_le_bytes());
        hasher.field("toolchain", std::env::var("RUSTUP_TOOLCHAIN").unwrap_or_default().as_bytes());
        hasher.finish()
    });
    let proxy = resolved
        .file_name()
        .is_some_and(|name| name.to_string_lossy().starts_with("rustup"));
    let record = stamp
        .filter(|_| !proxy)
        .map(|stamp| store_home.join("toolchains").join(stamp.hex()));
    if let Some(record) = &record
        && let Ok(text) = fs::read_to_string(record)
        && let Some((sysroot, version)) = text.split_once('\n')
        && !version.is_empty()
    {
        return Ok(Toolchain {
            version: version.to_string(),
            sysroot: sysroot.to_string(),
        });
    }
    let version = ask(rustc, &["-vV"])?;
    let sysroot = ask(rustc, &["--print", "sysroot"])?.trim().to_string();
    if let Some(record) = &record {
        let _ = write_atomic(record, format!("{sysroot}\n{version}").as_bytes(), 0o644);
    }
    Ok(Toolchain { version, sysroot })
}

pub const BACKEND_NAME_HEX_CHARS: usize = 16;

pub fn host_of(version: &str) -> Option<&str> {
    version.lines().find_map(|line| line.strip_prefix("host: ")).map(str::trim)
}

pub fn backend_argument(store: Option<&Store>, toolchain: Option<&Toolchain>, backend: &Path) -> String {
    let by_path = backend.display().to_string();
    let (Some(store), Some(toolchain)) = (store, toolchain) else {
        return by_path;
    };
    if std::env::var("NANORUST_BACKEND_BY_PATH").is_ok_and(|value| value == "1") {
        return by_path;
    }
    let (Some(host), Ok(digest)) = (host_of(&toolchain.version), store.file_digest(backend)) else {
        return by_path;
    };
    let name = format!("nanorust_{}", &digest.hex()[..BACKEND_NAME_HEX_CHARS]);
    let directory = Path::new(&toolchain.sysroot)
        .join("lib")
        .join("rustlib")
        .join(host)
        .join("codegen-backends");
    let file = format!(
        "{}rustc_codegen_{name}{}",
        std::env::consts::DLL_PREFIX,
        std::env::consts::DLL_SUFFIX
    );
    let installed = directory.join(file);
    if installed.is_file() || install_backend(backend, &directory, &installed).is_ok() {
        name
    } else {
        by_path
    }
}

pub const INSTALLED_BACKEND_AGE_MAX: std::time::Duration = std::time::Duration::from_secs(24 * 3600);

fn prune_backends(directory: &Path) {
    let Ok(entries) = fs::read_dir(directory) else { return };
    let prefix = format!("{}rustc_codegen_nanorust_", std::env::consts::DLL_PREFIX);
    for entry in entries.flatten() {
        let name = entry.file_name().to_string_lossy().into_owned();
        let stale = entry
            .metadata()
            .and_then(|metadata| metadata.modified())
            .ok()
            .and_then(|modified| std::time::SystemTime::now().duration_since(modified).ok())
            .is_some_and(|age| age >= INSTALLED_BACKEND_AGE_MAX);
        if name.starts_with(&prefix) && name.ends_with(std::env::consts::DLL_SUFFIX) && stale {
            let _ = fs::remove_file(entry.path());
        }
    }
}

fn install_backend(backend: &Path, directory: &Path, installed: &Path) -> std::io::Result<()> {
    fs::create_dir_all(directory)?;
    prune_backends(directory);
    let temporary = directory.join(temporary_name("backend"));
    let copied = fs::copy(backend, &temporary).and_then(|_| fs::rename(&temporary, installed));
    if copied.is_err() {
        let _ = fs::remove_file(&temporary);
    }
    copied
}

pub fn resolve_program(program: &str) -> Option<PathBuf> {
    if program.contains('/') {
        let path = PathBuf::from(program);
        return path.is_file().then_some(path);
    }
    let paths = std::env::var_os("PATH")?;
    std::env::split_paths(&paths)
        .map(|directory| directory.join(program))
        .find(|candidate| candidate.is_file())
}

pub fn linker_identity(store: &Store, linker: Option<&str>) -> Result<String, String> {
    let program = linker.unwrap_or("cc");
    if let (Ok(cached_key), Ok(cached_id)) = (
        std::env::var("NANORUST_CACHED_LINKER_KEY"),
        std::env::var("NANORUST_CACHED_LINKER_ID"),
    ) && cached_key == program
        && !cached_id.is_empty()
    {
        return Ok(cached_id);
    }
    let mut identity = String::new();
    let resolved = resolve_program(program).ok_or_else(|| format!("linker {program} not found"))?;
    let canonical = fs::canonicalize(&resolved).map_err(|error| io_at(&resolved)(error).to_string())?;
    let digest = store.file_digest(&canonical).map_err(|error| error.to_string())?;
    identity.push_str(&format!("linker {} {digest}\n", canonical.display()));
    if let Some(path) = crate::wrapper::nanorust_linker()
        && let Ok(canonical) = fs::canonicalize(&path)
        && let Ok(digest) = store.file_digest(&canonical)
    {
        identity.push_str(&format!(
            "nanorust-ld {} {digest}
",
            canonical.display()
        ));
    }
    for helper in ["ld", "ld.lld", "ld.gold", "ld.bfd", "mold"] {
        if let Some(path) = resolve_program(helper)
            && let Ok(canonical) = fs::canonicalize(&path)
            && let Ok(digest) = store.file_digest(&canonical)
        {
            identity.push_str(&format!("{helper} {} {digest}\n", canonical.display()));
        }
    }
    for library in SYSTEM_LIBRARIES {
        let path = Path::new(library);
        if let Ok(canonical) = fs::canonicalize(path)
            && let Ok(digest) = store.file_digest(&canonical)
        {
            identity.push_str(&format!("system {} {digest}\n", canonical.display()));
        }
    }
    Ok(identity)
}

const SYSTEM_LIBRARIES: [&str; 6] = [
    "/lib/x86_64-linux-gnu/libc.so.6",
    "/lib/aarch64-linux-gnu/libc.so.6",
    "/usr/lib64/libc.so.6",
    "/usr/lib/x86_64-linux-gnu/libc_nonshared.a",
    "/usr/lib/aarch64-linux-gnu/libc_nonshared.a",
    "/usr/lib/libSystem.B.tbd",
];
