use crate::store::{Store, io_at, write_atomic};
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
    let mut identity = String::new();
    let resolved = resolve_program(program).ok_or_else(|| format!("linker {program} not found"))?;
    let canonical = fs::canonicalize(&resolved).map_err(|error| io_at(&resolved)(error).to_string())?;
    let digest = store.file_digest(&canonical).map_err(|error| error.to_string())?;
    identity.push_str(&format!("linker {} {digest}\n", canonical.display()));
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
