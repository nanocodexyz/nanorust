use std::fs;
use std::path::{Path, PathBuf};
use std::time::{Duration, SystemTime};

pub const DIRECTORY: &str = "functions";
pub const USED_STAMP: &str = "used";
pub const ENV_ROOT: &str = "NANORUST_FNCACHE";
pub const ENV_IDENTITIES: &str = "NANORUST_FNIDS";
pub const SALT_AGE_MAX: Duration = Duration::from_secs(3 * 24 * 3600);

pub fn root(store_root: &Path) -> PathBuf {
    store_root.join(DIRECTORY)
}

pub fn enabled() -> bool {
    std::env::var(ENV_ROOT).map_or(true, |value| !value.is_empty() && value != "0")
}

pub fn identities_supported(target: Option<&str>) -> bool {
    match target {
        Some(triple) => {
            triple.contains("linux")
                || triple.contains("darwin")
                || triple.contains("freebsd")
                || triple.contains("netbsd")
                || triple.contains("openbsd")
        }
        None => cfg!(any(
            target_os = "linux",
            target_os = "macos",
            target_os = "freebsd",
            target_os = "netbsd",
            target_os = "openbsd"
        )),
    }
}

pub fn total_bytes(store_root: &Path) -> u64 {
    bytes_under(&root(store_root))
}

fn bytes_under(directory: &Path) -> u64 {
    let Ok(entries) = fs::read_dir(directory) else { return 0 };
    let mut total = 0u64;
    for entry in entries.filter_map(Result::ok) {
        let Ok(metadata) = entry.metadata() else { continue };
        total += if metadata.is_dir() {
            bytes_under(&entry.path())
        } else {
            metadata.len()
        };
    }
    total
}

pub struct Collected {
    pub removed: u64,
    pub kept: u64,
    pub freed_bytes: u64,
}

pub fn gc(store_root: &Path, now: SystemTime) -> Collected {
    let mut collected = Collected {
        removed: 0,
        kept: 0,
        freed_bytes: 0,
    };
    let Ok(entries) = fs::read_dir(root(store_root)) else {
        return collected;
    };
    let mut salts: Vec<PathBuf> = entries
        .filter_map(Result::ok)
        .map(|entry| entry.path())
        .filter(|path| path.is_dir())
        .collect();
    salts.sort();
    for salt in salts {
        let used = fs::metadata(salt.join(USED_STAMP))
            .and_then(|metadata| metadata.modified())
            .ok()
            .and_then(|modified| now.duration_since(modified).ok());
        let stale = used.is_none_or(|elapsed| elapsed >= SALT_AGE_MAX);
        if !stale {
            collected.kept += 1;
            continue;
        }
        let bytes = bytes_under(&salt);
        if fs::remove_dir_all(&salt).is_ok() {
            collected.removed += 1;
            collected.freed_bytes += bytes;
        }
    }
    collected
}
