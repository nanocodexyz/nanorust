use std::env;
use std::path::{Path, PathBuf};
use std::sync::{Arc, Mutex};

#[derive(Clone, Debug)]
pub struct Config {
    pub home: PathBuf,
    pub store: PathBuf,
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

pub fn env_flag(name: &str) -> bool {
    env::var(name).is_ok_and(|value| {
        let trimmed = value.trim();
        trimmed == "1" || trimmed.eq_ignore_ascii_case("true") || trimmed.eq_ignore_ascii_case("yes") || trimmed.eq_ignore_ascii_case("on")
    })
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
        let store = env::var_os("NANORUST_STORE")
            .filter(|value| !value.is_empty())
            .map(PathBuf::from)
            .unwrap_or_else(|| home.join("store"));
        Config { home, store }
    }
}
