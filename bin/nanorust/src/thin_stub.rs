use crate::remote::constant_time_eq;
use crate::sha256::{DIGEST_BYTES, Digest, Sha256};
use std::fmt;
use std::fs;
use std::io::{self, Read};
use std::os::unix::fs::PermissionsExt;
use std::path::{Path, PathBuf};

pub const POINTER_STUB_MAGIC: &[u8; 8] = b"NRSTUB01";
pub const POINTER_STUB_VERSION: u16 = 1;
pub const POINTER_STUB_PAYLOAD_BYTES: usize = 76;
pub const POINTER_STUB_BYTES: usize = 108;
pub const EXEC_STUB_MARKER: &str = "# NRXSTUB1";
pub const EXEC_STUB_MAX_BYTES: usize = 512;
pub const SHEBANG_LINE_BYTES_MAX: usize = 120;
pub const EXEC_STUB_BIN_NAME: &str = "nanorust-exec-stub";

const POINTER_INTEGRITY_DOMAIN: &[u8] = b"NRSTUB01:integrity:v1";
const EXEC_INTEGRITY_DOMAIN: &[u8] = b"NRXSTUB1:integrity:v1";
const HASH_CHUNK_BYTES: usize = 64 * 1024;

const _: () = assert!(POINTER_STUB_PAYLOAD_BYTES + DIGEST_BYTES == POINTER_STUB_BYTES);

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
#[repr(u8)]
pub enum ArtifactKind {
    Other = 0,
    Obj = 1,
    Nrx = 2,
    Archive = 3,
    Rlib = 4,
    Rmeta = 5,
    SharedLib = 6,
    Executable = 7,
}

impl ArtifactKind {
    pub fn from_u8(raw: u8) -> Option<Self> {
        match raw {
            0 => Some(Self::Other),
            1 => Some(Self::Obj),
            2 => Some(Self::Nrx),
            3 => Some(Self::Archive),
            4 => Some(Self::Rlib),
            5 => Some(Self::Rmeta),
            6 => Some(Self::SharedLib),
            7 => Some(Self::Executable),
            _ => None,
        }
    }

    pub fn from_path(path: &Path) -> Self {
        match path.extension().and_then(|ext| ext.to_str()) {
            Some("o" | "obj") => Self::Obj,
            Some("nrx") => Self::Nrx,
            Some("a") => Self::Archive,
            Some("rlib") => Self::Rlib,
            Some("rmeta") => Self::Rmeta,
            Some("so" | "dylib") => Self::SharedLib,
            _ => Self::Other,
        }
    }

    pub fn from_name(name: &str) -> Option<Self> {
        match name {
            "other" => Some(Self::Other),
            "obj" | "o" => Some(Self::Obj),
            "nrx" => Some(Self::Nrx),
            "archive" | "a" => Some(Self::Archive),
            "rlib" => Some(Self::Rlib),
            "rmeta" => Some(Self::Rmeta),
            "so" | "dylib" | "shared" => Some(Self::SharedLib),
            "bin" | "exe" | "executable" => Some(Self::Executable),
            _ => None,
        }
    }

    pub fn as_str(self) -> &'static str {
        match self {
            Self::Other => "other",
            Self::Obj => "obj",
            Self::Nrx => "nrx",
            Self::Archive => "archive",
            Self::Rlib => "rlib",
            Self::Rmeta => "rmeta",
            Self::SharedLib => "shared",
            Self::Executable => "executable",
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum StubError {
    BadLength { expected: usize, actual: usize },
    BadMagic,
    BadVersion(u16),
    BadReserved,
    BadExecutableFlag(u8),
    BadArtifactKind(u8),
    ChecksumMismatch,
    InvalidUtf8,
    InvalidInterpreter(String),
    MalformedExecStub(String),
}

impl fmt::Display for StubError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::BadLength { expected, actual } => {
                write!(f, "stub length mismatch: expected {expected} bytes, got {actual}")
            }
            Self::BadMagic => write!(f, "invalid stub magic"),
            Self::BadVersion(v) => write!(f, "unsupported stub version {v}"),
            Self::BadReserved => write!(f, "non-zero reserved bytes in stub"),
            Self::BadExecutableFlag(flag) => write!(f, "invalid executable flag {flag}"),
            Self::BadArtifactKind(kind) => write!(f, "unknown artifact kind {kind}"),
            Self::ChecksumMismatch => write!(f, "stub integrity checksum mismatch"),
            Self::InvalidUtf8 => write!(f, "exec stub is not valid UTF-8"),
            Self::InvalidInterpreter(msg) => write!(f, "invalid exec stub interpreter: {msg}"),
            Self::MalformedExecStub(msg) => write!(f, "malformed exec stub: {msg}"),
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PointerStub {
    pub digest: Digest,
    pub size_bytes: u64,
    pub is_executable: bool,
    pub artifact_kind: ArtifactKind,
}

fn pointer_checksum(payload: &[u8; POINTER_STUB_PAYLOAD_BYTES]) -> [u8; DIGEST_BYTES] {
    let mut hasher = Sha256::new();
    hasher.field("domain", POINTER_INTEGRITY_DOMAIN);
    hasher.field("payload", payload);
    hasher.finish().0
}

impl PointerStub {
    pub fn encode(&self) -> [u8; POINTER_STUB_BYTES] {
        let mut payload = [0u8; POINTER_STUB_PAYLOAD_BYTES];
        payload[0..8].copy_from_slice(POINTER_STUB_MAGIC);
        payload[8..10].copy_from_slice(&POINTER_STUB_VERSION.to_le_bytes());
        payload[10] = self.artifact_kind as u8;
        payload[11] = u8::from(self.is_executable);
        payload[16..48].copy_from_slice(&self.digest.0);
        payload[48..56].copy_from_slice(&self.size_bytes.to_le_bytes());
        let checksum = pointer_checksum(&payload);
        let mut out = [0u8; POINTER_STUB_BYTES];
        out[0..POINTER_STUB_PAYLOAD_BYTES].copy_from_slice(&payload);
        out[POINTER_STUB_PAYLOAD_BYTES..POINTER_STUB_BYTES].copy_from_slice(&checksum);
        out
    }

    pub fn decode(bytes: &[u8]) -> Result<Self, StubError> {
        if bytes.len() != POINTER_STUB_BYTES {
            return Err(StubError::BadLength {
                expected: POINTER_STUB_BYTES,
                actual: bytes.len(),
            });
        }
        if &bytes[0..8] != POINTER_STUB_MAGIC {
            return Err(StubError::BadMagic);
        }
        let version = u16::from_le_bytes([bytes[8], bytes[9]]);
        if version != POINTER_STUB_VERSION {
            return Err(StubError::BadVersion(version));
        }
        let artifact_kind = ArtifactKind::from_u8(bytes[10]).ok_or(StubError::BadArtifactKind(bytes[10]))?;
        let is_executable = match bytes[11] {
            0 => false,
            1 => true,
            other => return Err(StubError::BadExecutableFlag(other)),
        };
        if bytes[12..16] != [0u8; 4] || bytes[56..76] != [0u8; 20] {
            return Err(StubError::BadReserved);
        }
        let payload: [u8; POINTER_STUB_PAYLOAD_BYTES] = bytes[0..POINTER_STUB_PAYLOAD_BYTES].try_into().expect("payload slice length");
        let expected = pointer_checksum(&payload);
        if !constant_time_eq(&bytes[POINTER_STUB_PAYLOAD_BYTES..POINTER_STUB_BYTES], &expected) {
            return Err(StubError::ChecksumMismatch);
        }
        let digest = Digest(bytes[16..48].try_into().expect("digest slice length"));
        let size_bytes = u64::from_le_bytes(bytes[48..56].try_into().expect("size slice length"));
        Ok(Self {
            digest,
            size_bytes,
            is_executable,
            artifact_kind,
        })
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ExecStub {
    pub interpreter: String,
    pub digest: Digest,
    pub size_bytes: u64,
}

fn validate_interpreter(path: &str) -> Result<(), StubError> {
    if !path.starts_with('/') {
        return Err(StubError::InvalidInterpreter("must be an absolute path".to_string()));
    }
    if path.bytes().any(|b| b.is_ascii_whitespace() || b.is_ascii_control() || b == 0) {
        return Err(StubError::InvalidInterpreter("contains whitespace or control bytes".to_string()));
    }
    if 2 + path.len() > SHEBANG_LINE_BYTES_MAX {
        return Err(StubError::InvalidInterpreter(format!(
            "shebang length {} exceeds {SHEBANG_LINE_BYTES_MAX}",
            2 + path.len()
        )));
    }
    Ok(())
}

pub fn exec_stub_checksum_hex(digest: &Digest, size_bytes: u64) -> String {
    let mut hasher = Sha256::new();
    hasher.field("domain", EXEC_INTEGRITY_DOMAIN);
    hasher.field("digest", &digest.0);
    hasher.field("size", &size_bytes.to_le_bytes());
    let full = hasher.finish().hex();
    full[..32].to_string()
}

impl ExecStub {
    pub fn new(interpreter: impl Into<String>, digest: Digest, size_bytes: u64) -> Result<Self, StubError> {
        let interpreter = interpreter.into();
        validate_interpreter(&interpreter)?;
        Ok(Self {
            interpreter,
            digest,
            size_bytes,
        })
    }

    pub fn encode(&self) -> Result<Vec<u8>, StubError> {
        validate_interpreter(&self.interpreter)?;
        let checksum = exec_stub_checksum_hex(&self.digest, self.size_bytes);
        let text = format!(
            "#!{}
{EXEC_STUB_MARKER}
# digest={}
# size={}
# checksum={checksum}
",
            self.interpreter,
            self.digest.hex(),
            self.size_bytes
        );
        let bytes = text.into_bytes();
        assert!(bytes.len() <= EXEC_STUB_MAX_BYTES);
        Ok(bytes)
    }

    pub fn decode(bytes: &[u8]) -> Result<Self, StubError> {
        if bytes.len() > EXEC_STUB_MAX_BYTES {
            return Err(StubError::MalformedExecStub(format!(
                "exec stub size {} exceeds {EXEC_STUB_MAX_BYTES}",
                bytes.len()
            )));
        }
        let text = std::str::from_utf8(bytes).map_err(|_| StubError::InvalidUtf8)?;
        let lines: Vec<&str> = text.lines().collect();
        if lines.len() != 5 {
            return Err(StubError::MalformedExecStub(format!("expected 5 lines, found {}", lines.len())));
        }
        let interpreter = lines[0]
            .strip_prefix("#!")
            .ok_or_else(|| StubError::MalformedExecStub("missing shebang".to_string()))?;
        validate_interpreter(interpreter)?;
        if lines[1] != EXEC_STUB_MARKER {
            return Err(StubError::BadMagic);
        }
        let digest_hex = lines[2]
            .strip_prefix("# digest=")
            .ok_or_else(|| StubError::MalformedExecStub("missing digest field".to_string()))?;
        let digest = Digest::from_hex(digest_hex).ok_or_else(|| StubError::MalformedExecStub("invalid digest hex".to_string()))?;
        let size_str = lines[3]
            .strip_prefix("# size=")
            .ok_or_else(|| StubError::MalformedExecStub("missing size field".to_string()))?;
        let size_bytes = size_str
            .parse::<u64>()
            .map_err(|_| StubError::MalformedExecStub("invalid size integer".to_string()))?;
        let checksum = lines[4]
            .strip_prefix("# checksum=")
            .ok_or_else(|| StubError::MalformedExecStub("missing checksum field".to_string()))?;
        let expected = exec_stub_checksum_hex(&digest, size_bytes);
        if checksum.len() != 32 || !constant_time_eq(checksum.as_bytes(), expected.as_bytes()) {
            return Err(StubError::ChecksumMismatch);
        }
        Ok(Self {
            interpreter: interpreter.to_string(),
            digest,
            size_bytes,
        })
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum StubKind {
    Pointer,
    Exec,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct StubInfo {
    pub kind: StubKind,
    pub digest: Digest,
    pub size_bytes: u64,
    pub is_executable: bool,
    pub artifact_kind: ArtifactKind,
}

pub fn inspect_bytes(bytes: &[u8]) -> Option<StubInfo> {
    if bytes.len() == POINTER_STUB_BYTES && &bytes[0..8] == POINTER_STUB_MAGIC {
        let stub = PointerStub::decode(bytes).ok()?;
        return Some(StubInfo {
            kind: StubKind::Pointer,
            digest: stub.digest,
            size_bytes: stub.size_bytes,
            is_executable: stub.is_executable,
            artifact_kind: stub.artifact_kind,
        });
    }
    if bytes.len() <= EXEC_STUB_MAX_BYTES && bytes.starts_with(b"#!") {
        let stub = ExecStub::decode(bytes).ok()?;
        return Some(StubInfo {
            kind: StubKind::Exec,
            digest: stub.digest,
            size_bytes: stub.size_bytes,
            is_executable: true,
            artifact_kind: ArtifactKind::Executable,
        });
    }
    None
}

pub fn inspect_path(path: &Path) -> io::Result<Option<StubInfo>> {
    let meta = fs::symlink_metadata(path)?;
    if !meta.file_type().is_file() {
        return Ok(None);
    }
    let len = meta.len();
    if len == POINTER_STUB_BYTES as u64 {
        let mut buf = [0u8; POINTER_STUB_BYTES];
        let mut file = fs::File::open(path)?;
        file.read_exact(&mut buf)?;
        return Ok(inspect_bytes(&buf));
    }
    if len > 0 && len <= EXEC_STUB_MAX_BYTES as u64 {
        let mut buf = Vec::with_capacity(len as usize);
        let file = fs::File::open(path)?;
        file.take(EXEC_STUB_MAX_BYTES as u64 + 1).read_to_end(&mut buf)?;
        return Ok(inspect_bytes(&buf));
    }
    Ok(None)
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LogicalArtifact {
    pub digest: Digest,
    pub size_bytes: u64,
    pub is_stub: bool,
    pub stub_kind: Option<StubKind>,
    pub is_executable: bool,
    pub artifact_kind: ArtifactKind,
}

pub fn inspect_logical(path: &Path) -> io::Result<LogicalArtifact> {
    if let Some(info) = inspect_path(path)? {
        return Ok(LogicalArtifact {
            digest: info.digest,
            size_bytes: info.size_bytes,
            is_stub: true,
            stub_kind: Some(info.kind),
            is_executable: info.is_executable,
            artifact_kind: info.artifact_kind,
        });
    }
    let meta = fs::metadata(path)?;
    let is_executable = (meta.permissions().mode() & 0o111) != 0;
    let mut file = fs::File::open(path)?;
    let mut hasher = Sha256::new();
    let mut buf = [0u8; HASH_CHUNK_BYTES];
    let mut total = 0u64;
    loop {
        let n = file.read(&mut buf)?;
        if n == 0 {
            break;
        }
        hasher.update(&buf[..n]);
        total += n as u64;
    }
    Ok(LogicalArtifact {
        digest: hasher.finish(),
        size_bytes: total,
        is_stub: false,
        stub_kind: None,
        is_executable,
        artifact_kind: if is_executable {
            ArtifactKind::Executable
        } else {
            ArtifactKind::from_path(path)
        },
    })
}

pub fn collect_stubs_recursive(root: &Path) -> io::Result<Vec<(PathBuf, StubInfo)>> {
    let mut out = Vec::new();
    let meta = fs::symlink_metadata(root)?;
    if meta.file_type().is_file() {
        if let Some(info) = inspect_path(root)? {
            out.push((root.to_path_buf(), info));
        }
        return Ok(out);
    }
    if !meta.file_type().is_dir() {
        return Ok(out);
    }
    let mut stack = vec![root.to_path_buf()];
    while let Some(dir) = stack.pop() {
        let mut entries: Vec<PathBuf> = fs::read_dir(&dir)?.filter_map(|entry| entry.ok().map(|e| e.path())).collect();
        entries.sort();
        for entry in entries {
            let Ok(emeta) = fs::symlink_metadata(&entry) else {
                continue;
            };
            if emeta.file_type().is_dir() {
                stack.push(entry);
            } else if emeta.file_type().is_file()
                && let Ok(Some(info)) = inspect_path(&entry)
            {
                out.push((entry, info));
            }
        }
    }
    out.sort_by(|a, b| a.0.cmp(&b.0));
    Ok(out)
}

#[cfg(unix)]
pub fn ensure_exec_stub_symlink(bin_dir: &Path, nanorust_exe: &Path) -> io::Result<PathBuf> {
    fs::create_dir_all(bin_dir)?;
    let link_path = bin_dir.join(EXEC_STUB_BIN_NAME);
    if let Ok(existing) = fs::read_link(&link_path)
        && existing == nanorust_exe
    {
        return Ok(link_path);
    }
    let tmp = bin_dir.join(format!(".{EXEC_STUB_BIN_NAME}.{}.tmp", std::process::id()));
    let _ = fs::remove_file(&tmp);
    std::os::unix::fs::symlink(nanorust_exe, &tmp)?;
    if let Err(err) = fs::rename(&tmp, &link_path) {
        let _ = fs::remove_file(&tmp);
        return Err(err);
    }
    Ok(link_path)
}
