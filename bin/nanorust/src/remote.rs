use crate::key::{Action, Manifest, ScriptRun};
use crate::sha256::{Digest, digest};

pub const OBJECT_BYTES_MAX: u64 = 1 << 31;
pub const PREFIX: &str = "/v1/";
pub const HEALTHZ_PATH: &str = "/healthz";
pub const ENV_TOKEN: &str = "NANORUST_REMOTE_TOKEN";
pub const ENV_TOKEN_FILE: &str = "NANORUST_REMOTE_TOKEN_FILE";

#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Object {
    Blob(Digest),
    Action(Digest),
    Manifests(Digest),
    Manifest(Digest, Digest),
    Incremental(Digest),
}

pub const INCREMENTAL_SCHEMA_LINE: &str = "nanorust-incremental-v1
";
pub const INCREMENTAL_RECORD_BYTES_MAX: u64 = 16 * 1024 * 1024;

fn fanned(hex: &str) -> String {
    format!("{}/{hex}", &hex[..2])
}

pub fn path_of(object: &Object) -> String {
    match object {
        Object::Blob(digest) => format!("{PREFIX}blobs/{}", fanned(&digest.hex())),
        Object::Action(key) => format!("{PREFIX}actions/{}", fanned(&key.hex())),
        Object::Manifests(pre_key) => format!("{PREFIX}manifests/{}/", fanned(&pre_key.hex())),
        Object::Manifest(pre_key, manifest) => format!("{PREFIX}manifests/{}/{}", fanned(&pre_key.hex()), manifest.hex()),
        Object::Incremental(lineage) => format!("{PREFIX}incremental/{}", fanned(&lineage.hex())),
    }
}

pub fn is_canonical_hex(hex: &str) -> bool {
    hex.len() == 64 && hex.bytes().all(|byte| matches!(byte, b'0'..=b'9' | b'a'..=b'f'))
}

fn digest_in(fan: &str, hex: &str) -> Option<Digest> {
    if fan.len() != 2 || !is_canonical_hex(hex) || !hex.starts_with(fan) {
        return None;
    }
    Digest::from_hex(hex)
}

pub fn parse_path(path: &str) -> Option<Object> {
    let rest = path.strip_prefix(PREFIX)?;
    let mut parts = rest.split('/');
    let kind = parts.next()?;
    let fan = parts.next()?;
    let hex = parts.next()?;
    match (kind, parts.next(), parts.next()) {
        ("blobs", None, None) => Some(Object::Blob(digest_in(fan, hex)?)),
        ("actions", None, None) => Some(Object::Action(digest_in(fan, hex)?)),
        ("incremental", None, None) => Some(Object::Incremental(digest_in(fan, hex)?)),
        ("manifests", Some(""), None) => Some(Object::Manifests(digest_in(fan, hex)?)),
        ("manifests", Some(manifest), None) if is_canonical_hex(manifest) => {
            Some(Object::Manifest(digest_in(fan, hex)?, Digest::from_hex(manifest)?))
        }
        _ => None,
    }
}

pub fn check_upload(object: &Object, bytes: &[u8]) -> Result<(), String> {
    if bytes.len() as u64 > OBJECT_BYTES_MAX {
        return Err(format!("{} bytes is over the {OBJECT_BYTES_MAX}-byte limit", bytes.len()));
    }
    match object {
        Object::Blob(expected) => {
            let actual = digest(bytes);
            if actual != *expected && !nanorust_sim_core::armed(nanorust_sim_core::Canary::RemoteAcceptsWrongBlob) {
                return Err(format!("blob hashes to {actual}, not {expected}"));
            }
            Ok(())
        }
        Object::Action(_) => match Action::decode(bytes) {
            Ok(_) => Ok(()),
            Err(error) => ScriptRun::decode(bytes).map(|_| ()).map_err(|_| format!("action: {error}")),
        },
        Object::Manifest(_, expected) => {
            let text = std::str::from_utf8(bytes).map_err(|_| "manifest is not UTF-8".to_string())?;
            let manifest = Manifest::decode(text).map_err(|error| format!("manifest: {error}"))?;
            let actual = digest(bytes);
            if actual != *expected || manifest.digest() != actual {
                return Err(format!("manifest hashes to {actual}, not {expected}"));
            }
            Ok(())
        }
        Object::Manifests(_) => Err("a manifest list is not uploaded".to_string()),
        Object::Incremental(_) => {
            if bytes.len() as u64 > INCREMENTAL_RECORD_BYTES_MAX || !bytes.starts_with(INCREMENTAL_SCHEMA_LINE.as_bytes()) {
                return Err("not an incremental record".to_string());
            }
            std::str::from_utf8(bytes)
                .map(|_| ())
                .map_err(|_| "incremental record is not UTF-8".to_string())
        }
    }
}

pub fn parse_list(text: &str) -> Vec<Digest> {
    let mut out: Vec<Digest> = text.lines().filter_map(|line| Digest::from_hex(line.trim())).collect();
    out.sort();
    out.dedup();
    out
}

pub fn parse_token(text: &str) -> Option<String> {
    let trimmed = text.trim();
    (!trimmed.is_empty()).then(|| trimmed.to_string())
}

pub fn parse_token_list(text: &str) -> Vec<String> {
    let mut out: Vec<String> = text
        .lines()
        .map(str::trim)
        .filter(|line| !line.is_empty() && !line.starts_with('#'))
        .map(str::to_string)
        .collect();
    out.sort();
    out.dedup();
    out
}

pub fn parse_token_csv(text: &str) -> Vec<String> {
    let mut out: Vec<String> = text
        .split(',')
        .map(str::trim)
        .filter(|token| !token.is_empty())
        .map(str::to_string)
        .collect();
    out.sort();
    out.dedup();
    out
}

pub fn constant_time_eq(left: &[u8], right: &[u8]) -> bool {
    let mut diff = left.len() ^ right.len();
    for (&a, &b) in left.iter().zip(right.iter()) {
        diff |= usize::from(a ^ b);
    }
    diff == 0
}
