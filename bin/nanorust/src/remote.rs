use crate::key::{Action, Manifest, ScriptRun};
use crate::sha256::{Digest, digest};

pub const OBJECT_BYTES_MAX: u64 = 1 << 31;
pub const PREFIX: &str = "/v1/";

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

fn digest_in(fan: &str, hex: &str) -> Option<Digest> {
    let digest = Digest::from_hex(hex)?;
    (digest.hex() == hex && fan.len() == 2 && hex.starts_with(fan)).then_some(digest)
}

pub fn parse_path(path: &str) -> Option<Object> {
    let rest = path.strip_prefix(PREFIX)?;
    let parts: Vec<&str> = rest.split('/').collect();
    let object = match parts.as_slice() {
        ["blobs", fan, hex] => Object::Blob(digest_in(fan, hex)?),
        ["actions", fan, hex] => Object::Action(digest_in(fan, hex)?),
        ["incremental", fan, hex] => Object::Incremental(digest_in(fan, hex)?),
        ["manifests", fan, hex, ""] => Object::Manifests(digest_in(fan, hex)?),
        ["manifests", fan, hex, manifest] => Object::Manifest(
            digest_in(fan, hex)?,
            Digest::from_hex(manifest).filter(|digest| digest.hex() == *manifest)?,
        ),
        _ => return None,
    };
    (path_of(&object) == path).then_some(object)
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
