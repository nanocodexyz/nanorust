use crate::{Stats, Violation};
use nanorust::key::{Action, Backend, Output, ScriptFile, ScriptRun, action_blobs};
use nanorust::remote::{Object, check_upload, parse_path, path_of};
use nanorust::sha256::{Digest, digest};
use nanorust_sim_core::{Check, Prng};

pub const OBJECTS_PER_SEED: u64 = 16;
pub const BLOB_BYTES_MAX: u64 = 512;

fn violation(kind: &str, seed: u64, detail: String) -> Violation {
    Violation {
        check: Check::StoreKeys,
        kind: kind.to_string(),
        seed,
        detail,
        reproducer: None,
    }
}

fn random_digest(prng: &mut Prng) -> Digest {
    let mut bytes = [0u8; 8];
    for byte in bytes.iter_mut() {
        *byte = prng.below(256) as u8;
    }
    digest(&bytes)
}

fn object(prng: &mut Prng) -> Object {
    match prng.below(4) {
        0 => Object::Blob(random_digest(prng)),
        1 => Object::Action(random_digest(prng)),
        2 => Object::Manifests(random_digest(prng)),
        _ => Object::Manifest(random_digest(prng), random_digest(prng)),
    }
}

fn mangle(path: &str, prng: &mut Prng) -> String {
    let mut bytes = path.as_bytes().to_vec();
    match prng.below(5) {
        0 => {
            let at = prng.index(bytes.len());
            bytes[at] = *prng.pick(b"/.0aAfFzZ%");
        }
        1 => {
            let at = prng.index(bytes.len() + 1);
            bytes.splice(at..at, b"../".iter().copied());
        }
        2 => {
            let at = prng.index(bytes.len());
            bytes.remove(at);
        }
        3 => bytes.extend_from_slice(b"/x"),
        _ => {
            let at = prng.index(bytes.len());
            bytes[at] = bytes[at].to_ascii_uppercase();
        }
    }
    String::from_utf8_lossy(&bytes).into_owned()
}

pub const FILES_MAX: u64 = 4;

fn record_bytes(prng: &mut Prng) -> (Vec<u8>, Vec<Digest>, &'static str) {
    let count = prng.below(FILES_MAX + 1) as usize;
    let digests: Vec<Digest> = (0..count).map(|_| random_digest(prng)).collect();
    if prng.chance(500) {
        let run = ScriptRun {
            directories: vec!["gen".to_string()],
            files: digests
                .iter()
                .enumerate()
                .map(|(index, digest)| ScriptFile {
                    path: format!("gen/file{index}.rs"),
                    digest: *digest,
                    bytes: prng.below(1 << 20),
                    executable: prng.chance(100),
                    relocated: prng.chance(300),
                })
                .collect(),
            stdout: b"cargo:rerun-if-changed=build.rs\n".to_vec(),
            stderr: Vec::new(),
        };
        return (run.encode(), digests, "script run");
    }
    let dep_info = (!digests.is_empty() && prng.chance(700)).then(|| digests[digests.len() - 1]);
    let outputs = digests.len() - usize::from(dep_info.is_some());
    let action = Action {
        backend: if prng.chance(500) { Backend::Nanorust } else { Backend::Llvm },
        fallback: None,
        outputs: (0..outputs)
            .map(|index| Output {
                name: format!("libdemo{index}.rlib"),
                digest: digests[index],
                bytes: prng.below(1 << 20),
                executable: false,
            })
            .collect(),
        dep_info,
        stdout: Vec::new(),
        stderr: Vec::new(),
    };
    let mut expected = digests[..outputs].to_vec();
    expected.extend(dep_info);
    (action.encode(), expected, "action")
}

pub fn check(seed: u64, stats: &mut Stats) -> Result<(), Violation> {
    let mut prng = Prng::new(seed ^ 0x6d69_7272);
    for _ in 0..OBJECTS_PER_SEED {
        let (bytes, expected, kind) = record_bytes(&mut prng);
        if action_blobs(&bytes).as_deref() != Some(expected.as_slice()) {
            return Err(violation(
                "StoreForgetsBlobs",
                seed,
                format!(
                    "a {kind} referencing {} blobs reads back as {:?}",
                    expected.len(),
                    action_blobs(&bytes).map(|blobs| blobs.len())
                ),
            ));
        }
        if check_upload(&Object::Action(random_digest(&mut prng)), &bytes).is_err() {
            return Err(violation(
                "RemoteRejectsAction",
                seed,
                format!("a well-formed {kind} was refused as an upload"),
            ));
        }
    }
    for _ in 0..OBJECTS_PER_SEED {
        let object = object(&mut prng);
        let path = path_of(&object);
        if parse_path(&path).as_ref() != Some(&object) {
            return Err(violation(
                "RemotePathRoundTrip",
                seed,
                format!("{path} does not parse back to {object:?}"),
            ));
        }
        let mangled = mangle(&path, &mut prng);
        if let Some(parsed) = parse_path(&mangled)
            && path_of(&parsed) != mangled
        {
            return Err(violation(
                "RemotePathAlias",
                seed,
                format!("{mangled:?} is accepted as {parsed:?}, whose path is {}", path_of(&parsed)),
            ));
        }
        let length = prng.below(BLOB_BYTES_MAX + 1) as usize;
        let mut bytes: Vec<u8> = (0..length).map(|_| prng.below(256) as u8).collect();
        let blob = Object::Blob(digest(&bytes));
        if let Err(error) = check_upload(&blob, &bytes) {
            return Err(violation(
                "RemoteRejectsBlob",
                seed,
                format!("a {length}-byte blob under its own digest was refused: {error}"),
            ));
        }
        if bytes.is_empty() {
            bytes.push(0);
        } else {
            let at = prng.index(bytes.len());
            bytes[at] ^= 1 << prng.below(8);
        }
        if check_upload(&blob, &bytes).is_ok() {
            return Err(violation(
                "RemoteAcceptsWrongBlob",
                seed,
                format!("a blob with one flipped bit was accepted under {blob:?}"),
            ));
        }
        stats.keys += 1;
    }
    Ok(())
}
