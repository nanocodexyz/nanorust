use crate::http::Remote;
use crate::store::{Store, write_atomic};
use nanorust::key;
use nanorust::remote::{self, Object};
use nanorust::sha256::Digest;
use std::fs;
use std::path::PathBuf;
use std::time::{Duration, SystemTime};

pub const DOWN_BACKOFF: Duration = Duration::from_secs(60);

pub struct Mirror {
    pub remote: Remote,
    down_marker: PathBuf,
}

pub const REMOTE_FILE: &str = "remote";

pub fn remote_url(home: &std::path::Path) -> Option<String> {
    if let Ok(url) = std::env::var("NANORUST_REMOTE") {
        return Some(url).filter(|url| !url.is_empty() && url != "off");
    }
    let shared = crate::config::home_dir().join(".nanorust").join(REMOTE_FILE);
    [home.join(REMOTE_FILE), shared]
        .iter()
        .find_map(|path| fs::read_to_string(path).ok())
        .and_then(|text| text.lines().next().map(|line| line.trim().to_string()))
        .filter(|url| !url.is_empty() && url != "off")
}

pub fn from_env(home: &std::path::Path) -> Option<Mirror> {
    let url = remote_url(home)?;
    let token = std::env::var("NANORUST_REMOTE_TOKEN").ok().filter(|token| !token.is_empty());
    let remote = match Remote::parse(&url, token) {
        Ok(remote) => remote,
        Err(error) => {
            eprintln!("nanorust: warning: NANORUST_REMOTE ignored: {error}");
            return None;
        }
    };
    let down_marker = home.join("remote-down");
    let mirror = Mirror { remote, down_marker };
    (!mirror.recently_down()).then_some(mirror)
}

pub fn object_path(store: &Store, object: &Object) -> PathBuf {
    match object {
        Object::Blob(digest) => store.layout.blob(digest),
        Object::Action(key) => store.layout.action(key),
        Object::Manifests(pre_key) => store.layout.manifest_dir(pre_key),
        Object::Manifest(pre_key, manifest) => store.layout.manifest(pre_key, manifest),
        Object::Incremental(lineage) => crate::incremental::record_path(store, lineage),
    }
}

fn blobs_of(bytes: &[u8]) -> Vec<Digest> {
    key::action_blobs(bytes).unwrap_or_default()
}

impl Mirror {
    fn recently_down(&self) -> bool {
        fs::metadata(&self.down_marker)
            .and_then(|metadata| metadata.modified())
            .ok()
            .and_then(|modified| SystemTime::now().duration_since(modified).ok())
            .is_some_and(|age| age < DOWN_BACKOFF)
    }

    fn mark_down(&self, error: &std::io::Error) {
        let _ = write_atomic(&self.down_marker, format!("{error}\n").as_bytes(), 0o644);
    }

    fn get(&self, object: &Object) -> Result<Option<Vec<u8>>, String> {
        let response = self.remote.request("GET", &remote::path_of(object), &[]).map_err(|error| {
            if matches!(
                error.kind(),
                std::io::ErrorKind::ConnectionRefused | std::io::ErrorKind::TimedOut | std::io::ErrorKind::NotFound
            ) {
                self.mark_down(&error);
            }
            format!("remote: {error}")
        })?;
        match response.status {
            200 => Ok(Some(response.body)),
            404 => Ok(None),
            status => Err(format!("remote answered {status} for {}", remote::path_of(object))),
        }
    }

    fn fetch_into(&self, store: &Store, object: &Object) -> Result<bool, String> {
        let path = object_path(store, object);
        if path.is_file() {
            return Ok(true);
        }
        let Some(bytes) = self.get(object)? else { return Ok(false) };
        remote::check_upload(object, &bytes).map_err(|error| format!("remote sent a bad object: {error}"))?;
        write_atomic(&path, &bytes, 0o444).map_err(|error| error.to_string())?;
        Ok(true)
    }

    pub fn pull_manifests(&self, store: &Store, pre_key: &Digest) -> Result<usize, String> {
        let Some(list) = self.get(&Object::Manifests(*pre_key))? else {
            return Ok(0);
        };
        let mut pulled = 0usize;
        for manifest in remote::parse_list(&String::from_utf8_lossy(&list)) {
            if !self.fetch_into(store, &Object::Manifest(*pre_key, manifest))? {
                continue;
            }
            if self.fetch_into(store, &Object::Action(key::action_key(pre_key, &manifest)))? {
                pulled += 1;
            }
        }
        Ok(pulled)
    }

    pub fn pull_blobs(&self, store: &Store, digests: &[Digest]) -> Result<(), String> {
        for digest in digests {
            if !store.has_blob(digest) && !self.fetch_into(store, &Object::Blob(*digest))? {
                return Err(format!("remote has no blob {digest}"));
            }
        }
        Ok(())
    }

    fn put_file(&self, object: &Object, bytes: &[u8]) -> Result<(), String> {
        let path = remote::path_of(object);
        let response = self
            .remote
            .request("PUT", &path, bytes)
            .map_err(|error| format!("remote: {error}"))?;
        match response.status {
            200 | 201 => Ok(()),
            status => Err(format!(
                "remote answered {status} for PUT {path}: {}",
                String::from_utf8_lossy(&response.body).trim()
            )),
        }
    }

    fn present(&self, object: &Object) -> bool {
        self.remote
            .request("HEAD", &remote::path_of(object), &[])
            .is_ok_and(|response| response.status == 200)
    }

    pub fn pull_incremental(&self, store: &Store, lineage: &Digest) -> Result<bool, String> {
        let object = Object::Incremental(*lineage);
        if !self.fetch_into(store, &object)? {
            return Ok(false);
        }
        let blobs = crate::incremental::read_record(&object_path(store, &object))
            .map(|record| crate::incremental::blobs_of(&record))
            .ok_or("remote sent a malformed incremental record")?;
        self.pull_blobs(store, &blobs)?;
        Ok(true)
    }

    pub fn push_incremental(&self, store: &Store, lineage: &Digest) -> Result<usize, String> {
        let object = Object::Incremental(*lineage);
        let path = object_path(store, &object);
        let bytes = fs::read(&path).map_err(|error| error.to_string())?;
        let blobs = crate::incremental::read_record(&path)
            .map(|record| crate::incremental::blobs_of(&record))
            .ok_or("malformed incremental record")?;
        let mut sent = 0usize;
        for digest in blobs {
            let blob = Object::Blob(digest);
            if self.present(&blob) {
                continue;
            }
            let bytes = store.read_blob(&digest).map_err(|error| error.to_string())?;
            self.put_file(&blob, &bytes)?;
            sent += 1;
        }
        self.put_file(&object, &bytes)?;
        Ok(sent + 1)
    }

    pub fn push(&self, store: &Store, pre_key: &Digest, manifest: &Digest) -> Result<usize, String> {
        if self.present(&Object::Manifest(*pre_key, *manifest)) {
            return Ok(0);
        }
        let action = Object::Action(key::action_key(pre_key, manifest));
        let action_bytes = fs::read(object_path(store, &action)).map_err(|error| error.to_string())?;
        let mut sent = 0usize;
        for digest in blobs_of(&action_bytes) {
            let object = Object::Blob(digest);
            if self.present(&object) {
                continue;
            }
            let bytes = store.read_blob(&digest).map_err(|error| error.to_string())?;
            self.put_file(&object, &bytes)?;
            sent += 1;
        }
        let manifest_object = Object::Manifest(*pre_key, *manifest);
        let manifest_bytes = fs::read(object_path(store, &manifest_object)).map_err(|error| error.to_string())?;
        self.put_file(&action, &action_bytes)?;
        self.put_file(&manifest_object, &manifest_bytes)?;
        Ok(sent + 2)
    }
}

pub fn spawn_push(pre_key: &Digest, manifest: &Digest) {
    if remote_url(&crate::config::nanorust_home()).is_none() || std::env::var("NANORUST_REMOTE_PUSH").is_ok_and(|value| value == "0") {
        return;
    }
    let Ok(exe) = std::env::current_exe() else { return };
    use std::os::unix::process::CommandExt;
    let _ = std::process::Command::new(exe)
        .args(["__push", &pre_key.hex(), &manifest.hex()])
        .env_remove("NANORUST_WRAPPER")
        .stdin(std::process::Stdio::null())
        .stdout(std::process::Stdio::null())
        .stderr(std::process::Stdio::null())
        .process_group(0)
        .spawn();
}

pub fn run_push(args: &[String]) -> i32 {
    let (Some(pre_key), Some(manifest)) = (
        args.first().and_then(|hex| Digest::from_hex(hex)),
        args.get(1).and_then(|hex| Digest::from_hex(hex)),
    ) else {
        return 2;
    };
    let config = crate::config::Config::from_env();
    let (Some(root), Some(mirror)) = (config.store.as_ref(), from_env(&config.home)) else {
        return 1;
    };
    let Ok(store) = Store::open(root) else { return 1 };
    match mirror.push(&store, &pre_key, &manifest) {
        Ok(_) => 0,
        Err(error) => {
            store.append_event(&format!("push-failed {} {error}", pre_key.hex()).replace('\n', " "));
            1
        }
    }
}
