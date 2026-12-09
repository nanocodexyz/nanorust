use crate::http::{Remote, Response};
use crate::store::{Store, write_atomic};
use nanorust::batch::{self, Record, Route, Status};
use nanorust::key;
use nanorust::meet::{self, Answer, Ask, Finish, Meet, Seen, Step, Verb};
use nanorust::remote::{self, Object};
use nanorust::sha256::Digest;
use nanorust::sha256::Sha256;
use nanorust::{shard, tier};
use std::collections::BTreeSet;
use std::fs;
use std::path::PathBuf;
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::sync::{Arc, Condvar, Mutex};
use std::time::{Duration, Instant, SystemTime, UNIX_EPOCH};

pub const DOWN_BACKOFF: Duration = Duration::from_secs(60);
pub const ENV_REMOTE_LEASE: &str = "NANORUST_REMOTE_LEASE";

pub struct Shard {
    pub url: String,
    pub remote: Remote,
    batch: AtomicBool,
    meet: AtomicBool,
}

pub struct Mirror {
    pub shards: Vec<Shard>,
    urls: Vec<String>,
    down_marker: Option<PathBuf>,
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
    if let Some(node) = crate::daemon::client(&url, token.as_deref()) {
        return Some(node);
    }
    direct(&url, token, home)
}

pub fn direct_from_env(home: &std::path::Path) -> Option<Mirror> {
    let url = remote_url(home)?;
    let token = std::env::var("NANORUST_REMOTE_TOKEN").ok().filter(|token| !token.is_empty());
    direct(&url, token, home)
}

fn direct(url: &str, token: Option<String>, home: &std::path::Path) -> Option<Mirror> {
    let mirror = match Mirror::new(url, token, Some(home.join("remote-down"))) {
        Ok(mirror) => mirror,
        Err(error) => {
            eprintln!("nanorust: warning: NANORUST_REMOTE ignored: {error}");
            return None;
        }
    };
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

pub fn store_object(store: &Store, object: &Object, bytes: &[u8]) -> Result<bool, String> {
    tier::admit(object, bytes).map_err(|error| format!("remote sent a bad object: {error}"))?;
    let path = object_path(store, object);
    if path.is_file() {
        return Ok(false);
    }
    write_atomic(&path, bytes, 0o444).map_err(|error| error.to_string())?;
    Ok(true)
}

impl Mirror {
    pub fn new(list: &str, token: Option<String>, down_marker: Option<PathBuf>) -> Result<Mirror, String> {
        let urls = shard::parse_list(list);
        if urls.is_empty() {
            return Err(format!("{list}: no server"));
        }
        if urls.len() > shard::SHARDS_MAX {
            return Err(format!("{} servers is over the {} limit", urls.len(), shard::SHARDS_MAX));
        }
        let shards = urls
            .iter()
            .map(|url| {
                Ok(Shard {
                    url: url.clone(),
                    remote: Remote::parse(url, token.clone())?,
                    batch: AtomicBool::new(true),
                    meet: AtomicBool::new(true),
                })
            })
            .collect::<Result<Vec<Shard>, String>>()?;
        Ok(Mirror { shards, urls, down_marker })
    }

    pub fn with_remote(url: String, remote: Remote) -> Mirror {
        Mirror {
            shards: vec![Shard {
                url: url.clone(),
                remote,
                batch: AtomicBool::new(true),
                meet: AtomicBool::new(true),
            }],
            urls: vec![url],
            down_marker: None,
        }
    }

    pub fn connects(&self) -> u64 {
        self.shards.iter().map(|shard| shard.remote.connects.load(Ordering::Relaxed)).sum()
    }

    pub fn shard(&self, key: &Digest) -> &Shard {
        &self.shards[shard::owner(key, &self.urls)]
    }

    pub fn recently_down(&self) -> bool {
        let Some(marker) = &self.down_marker else { return false };
        fs::metadata(marker)
            .and_then(|metadata| metadata.modified())
            .ok()
            .and_then(|modified| SystemTime::now().duration_since(modified).ok())
            .is_some_and(|age| age < DOWN_BACKOFF)
    }

    fn call(&self, shard: &Shard, method: &str, path: &str, body: &[u8]) -> Result<Response, String> {
        shard.remote.request(method, path, body).map_err(|error| {
            if matches!(
                error.kind(),
                std::io::ErrorKind::ConnectionRefused | std::io::ErrorKind::TimedOut | std::io::ErrorKind::NotFound
            ) && let Some(marker) = &self.down_marker
            {
                let _ = write_atomic(marker, format!("{} {error}\n", shard.url).as_bytes(), 0o644);
            }
            format!("remote {}: {error}", shard.url)
        })
    }

    fn batch_call(&self, shard: &Shard, route: Route, key: &Digest, body: &[u8]) -> Result<Option<Vec<u8>>, String> {
        if !shard.batch.load(Ordering::Relaxed) {
            return Ok(None);
        }
        let path = batch::route_path(route, key);
        let method = if route == Route::Lookup { "GET" } else { "POST" };
        let response = self.call(shard, method, &path, body)?;
        match response.status {
            200 | 201 => Ok(Some(response.body)),
            404 => {
                shard.batch.store(false, Ordering::Relaxed);
                Ok(None)
            }
            status => Err(format!(
                "remote answered {status} for {path}: {}",
                String::from_utf8_lossy(&response.body).trim()
            )),
        }
    }

    pub fn meet(&self, pre_key: &Digest, key: &Digest, ask: &Ask) -> Result<Option<Answer>, String> {
        let shard = self.shard(pre_key);
        if !shard.meet.load(Ordering::Relaxed) {
            return Ok(None);
        }
        let response = self.call(shard, "POST", &meet::path(pre_key, key), ask.encode().as_bytes())?;
        if response.status == 404 {
            shard.meet.store(false, Ordering::Relaxed);
            return Ok(None);
        }
        Answer::decode(response.status, &response.body)
            .map(Some)
            .ok_or_else(|| format!("remote answered {} to a lease {}", response.status, ask.verb.name()))
    }

    fn get(&self, shard: &Shard, object: &Object) -> Result<Option<Vec<u8>>, String> {
        let response = self.call(shard, "GET", &remote::path_of(object), &[])?;
        match response.status {
            200 => Ok(Some(response.body)),
            404 => Ok(None),
            status => Err(format!("remote answered {status} for {}", remote::path_of(object))),
        }
    }

    fn fetch_into(&self, shard: &Shard, store: &Store, object: &Object) -> Result<bool, String> {
        if object_path(store, object).is_file() {
            return Ok(true);
        }
        let Some(bytes) = self.get(shard, object)? else { return Ok(false) };
        store_object(store, object, &bytes)?;
        Ok(true)
    }

    pub fn fetch_any(&self, store: &Store, object: &Object) -> Result<bool, String> {
        let first = shard::owner(&shard::key_of(object), &self.urls);
        let order = std::iter::once(first).chain((0..self.shards.len()).filter(|index| *index != first));
        let mut failure = None;
        for index in order {
            match self.fetch_into(&self.shards[index], store, object) {
                Ok(true) => return Ok(true),
                Ok(false) => {}
                Err(error) => failure = Some(error),
            }
        }
        failure.map_or(Ok(false), Err)
    }

    pub fn pull_manifests(&self, store: &Store, pre_key: &Digest) -> Result<usize, String> {
        let shard = self.shard(pre_key);
        let Some(body) = self.batch_call(shard, Route::Lookup, pre_key, &[])? else {
            return self.pull_manifests_one_by_one(shard, store, pre_key);
        };
        let records = batch::decode_records(&body).map_err(|error| format!("remote sent a bad lookup: {error}"))?;
        let mut manifests: BTreeSet<Digest> = BTreeSet::new();
        for record in &records {
            match &record.object {
                Object::Manifest(key, manifest) if key == pre_key => {
                    manifests.insert(*manifest);
                }
                Object::Action(_) => {}
                other => return Err(format!("remote answered a lookup with {other:?}")),
            }
        }
        let actions: BTreeSet<Digest> = manifests.iter().map(|manifest| key::action_key(pre_key, manifest)).collect();
        for record in &records {
            if let Object::Action(action) = &record.object
                && !actions.contains(action)
            {
                return Err(format!("remote answered a lookup with an unasked action {action}"));
            }
            match &record.status {
                Status::Present(bytes) => {
                    store_object(store, &record.object, bytes)?;
                }
                Status::Missing => {}
                Status::Deferred | Status::Large => {
                    self.fetch_into(shard, store, &record.object)?;
                }
            }
        }
        Ok(manifests
            .iter()
            .filter(|manifest| {
                store.layout.manifest(pre_key, manifest).is_file() && store.layout.action(&key::action_key(pre_key, manifest)).is_file()
            })
            .count())
    }

    fn pull_manifests_one_by_one(&self, shard: &Shard, store: &Store, pre_key: &Digest) -> Result<usize, String> {
        let Some(list) = self.get(shard, &Object::Manifests(*pre_key))? else {
            return Ok(0);
        };
        let mut pulled = 0usize;
        for manifest in remote::parse_list(&String::from_utf8_lossy(&list)) {
            if !self.fetch_into(shard, store, &Object::Manifest(*pre_key, manifest))? {
                continue;
            }
            if self.fetch_into(shard, store, &Object::Action(key::action_key(pre_key, &manifest)))? {
                pulled += 1;
            }
        }
        Ok(pulled)
    }

    pub fn fetch_objects(&self, store: &Store, family: &Digest, objects: &[Object]) -> Result<(), String> {
        let shard = self.shard(family);
        let mut queue: Vec<Object> = objects
            .iter()
            .filter(|object| !object_path(store, object).is_file())
            .cloned()
            .collect();
        while !queue.is_empty() {
            let take = queue.len().min(batch::BATCH_RECORDS_MAX);
            let chunk: Vec<Object> = queue.drain(..take).collect();
            let Some(body) = self.batch_call(shard, Route::Fetch, family, &batch::encode_wants(&chunk))? else {
                for object in chunk.iter().chain(queue.iter()) {
                    self.fetch_into(shard, store, object)?;
                }
                return Ok(());
            };
            let records = batch::decode_records(&body).map_err(|error| format!("remote sent a bad batch: {error}"))?;
            if !batch::answers(&chunk, &records) {
                return Err("remote answered a batch with other objects".to_string());
            }
            let mut deferred: Vec<Object> = Vec::new();
            let mut progressed = false;
            for record in records {
                match record.status {
                    Status::Present(bytes) => {
                        store_object(store, &record.object, &bytes)?;
                        progressed = true;
                    }
                    Status::Missing => {}
                    Status::Deferred => deferred.push(record.object),
                    Status::Large => {
                        self.fetch_into(shard, store, &record.object)?;
                        progressed = true;
                    }
                }
            }
            if !deferred.is_empty() && !progressed {
                return Err("remote deferred every object of a batch".to_string());
            }
            queue.splice(0..0, deferred);
        }
        Ok(())
    }

    pub fn pull_blobs(&self, store: &Store, family: &Digest, digests: &[Digest]) -> Result<(), String> {
        let mut wanted: Vec<Digest> = digests.iter().filter(|digest| !store.has_blob(digest)).copied().collect();
        wanted.sort();
        wanted.dedup();
        if wanted.is_empty() {
            return Ok(());
        }
        let objects: Vec<Object> = wanted.iter().map(|digest| Object::Blob(*digest)).collect();
        self.fetch_objects(store, family, &objects)?;
        match wanted.iter().find(|digest| !store.has_blob(digest)) {
            Some(digest) => Err(format!("remote has no blob {digest}")),
            None => Ok(()),
        }
    }

    fn put_file(&self, shard: &Shard, object: &Object, bytes: &[u8]) -> Result<(), String> {
        let path = remote::path_of(object);
        let response = self.call(shard, "PUT", &path, bytes)?;
        match response.status {
            200 | 201 => Ok(()),
            status => Err(format!(
                "remote answered {status} for PUT {path}: {}",
                String::from_utf8_lossy(&response.body).trim()
            )),
        }
    }

    fn present(&self, shard: &Shard, object: &Object) -> bool {
        self.call(shard, "HEAD", &remote::path_of(object), &[])
            .is_ok_and(|response| response.status == 200)
    }

    fn lacking(&self, shard: &Shard, family: &Digest, objects: &[Object]) -> Result<Option<BTreeSet<Object>>, String> {
        let mut out = BTreeSet::new();
        for chunk in objects.chunks(batch::BATCH_RECORDS_MAX) {
            let Some(body) = self.batch_call(shard, Route::Missing, family, &batch::encode_wants(chunk))? else {
                return Ok(None);
            };
            let missing = batch::decode_wants(&body).map_err(|error| format!("remote sent a bad batch: {error}"))?;
            if missing.iter().any(|object| !chunk.contains(object)) {
                return Err("remote lacks objects it was not asked about".to_string());
            }
            out.extend(missing);
        }
        Ok(Some(out))
    }

    fn send_frame(&self, shard: &Shard, family: &Digest, frame: &mut Vec<Record>) -> Result<(), String> {
        if frame.is_empty() {
            return Ok(());
        }
        let records = std::mem::take(frame);
        match self.batch_call(shard, Route::Upload, family, &batch::encode_records(&records))? {
            Some(_) => Ok(()),
            None => {
                for record in &records {
                    if let Status::Present(bytes) = &record.status {
                        self.put_file(shard, &record.object, bytes)?;
                    }
                }
                Ok(())
            }
        }
    }

    fn upload(&self, shard: &Shard, store: &Store, family: &Digest, objects: &[Object]) -> Result<usize, String> {
        let mut frame: Vec<Record> = Vec::new();
        let mut frame_bytes = 0u64;
        for object in objects {
            let bytes = fs::read(object_path(store, object)).map_err(|error| format!("{object:?}: {error}"))?;
            let length = bytes.len() as u64;
            if length > batch::BATCH_INLINE_BYTES_MAX || !shard.batch.load(Ordering::Relaxed) {
                self.send_frame(shard, family, &mut frame)?;
                frame_bytes = 0;
                self.put_file(shard, object, &bytes)?;
                continue;
            }
            if frame.len() == batch::BATCH_RECORDS_MAX || frame_bytes + length > batch::BATCH_BYTES_MAX {
                self.send_frame(shard, family, &mut frame)?;
                frame_bytes = 0;
            }
            frame_bytes += length;
            frame.push(Record {
                object: object.clone(),
                status: Status::Present(bytes),
            });
        }
        self.send_frame(shard, family, &mut frame)?;
        Ok(objects.len())
    }

    pub fn push_objects(&self, store: &Store, family: &Digest, objects: &[Object], gate: Option<&Object>) -> Result<usize, String> {
        let shard = self.shard(family);
        if let Some(lacking) = self.lacking(shard, family, objects)? {
            if gate.is_some_and(|gate| !lacking.contains(gate)) {
                return Ok(0);
            }
            let send: Vec<Object> = objects.iter().filter(|object| lacking.contains(object)).cloned().collect();
            return self.upload(shard, store, family, &send);
        }
        if gate.is_some_and(|gate| self.present(shard, gate)) {
            return Ok(0);
        }
        let mut sent = 0usize;
        for object in objects {
            if matches!(object, Object::Blob(_)) && self.present(shard, object) {
                continue;
            }
            let bytes = fs::read(object_path(store, object)).map_err(|error| format!("{object:?}: {error}"))?;
            self.put_file(shard, object, &bytes)?;
            sent += 1;
        }
        Ok(sent)
    }

    pub fn pull_incremental(&self, store: &Store, lineage: &Digest) -> Result<bool, String> {
        let object = Object::Incremental(*lineage);
        if !self.fetch_into(self.shard(lineage), store, &object)? {
            return Ok(false);
        }
        let blobs = crate::incremental::read_record(&object_path(store, &object))
            .map(|record| crate::incremental::blobs_of(&record))
            .ok_or("remote sent a malformed incremental record")?;
        self.pull_blobs(store, lineage, &blobs)?;
        Ok(true)
    }

    pub fn push_incremental(&self, store: &Store, lineage: &Digest) -> Result<usize, String> {
        let object = Object::Incremental(*lineage);
        let blobs = crate::incremental::read_record(&object_path(store, &object))
            .map(|record| crate::incremental::blobs_of(&record))
            .ok_or("malformed incremental record")?;
        let mut objects = unique_blobs(blobs);
        objects.push(object);
        self.push_objects(store, lineage, &objects, None)
    }

    pub fn push(&self, store: &Store, pre_key: &Digest, manifest: &Digest) -> Result<usize, String> {
        let action = Object::Action(key::action_key(pre_key, manifest));
        let action_bytes = fs::read(object_path(store, &action)).map_err(|error| error.to_string())?;
        let manifest_object = Object::Manifest(*pre_key, *manifest);
        let mut objects = unique_blobs(blobs_of(&action_bytes));
        objects.push(action);
        objects.push(manifest_object.clone());
        self.push_objects(store, pre_key, &objects, Some(&manifest_object))
    }
}

fn unique_blobs(mut digests: Vec<Digest>) -> Vec<Object> {
    digests.sort();
    digests.dedup();
    digests.into_iter().map(Object::Blob).collect()
}

pub fn spawn_push(pre_key: &Digest, manifest: &Digest) {
    if remote_url(&crate::config::nanorust_home()).is_none() || std::env::var("NANORUST_REMOTE_PUSH").is_ok_and(|value| value == "0") {
        return;
    }
    let Ok(exe) = std::env::current_exe() else { return };
    use std::os::unix::process::CommandExt;
    let mut command = std::process::Command::new(exe);
    pass_lease(&mut command);
    let spawned = command
        .args(["__push", &pre_key.hex(), &manifest.hex()])
        .env_remove("NANORUST_WRAPPER")
        .stdin(std::process::Stdio::null())
        .stdout(std::process::Stdio::null())
        .stderr(std::process::Stdio::null())
        .process_group(0)
        .spawn();
    if spawned.is_ok() {
        lease_handed();
    }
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
    let mut scope = inherit_lease();
    let mut code = 0;
    for finish in meet::finishing() {
        match finish {
            Finish::Upload => {
                if let Err(error) = mirror.push(&store, &pre_key, &manifest) {
                    store.append_event(&format!("push-failed {} {error}", pre_key.hex()).replace('\n', " "));
                    code = 1;
                }
            }
            Finish::Release => drop(scope.take()),
        }
    }
    code
}

struct Renewal {
    stopped: Mutex<bool>,
    wake: Condvar,
}

impl Renewal {
    fn stop(&self) {
        *self.stopped.lock().unwrap_or_else(|poisoned| poisoned.into_inner()) = true;
        self.wake.notify_all();
    }
}

struct RemoteLease {
    url: String,
    token: Option<String>,
    pre_key: Digest,
    key: Digest,
    holder: u128,
    handed: bool,
    renewal: Arc<Renewal>,
}

static HELD: Mutex<Option<RemoteLease>> = Mutex::new(None);
static HOLDERS: AtomicU64 = AtomicU64::new(0);

fn held() -> std::sync::MutexGuard<'static, Option<RemoteLease>> {
    HELD.lock().unwrap_or_else(|poisoned| poisoned.into_inner())
}

fn ask(verb: Verb, holder: u128) -> Ask {
    Ask {
        verb,
        holder,
        ttl_ms: meet::MEET_TTL_MILLISECONDS_DEFAULT,
    }
}

fn holder_id() -> u128 {
    let mut hasher = Sha256::new();
    let nanos = SystemTime::now().duration_since(UNIX_EPOCH).map_or(0, |since| since.as_nanos());
    hasher.field("pid", &std::process::id().to_le_bytes());
    hasher.field("nanos", &nanos.to_le_bytes());
    hasher.field("count", &HOLDERS.fetch_add(1, Ordering::Relaxed).to_le_bytes());
    hasher.field("host", fs::read("/proc/sys/kernel/random/boot_id").unwrap_or_default().as_slice());
    hasher.field("name", fs::read("/etc/hostname").unwrap_or_default().as_slice());
    let digest = hasher.finish();
    let mut bytes = [0u8; 16];
    bytes.copy_from_slice(&digest.0[..16]);
    u128::from_le_bytes(bytes).max(1)
}

fn send(url: &str, token: Option<String>, pre_key: &Digest, key: &Digest, ask: &Ask) -> Option<Answer> {
    let remote = Remote::parse(url, token).ok()?;
    let response = remote.request("POST", &meet::path(pre_key, key), ask.encode().as_bytes()).ok()?;
    Answer::decode(response.status, &response.body)
}

impl RemoteLease {
    fn start(url: String, token: Option<String>, pre_key: Digest, key: Digest, holder: u128) -> RemoteLease {
        let renewal = Arc::new(Renewal {
            stopped: Mutex::new(false),
            wake: Condvar::new(),
        });
        let lease = RemoteLease {
            url,
            token,
            pre_key,
            key,
            holder,
            handed: false,
            renewal: renewal.clone(),
        };
        let (url, token) = (lease.url.clone(), lease.token.clone());
        std::thread::spawn(move || {
            let period = Duration::from_millis(meet::MEET_RENEW_MILLISECONDS);
            loop {
                let stopped = renewal.stopped.lock().unwrap_or_else(|poisoned| poisoned.into_inner());
                let (stopped, _) = renewal
                    .wake
                    .wait_timeout_while(stopped, period, |stopped| !*stopped)
                    .unwrap_or_else(|poisoned| poisoned.into_inner());
                if *stopped {
                    return;
                }
                drop(stopped);
                match send(&url, token.clone(), &pre_key, &key, &ask(Verb::Renew, holder)) {
                    Some(Answer::Granted { .. }) => {}
                    _ => return,
                }
            }
        });
        lease
    }

    fn encode(&self) -> String {
        format!("{} {} {:032x}", self.pre_key.hex(), self.key.hex(), self.holder)
    }
}

impl Drop for RemoteLease {
    fn drop(&mut self) {
        self.renewal.stop();
        if !self.handed {
            let _ = send(
                &self.url,
                self.token.clone(),
                &self.pre_key,
                &self.key,
                &ask(Verb::Release, self.holder),
            );
        }
    }
}

pub struct Scope(());

impl Drop for Scope {
    fn drop(&mut self) {
        let lease = held().take();
        drop(lease);
    }
}

fn install(lease: RemoteLease) -> Scope {
    let previous = held().replace(lease);
    drop(previous);
    Scope(())
}

pub fn pass_lease(command: &mut std::process::Command) -> bool {
    match held().as_ref() {
        Some(lease) if !lease.handed => {
            command.env(ENV_REMOTE_LEASE, lease.encode());
            true
        }
        _ => {
            command.env_remove(ENV_REMOTE_LEASE);
            false
        }
    }
}

pub fn lease_handed() {
    if let Some(lease) = held().as_mut() {
        lease.handed = true;
        lease.renewal.stop();
    }
}

pub fn inherit_lease() -> Option<Scope> {
    let text = std::env::var(ENV_REMOTE_LEASE).ok()?;
    unsafe { std::env::remove_var(ENV_REMOTE_LEASE) };
    let mut fields = text.split(' ');
    let pre_key = Digest::from_hex(fields.next()?)?;
    let key = Digest::from_hex(fields.next()?)?;
    let holder = fields
        .next()
        .and_then(|hex| u128::from_str_radix(hex, 16).ok())
        .filter(|holder| *holder != 0)?;
    let config = crate::config::Config::from_env();
    let url = remote_url(&config.home)?;
    let token = std::env::var("NANORUST_REMOTE_TOKEN").ok().filter(|token| !token.is_empty());
    let urls = shard::parse_list(&url);
    let owner = urls.get(shard::owner(&pre_key, &urls))?.clone();
    Some(install(RemoteLease::start(owner, token, pre_key, key, holder)))
}

pub enum Met<T> {
    Coalesced { found: T, waited_ms: u64 },
    Compile { scope: Option<Scope>, waited_ms: u64 },
}

pub fn remote_flight<T>(mirror: &Mirror, pre_key: &Digest, key: &Digest, fresh: bool, mut lookup: impl FnMut() -> Option<T>) -> Met<T> {
    if !crate::lease::enabled() {
        return Met::Compile { scope: None, waited_ms: 0 };
    }
    let holder = holder_id();
    let clock = Instant::now();
    let mono_ms = || u64::try_from(clock.elapsed().as_millis()).unwrap_or(u64::MAX);
    let mut flight = Meet::new(crate::lease::may_wait(), fresh, 0);
    let claim = || match mirror.meet(pre_key, key, &ask(Verb::Claim, holder)) {
        Ok(Some(Answer::Granted { .. })) => Seen::Granted,
        Ok(Some(Answer::Held { retry_ms })) => Seen::Held { retry_ms },
        _ => Seen::Unavailable,
    };
    let shard = mirror.shard(pre_key);
    let lease = || RemoteLease::start(shard.url.clone(), shard.remote.token.clone(), *pre_key, *key, holder);
    let release = || {
        let _ = send(&shard.url, shard.remote.token.clone(), pre_key, key, &ask(Verb::Release, holder));
    };
    let mut seen = Seen::Start;
    let mut found = None;
    loop {
        match flight.next(seen, mono_ms()) {
            Step::Claim => seen = claim(),
            Step::Wait { millis } => {
                std::thread::sleep(Duration::from_millis(millis));
                seen = claim();
            }
            Step::Lookup => {
                found = lookup();
                seen = if found.is_some() { Seen::Matched } else { Seen::Missed };
            }
            Step::Restore => {
                if flight.granted() {
                    release();
                }
                return match found.take() {
                    Some(found) => Met::Coalesced {
                        found,
                        waited_ms: flight.waited_ms(),
                    },
                    None => Met::Compile {
                        scope: None,
                        waited_ms: flight.waited_ms(),
                    },
                };
            }
            Step::Compile { leased } => {
                let scope = match (leased, flight.granted()) {
                    (true, true) => Some(install(lease())),
                    (false, true) => {
                        release();
                        None
                    }
                    _ => None,
                };
                return Met::Compile {
                    scope,
                    waited_ms: flight.waited_ms(),
                };
            }
        }
    }
}
