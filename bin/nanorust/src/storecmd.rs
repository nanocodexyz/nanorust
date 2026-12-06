use crate::config::Config;
use crate::store::{Store, StoreError};
use nanorust::key::{self, Manifest};
use nanorust::retain;
use nanorust::sha256::Digest;
use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};
use std::time::{Duration, SystemTime};

macro_rules! say {
    ($($argument:tt)*) => {{
        use std::io::Write as _;
        let _ = writeln!(std::io::stdout(), $($argument)*);
    }};
}

pub const GC_SIZE_DEFAULT_BYTES: u64 = 20 * 1024 * 1024 * 1024;
pub const GC_GRACE: Duration = Duration::from_secs(600);
pub const STAT_RECORD_AGE_MAX: Duration = Duration::from_secs(7 * 24 * 3600);

fn files_two_deep(directory: &Path) -> Vec<(PathBuf, fs::Metadata)> {
    let mut out = Vec::new();
    let Ok(fans) = fs::read_dir(directory) else { return out };
    let mut fans: Vec<PathBuf> = fans
        .filter_map(Result::ok)
        .map(|entry| entry.path())
        .filter(|path| path.is_dir())
        .collect();
    fans.sort();
    for fan in fans {
        let Ok(entries) = fs::read_dir(&fan) else { continue };
        let mut entries: Vec<(PathBuf, fs::Metadata)> = entries
            .filter_map(Result::ok)
            .filter_map(|entry| Some((entry.path(), entry.metadata().ok()?)))
            .collect();
        entries.sort_by(|left, right| left.0.cmp(&right.0));
        out.extend(entries);
    }
    out
}

fn digest_of(path: &Path) -> Option<Digest> {
    Digest::from_hex(path.file_name()?.to_str()?)
}

pub fn human_bytes(bytes: u64) -> String {
    const UNITS: [&str; 5] = ["B", "KiB", "MiB", "GiB", "TiB"];
    let mut value = bytes as f64;
    let mut unit = 0usize;
    while value >= 1024.0 && unit + 1 < UNITS.len() {
        value /= 1024.0;
        unit += 1;
    }
    if unit == 0 {
        format!("{bytes} B")
    } else {
        format!("{value:.1} {}", UNITS[unit])
    }
}

pub fn parse_size(text: &str) -> Option<u64> {
    let text = text.trim();
    let (number, multiplier) = match text.chars().last()? {
        'K' | 'k' => (&text[..text.len() - 1], 1024u64),
        'M' | 'm' => (&text[..text.len() - 1], 1024 * 1024),
        'G' | 'g' => (&text[..text.len() - 1], 1024 * 1024 * 1024),
        'T' | 't' => (&text[..text.len() - 1], 1024 * 1024 * 1024 * 1024),
        _ => (text, 1),
    };
    number.trim().parse::<u64>().ok()?.checked_mul(multiplier)
}

fn open() -> Result<Store, String> {
    let config = Config::from_env();
    let root = config.store.ok_or("store disabled by NANORUST_NO_STORE")?;
    Store::open(&root).map_err(|error: StoreError| error.to_string())
}

pub fn run(args: &[String]) -> i32 {
    let store = match open() {
        Ok(store) => store,
        Err(error) => {
            eprintln!("nanorust store: {error}");
            return 1;
        }
    };
    match args.first().map(String::as_str) {
        Some("stats") => stats(&store),
        Some("gc") => {
            let mut limit = GC_SIZE_DEFAULT_BYTES;
            if let Some(index) = args.iter().position(|arg| arg == "--max-size") {
                match args.get(index + 1).and_then(|text| parse_size(text)) {
                    Some(bytes) => limit = bytes,
                    None => {
                        eprintln!("nanorust store gc: --max-size needs a size like 10G");
                        return 2;
                    }
                }
            }
            gc(&store, limit)
        }
        Some("verify") => verify(&store, args.iter().any(|arg| arg == "--repair")),
        Some("serve") => serve(store, &args[1..]),
        Some("push") => push_all(&store),
        _ => {
            eprintln!(
                "usage: nanorust store stats | gc [--max-size SIZE] | verify [--repair] | serve [--listen ADDR] [--read-only] [--max-size SIZE] | push"
            );
            2
        }
    }
}

fn push_all(store: &Store) -> i32 {
    let config = Config::from_env();
    let Some(mirror) = crate::mirror::from_env(&config.home) else {
        eprintln!("nanorust store push: set NANORUST_REMOTE=http://host:port (or it was unreachable in the last minute)");
        return 2;
    };
    let mut entries: Vec<(Digest, Digest)> = Vec::new();
    for (directory, _) in files_two_deep(&store.layout.manifests()) {
        let Some(pre_key) = directory.file_name().and_then(|name| name.to_str()).and_then(Digest::from_hex) else {
            continue;
        };
        let Ok(names) = fs::read_dir(&directory) else { continue };
        for name in names.filter_map(Result::ok) {
            if let Some(manifest) = name.file_name().to_str().and_then(Digest::from_hex) {
                entries.push((pre_key, manifest));
            }
        }
    }
    entries.sort();
    let (mut sent, mut skipped, mut failed) = (0usize, 0usize, 0usize);
    for (pre_key, manifest) in &entries {
        match mirror.push(store, pre_key, manifest) {
            Ok(0) => skipped += 1,
            Ok(_) => sent += 1,
            Err(error) => {
                failed += 1;
                if failed <= 3 {
                    eprintln!("nanorust store push: {}: {error}", pre_key.hex());
                }
            }
        }
    }
    say!(
        "nanorust store push: {} entries: {sent} sent, {skipped} already there, {failed} failed",
        entries.len()
    );
    if failed == 0 { 0 } else { 1 }
}

pub const SERVE_CONNECTIONS_MAX: usize = 64;
pub const SERVE_GC_INTERVAL: Duration = Duration::from_secs(600);
pub const SERVE_LISTEN_DEFAULT: &str = "127.0.0.1:7878";

fn serve_one(store: &Store, stream: std::net::TcpStream, read_only: bool, token: Option<&str>) -> std::io::Result<()> {
    use nanorust::remote::{self, Object};
    stream.set_read_timeout(Some(crate::http::IO_TIMEOUT))?;
    stream.set_write_timeout(Some(crate::http::IO_TIMEOUT))?;
    let mut writer = stream.try_clone()?;
    let mut reader = std::io::BufReader::new(stream);
    let request = crate::http::read_request(&mut reader, remote::OBJECT_BYTES_MAX)?;
    if token.is_some() && request.token.as_deref() != token {
        return crate::http::respond(&mut writer, 401, b"token required\n");
    }
    let Some(object) = remote::parse_path(&request.path) else {
        return crate::http::respond(&mut writer, 404, b"no such object\n");
    };
    let path = crate::mirror::object_path(store, &object);
    match (request.method.as_str(), &object) {
        ("GET", Object::Manifests(_)) => {
            let mut names: Vec<String> = fs::read_dir(&path)
                .map(|entries| {
                    entries
                        .filter_map(Result::ok)
                        .filter_map(|entry| entry.file_name().to_str().map(str::to_string))
                        .collect()
                })
                .unwrap_or_default();
            names.retain(|name| Digest::from_hex(name).is_some());
            names.sort();
            let body: String = names.iter().map(|name| format!("{name}\n")).collect();
            crate::http::respond(&mut writer, if names.is_empty() { 404 } else { 200 }, body.as_bytes())
        }
        ("GET", _) => match fs::read(&path) {
            Ok(bytes) => {
                if let Object::Action(key) = &object {
                    store.touch_action(key);
                }
                crate::http::respond(&mut writer, 200, &bytes)
            }
            Err(_) => crate::http::respond(&mut writer, 404, b""),
        },
        ("HEAD", _) => crate::http::respond(&mut writer, if path.is_file() { 200 } else { 404 }, b""),
        ("PUT", _) if read_only => crate::http::respond(&mut writer, 403, b"read-only\n"),
        ("PUT", _) => match remote::check_upload(&object, &request.body) {
            Err(error) => crate::http::respond(&mut writer, 400, format!("{error}\n").as_bytes()),
            Ok(()) if path.is_file() => crate::http::respond(&mut writer, 200, b""),
            Ok(()) => match crate::store::write_atomic(&path, &request.body, 0o444) {
                Ok(()) => crate::http::respond(&mut writer, 201, b""),
                Err(error) => crate::http::respond(&mut writer, 500, format!("{error}\n").as_bytes()),
            },
        },
        _ => crate::http::respond(&mut writer, 405, b""),
    }
}

fn serve(store: Store, args: &[String]) -> i32 {
    let listen = args
        .iter()
        .position(|arg| arg == "--listen")
        .and_then(|index| args.get(index + 1))
        .map_or(SERVE_LISTEN_DEFAULT, String::as_str);
    let read_only = args.iter().any(|arg| arg == "--read-only");
    let limit = match args.iter().position(|arg| arg == "--max-size") {
        None => None,
        Some(index) => match args.get(index + 1).and_then(|text| parse_size(text)) {
            Some(bytes) => Some(bytes),
            None => {
                eprintln!("nanorust store serve: --max-size needs a size like 40G");
                return 2;
            }
        },
    };
    let token = std::env::var("NANORUST_REMOTE_TOKEN").ok().filter(|token| !token.is_empty());
    let listener = match crate::http::bind(listen) {
        Ok(listener) => listener,
        Err(error) => {
            eprintln!("nanorust store serve: cannot listen on {listen}: {error}");
            return 1;
        }
    };
    say!(
        "nanorust store serve: {} on http://{listen}{}{}",
        store.layout.root.display(),
        if read_only { ", read-only" } else { "" },
        if token.is_some() { ", token required" } else { "" }
    );
    let store = std::sync::Arc::new(store);
    if let Some(limit) = limit {
        let collected = store.clone();
        std::thread::spawn(move || {
            loop {
                gc(&collected, limit);
                std::thread::sleep(SERVE_GC_INTERVAL);
            }
        });
    }
    let token = std::sync::Arc::new(token);
    let active = std::sync::Arc::new(std::sync::atomic::AtomicUsize::new(0));
    for stream in listener.incoming() {
        let Ok(mut stream) = stream else { continue };
        if active.load(std::sync::atomic::Ordering::SeqCst) >= SERVE_CONNECTIONS_MAX {
            let _ = crate::http::respond(&mut stream, 503, b"busy\n");
            continue;
        }
        active.fetch_add(1, std::sync::atomic::Ordering::SeqCst);
        let (store, token, active) = (store.clone(), token.clone(), active.clone());
        std::thread::spawn(move || {
            let _ = serve_one(&store, stream, read_only, token.as_deref());
            active.fetch_sub(1, std::sync::atomic::Ordering::SeqCst);
        });
    }
    0
}

fn stats(store: &Store) -> i32 {
    let blobs = files_two_deep(&store.layout.blobs());
    let blob_bytes: u64 = blobs.iter().map(|(_, metadata)| metadata.len()).sum();
    let actions = files_two_deep(&store.layout.actions());
    let keys = files_two_deep(&store.layout.manifests());
    let manifests: usize = keys
        .iter()
        .filter_map(|(path, _)| fs::read_dir(path).ok())
        .map(|entries| entries.count())
        .sum();
    say!("store      {}", store.layout.root.display());
    say!("blobs      {} ({})", blobs.len(), human_bytes(blob_bytes));
    say!("actions    {}", actions.len());
    say!("manifests  {manifests} under {} pre-keys", keys.len());
    let mut events: BTreeMap<String, u64> = BTreeMap::new();
    let mut backends: BTreeMap<String, u64> = BTreeMap::new();
    let mut saved_ms = 0u128;
    if let Ok(text) = fs::read_to_string(store.layout.events()) {
        for line in text.lines() {
            let parts: Vec<&str> = line.splitn(5, ' ').collect();
            if parts.len() < 4 {
                continue;
            }
            *events.entry(parts[0].to_string()).or_default() += 1;
            if parts[0] != "hit" {
                *backends.entry(parts[2].to_string()).or_default() += 1;
            } else {
                saved_ms += parts[3].parse::<u128>().unwrap_or(0);
            }
        }
    }
    let line: Vec<String> = events.iter().map(|(event, count)| format!("{count} {event}")).collect();
    say!("events     {}", if line.is_empty() { "none".to_string() } else { line.join(", ") });
    let line: Vec<String> = backends.iter().map(|(backend, count)| format!("{count} {backend}")).collect();
    say!("compiled   {}", if line.is_empty() { "none".to_string() } else { line.join(", ") });
    let hits = events.get("hit").copied().unwrap_or(0);
    let total: u64 = events.values().sum();
    if total > 0 {
        say!(
            "hit rate   {:.1}% ({hits} of {total}; restores took {:.1}s summed)",
            hits as f64 * 100.0 / total as f64,
            saved_ms as f64 / 1000.0
        );
    }
    0
}

fn old(metadata: &fs::Metadata, age: Duration) -> bool {
    metadata
        .modified()
        .ok()
        .and_then(|modified| SystemTime::now().duration_since(modified).ok())
        .is_some_and(|elapsed| elapsed >= age)
}

pub fn gc(store: &Store, limit: u64) -> i32 {
    let now = SystemTime::now();
    let age = |metadata: &fs::Metadata| {
        metadata
            .modified()
            .ok()
            .and_then(|modified| now.duration_since(modified).ok())
            .unwrap_or(Duration::ZERO)
    };
    let files: BTreeMap<Digest, (PathBuf, fs::Metadata)> = files_two_deep(&store.layout.blobs())
        .into_iter()
        .filter_map(|(path, metadata)| Some((digest_of(&path)?, (path, metadata))))
        .collect();
    let blobs: BTreeMap<Digest, retain::Blob> = files
        .iter()
        .map(|(digest, (_, metadata))| {
            (
                *digest,
                retain::Blob {
                    bytes: metadata.len(),
                    age: age(metadata),
                },
            )
        })
        .collect();
    let mut entries: Vec<retain::Entry> = Vec::new();
    let mut paths: Vec<PathBuf> = Vec::new();
    for (path, metadata) in files_two_deep(&store.layout.actions()) {
        let Some(key) = digest_of(&path) else { continue };
        let referenced = fs::read(&path).ok().and_then(|bytes| key::action_blobs(&bytes)).unwrap_or_default();
        entries.push(retain::Entry {
            kind: retain::Kind::Action,
            key,
            age: age(&metadata),
            blobs: referenced,
        });
        paths.push(path);
    }
    for (path, metadata) in files_two_deep(&crate::incremental::records_dir(store)) {
        let Some(key) = digest_of(&path) else { continue };
        let referenced = crate::incremental::read_record(&path)
            .map(|record| crate::incremental::blobs_of(&record))
            .unwrap_or_default();
        entries.push(retain::Entry {
            kind: retain::Kind::Incremental,
            key,
            age: age(&metadata),
            blobs: referenced,
        });
        paths.push(path);
    }
    let plan = retain::entries_to_remove(&entries, &blobs, limit);
    let mut removed = vec![false; entries.len()];
    for index in plan.expired.iter().chain(&plan.evicted) {
        removed[*index] = fs::remove_file(&paths[*index]).is_ok();
    }
    let gone = |kind: retain::Kind| {
        (0..entries.len())
            .filter(|index| removed[*index] && entries[*index].kind == kind)
            .count()
    };
    let (removed_actions, removed_records) = (gone(retain::Kind::Action), gone(retain::Kind::Incremental));
    let expired_records = plan.expired.iter().filter(|index| removed[**index]).count();
    let live_bytes = plan.live_bytes;
    let mut removed_blobs = 0u64;
    let mut freed = 0u64;
    for digest in retain::blobs_to_remove(&entries, &removed, &blobs) {
        let (path, metadata) = &files[&digest];
        if fs::remove_file(path).is_ok() {
            removed_blobs += 1;
            freed += metadata.len();
        }
    }
    let mut removed_manifests = 0u64;
    for (directory, _) in files_two_deep(&store.layout.manifests()) {
        let Some(pre_key) = digest_of(&directory) else { continue };
        let Ok(entries) = fs::read_dir(&directory) else { continue };
        for entry in entries.filter_map(Result::ok) {
            let path = entry.path();
            let Some(manifest) = digest_of(&path) else { continue };
            let orphan = !store.layout.action(&key::action_key(&pre_key, &manifest)).is_file();
            if orphan && entry.metadata().is_ok_and(|metadata| old(&metadata, GC_GRACE)) && fs::remove_file(&path).is_ok() {
                removed_manifests += 1;
            }
        }
        let _ = fs::remove_dir(&directory);
    }
    if let Ok(entries) = fs::read_dir(store.layout.root.join("tables")) {
        for entry in entries.filter_map(Result::ok) {
            if entry.metadata().is_ok_and(|metadata| old(&metadata, retain::INCREMENTAL_AGE_MAX)) {
                let _ = fs::remove_file(entry.path());
            }
        }
    }
    let mut removed_stats = 0u64;
    for (path, metadata) in files_two_deep(&store.layout.stats()) {
        if old(&metadata, STAT_RECORD_AGE_MAX) && fs::remove_file(&path).is_ok() {
            removed_stats += 1;
        }
    }
    if let Ok(entries) = fs::read_dir(store.layout.tmp()) {
        for entry in entries.filter_map(Result::ok) {
            if entry.metadata().is_ok_and(|metadata| old(&metadata, GC_GRACE)) {
                let _ = fs::remove_file(entry.path());
            }
        }
    }
    say!(
        "removed {removed_actions} actions, {removed_records} incremental records ({expired_records} unused for 3 days), {removed_blobs} blobs ({}), {removed_manifests} manifests, {removed_stats} stat records; {} referenced, limit {}",
        human_bytes(freed),
        human_bytes(live_bytes),
        human_bytes(limit)
    );
    let functions = crate::fnstore::gc(&store.layout.root, now);
    if functions.removed > 0 {
        say!(
            "removed {} function record sets ({}) unused for 3 days; {} kept",
            functions.removed,
            human_bytes(functions.freed_bytes),
            functions.kept
        );
    }
    0
}

fn verify(store: &Store, repair: bool) -> i32 {
    let mut problems = 0u64;
    let mut checked = 0u64;
    let mut report = |what: String, path: &Path| {
        problems += 1;
        say!("{what}: {}", path.display());
        if repair {
            let _ = fs::remove_file(path);
        }
    };
    for (path, _) in files_two_deep(&store.layout.blobs()) {
        checked += 1;
        let Some(expected) = digest_of(&path) else {
            report("stray file".to_string(), &path);
            continue;
        };
        match fs::File::open(&path).and_then(crate::store::hash_reader) {
            Ok((digest, _)) if digest == expected => {}
            Ok((digest, _)) => report(format!("blob hashes to {digest}"), &path),
            Err(error) => report(format!("unreadable blob ({error})"), &path),
        }
    }
    for (path, _) in files_two_deep(&store.layout.actions()) {
        checked += 1;
        match fs::read(&path).ok().and_then(|bytes| key::action_blobs(&bytes)) {
            Some(referenced) => {
                let missing = referenced.into_iter().find(|digest| !store.has_blob(digest));
                if let Some(digest) = missing {
                    report(format!("action references missing blob {digest}"), &path);
                }
            }
            None => report("undecodable action".to_string(), &path),
        }
    }
    for (directory, _) in files_two_deep(&store.layout.manifests()) {
        let Ok(entries) = fs::read_dir(&directory) else { continue };
        for entry in entries.filter_map(Result::ok) {
            checked += 1;
            let path = entry.path();
            let decoded = fs::read_to_string(&path).ok().and_then(|text| Manifest::decode(&text).ok());
            match (decoded, digest_of(&path)) {
                (Some(manifest), Some(name)) if manifest.digest() == name => {}
                _ => report("manifest does not match its name".to_string(), &path),
            }
        }
    }
    say!(
        "checked {checked} files, {problems} problems{}",
        if repair && problems > 0 { " (removed)" } else { "" }
    );
    if problems > 0 { 1 } else { 0 }
}
