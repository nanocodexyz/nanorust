use crate::http::{self, Remote};
use crate::mirror::Mirror;
use crate::serve::{self, Hooks, Idle};
use crate::store::{Store, mtime_nanos, write_atomic};
use nanorust::batch::STATS_PATH;
use nanorust::node::{self, Identity, Probe, Route, Seen, Starter, Step};
use nanorust::sha256::Digest;
use std::fs::{self, File, OpenOptions};
use std::os::unix::fs::{DirBuilderExt, MetadataExt, OpenOptionsExt, PermissionsExt};
use std::os::unix::process::CommandExt;
use std::path::{Path, PathBuf};
use std::process::{Child, Command, Stdio};
use std::time::{Duration, Instant, SystemTime};

pub const NODE_MAX_SIZE_DEFAULT: &str = "20G";
const SOCKET_NAME: &str = "sock";
const LOCK_NAME: &str = "lock";
const FAILED_NAME: &str = "failed";
const LOG_NAME: &str = "log";
const STORE_NAME: &str = "store";
const UPSTREAM_DOWN_NAME: &str = "upstream-down";
const LOG_BYTES_MAX: u64 = 1 << 20;

unsafe extern "C" {
    fn setsid() -> i32;
}

fn enabled() -> bool {
    std::env::var("NANORUST_NODE_TIER").map_or(true, |value| value != "0")
}

fn root() -> PathBuf {
    match std::env::var_os("NANORUST_NODE_DIR") {
        Some(dir) if !dir.is_empty() => PathBuf::from(dir),
        _ => crate::config::home_dir().join(".nanorust").join("node"),
    }
}

fn token_source() -> Option<crate::config::TokenSource> {
    crate::config::TokenSource::from_env()
}

fn set_dir(list: &str, token: Option<&crate::config::TokenSource>) -> PathBuf {
    let key = token.map(crate::config::TokenSource::set_key);
    root().join(node::set_name(&node::set_id(list, key.as_deref())))
}

fn own_stamp() -> Option<Digest> {
    let exe = std::env::current_exe().ok()?;
    let metadata = fs::metadata(exe).ok()?;
    Some(node::stamp(metadata.dev(), metadata.ino(), metadata.len(), mtime_nanos(&metadata)))
}

fn socket_url(dir: &Path) -> Option<String> {
    let path = dir.join(SOCKET_NAME);
    let text = path.to_str()?;
    (text.len() <= node::NODE_SOCKET_PATH_BYTES_MAX).then(|| format!("{}{text}", http::UNIX_PREFIX))
}

fn probe(url: &str, token: Option<&crate::config::TokenSource>) -> (Probe, Option<Remote>) {
    let Ok(remote) = Remote::parse(url, token.cloned()) else {
        return (Probe::Silent, None);
    };
    let answered = remote
        .probe(STATS_PATH, Duration::from_millis(node::NODE_PROBE_MILLISECONDS_MAX))
        .ok()
        .filter(|response| response.status == 200)
        .and_then(|response| String::from_utf8(response.body).ok())
        .and_then(|body| Identity::from_stats(&body));
    match answered {
        Some(identity) => (Probe::Answered(identity), Some(remote)),
        None => (Probe::Silent, None),
    }
}

pub fn client(list: &str, token: Option<&crate::config::TokenSource>) -> Option<Mirror> {
    if !enabled() || list.starts_with(http::UNIX_PREFIX) {
        return None;
    }
    let mine = own_stamp()?;
    let url = socket_url(&set_dir(list, token))?;
    let (seen, remote) = probe(&url, token);
    match (node::route(&seen, &mine), remote) {
        (Route::Node, Some(remote)) => Some(Mirror::with_remote(url, remote)),
        _ => None,
    }
}

fn recent(path: &Path, window: Duration) -> bool {
    fs::metadata(path)
        .and_then(|metadata| metadata.modified())
        .ok()
        .and_then(|modified| SystemTime::now().duration_since(modified).ok())
        .is_some_and(|age| age < window)
}

fn spawn(dir: &Path, list: &str) -> Option<Child> {
    let exe = std::env::current_exe().ok()?;
    let log_path = dir.join(LOG_NAME);
    let mut log = OpenOptions::new().create(true).append(true).mode(0o600).open(&log_path).ok()?;
    if log.metadata().is_ok_and(|metadata| metadata.len() > LOG_BYTES_MAX) {
        log = File::create(&log_path).ok()?;
    }
    let err = log.try_clone().ok()?;
    let mut command = Command::new(exe);
    command
        .arg("__node-serve")
        .arg(dir)
        .arg(list)
        .current_dir("/")
        .env_remove("NANORUST_WRAPPER")
        .env_remove("NANORUST_UPSTREAM_TOKEN")
        .stdin(Stdio::null())
        .stdout(log)
        .stderr(err);
    unsafe {
        command.pre_exec(|| {
            setsid();
            Ok(())
        });
    }
    command.spawn().ok()
}

pub fn ensure(home: &Path) {
    if !enabled() {
        return;
    }
    let Some(list) = crate::mirror::remote_url(home) else { return };
    let token = token_source();
    if list.starts_with(http::UNIX_PREFIX) || Mirror::new(&list, token.clone(), None).is_err() {
        return;
    }
    let Some(mine) = own_stamp() else { return };
    let dir = set_dir(&list, token.as_ref());
    if fs::DirBuilder::new().recursive(true).mode(0o700).create(&dir).is_err() {
        return;
    }
    let Some(url) = socket_url(&dir) else { return };
    let mut starter = Starter::new();
    let mut seen = Seen::Start {
        backed_off: recent(&dir.join(FAILED_NAME), Duration::from_millis(node::NODE_BACKOFF_MILLISECONDS)),
    };
    let mut lock: Option<File> = None;
    let mut child: Option<Child> = None;
    let mut failed_spawn = false;
    loop {
        match starter.next(seen, &mine) {
            Step::Probe => {
                let begin = Instant::now();
                let (answer, _) = probe(&url, token.as_ref());
                let elapsed_ms = u64::try_from(begin.elapsed().as_millis()).unwrap_or(u64::MAX);
                let exited = child.as_mut().is_some_and(|child| !matches!(child.try_wait(), Ok(None)));
                seen = if exited && !node::usable(&answer, &mine) {
                    Seen::Exited
                } else {
                    Seen::Probed { probe: answer, elapsed_ms }
                };
            }
            Step::Lock => {
                let file = OpenOptions::new()
                    .create(true)
                    .truncate(false)
                    .write(true)
                    .mode(0o600)
                    .open(dir.join(LOCK_NAME));
                seen = match file {
                    Ok(file) if file.try_lock().is_ok() => {
                        lock = Some(file);
                        Seen::Locked
                    }
                    _ => Seen::LockBusy,
                };
            }
            Step::Wait { millis } => {
                std::thread::sleep(Duration::from_millis(millis));
                seen = Seen::Waited;
            }
            Step::Spawn => {
                child = spawn(&dir, &list);
                failed_spawn = child.is_none();
                seen = if failed_spawn { Seen::SpawnFailed } else { Seen::Spawned };
            }
            Step::Use => break,
            Step::Direct => {
                if let Some(mut child) = child.take() {
                    let _ = child.kill();
                    let _ = child.wait();
                    failed_spawn = true;
                }
                if failed_spawn {
                    let _ = write_atomic(&dir.join(FAILED_NAME), b"node tier did not start\n", 0o600);
                    eprintln!(
                        "nanorust: node cache tier did not start (see {}); using the remote directly",
                        dir.join(LOG_NAME).display()
                    );
                }
                break;
            }
        }
    }
    assert!(starter.finished());
    drop(lock);
}

fn retire(socket: &Path, parked: &Path, inode: (u64, u64)) {
    if fs::rename(socket, parked).is_err() {
        return;
    }
    let ours = fs::metadata(parked).is_ok_and(|metadata| (metadata.dev(), metadata.ino()) == inode);
    if ours {
        let _ = fs::remove_file(parked);
    } else {
        let _ = fs::rename(parked, socket);
    }
}

pub fn run_daemon(args: &[String]) -> i32 {
    let [dir, list] = args else {
        eprintln!("usage: nanorust __node-serve DIR URL[,URL...]");
        return 2;
    };
    let dir = PathBuf::from(dir);
    let Some(mine) = own_stamp() else {
        eprintln!("nanorust node: cannot stat own executable");
        return 1;
    };
    let store = match Store::open(&dir.join(STORE_NAME)) {
        Ok(store) => store,
        Err(error) => {
            eprintln!("nanorust node: cannot open store: {error}");
            return 1;
        }
    };
    let pid = std::process::id();
    let socket = dir.join(SOCKET_NAME);
    let fresh = dir.join(format!("{SOCKET_NAME}.{pid}"));
    let parked = dir.join(format!("{SOCKET_NAME}.{pid}.retired"));
    if fresh.as_os_str().len() > http::UNIX_PATH_BYTES_MAX {
        eprintln!("nanorust node: {} is too long for a socket path", fresh.display());
        return 1;
    }
    let _ = fs::remove_file(&fresh);
    let listener = match http::bind(&format!("{}{}", http::UNIX_PREFIX, fresh.display())) {
        Ok(listener) => listener,
        Err(error) => {
            eprintln!("nanorust node: cannot listen on {}: {error}", fresh.display());
            return 1;
        }
    };
    let bound = fs::set_permissions(&fresh, fs::Permissions::from_mode(0o600))
        .and_then(|()| fs::metadata(&fresh))
        .map(|metadata| (metadata.dev(), metadata.ino()))
        .and_then(|inode| fs::rename(&fresh, &socket).map(|()| inode));
    let inode = match bound {
        Ok(inode) => inode,
        Err(error) => {
            let _ = fs::remove_file(&fresh);
            eprintln!("nanorust node: cannot publish {}: {error}", socket.display());
            return 1;
        }
    };
    let bound_ms = std::env::var("NANORUST_NODE_IDLE_SECONDS")
        .ok()
        .and_then(|text| text.parse::<u64>().ok())
        .map_or(node::NODE_IDLE_MILLISECONDS_DEFAULT, |seconds| seconds.saturating_mul(1000));
    let max_size = std::env::var("NANORUST_NODE_MAX_SIZE")
        .ok()
        .filter(|text| !text.is_empty())
        .unwrap_or_else(|| NODE_MAX_SIZE_DEFAULT.to_string());
    let current_socket = socket.clone();
    let hooks = Hooks {
        listener: Some(listener),
        identity: Some(Identity { pid, stamp: mine }.encode()),
        upstream_down: Some(dir.join(UPSTREAM_DOWN_NAME)),
        idle: Some(Idle {
            bound_ms,
            current: Box::new(move || {
                let ours = fs::metadata(&current_socket).is_ok_and(|metadata| (metadata.dev(), metadata.ino()) == inode);
                ours && own_stamp() == Some(mine)
            }),
            retire: Box::new(move || retire(&socket, &parked, inode)),
        }),
    };
    let args: Vec<String> = [
        "--listen",
        &format!("{}{}", http::UNIX_PREFIX, dir.join(SOCKET_NAME).display()),
        "--upstream",
        list,
        "--max-size",
        &max_size,
    ]
    .iter()
    .map(|arg| arg.to_string())
    .collect();
    serve::serve_with(store, &args, hooks)
}
