use crate::store::Store;
use nanorust::flight::{Flight, Holder, LEASE_RECORD_BYTES_MAX, Probe, Seen, Step};
use nanorust::sha256::Digest;
use std::fs::{self, File, OpenOptions, TryLockError};
use std::io::{self, Read};
use std::os::unix::fs::{FileExt, MetadataExt};
use std::os::unix::io::{AsRawFd, FromRawFd};
use std::os::unix::process::CommandExt;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::{Duration, Instant, SystemTime, UNIX_EPOCH};

pub const ENV_SINGLE_FLIGHT: &str = "NANORUST_SINGLE_FLIGHT";
pub const ENV_LEASE_HELD: &str = "NANORUST_LEASE_HELD";
pub const ENV_LEASE_FD: &str = "NANORUST_LEASE_FD";
pub const ENV_LEASE_PATH: &str = "NANORUST_LEASE_PATH";
pub const LEASE_OPEN_ATTEMPTS_MAX: u32 = 4;
pub const LEASE_FD_MAX: i32 = 1 << 20;

const F_GETFD: i32 = 1;
const F_SETFD: i32 = 2;
const FD_CLOEXEC: i32 = 1;

unsafe extern "C" {
    fn fcntl(fd: i32, cmd: i32, ...) -> i32;
}

pub fn enabled() -> bool {
    std::env::var(ENV_SINGLE_FLIGHT).map_or(true, |value| value != "0")
}

pub fn may_wait() -> bool {
    std::env::var_os(ENV_LEASE_HELD).is_none()
}

pub fn lease_path(store: &Store, key: &Digest) -> PathBuf {
    let hex = key.hex();
    store.layout.root.join("leases").join(&hex[..2]).join(&hex)
}

fn wall_ms() -> u64 {
    SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map_or(0, |since| u64::try_from(since.as_millis()).unwrap_or(u64::MAX))
}

fn mtime_ms(metadata: &fs::Metadata) -> u64 {
    u64::try_from(metadata.mtime()).unwrap_or(0) * 1000 + u64::try_from(metadata.mtime_nsec()).unwrap_or(0) / 1_000_000
}

fn read_holder(file: &File) -> Option<Holder> {
    let mut bytes = Vec::with_capacity(LEASE_RECORD_BYTES_MAX + 1);
    let limit = u64::try_from(LEASE_RECORD_BYTES_MAX + 1).expect("record bound fits u64");
    let mut reader: &File = file;
    let mut taken = Read::take(&mut reader, limit);
    let _ = taken.read_to_end(&mut bytes);
    std::str::from_utf8(&bytes).ok().and_then(|text| Holder::decode(text).ok())
}

fn locked_probe(file: &File) -> io::Result<Probe> {
    let started_ms = match read_holder(file) {
        Some(holder) => holder.started_ms,
        None => mtime_ms(&file.metadata()?),
    };
    Ok(Probe::Locked { started_ms })
}

fn same_file(a: &fs::Metadata, b: &fs::Metadata) -> bool {
    a.dev() == b.dev() && a.ino() == b.ino()
}

pub struct Lease {
    file: File,
    path: PathBuf,
    handed_off: bool,
}

impl Lease {
    fn take(file: File, path: PathBuf) -> io::Result<Lease> {
        let holder = Holder {
            pid: std::process::id(),
            started_ms: wall_ms(),
        };
        file.set_len(0)?;
        file.write_all_at(holder.encode().as_bytes(), 0)?;
        Ok(Lease {
            file,
            path,
            handed_off: false,
        })
    }

    pub fn pass_to(&self, command: &mut Command) {
        let fd = self.file.as_raw_fd();
        command.env(ENV_LEASE_FD, fd.to_string()).env(ENV_LEASE_PATH, &self.path);
        unsafe {
            command.pre_exec(move || {
                if fcntl(fd, F_SETFD, 0) == -1 {
                    return Err(io::Error::last_os_error());
                }
                Ok(())
            });
        }
    }

    pub fn handed_off(&mut self) {
        self.handed_off = true;
    }
}

impl Drop for Lease {
    fn drop(&mut self) {
        if !self.handed_off
            && let (Ok(held), Ok(current)) = (self.file.metadata(), fs::metadata(&self.path))
            && same_file(&held, &current)
        {
            let _ = fs::remove_file(&self.path);
        }
    }
}

pub fn inherited() -> Option<Lease> {
    let fd = std::env::var(ENV_LEASE_FD).ok();
    let path = std::env::var_os(ENV_LEASE_PATH).map(PathBuf::from);
    unsafe {
        std::env::remove_var(ENV_LEASE_FD);
        std::env::remove_var(ENV_LEASE_PATH);
    }
    let fd: i32 = fd?.parse().ok().filter(|fd| (3..LEASE_FD_MAX).contains(fd))?;
    let path = path?;
    if unsafe { fcntl(fd, F_GETFD) } == -1 || unsafe { fcntl(fd, F_SETFD, FD_CLOEXEC) } == -1 {
        return None;
    }
    let file = unsafe { File::from_raw_fd(fd) };
    Some(Lease {
        file,
        path,
        handed_off: false,
    })
}

struct Acquired {
    probe: Probe,
    lease: Option<Lease>,
    seen: Option<fs::Metadata>,
}

fn acquire(path: &Path) -> io::Result<Acquired> {
    if let Some(parent) = path.parent() {
        fs::create_dir_all(parent)?;
    }
    for _ in 0..LEASE_OPEN_ATTEMPTS_MAX {
        let file = OpenOptions::new().read(true).write(true).create(true).truncate(false).open(path)?;
        let held = file.metadata()?;
        match file.try_lock() {
            Ok(()) => {
                match fs::metadata(path) {
                    Ok(current) if same_file(&held, &current) => {}
                    _ => continue,
                }
                let previous = read_holder(&file);
                let lease = Lease::take(file, path.to_path_buf())?;
                return Ok(Acquired {
                    probe: Probe::Unlocked(previous),
                    lease: Some(lease),
                    seen: Some(held),
                });
            }
            Err(TryLockError::WouldBlock) => {
                return Ok(Acquired {
                    probe: locked_probe(&file)?,
                    lease: None,
                    seen: Some(held),
                });
            }
            Err(TryLockError::Error(error)) => return Err(error),
        }
    }
    Err(io::Error::other(format!("lease {} kept moving", path.display())))
}

fn probe(path: &Path) -> io::Result<(Probe, Option<fs::Metadata>)> {
    let file = match File::open(path) {
        Ok(file) => file,
        Err(error) if error.kind() == io::ErrorKind::NotFound => return Ok((Probe::Absent, None)),
        Err(error) => return Err(error),
    };
    let held = file.metadata()?;
    match file.try_lock_shared() {
        Ok(()) => Ok((Probe::Unlocked(read_holder(&file)), Some(held))),
        Err(TryLockError::WouldBlock) => Ok((locked_probe(&file)?, Some(held))),
        Err(TryLockError::Error(error)) => Err(error),
    }
}

fn break_lease(path: &Path, seen: Option<&fs::Metadata>) {
    if let (Some(seen), Ok(current)) = (seen, fs::metadata(path))
        && same_file(seen, &current)
    {
        let _ = fs::remove_file(path);
    }
}

pub enum Flown<T> {
    Coalesced { found: T, waited_ms: u64 },
    Compile { lease: Option<Lease>, waited_ms: u64 },
}

pub fn single_flight<T>(store: &Store, key: &Digest, mut lookup: impl FnMut() -> Option<T>) -> Flown<T> {
    if !enabled() {
        return Flown::Compile { lease: None, waited_ms: 0 };
    }
    let path = lease_path(store, key);
    let clock = Instant::now();
    let mono_ms = || u64::try_from(clock.elapsed().as_millis()).unwrap_or(u64::MAX);
    let mut flight = Flight::new(may_wait(), 0);
    let mut seen = Seen::Start;
    let mut lease: Option<Lease> = None;
    let mut found: Option<T> = None;
    let mut observed: Option<fs::Metadata> = None;
    loop {
        match flight.next(seen, mono_ms(), wall_ms()) {
            Step::Acquire => {
                seen = match acquire(&path) {
                    Ok(acquired) => {
                        lease = acquired.lease;
                        observed = acquired.seen;
                        Seen::Acquired(acquired.probe)
                    }
                    Err(_) => Seen::Unavailable,
                }
            }
            Step::Wait { millis } => {
                std::thread::sleep(Duration::from_millis(millis));
                seen = match probe(&path) {
                    Ok((probed, metadata)) => {
                        observed = metadata;
                        Seen::Probed(probed)
                    }
                    Err(_) => Seen::Unavailable,
                }
            }
            Step::Break => {
                break_lease(&path, observed.as_ref());
                seen = Seen::Broken;
            }
            Step::Lookup => {
                found = lookup();
                seen = if found.is_some() { Seen::Matched } else { Seen::Missed };
            }
            Step::Restore => {
                return match found.take() {
                    Some(found) => Flown::Coalesced {
                        found,
                        waited_ms: flight.waited_ms(),
                    },
                    None => Flown::Compile {
                        lease: None,
                        waited_ms: flight.waited_ms(),
                    },
                };
            }
            Step::Compile { leased } => {
                return Flown::Compile {
                    lease: if leased { lease.take() } else { None },
                    waited_ms: flight.waited_ms(),
                };
            }
        }
    }
}
