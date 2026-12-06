use nanorust_link::{Files, LinkError, Outcome};
use std::collections::HashMap;
use std::ffi::c_void;
use std::fs::{File, OpenOptions};
use std::io::Write;
use std::os::unix::fs::OpenOptionsExt;
use std::os::unix::io::AsRawFd;
use std::os::unix::process::CommandExt;
use std::process::{Command, ExitCode};
use std::sync::Mutex;

unsafe extern "C" {
    fn mmap(address: *mut c_void, length: usize, protection: i32, flags: i32, descriptor: i32, offset: i64) -> *mut c_void;
}

const PROT_READ: i32 = 1;
const MAP_PRIVATE: i32 = 2;
const MAP_FAILED: usize = usize::MAX;
const OUTPUT_MODE: u32 = 0o777;

#[derive(Clone, Copy)]
struct Mapping {
    address: usize,
    length: usize,
}

struct Disk {
    maps: Mutex<HashMap<String, Option<Mapping>>>,
}

fn map_file(path: &str) -> Option<Mapping> {
    let file = File::open(path).ok()?;
    let metadata = file.metadata().ok()?;
    if !metadata.is_file() {
        return None;
    }
    let length = metadata.len() as usize;
    if length == 0 {
        return Some(Mapping { address: 0, length: 0 });
    }
    let address = unsafe { mmap(std::ptr::null_mut(), length, PROT_READ, MAP_PRIVATE, file.as_raw_fd(), 0) };
    if address as usize == MAP_FAILED {
        return None;
    }
    Some(Mapping {
        address: address as usize,
        length,
    })
}

impl Files for Disk {
    fn read(&self, path: &str) -> Option<&[u8]> {
        let mut maps = self.maps.lock().expect("file map lock");
        let mapping = match maps.get(path) {
            Some(mapping) => *mapping,
            None => {
                let mapping = map_file(path);
                maps.insert(path.to_string(), mapping);
                mapping
            }
        }?;
        if mapping.length == 0 {
            return Some(&[]);
        }
        Some(unsafe { std::slice::from_raw_parts(mapping.address as *const u8, mapping.length) })
    }
}

fn on_path(program: &str) -> bool {
    std::env::var_os("PATH").is_some_and(|path| std::env::split_paths(&path).any(|directory| directory.join(program).is_file()))
}

fn log(line: &str) {
    let Ok(path) = std::env::var("NANORUST_LD_LOG") else { return };
    if let Ok(mut file) = OpenOptions::new().append(true).create(true).open(path) {
        let _ = writeln!(file, "{line}");
    }
}

fn fallback(arguments: &[String], reason: &str) -> ExitCode {
    let program = std::env::var("NANORUST_LD_FALLBACK").unwrap_or_else(|_| {
        if on_path("ld.mold") {
            "ld.mold".to_string()
        } else {
            "ld.bfd".to_string()
        }
    });
    eprintln!("nanorust-ld: {reason}; linking with {program}");
    log(&format!("fallback {reason}"));
    let error = Command::new(&program).args(arguments).exec();
    eprintln!("nanorust-ld: cannot run {program}: {error}");
    ExitCode::FAILURE
}

fn write_output(path: &str, bytes: &[u8]) -> std::io::Result<()> {
    match std::fs::remove_file(path) {
        Ok(()) => {}
        Err(error) if error.kind() == std::io::ErrorKind::NotFound => {}
        Err(error) => return Err(error),
    }
    let mut file = OpenOptions::new().write(true).create_new(true).mode(OUTPUT_MODE).open(path)?;
    file.write_all(bytes)
}

fn main() -> ExitCode {
    let arguments: Vec<String> = std::env::args().skip(1).collect();
    let strict = std::env::var("NANORUST_LD_STRICT").is_ok_and(|value| value == "1");
    if let Ok(name) = std::env::var("NANORUST_CANARY")
        && let Some(canary) = nanorust_sim_core::Canary::from_name(&name)
    {
        nanorust_sim_core::arm(canary);
    }
    let disk = Disk {
        maps: Mutex::new(HashMap::new()),
    };
    let start = std::time::Instant::now();
    let result = nanorust_link::link(&arguments, &disk);
    if let Ok(Outcome::Linked { path, bytes }) = &result {
        log(&format!("linked {path} bytes={} us={}", bytes.len(), start.elapsed().as_micros()));
    }
    match result {
        Ok(Outcome::Version) => {
            println!("nanorust-ld 0.1 (compatible with GNU linkers)");
            ExitCode::SUCCESS
        }
        Ok(Outcome::Linked { path, bytes }) => match write_output(&path, &bytes) {
            Ok(()) => ExitCode::SUCCESS,
            Err(error) => {
                eprintln!("nanorust-ld: cannot write {path}: {error}");
                ExitCode::FAILURE
            }
        },
        Err(LinkError::Unsupported(what)) if !strict => fallback(&arguments, &format!("unsupported {what}")),
        Err(error) => {
            eprintln!("nanorust-ld: error: {error}");
            ExitCode::FAILURE
        }
    }
}
