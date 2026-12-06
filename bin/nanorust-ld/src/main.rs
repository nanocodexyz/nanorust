use nanorust_link::{Files, LinkError, Outcome, OutputFile};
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
    fn munmap(address: *mut c_void, length: usize) -> i32;
}

const PROT_READ: i32 = 1;
const PROT_WRITE: i32 = 2;
const MAP_SHARED: i32 = 1;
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

struct MappedOutput {
    created: Option<String>,
    file: Option<File>,
    mapping: Option<Mapping>,
}

impl MappedOutput {
    fn finish(&mut self) -> Result<(), String> {
        if let Some(mapping) = self.mapping.take()
            && unsafe { munmap(mapping.address as *mut c_void, mapping.length) } != 0
        {
            return Err(format!("cannot unmap output: {}", std::io::Error::last_os_error()));
        }
        self.file = None;
        Ok(())
    }
}

impl OutputFile for MappedOutput {
    fn buffer(&mut self, path: &str, bytes: u64) -> Result<&mut [u8], String> {
        match std::fs::remove_file(path) {
            Ok(()) => {}
            Err(error) if error.kind() == std::io::ErrorKind::NotFound => {}
            Err(error) => return Err(format!("cannot remove {path}: {error}")),
        }
        let file = OpenOptions::new()
            .read(true)
            .write(true)
            .create_new(true)
            .mode(OUTPUT_MODE)
            .open(path)
            .map_err(|error| format!("cannot create {path}: {error}"))?;
        self.created = Some(path.to_string());
        file.set_len(bytes).map_err(|error| format!("cannot size {path}: {error}"))?;
        let length = bytes as usize;
        if length == 0 {
            self.file = Some(file);
            return Ok(&mut []);
        }
        let address = unsafe {
            mmap(
                std::ptr::null_mut(),
                length,
                PROT_READ | PROT_WRITE,
                MAP_SHARED,
                file.as_raw_fd(),
                0,
            )
        };
        if address as usize == MAP_FAILED {
            return Err(format!("cannot map {path}: {}", std::io::Error::last_os_error()));
        }
        self.file = Some(file);
        self.mapping = Some(Mapping {
            address: address as usize,
            length,
        });
        Ok(unsafe { std::slice::from_raw_parts_mut(address as *mut u8, length) })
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

fn output_argument(arguments: &[String]) -> Option<&str> {
    let mut found = None;
    for (index, argument) in arguments.iter().enumerate() {
        if argument == "-o" || argument == "--output" || argument == "-output" {
            found = arguments.get(index + 1).map(String::as_str);
        } else if let Some(path) = argument.strip_prefix("--output=").or_else(|| argument.strip_prefix("-output=")) {
            found = Some(path);
        }
    }
    found
}

fn retire_output(arguments: &[String]) -> Option<std::thread::JoinHandle<()>> {
    let path = output_argument(arguments)?;
    if !std::fs::symlink_metadata(path).is_ok_and(|metadata| metadata.is_file()) {
        return None;
    }
    let retired = format!("{path}.nanorust-ld-old-{}", std::process::id());
    std::fs::rename(path, &retired).ok()?;
    Some(std::thread::spawn(move || {
        let _ = std::fs::remove_file(retired);
    }))
}

fn main() -> ExitCode {
    let arguments: Vec<String> = std::env::args().skip(1).collect();
    let retiring = retire_output(&arguments);
    let strict = std::env::var("NANORUST_LD_STRICT").is_ok_and(|value| value == "1");
    if let Ok(name) = std::env::var("NANORUST_CANARY")
        && let Some(canary) = nanorust_sim_core::Canary::from_name(&name)
    {
        nanorust_sim_core::arm(canary);
    }
    let disk = Disk {
        maps: Mutex::new(HashMap::new()),
    };
    let mut output = MappedOutput {
        created: None,
        file: None,
        mapping: None,
    };
    let start = std::time::Instant::now();
    let stats = std::env::var("NANORUST_LD_STATS").is_ok_and(|value| value == "1");
    let mut last = start;
    let mut mark = |phase: &'static str| {
        if stats {
            let now = std::time::Instant::now();
            eprintln!("nanorust-ld phase {phase} ms={:.1}", (now - last).as_secs_f64() * 1e3);
            last = now;
        }
    };
    let result = nanorust_link::link(&arguments, &disk, &mut output, &mut mark);
    if result.is_err()
        && let Some(path) = &output.created
    {
        let _ = std::fs::remove_file(path);
    }
    if let Some(handle) = retiring {
        let _ = handle.join();
    }
    match result {
        Ok(Outcome::Version) => {
            println!("nanorust-ld 0.1 (compatible with GNU linkers)");
            ExitCode::SUCCESS
        }
        Ok(Outcome::Linked { path, bytes }) => {
            if let Err(error) = output.finish() {
                eprintln!("nanorust-ld: {error}");
                return ExitCode::FAILURE;
            }
            if stats {
                eprintln!("nanorust-ld total_ms={:.1}", start.elapsed().as_secs_f64() * 1e3);
            }
            log(&format!("linked {path} bytes={bytes} us={}", start.elapsed().as_micros()));
            ExitCode::SUCCESS
        }
        Err(LinkError::Unsupported(what)) if !strict => fallback(&arguments, &format!("unsupported {what}")),
        Err(error) => {
            eprintln!("nanorust-ld: error: {error}");
            ExitCode::FAILURE
        }
    }
}
