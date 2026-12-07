use nanorust_link::{Files, LinkError, Outcome, OutputFile, OutputSink};
use std::collections::HashMap;
use std::ffi::c_void;
use std::fs::{File, OpenOptions};
use std::io::Write;
use std::os::unix::fs::OpenOptionsExt;
use std::os::unix::io::AsRawFd;
use std::os::unix::process::CommandExt;
use std::process::{Command, ExitCode};
use std::sync::RwLock;

unsafe extern "C" {
    fn mmap(address: *mut c_void, length: usize, protection: i32, flags: i32, descriptor: i32, offset: i64) -> *mut c_void;
    fn munmap(address: *mut c_void, length: usize) -> i32;
    fn fallocate(descriptor: i32, mode: i32, offset: i64, length: i64) -> i32;
    fn dlsym(handle: *mut c_void, symbol: *const std::ffi::c_char) -> *mut c_void;
    fn getauxval(kind: u64) -> u64;
}

const AT_PHDR: u64 = 3;

const PROT_EXEC: i32 = 4;
const MAP_ANONYMOUS: i32 = 0x20;
const JIT_REGION_BYTES: usize = 1 << 30;

fn jit(arguments: &[String]) -> ExitCode {
    let Some(entry) = arguments
        .iter()
        .position(|argument| argument == "--call")
        .and_then(|at| arguments.get(at + 1))
    else {
        eprintln!("nanorust-ld --jit OBJECT... --call SYMBOL [--patch OBJECT...]");
        return ExitCode::FAILURE;
    };
    let paths: Vec<&String> = arguments.iter().skip(1).take_while(|argument| *argument != "--call").collect();
    let patches: Vec<&String> = arguments.iter().skip_while(|argument| *argument != "--patch").skip(1).collect();
    let disk = Disk::new();
    let read_all =
        |list: &[&String]| -> Option<Vec<(String, &[u8])>> { list.iter().map(|path| Some((path.to_string(), disk.read(path)?))).collect() };
    let (Some(objects), Some(patch_objects)) = (read_all(&paths), read_all(&patches)) else {
        eprintln!("nanorust-ld: cannot read an object");
        return ExitCode::FAILURE;
    };
    let region = unsafe {
        mmap(
            std::ptr::null_mut(),
            JIT_REGION_BYTES,
            PROT_READ | PROT_WRITE | PROT_EXEC,
            MAP_PRIVATE | MAP_ANONYMOUS,
            -1,
            0,
        )
    };
    if region as usize == MAP_FAILED {
        eprintln!("nanorust-ld: cannot map the JIT region: {}", std::io::Error::last_os_error());
        return ExitCode::FAILURE;
    }
    let base = region as u64;
    let memory = unsafe { std::slice::from_raw_parts_mut(region as *mut u8, JIT_REGION_BYTES) };
    let host: HashMap<Vec<u8>, u64> = std::env::current_exe()
        .ok()
        .and_then(|path| disk.read(&path.to_string_lossy()).map(|bytes| bytes.to_vec()))
        .and_then(|bytes| {
            let (phdr, symbols) = nanorust_link::executable_symbols(&bytes)?;
            let bias = unsafe { getauxval(AT_PHDR) }.wrapping_sub(phdr);
            Some(
                symbols
                    .into_iter()
                    .map(|(name, value)| (name.to_vec(), value.wrapping_add(bias)))
                    .collect(),
            )
        })
        .unwrap_or_default();
    let mut loaded_symbols: HashMap<Vec<u8>, u64> = HashMap::new();
    let mut used = 0u64;
    for (round, list) in [objects, patch_objects].into_iter().enumerate() {
        if list.is_empty() {
            continue;
        }
        let views: Vec<(&str, &[u8])> = list.iter().map(|(name, bytes)| (name.as_str(), *bytes)).collect();
        let mut resolve = |name: &[u8]| -> Option<u64> {
            if let Some(&address) = loaded_symbols.get(name) {
                return Some(address);
            }
            let text = std::ffi::CString::new(name).ok()?;
            let address = unsafe { dlsym(std::ptr::null_mut(), text.as_ptr()) };
            if !address.is_null() {
                return Some(address as u64);
            }
            host.get(name).copied()
        };
        let start = std::time::Instant::now();
        let loaded = match nanorust_link::load_objects_from(&views, base, used, memory, &mut resolve) {
            Ok(loaded) => loaded,
            Err(error) => {
                eprintln!("nanorust-ld: error: {error}");
                return ExitCode::FAILURE;
            }
        };
        let mut redirected = 0;
        for (name, address) in &loaded.symbols {
            if let Some(&old) = loaded_symbols.get(name)
                && old != *address
            {
                if let Err(error) = nanorust_link::redirect(memory, base, old, *address) {
                    eprintln!("nanorust-ld: error: {error}");
                    return ExitCode::FAILURE;
                }
                redirected += 1;
            } else {
                loaded_symbols.insert(name.clone(), *address);
            }
        }
        eprintln!(
            "nanorust-ld: round {round} loaded {} bytes, redirected {redirected} functions in {} us",
            loaded.used_bytes - used,
            start.elapsed().as_micros()
        );
        used = loaded.used_bytes;
        let Some(&address) = loaded_symbols.get(entry.as_bytes()) else {
            eprintln!("nanorust-ld: {entry} is not defined by the loaded objects");
            return ExitCode::FAILURE;
        };
        let function: extern "C" fn() -> i32 = unsafe { std::mem::transmute(address as usize) };
        let status = function();
        eprintln!("nanorust-ld: {entry} returned {status}");
    }
    ExitCode::SUCCESS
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
    identity: [u64; 3],
}

const DISK_SHARDS: usize = 32;

struct Disk {
    shards: Vec<RwLock<HashMap<String, Option<Mapping>>>>,
}

impl Disk {
    fn new() -> Disk {
        Disk {
            shards: (0..DISK_SHARDS).map(|_| RwLock::new(HashMap::new())).collect(),
        }
    }

    fn shard(&self, path: &str) -> &RwLock<HashMap<String, Option<Mapping>>> {
        let mut hash = 0xcbf2_9ce4_8422_2325u64;
        for &byte in path.as_bytes() {
            hash ^= u64::from(byte);
            hash = hash.wrapping_mul(0x0000_0100_0000_01b3);
        }
        &self.shards[(hash as usize) & (DISK_SHARDS - 1)]
    }
}

fn map_file(path: &str) -> Option<Mapping> {
    use std::os::unix::fs::MetadataExt;
    let file = File::open(path).ok()?;
    let metadata = file.metadata().ok()?;
    if !metadata.is_file() {
        return None;
    }
    let mtime = (metadata.mtime() as u64)
        .wrapping_mul(1_000_000_000)
        .wrapping_add(metadata.mtime_nsec() as u64);
    let identity = [metadata.len(), mtime, metadata.ino()];
    let length = metadata.len() as usize;
    if length == 0 {
        return Some(Mapping {
            address: 0,
            length: 0,
            identity,
        });
    }
    let address = unsafe { mmap(std::ptr::null_mut(), length, PROT_READ, MAP_PRIVATE, file.as_raw_fd(), 0) };
    if address as usize == MAP_FAILED {
        return None;
    }
    Some(Mapping {
        address: address as usize,
        length,
        identity,
    })
}

fn identity_of(path: &str) -> Option<[u64; 3]> {
    use std::os::unix::fs::MetadataExt;
    let metadata = std::fs::metadata(path).ok()?;
    if !metadata.is_file() {
        return None;
    }
    let mtime = (metadata.mtime() as u64)
        .wrapping_mul(1_000_000_000)
        .wrapping_add(metadata.mtime_nsec() as u64);
    Some([metadata.len(), mtime, metadata.ino()])
}

impl Files for Disk {
    fn exists(&self, path: &str) -> bool {
        std::fs::metadata(path).is_ok_and(|metadata| metadata.is_file())
    }

    fn identity(&self, path: &str) -> Option<[u64; 3]> {
        if let Some(mapping) = self.shard(path).read().expect("file map lock").get(path).copied() {
            return mapping.map(|entry| entry.identity);
        }
        identity_of(path)
    }

    fn prefix(&self, path: &str, bytes: usize) -> Option<Vec<u8>> {
        use std::io::Read;
        let mut head = Vec::with_capacity(bytes);
        File::open(path).ok()?.take(bytes as u64).read_to_end(&mut head).ok()?;
        Some(head)
    }

    fn read(&self, path: &str) -> Option<&[u8]> {
        let shard = self.shard(path);
        if let Some(mapping) = shard.read().expect("file map lock").get(path).copied() {
            let mapping = mapping?;
            if mapping.length == 0 {
                return Some(&[]);
            }
            return Some(unsafe { std::slice::from_raw_parts(mapping.address as *const u8, mapping.length) });
        }
        let fresh = map_file(path);
        let mapping = {
            let mut maps = shard.write().expect("file map lock");
            match maps.get(path).copied() {
                Some(existing) => {
                    if let Some(dup) = fresh
                        && dup.length > 0
                    {
                        unsafe { munmap(dup.address as *mut c_void, dup.length) };
                    }
                    existing
                }
                None => {
                    maps.insert(path.to_string(), fresh);
                    fresh
                }
            }
        }?;
        if mapping.length == 0 {
            return Some(&[]);
        }
        Some(unsafe { std::slice::from_raw_parts(mapping.address as *const u8, mapping.length) })
    }
}

struct FileSink {
    file: File,
}

impl OutputSink for FileSink {
    fn write_at(&self, offset: u64, bytes: &[u8]) -> Result<(), String> {
        use std::os::unix::fs::FileExt;
        self.file
            .write_all_at(bytes, offset)
            .map_err(|error| format!("cannot write output: {error}"))
    }
}

struct MappedOutput {
    created: Option<String>,
    file: Option<File>,
    mapping: Option<Mapping>,
    sink: Option<FileSink>,
    retiring: Option<std::thread::JoinHandle<()>>,
}

impl MappedOutput {
    fn finish(&mut self) -> Result<(), String> {
        if let Some(mapping) = self.mapping.take()
            && unsafe { munmap(mapping.address as *mut c_void, mapping.length) } != 0
        {
            return Err(format!("cannot unmap output: {}", std::io::Error::last_os_error()));
        }
        self.file = None;
        self.sink = None;
        Ok(())
    }
}

fn stable_directory(path: &str) -> std::path::PathBuf {
    let path = std::path::Path::new(path);
    let parent = path
        .parent()
        .filter(|parent| !parent.as_os_str().is_empty())
        .unwrap_or(std::path::Path::new("."));
    match parent.file_name() {
        Some(name) if name == "out" => parent.parent().unwrap_or(parent).to_path_buf(),
        _ => parent.to_path_buf(),
    }
}

fn stable_path(path: &str, suffix: &str) -> String {
    let name = std::path::Path::new(path)
        .file_name()
        .map_or_else(|| "a.out".into(), |name| name.to_string_lossy().into_owned());
    stable_directory(path)
        .join(format!("{name}.{suffix}"))
        .to_string_lossy()
        .into_owned()
}

fn image_path(path: &str) -> String {
    stable_path(path, "nanorust-image")
}

fn incremental_enabled() -> bool {
    !std::env::var("NANORUST_LD_INCREMENTAL").is_ok_and(|value| value == "0")
}

impl OutputFile for MappedOutput {
    fn wants_incremental(&self) -> bool {
        incremental_enabled()
    }

    fn state_path(&self, path: &str) -> String {
        stable_path(path, "nanorust-link")
    }

    fn identity(&self, path: &str) -> Option<[u64; 3]> {
        identity_of(&image_path(path))
    }

    fn existing(&mut self, path: &str, bytes: u64) -> Option<&mut [u8]> {
        if !incremental_enabled() {
            return None;
        }
        let file = OpenOptions::new().read(true).write(true).open(image_path(path)).ok()?;
        if file.metadata().ok()?.len() != bytes || bytes == 0 {
            return None;
        }
        let length = bytes as usize;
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
            return None;
        }
        self.file = Some(file);
        self.mapping = Some(Mapping {
            address: address as usize,
            length,
            identity: [0; 3],
        });
        Some(unsafe { std::slice::from_raw_parts_mut(address as *mut u8, length) })
    }

    fn create_stream(&mut self, path: &str, bytes: u64) -> Result<Option<&dyn OutputSink>, String> {
        self.retiring = retire_output(path);
        let _ = std::fs::remove_file(self.state_path(path));
        let _ = std::fs::remove_file(image_path(path));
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
        if bytes > 0 {
            let preallocated = unsafe { fallocate(file.as_raw_fd(), 0, 0, bytes as i64) };
            if preallocated != 0 {
                file.set_len(bytes).map_err(|error| format!("cannot size {path}: {error}"))?;
            }
        } else {
            file.set_len(0).map_err(|error| format!("cannot size {path}: {error}"))?;
        }
        self.sink = Some(FileSink { file });
        Ok(self.sink.as_ref().map(|sink| sink as &dyn OutputSink))
    }

    fn buffer(&mut self, path: &str, bytes: u64) -> Result<&mut [u8], String> {
        self.retiring = retire_output(path);
        let _ = std::fs::remove_file(self.state_path(path));
        let _ = std::fs::remove_file(image_path(path));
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
        if bytes > 0 {
            let preallocated = unsafe { fallocate(file.as_raw_fd(), 0, 0, bytes as i64) };
            if preallocated != 0 {
                file.set_len(bytes).map_err(|error| format!("cannot size {path}: {error}"))?;
            }
        } else {
            file.set_len(0).map_err(|error| format!("cannot size {path}: {error}"))?;
        }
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
            identity: [0; 3],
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

const WRITE_BANDWIDTH_BYTES_PER_US: u64 = 25_000;

fn component(wall_us: u128, written_bytes: u64) {
    let Ok(path) = std::env::var("NANORUST_LD_COMPONENT_LOG") else {
        return;
    };
    let bound_us = written_bytes.div_ceil(WRITE_BANDWIDTH_BYTES_PER_US).max(1);
    if let Ok(mut file) = OpenOptions::new().append(true).create(true).open(path) {
        let _ = writeln!(file, "nanorust-component name=link wall_us={wall_us} bound_us={bound_us}");
    }
}

fn save_edits(path: &str, edits: &[(u64, Vec<u8>)]) {
    use std::os::unix::fs::FileExt;
    let state_path = stable_path(path, "nanorust-link");
    let image = image_path(path);
    if !std::path::Path::new(path).exists() || identity_of(&image) != identity_of(path) {
        let _ = std::fs::remove_file(path);
        let _ = std::fs::hard_link(&image, path);
    }
    let updated = (|| -> Option<()> {
        let identity = identity_of(&image)?;
        let file = OpenOptions::new().read(true).write(true).open(&state_path).ok()?;
        let length = file.metadata().ok()?.len();
        for (offset, bytes) in edits {
            file.write_all_at(bytes, *offset).ok()?;
        }
        let trailer: Vec<u8> = identity.iter().flat_map(|value| value.to_le_bytes()).collect();
        file.write_all_at(&trailer, length.checked_sub(trailer.len() as u64)?).ok()
    })();
    if updated.is_none() {
        let _ = std::fs::remove_file(&state_path);
    }
}

fn save_state(path: &str, mut state: Vec<u8>) {
    let state_path = stable_path(path, "nanorust-link");
    let image = image_path(path);
    if !incremental_enabled() || state.is_empty() {
        return;
    }
    if !std::path::Path::new(path).exists() {
        let _ = std::fs::hard_link(&image, path);
    }
    if identity_of(&image) != identity_of(path) {
        let _ = std::fs::remove_file(&image);
        if std::fs::hard_link(path, &image).is_err() {
            let _ = std::fs::remove_file(&state_path);
            return;
        }
    }
    let Some(identity) = identity_of(&image) else {
        let _ = std::fs::remove_file(&state_path);
        return;
    };
    for value in identity {
        state.extend_from_slice(&value.to_le_bytes());
    }
    let staged = format!("{state_path}.{}", std::process::id());
    if std::fs::write(&staged, &state).is_err() || std::fs::rename(&staged, &state_path).is_err() {
        let _ = std::fs::remove_file(&staged);
        let _ = std::fs::remove_file(&state_path);
    }
}

fn retire_output(path: &str) -> Option<std::thread::JoinHandle<()>> {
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
    if arguments.first().is_some_and(|argument| argument == "--jit") {
        return jit(&arguments);
    }

    let strict = std::env::var("NANORUST_LD_STRICT").is_ok_and(|value| value == "1");
    if let Ok(name) = std::env::var("NANORUST_CANARY")
        && let Some(canary) = nanorust_sim_core::Canary::from_name(&name)
    {
        nanorust_sim_core::arm(canary);
    }
    let disk = Disk::new();
    let mut output = MappedOutput {
        created: None,
        file: None,
        mapping: None,
        sink: None,
        retiring: None,
    };
    let start = std::time::Instant::now();
    let stats = std::env::var("NANORUST_LD_STATS").is_ok_and(|value| value == "1");
    let mut last = start;
    let mut phases = String::new();
    let mut mark = |phase: &'static str| {
        let now = std::time::Instant::now();
        let elapsed = (now - last).as_secs_f64() * 1e3;
        if stats {
            eprintln!("nanorust-ld phase {phase} ms={elapsed:.1}");
        }
        phases.push_str(&format!(" {phase}={elapsed:.1}"));
        last = now;
    };
    let mut notes = Vec::new();
    let result = nanorust_link::link(&arguments, &disk, &mut output, &mut mark, &mut notes);
    if stats {
        for note in &notes {
            eprintln!("nanorust-ld {note}");
        }
    }
    if result.is_err()
        && let Some(path) = &output.created
    {
        let _ = std::fs::remove_file(path);
    }
    if let Some(handle) = output.retiring.take() {
        let _ = handle.join();
    }
    match result {
        Ok(Outcome::Version) => {
            println!("nanorust-ld 0.1 (compatible with GNU linkers)");
            ExitCode::SUCCESS
        }
        Ok(Outcome::Linked { path, bytes, state }) => {
            if let Err(error) = output.finish() {
                eprintln!("nanorust-ld: {error}");
                return ExitCode::FAILURE;
            }
            save_state(&path, state);
            if stats {
                eprintln!("nanorust-ld total_ms={:.1}", start.elapsed().as_secs_f64() * 1e3);
            }
            log(&format!(
                "linked {path} bytes={bytes} us={} {} ms:{phases}",
                start.elapsed().as_micros(),
                notes.join("; ")
            ));
            component(start.elapsed().as_micros(), bytes);
            let _ = std::io::Write::flush(&mut std::io::stdout());
            let _ = std::io::Write::flush(&mut std::io::stderr());
            std::process::exit(0)
        }
        Ok(Outcome::Patched {
            path,
            changed,
            written,
            rehashed,
            state,
        }) => {
            if let Err(error) = output.finish() {
                eprintln!("nanorust-ld: {error}");
                return ExitCode::FAILURE;
            }
            save_edits(&path, &state);
            if stats {
                eprintln!(
                    "nanorust-ld patched objects={changed} total_ms={:.1}",
                    start.elapsed().as_secs_f64() * 1e3
                );
            }
            log(&format!(
                "patched {path} objects={changed} written={written} rehashed={rehashed} us={} ms:{phases}",
                start.elapsed().as_micros()
            ));
            component(start.elapsed().as_micros(), written);
            let _ = std::io::Write::flush(&mut std::io::stdout());
            let _ = std::io::Write::flush(&mut std::io::stderr());
            std::process::exit(0)
        }
        Err(LinkError::Unsupported(what)) if !strict => fallback(&arguments, &format!("unsupported {what}")),
        Err(error) => {
            eprintln!("nanorust-ld: error: {error}");
            ExitCode::FAILURE
        }
    }
}
