use crate::Fallible;
use std::fs::File;
use std::os::unix::process::{CommandExt, ExitStatusExt};
use std::path::Path;
use std::process::{Command, Stdio};
use std::sync::mpsc;
use std::time::{Duration, Instant};

#[cfg(target_os = "macos")]
type Microseconds = i32;
#[cfg(not(target_os = "macos"))]
type Microseconds = i64;

#[repr(C)]
#[derive(Clone, Copy, Default)]
struct Timeval {
    seconds: i64,
    microseconds: Microseconds,
}

pub const RUSAGE_LONGS_REST: usize = 14;

#[repr(C)]
#[derive(Clone, Copy, Default)]
struct Rusage {
    user: Timeval,
    system: Timeval,
    rest: [i64; RUSAGE_LONGS_REST],
}

const RUSAGE_CHILDREN: i32 = -1;

unsafe extern "C" {
    fn getrusage(who: i32, usage: *mut Rusage) -> i32;
}

fn microseconds(time: Timeval) -> u64 {
    assert!(time.seconds >= 0 && time.microseconds >= 0);
    time.seconds as u64 * 1_000_000 + time.microseconds as u64
}

fn children_cpu_us() -> u64 {
    let mut usage = Rusage::default();
    let status = unsafe { getrusage(RUSAGE_CHILDREN, &mut usage) };
    assert_eq!(status, 0, "getrusage(RUSAGE_CHILDREN) cannot fail with a valid pointer");
    microseconds(usage.user) + microseconds(usage.system)
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Exit {
    Code(i32),
    Signal(i32),
    TimedOut,
    LlvmOnly,
}

impl Exit {
    pub fn ok(self) -> bool {
        self == Exit::Code(0)
    }

    pub fn text(self) -> String {
        match self {
            Exit::Code(code) => code.to_string(),
            Exit::Signal(signal) => format!("signal{signal}"),
            Exit::TimedOut => "timeout".to_string(),
            Exit::LlvmOnly => "llvm-only".to_string(),
        }
    }
}

#[derive(Clone, Copy, Debug)]
pub struct Sample {
    pub wall_us: u64,
    pub cpu_us: u64,
    pub exit: Exit,
}

pub fn run(command: Command, log: &Path, timeout: Duration) -> Fallible<Sample> {
    run_split(command, log, None, timeout)
}

pub fn run_split(mut command: Command, log: &Path, stdout: Option<&Path>, timeout: Duration) -> Fallible<Sample> {
    if let Some(dir) = log.parent() {
        std::fs::create_dir_all(dir).map_err(|error| format!("log dir {}: {error}", dir.display()))?;
    }
    let err = File::create(log).map_err(|error| format!("log {}: {error}", log.display()))?;
    let out = match stdout {
        Some(path) => File::create(path).map_err(|error| format!("stdout {}: {error}", path.display()))?,
        None => err.try_clone().map_err(|error| format!("log {}: {error}", log.display()))?,
    };
    command.stdin(Stdio::null()).stdout(out).stderr(err).process_group(0);
    let cpu_before = children_cpu_us();
    let start = Instant::now();
    let mut child = command
        .spawn()
        .map_err(|error| format!("spawn {:?}: {error}", command.get_program()))?;
    let pid = child.id();
    let (sender, receiver) = mpsc::channel();
    let waiter = std::thread::spawn(move || {
        let status = child.wait();
        let wall = start.elapsed();
        let _ = sender.send((status, wall));
    });
    let (status, wall, timed_out) = match receiver.recv_timeout(timeout) {
        Ok((status, wall)) => (status, wall, false),
        Err(_) => {
            let _ = Command::new("kill").args(["-KILL", &format!("-{pid}")]).status();
            let (status, wall) = receiver.recv().map_err(|_| "waiter thread vanished".to_string())?;
            (status, wall, true)
        }
    };
    waiter.join().map_err(|_| "waiter thread panicked".to_string())?;
    let cpu_after = children_cpu_us();
    assert!(cpu_after >= cpu_before);
    let status = status.map_err(|error| format!("wait: {error}"))?;
    let exit = if timed_out {
        Exit::TimedOut
    } else if let Some(code) = status.code() {
        Exit::Code(code)
    } else {
        Exit::Signal(status.signal().unwrap_or(0))
    };
    Ok(Sample {
        wall_us: wall.as_micros() as u64,
        cpu_us: cpu_after - cpu_before,
        exit,
    })
}

pub fn quiet(command: &mut Command) -> Fallible<()> {
    let output = command
        .stdin(Stdio::null())
        .output()
        .map_err(|error| format!("spawn {:?}: {error}", command.get_program()))?;
    if output.status.success() {
        return Ok(());
    }
    let stderr = String::from_utf8_lossy(&output.stderr);
    let last = stderr
        .lines()
        .rev()
        .find(|line| !line.trim().is_empty())
        .unwrap_or("")
        .trim()
        .to_string();
    Err(format!(
        "{:?} {:?} failed: {last}",
        command.get_program(),
        command.get_args().collect::<Vec<_>>()
    ))
}

pub const MACHO_MAGIC_64: u32 = 0xfeed_facf;
pub const MACHO_HEADER_BYTES: usize = 32;
pub const MACHO_SEGMENT_64: u32 = 0x19;
pub const MACHO_SEGMENT_HEADER_BYTES: usize = 72;
pub const MACHO_SECTION_BYTES: usize = 80;
pub const MACHO_INSTRUCTION_FLAGS: u32 = 0x8000_0000 | 0x400;
pub const ELF_MAGIC: &[u8] = b"\x7fELF";
pub const ELF_SECTION_FLAGS_ALLOC_EXEC: u64 = 0x2 | 0x4;
pub const ELF_SECTION_NOBITS: u32 = 8;

fn read_u16(bytes: &[u8], at: usize) -> Option<u16> {
    Some(u16::from_le_bytes(bytes.get(at..at + 2)?.try_into().ok()?))
}

fn read_u32(bytes: &[u8], at: usize) -> Option<u32> {
    Some(u32::from_le_bytes(bytes.get(at..at + 4)?.try_into().ok()?))
}

fn read_u64(bytes: &[u8], at: usize) -> Option<u64> {
    Some(u64::from_le_bytes(bytes.get(at..at + 8)?.try_into().ok()?))
}

fn macho_text_bytes(bytes: &[u8]) -> Option<u64> {
    let commands = read_u32(bytes, 16)? as usize;
    let mut at = MACHO_HEADER_BYTES;
    let mut total = 0u64;
    for _ in 0..commands {
        let command = read_u32(bytes, at)?;
        let size = read_u32(bytes, at + 4)? as usize;
        if size == 0 {
            return None;
        }
        if command == MACHO_SEGMENT_64 {
            let sections = read_u32(bytes, at + 64)? as usize;
            for index in 0..sections {
                let section = at + MACHO_SEGMENT_HEADER_BYTES + index * MACHO_SECTION_BYTES;
                if read_u32(bytes, section + 64)? & MACHO_INSTRUCTION_FLAGS != 0 {
                    total += read_u64(bytes, section + 40)?;
                }
            }
        }
        at += size;
    }
    Some(total)
}

fn elf_text_bytes(bytes: &[u8]) -> Option<u64> {
    if bytes.get(4..6)? != [2, 1] {
        return None;
    }
    let table = read_u64(bytes, 0x28)? as usize;
    let entry = read_u16(bytes, 0x3a)? as usize;
    let count = read_u16(bytes, 0x3c)? as usize;
    let mut total = 0u64;
    for index in 0..count {
        let header = table + index * entry;
        let kind = read_u32(bytes, header + 4)?;
        let flags = read_u64(bytes, header + 8)?;
        if kind != ELF_SECTION_NOBITS && flags & ELF_SECTION_FLAGS_ALLOC_EXEC == ELF_SECTION_FLAGS_ALLOC_EXEC {
            total += read_u64(bytes, header + 32)?;
        }
    }
    Some(total)
}

pub fn text_bytes(path: &Path) -> Option<u64> {
    let bytes = std::fs::read(path).ok()?;
    if read_u32(&bytes, 0)? == MACHO_MAGIC_64 {
        return macho_text_bytes(&bytes);
    }
    if bytes.starts_with(ELF_MAGIC) {
        return elf_text_bytes(&bytes);
    }
    None
}

pub fn text_field(path: &Path) -> String {
    text_bytes(path).map_or("-".to_string(), |bytes| bytes.to_string())
}
