use nanorust_sim_core::{Canary, armed};
use std::io::Read;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::time::{Duration, Instant};

pub const LOWER_SHARD_SIZE: &str = "16";
pub const COMPILE_TIMEOUT_SECONDS: u64 = 300;
pub const OUTPUT_BYTES_MAX: usize = 1 << 20;
pub const POLL_MILLISECONDS: u64 = 2;

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Backend {
    Llvm,
    Forge,
    Nanorust,
    LlvmAarch64,
    NanorustAarch64,
    NanorustLinked,
    NanorustTemplate,
}

pub const AARCH64_TARGET: &str = "aarch64-unknown-linux-gnu";
pub const AARCH64_LINKER: &str = "aarch64-linux-gnu-gcc";
pub const AARCH64_QEMU: &str = "qemu-aarch64";
pub const AARCH64_SYSROOT: &str = "/usr/aarch64-linux-gnu";
pub const ELF_MACHINE_AARCH64: u16 = 183;
pub const EMULATED_TIMEOUT_FACTOR: u32 = 4;
pub const LINKER: &str = "target/release/nanorust-ld";
pub const LINKER_DIRECTORY: &str = "target/release/nanorust-ld-shim";

impl Backend {
    pub fn is_nanorust(self) -> bool {
        matches!(
            self,
            Backend::Nanorust | Backend::NanorustAarch64 | Backend::NanorustLinked | Backend::NanorustTemplate
        )
    }

    pub fn is_aarch64(self) -> bool {
        matches!(self, Backend::LlvmAarch64 | Backend::NanorustAarch64)
    }

    pub fn short(self) -> &'static str {
        match self {
            Backend::Llvm => "llvm",
            Backend::Forge => "forge",
            Backend::Nanorust => "nanorust",
            Backend::LlvmAarch64 => "llvm-a64",
            Backend::NanorustAarch64 => "nanorust-a64",
            Backend::NanorustLinked => "nanorust-ld",
            Backend::NanorustTemplate => "nanorust-tmpl",
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Config {
    pub backend: Backend,
    pub optimize: bool,
}

impl Config {
    pub const REFERENCE: Config = Config {
        backend: Backend::Llvm,
        optimize: false,
    };

    pub fn name(self) -> String {
        format!("{}-{}", self.backend.short(), if self.optimize { "O3" } else { "O0" })
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Build {
    pub overflow_checks: bool,
    pub codegen_units: u32,
    pub debuginfo: u32,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Split {
    pub library: Backend,
    pub binary: Backend,
    pub optimize: bool,
}

impl Split {
    pub fn name(self) -> String {
        format!(
            "lib-{}+bin-{}-{}",
            self.library.short(),
            self.binary.short(),
            if self.optimize { "O3" } else { "O0" }
        )
    }
}

#[derive(Clone, Debug)]
pub struct Toolchain {
    pub aarch64: bool,
    pub rustc: PathBuf,
    pub forge: Option<PathBuf>,
    pub nanorust: Option<PathBuf>,
    pub linker: Option<PathBuf>,
}

const MAIN_OPENING: &str = "fn main() {";
const EARLIER_STATEMENT: &str = r#"println!("nanorust-ld earlier version");"#;

const SLOT_READ: &str = r#"if let Some(text) = std::hint::black_box(&NANORUST_LD_SLOT).0 { println!("{text}"); } NANORUST_LD_TLS.with(|cell| cell.set(std::hint::black_box(cell.get()) + 1));"#;
const SLOT_TLS: &str = "thread_local! { static NANORUST_LD_TLS: std::cell::Cell<u64> = const { std::cell::Cell::new(0) }; }";
const SLOT_EARLIER: &str = r#"static NANORUST_LD_SLOT: (Option<&str>, Option<&str>) = (Some("nanorust-ld earlier slot"), None);"#;
const SLOT_LATER: &str = r#"static NANORUST_LD_SLOT: (Option<&str>, Option<&str>) = (None, Some("nanorust-ld later slot"));"#;

fn linked_versions(source: &str) -> Option<(String, String)> {
    let at = source.find(MAIN_OPENING)? + MAIN_OPENING.len();
    let (head, tail) = source.split_at(at);
    Some((
        format!("{head}{EARLIER_STATEMENT}{SLOT_READ}{tail}\n{SLOT_EARLIER}\n{SLOT_TLS}\n"),
        format!("{head}{SLOT_READ}{tail}\n{SLOT_LATER}\n{SLOT_TLS}\n"),
    ))
}

fn linker_directory() -> Option<PathBuf> {
    if !cfg!(all(target_os = "linux", target_arch = "x86_64")) {
        return None;
    }
    let linker = std::fs::canonicalize(LINKER).ok()?;
    let directory = std::fs::canonicalize(".").ok()?.join(LINKER_DIRECTORY);
    let shim = directory.join("ld.mold");
    if std::fs::read_link(&shim).ok().as_deref() != Some(linker.as_path()) {
        std::fs::create_dir_all(&directory).ok()?;
        let _ = std::fs::remove_file(&shim);
        std::os::unix::fs::symlink(&linker, &shim).ok()?;
    }
    Some(directory)
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Outcome {
    pub status: String,
    pub stdout: String,
    pub stderr: String,
}

#[derive(Clone, Debug)]
pub enum CompileError {
    Unsupported(String),
    Failed(String),
    Timeout,
}

impl Toolchain {
    pub fn discover(rustc: Option<PathBuf>, forge: Option<PathBuf>, nanorust: Option<PathBuf>) -> Result<Toolchain, String> {
        let rustc = match rustc {
            Some(path) => path,
            None => {
                let output = Command::new("rustc")
                    .args(["--print", "sysroot"])
                    .output()
                    .map_err(|error| format!("rustc: {error}"))?;
                if !output.status.success() {
                    return Err(format!("rustc --print sysroot failed: {}", String::from_utf8_lossy(&output.stderr)));
                }
                let sysroot = String::from_utf8_lossy(&output.stdout).trim().to_string();
                Path::new(&sysroot).join("bin").join("rustc")
            }
        };
        let home = std::env::var_os("HOME").map(PathBuf::from).unwrap_or_default();
        let forge = forge.or_else(|| {
            let default = home.join(".forge/backend/librustc_codegen_forge.so");
            default.exists().then_some(default)
        });
        let nanorust = nanorust.or_else(|| {
            let default = PathBuf::from("target/release/librustc_codegen_nanorust.so");
            default.exists().then(|| std::fs::canonicalize(&default).unwrap_or(default))
        });
        let sysroot = rustc.parent().and_then(Path::parent).map(Path::to_path_buf).unwrap_or_default();
        let aarch64 = sysroot.join("lib/rustlib").join(AARCH64_TARGET).exists()
            && Command::new(AARCH64_LINKER)
                .arg("--version")
                .output()
                .is_ok_and(|output| output.status.success())
            && Command::new(AARCH64_QEMU)
                .arg("--version")
                .output()
                .is_ok_and(|output| output.status.success());
        let linker = nanorust.as_ref().and_then(|_| linker_directory());
        Ok(Toolchain {
            aarch64,
            rustc,
            forge,
            nanorust,
            linker,
        })
    }

    pub fn configs(&self) -> Vec<Config> {
        let mut configs = vec![
            Config::REFERENCE,
            Config {
                backend: Backend::Llvm,
                optimize: true,
            },
        ];
        if self.forge.is_some() {
            configs.push(Config {
                backend: Backend::Forge,
                optimize: false,
            });
            configs.push(Config {
                backend: Backend::Forge,
                optimize: true,
            });
        }
        if self.nanorust.is_some() {
            configs.push(Config {
                backend: Backend::Nanorust,
                optimize: false,
            });
            configs.push(Config {
                backend: Backend::Nanorust,
                optimize: true,
            });
            configs.push(Config {
                backend: Backend::NanorustTemplate,
                optimize: false,
            });
            if self.linker.is_some() {
                configs.push(Config {
                    backend: Backend::NanorustLinked,
                    optimize: false,
                });
            }
        }
        if self.aarch64 {
            configs.push(Config {
                backend: Backend::LlvmAarch64,
                optimize: false,
            });
            if self.nanorust.is_some() {
                configs.push(Config {
                    backend: Backend::NanorustAarch64,
                    optimize: false,
                });
                configs.push(Config {
                    backend: Backend::NanorustAarch64,
                    optimize: true,
                });
            }
        }
        configs
    }

    fn mutated(&self, backend: Backend, optimize: bool, source: &str) -> String {
        let release = backend == Backend::Llvm && optimize && armed(Canary::SimMiscompilesRelease);
        let nanorust = backend.is_nanorust() && armed(Canary::SimMiscompilesNanorust);
        if release || nanorust {
            source.replace("(h >> 29)", "(h >> 28)")
        } else {
            source.to_string()
        }
    }

    fn invoke(&self, backend: Backend, optimize: bool, build: &Build, dir: &Path, arguments: &[&str]) -> Result<(), CompileError> {
        let mut command = Command::new(&self.rustc);
        command
            .current_dir(dir)
            .args(["--edition", "2024", "--cap-lints", "allow"])
            .arg("-C")
            .arg(format!("debuginfo={}", build.debuginfo))
            .arg("-C")
            .arg(format!("opt-level={}", if optimize { 3 } else { 0 }))
            .arg("-C")
            .arg(format!("overflow-checks={}", if build.overflow_checks { "on" } else { "off" }))
            .arg("-C")
            .arg(format!("codegen-units={}", build.codegen_units))
            .args(arguments);
        if backend.is_aarch64() {
            command
                .args(["--target", AARCH64_TARGET, "-C"])
                .arg(format!("linker={AARCH64_LINKER}"));
        }
        match backend {
            Backend::Llvm | Backend::LlvmAarch64 => {}
            Backend::Forge => {
                let forge = self.forge.as_ref().expect("forge configured");
                command.arg(format!("-Zcodegen-backend={}", forge.display()));
            }
            Backend::Nanorust | Backend::NanorustAarch64 | Backend::NanorustLinked | Backend::NanorustTemplate => {
                let nanorust = self.nanorust.as_ref().expect("nanorust configured");
                command
                    .arg(format!("-Zcodegen-backend={}", nanorust.display()))
                    .env("NANORUST_CODEGEN", "1")
                    .env("NANORUST_LOWER_SHARD_SIZE", LOWER_SHARD_SIZE);
                if build.codegen_units > 1 {
                    command
                        .arg("-C")
                        .arg(format!("incremental={}", dir.join("incremental").display()))
                        .env("NANORUST_SPLIT_CGUS", "force");
                }
                let canary = nanorust_sim_core::armed_canary();
                if canary != Canary::None {
                    command.env("NANORUST_CANARY", canary.name());
                }
            }
        }
        if backend == Backend::NanorustTemplate {
            command.env("NANORUST_TIER", "template");
        }
        if backend == Backend::NanorustLinked {
            let directory = self.linker.as_ref().expect("nanorust-ld configured");
            command
                .args(["-C", "linker-features=-lld", "-C", "link-arg=-fuse-ld=mold", "-C"])
                .arg(format!("link-arg=-B{}", directory.display()))
                .env("NANORUST_LD_STRICT", "1")
                .env("NANORUST_FNIDS", "1")
                .env("NANORUST_FNCACHE", "null");
        }
        let output = run_command(&mut command, Duration::from_secs(COMPILE_TIMEOUT_SECONDS)).map_err(CompileError::Failed)?;
        if output.status == "timeout" {
            return Err(CompileError::Timeout);
        }
        if output.status != "exit 0" {
            let detail = format!("{}\n{}", output.status, output.stderr);
            if backend.is_nanorust()
                && let Some(marker) = ["nanorust: unsupported:", "Unsupported"]
                    .into_iter()
                    .find(|marker| detail.contains(marker))
            {
                return Err(CompileError::Unsupported(first_line_with(&detail, marker)));
            }
            return Err(CompileError::Failed(detail));
        }
        Ok(())
    }

    pub fn compile(&self, config: Config, dir: &Path, source: &str, build: &Build) -> Result<PathBuf, CompileError> {
        let mut source = self.mutated(config.backend, config.optimize, source);
        let dir = dir.join(config.name());
        std::fs::create_dir_all(&dir).map_err(|error| CompileError::Failed(format!("mkdir: {error}")))?;
        if config.backend == Backend::NanorustLinked
            && let Some((earlier, later)) = linked_versions(&source)
        {
            source = later;
            std::fs::write(dir.join("main.rs"), earlier).map_err(|error| CompileError::Failed(format!("write: {error}")))?;
            self.invoke(
                config.backend,
                config.optimize,
                build,
                &dir,
                &["--crate-name", "main", "-o", "main", "main.rs"],
            )?;
        }
        std::fs::write(dir.join("main.rs"), source).map_err(|error| CompileError::Failed(format!("write: {error}")))?;
        self.invoke(
            config.backend,
            config.optimize,
            build,
            &dir,
            &["--crate-name", "main", "-o", "main", "main.rs"],
        )?;
        if config.backend == Backend::NanorustLinked
            && let Ok(bytes) = std::fs::read(dir.join("main"))
            && nanorust_link::build_id_holds(&bytes) == Some(false)
        {
            return Err(CompileError::Failed(
                "nanorust-ld: the build id does not match the output".to_string(),
            ));
        }
        Ok(dir.join("main"))
    }

    pub fn compile_split(&self, split: Split, dir: &Path, library: &str, binary: &str, build: &Build) -> Result<PathBuf, CompileError> {
        let dir = dir.join(split.name());
        std::fs::create_dir_all(&dir).map_err(|error| CompileError::Failed(format!("mkdir: {error}")))?;
        std::fs::write(dir.join("gen.rs"), self.mutated(split.library, split.optimize, library))
            .map_err(|error| CompileError::Failed(format!("write: {error}")))?;
        std::fs::write(dir.join("main.rs"), self.mutated(split.binary, split.optimize, binary))
            .map_err(|error| CompileError::Failed(format!("write: {error}")))?;
        self.invoke(
            split.library,
            split.optimize,
            build,
            &dir,
            &["--crate-type", "lib", "--crate-name", "genlib", "-o", "libgenlib.rlib", "gen.rs"],
        )?;
        self.invoke(
            split.binary,
            split.optimize,
            build,
            &dir,
            &[
                "--crate-name",
                "main",
                "--extern",
                "genlib=libgenlib.rlib",
                "-L",
                ".",
                "-o",
                "main",
                "main.rs",
            ],
        )?;
        Ok(dir.join("main"))
    }

    pub fn run(&self, binary: &Path, timeout: Duration) -> Result<Outcome, String> {
        let emulated = elf_machine(binary) == Some(ELF_MACHINE_AARCH64);
        let timeout = if emulated { timeout * EMULATED_TIMEOUT_FACTOR } else { timeout };
        let mut command = if emulated {
            let mut command = Command::new(AARCH64_QEMU);
            command.args(["-L", AARCH64_SYSROOT]).arg(binary);
            command
        } else {
            Command::new(binary)
        };
        command.env("RUST_BACKTRACE", "0").env_remove("RUST_LIB_BACKTRACE");
        let mut outcome = run_command(&mut command, timeout)?;
        outcome.stderr = normalize_stderr(&outcome.stderr);
        Ok(outcome)
    }
}

fn first_line_with(text: &str, needle: &str) -> String {
    let line = text.lines().find(|line| line.contains(needle)).unwrap_or(needle).trim();
    let line = line.split(" (in ").next().unwrap_or(line);
    line.trim_start_matches("error: ").to_string()
}

pub fn elf_machine(path: &Path) -> Option<u16> {
    let mut header = [0u8; 20];
    let mut file = std::fs::File::open(path).ok()?;
    file.read_exact(&mut header).ok()?;
    (header[..4] == *b"ELF").then(|| u16::from_le_bytes([header[18], header[19]]))
}

pub fn normalize_stderr(stderr: &str) -> String {
    let mut out = String::new();
    for line in stderr.lines() {
        let mut line = line.to_string();
        if let Some(start) = line.find("' (")
            && line.starts_with("thread '")
            && let Some(length) = line[start + 3..].find(')')
        {
            line.replace_range(start + 1..start + 3 + length + 1, "");
        }
        out.push_str(&line);
        out.push('\n');
    }
    out
}

fn read_capped(mut pipe: impl Read + Send + 'static) -> std::thread::JoinHandle<Vec<u8>> {
    std::thread::spawn(move || {
        let mut buffer = Vec::new();
        let mut chunk = [0u8; 8192];
        loop {
            match pipe.read(&mut chunk) {
                Ok(0) | Err(_) => break,
                Ok(count) => {
                    if buffer.len() < OUTPUT_BYTES_MAX {
                        buffer.extend_from_slice(&chunk[..count]);
                    }
                }
            }
        }
        buffer
    })
}

pub fn run_command(command: &mut Command, timeout: Duration) -> Result<Outcome, String> {
    let mut child = command
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .map_err(|error| format!("spawn: {error}"))?;
    let stdout = read_capped(child.stdout.take().expect("stdout piped"));
    let stderr = read_capped(child.stderr.take().expect("stderr piped"));
    let start = Instant::now();
    let status = loop {
        match child.try_wait().map_err(|error| format!("wait: {error}"))? {
            Some(status) => break Some(status),
            None => {
                if start.elapsed() > timeout {
                    let _ = child.kill();
                    let _ = child.wait();
                    break None;
                }
                std::thread::sleep(Duration::from_millis(POLL_MILLISECONDS));
            }
        }
    };
    let stdout = stdout.join().expect("stdout reader");
    let stderr = stderr.join().expect("stderr reader");
    let status = match status {
        None => "timeout".to_string(),
        Some(status) => match status.code() {
            Some(code) => format!("exit {code}"),
            None => {
                use std::os::unix::process::ExitStatusExt;
                format!("signal {}", status.signal().unwrap_or(0))
            }
        },
    };
    Ok(Outcome {
        status,
        stdout: String::from_utf8_lossy(&stdout).into_owned(),
        stderr: String::from_utf8_lossy(&stderr).into_owned(),
    })
}
