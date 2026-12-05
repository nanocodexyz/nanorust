use nanorust_sim_core::{Canary, armed};
use std::io::Read;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::time::{Duration, Instant};

pub const COMPILE_TIMEOUT_SECONDS: u64 = 300;
pub const OUTPUT_BYTES_MAX: usize = 1 << 20;
pub const POLL_MILLISECONDS: u64 = 2;

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Backend {
    Llvm,
    Forge,
    Nanorust,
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
        let backend = match self.backend {
            Backend::Llvm => "llvm",
            Backend::Forge => "forge",
            Backend::Nanorust => "nanorust",
        };
        format!("{backend}-{}", if self.optimize { "O3" } else { "O0" })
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
        let short = |backend: Backend| match backend {
            Backend::Llvm => "llvm",
            Backend::Forge => "forge",
            Backend::Nanorust => "nanorust",
        };
        format!(
            "lib-{}+bin-{}-{}",
            short(self.library),
            short(self.binary),
            if self.optimize { "O3" } else { "O0" }
        )
    }
}

#[derive(Clone, Debug)]
pub struct Toolchain {
    pub rustc: PathBuf,
    pub forge: Option<PathBuf>,
    pub nanorust: Option<PathBuf>,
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
        Ok(Toolchain { rustc, forge, nanorust })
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
        }
        configs
    }

    fn mutated(&self, backend: Backend, optimize: bool, source: &str) -> String {
        let release = backend == Backend::Llvm && optimize && armed(Canary::SimMiscompilesRelease);
        let nanorust = backend == Backend::Nanorust && armed(Canary::SimMiscompilesNanorust);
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
        match backend {
            Backend::Llvm => {}
            Backend::Forge => {
                let forge = self.forge.as_ref().expect("forge configured");
                command.arg(format!("-Zcodegen-backend={}", forge.display()));
            }
            Backend::Nanorust => {
                let nanorust = self.nanorust.as_ref().expect("nanorust configured");
                command
                    .arg(format!("-Zcodegen-backend={}", nanorust.display()))
                    .env("NANORUST_CODEGEN", "1");
                let canary = nanorust_sim_core::armed_canary();
                if canary != Canary::None {
                    command.env("NANORUST_CANARY", canary.name());
                }
            }
        }
        let output = run_command(&mut command, Duration::from_secs(COMPILE_TIMEOUT_SECONDS)).map_err(CompileError::Failed)?;
        if output.status == "timeout" {
            return Err(CompileError::Timeout);
        }
        if output.status != "exit 0" {
            let detail = format!("{}\n{}", output.status, output.stderr);
            if backend == Backend::Nanorust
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
        let source = self.mutated(config.backend, config.optimize, source);
        let dir = dir.join(config.name());
        std::fs::create_dir_all(&dir).map_err(|error| CompileError::Failed(format!("mkdir: {error}")))?;
        std::fs::write(dir.join("main.rs"), source).map_err(|error| CompileError::Failed(format!("write: {error}")))?;
        self.invoke(
            config.backend,
            config.optimize,
            build,
            &dir,
            &["--crate-name", "main", "-o", "main", "main.rs"],
        )?;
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
        let mut command = Command::new(binary);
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
