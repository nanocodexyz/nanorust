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
const DELEGATE_LLVM_ENV: &str = "NANORUST_DELEGATE_LLVM";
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
            let default = default_plugin();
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
        if cfg!(all(target_os = "linux", target_arch = "x86_64")) && nanorust_sim_core::armed_canary() == Canary::None {
            static JIT_CHECKED: std::sync::OnceLock<Result<(), String>> = std::sync::OnceLock::new();
            let verbose = std::env::var_os("NANORUST_JIT_BENCH").is_some();
            if let Err(error) = JIT_CHECKED.get_or_init(|| verify_jit_hotpatch(verbose)) {
                return Err(format!("jit hotpatch check failed: {error}"));
            }
        }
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
        self.invoke_with(backend, optimize, build, dir, arguments, &[])
    }

    fn invoke_with(
        &self,
        backend: Backend,
        optimize: bool,
        build: &Build,
        dir: &Path,
        arguments: &[&str],
        env: &[(&str, &str)],
    ) -> Result<(), CompileError> {
        let mut command = Command::new(&self.rustc);
        command.envs(env.iter().copied());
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

    pub fn fallback_hashes(
        &self,
        dir: &Path,
        library: &str,
        optimize: bool,
        build: &Build,
    ) -> Result<Vec<(Backend, String, String)>, CompileError> {
        let mut backends = vec![Backend::Nanorust];
        if self.aarch64 {
            backends.push(Backend::NanorustAarch64);
        }
        let mut found = Vec::new();
        for backend in backends {
            let dir = dir.join("fallback-hash").join(backend.short());
            std::fs::create_dir_all(&dir).map_err(|error| CompileError::Failed(format!("mkdir: {error}")))?;
            std::fs::write(dir.join("gen.rs"), library).map_err(|error| CompileError::Failed(format!("write: {error}")))?;
            let mut hashes = Vec::new();
            for (output, env) in [
                ("libgenlib-nanorust.rmeta", &[][..]),
                ("libgenlib-llvm.rmeta", &[(DELEGATE_LLVM_ENV, "1")][..]),
            ] {
                let _ = std::fs::remove_dir_all(dir.join("incremental"));
                self.invoke_with(
                    backend,
                    optimize,
                    build,
                    &dir,
                    &[
                        "--crate-type",
                        "lib",
                        "--crate-name",
                        "genlib",
                        "--emit=metadata",
                        "-o",
                        output,
                        "gen.rs",
                    ],
                    env,
                )?;
                hashes.push(self.crate_hash(&dir.join(output))?);
            }
            let llvm = hashes.pop().expect("two hashes");
            let nanorust = hashes.pop().expect("two hashes");
            found.push((backend, nanorust, llvm));
        }
        Ok(found)
    }

    fn crate_hash(&self, metadata: &Path) -> Result<String, CompileError> {
        let output = Command::new(&self.rustc)
            .arg("-Zls=root")
            .arg(metadata)
            .output()
            .map_err(|error| CompileError::Failed(format!("rustc -Zls: {error}")))?;
        let text = String::from_utf8_lossy(&output.stdout);
        text.lines()
            .find_map(|line| line.strip_prefix("hash "))
            .and_then(|rest| rest.split_whitespace().next())
            .map(str::to_string)
            .ok_or_else(|| CompileError::Failed(format!("no crate hash in rustc -Zls=root {}", metadata.display())))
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

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
mod jit_verify {
    use nanorust_backend::{CodeTarget, OptLevel, Target};
    use nanorust_ir::{
        BinaryOp, Data, DataId, DataInit, FuncId, FunctionBuilder, Linkage, MemFlags, Module, Signature, SymbolRef, Type, Visibility,
    };
    use nanorust_link::{Files, Loaded, MemoryOutput};
    use nanorust_object::RelocKind;
    use std::time::Instant;

    const PROT_RWX: i32 = 1 | 2 | 4;
    const MAP_PRIVATE_ANON: i32 = 0x02 | 0x20;
    const MAP_FAILED: usize = usize::MAX;
    const REGION_BYTES: usize = 8 << 20;
    const ROUNDS: i64 = 200;

    unsafe extern "C" {
        fn mmap(addr: *mut u8, length: usize, prot: i32, flags: i32, fd: i32, offset: isize) -> *mut u8;
        fn munmap(addr: *mut u8, length: usize) -> i32;
    }

    struct MemFiles<'a> {
        name: &'a str,
        bytes: &'a [u8],
    }

    impl Files for MemFiles<'_> {
        fn read(&self, path: &str) -> Option<&[u8]> {
            (path == self.name).then_some(self.bytes)
        }
    }

    fn elf_reloc_kind(kind: RelocKind) -> Result<u32, String> {
        match kind {
            RelocKind::Abs64 => Ok(1),
            RelocKind::Pc32 => Ok(2),
            RelocKind::X86Plt32 => Ok(4),
            RelocKind::X86GotPcRel => Ok(9),
            RelocKind::Abs32 => Ok(10),
            RelocKind::Abs32Signed => Ok(11),
            RelocKind::Pc64 => Ok(24),
            RelocKind::X86GotPcRelX => Ok(41),
            RelocKind::X86RexGotPcRelX => Ok(42),
            other => Err(format!("unsupported jit reloc kind {other:?}")),
        }
    }

    fn build_helper_body(sig: &Signature, mul: i64, add: i64) -> nanorust_ir::Body {
        let mut b = FunctionBuilder::new(sig);
        let entry = b.entry_block();
        b.switch_to_block(entry);
        let x = b.block_params(entry)[0];
        let k_mul = b.iconst(Type::I64, mul as u64 as u128);
        let prod = b.binary(BinaryOp::Imul, x, k_mul);
        let k_add = b.iconst(Type::I64, add as u64 as u128);
        let sum = b.binary(BinaryOp::Iadd, prod, k_add);
        b.ret(&[sum]);
        b.finish()
    }

    fn build_entry_body(sig: &Signature, counter: DataId, helper: FuncId, scale: i64) -> nanorust_ir::Body {
        let mut b = FunctionBuilder::new(sig);
        let entry = b.entry_block();
        b.switch_to_block(entry);
        let x = b.block_params(entry)[0];
        let ptr = b.data_addr(counter, 0);
        let cur = b.load(Type::I64, MemFlags::aligned(8), ptr, 0);
        let one = b.iconst(Type::I64, 1);
        let next = b.binary(BinaryOp::Iadd, cur, one);
        b.store(MemFlags::aligned(8), next, ptr, 0);
        let res = b.call(helper, &[x], &[Type::I64])[0];
        let k_scale = b.iconst(Type::I64, scale as u64 as u128);
        let hi = b.binary(BinaryOp::Imul, next, k_scale);
        let total = b.binary(BinaryOp::Iadd, hi, res);
        b.ret(&[total]);
        b.finish()
    }

    type OwnedReloc = (u64, u32, Vec<u8>, i64);

    fn collect_relocs(module: &Module, compiled: &nanorust_backend::CompiledFunction) -> Result<Vec<OwnedReloc>, String> {
        let mut out = Vec::with_capacity(compiled.relocs.len());
        for reloc in &compiled.relocs {
            let sym_name = match &reloc.target {
                CodeTarget::Symbol(SymbolRef::Func(id)) => module.func(*id).name.as_bytes().to_vec(),
                CodeTarget::Symbol(SymbolRef::Data(id)) => module.data(*id).name.as_bytes().to_vec(),
                CodeTarget::Extern(name) => name.as_bytes().to_vec(),
            };
            out.push((reloc.offset, elf_reloc_kind(reloc.kind)?, sym_name, reloc.addend));
        }
        Ok(out)
    }

    pub fn run(verbose: bool) -> Result<(), String> {
        let sig = Signature::new(&[Type::I64], &[Type::I64]);
        let mut module = Module::new();
        let counter = module.declare_data(Data {
            name: "jit_counter".to_string(),
            linkage: Linkage::Export,
            visibility: Visibility::Default,
            align: 8,
            mutable: true,
            tls: false,
            section: None,
            init: Some(DataInit::Bytes {
                bytes: 5i64.to_le_bytes().to_vec(),
                relocs: Vec::new(),
            }),
        });
        let helper = module.declare_func("jit_helper", sig.clone(), Linkage::Export, Visibility::Default);
        let entry = module.declare_func("jit_entry", sig.clone(), Linkage::Export, Visibility::Default);
        module.funcs[helper.index()].body = Some(build_helper_body(&sig, 1, 10));
        module.funcs[entry.index()].body = Some(build_entry_body(&sig, counter, helper, 1000));

        let base_obj = nanorust_backend::compile_module(&module, Target::X86_64Linux, OptLevel::Template)
            .map_err(|error| format!("compile base: {error}"))?;
        let files = MemFiles {
            name: "base.o",
            bytes: &base_obj,
        };
        let mut output = MemoryOutput { bytes: Vec::new() };
        let args = vec!["-shared".to_string(), "-o".to_string(), "base.so".to_string(), "base.o".to_string()];
        let mut notes = Vec::new();
        nanorust_link::link(&args, &files, &mut output, &mut |_| {}, &mut notes).map_err(|error| format!("link base image: {error}"))?;

        let region = unsafe { mmap(std::ptr::null_mut(), REGION_BYTES, PROT_RWX, MAP_PRIVATE_ANON, -1, 0) };
        if region as usize == MAP_FAILED {
            return Err("mmap RWX region failed".to_string());
        }
        let base = region as u64;
        let memory = unsafe { std::slice::from_raw_parts_mut(region, REGION_BYTES) };

        let result = (|| -> Result<(), String> {
            let mut resolve = |_name: &[u8]| -> Option<u64> { None };
            let t_img = Instant::now();
            let mut loaded =
                Loaded::from_image(&output.bytes, base, memory, &mut resolve).map_err(|error| format!("from_image: {error}"))?;
            let img_ns = t_img.elapsed().as_nanos() as u64;

            let entry_addr = loaded
                .symbol(b"jit_entry")
                .ok_or_else(|| "jit_entry missing in loaded image".to_string())?;
            let call_entry: extern "C" fn(i64) -> i64 = unsafe { std::mem::transmute(entry_addr as usize) };

            let got0 = call_entry(7);
            if got0 != 6 * 1000 + 17 {
                return Err(format!("base call 0: expected 6017, got {got0}"));
            }
            let got1 = call_entry(7);
            if got1 != 7 * 1000 + 17 {
                return Err(format!("base call 1: expected 7017, got {got1}"));
            }

            let mut generator = nanorust_backend::code_generator(Target::X86_64Linux);
            let mut compile_ns = Vec::with_capacity(ROUNDS as usize);
            let mut patch_ns = Vec::with_capacity(ROUNDS as usize);
            let mut patch_to_exec_ns = Vec::with_capacity(ROUNDS as usize);
            let mut total_ns = Vec::with_capacity(ROUNDS as usize);

            for v in 1..=ROUNDS {
                module.funcs[helper.index()].body = Some(build_helper_body(&sig, v, v + 1));
                let t0 = Instant::now();
                let compiled = generator
                    .compile_function(&module, helper, OptLevel::Template)
                    .map_err(|error| format!("template compile round {v}: {error}"))?;
                let owned_relocs = collect_relocs(&module, &compiled)?;
                let reloc_refs: Vec<(u64, u32, &[u8], i64)> = owned_relocs
                    .iter()
                    .map(|(off, kind, name, addend)| (*off, *kind, name.as_slice(), *addend))
                    .collect();
                let t1 = Instant::now();
                loaded
                    .patch_function(
                        base,
                        memory,
                        b"jit_helper",
                        &compiled.code,
                        compiled.align,
                        &reloc_refs,
                        &mut resolve,
                    )
                    .map_err(|error| format!("patch_function round {v}: {error}"))?;
                let t2 = Instant::now();
                let got = call_entry(7);
                let t3 = Instant::now();
                let expected = (7 + v) * 1000 + (7 * v + v + 1);
                if got != expected {
                    return Err(format!("hotpatch round {v}: expected {expected}, got {got}"));
                }
                compile_ns.push((t1 - t0).as_nanos() as u64);
                patch_ns.push((t2 - t1).as_nanos() as u64);
                patch_to_exec_ns.push((t3 - t1).as_nanos() as u64);
                total_ns.push((t3 - t0).as_nanos() as u64);
            }

            module.funcs[entry.index()].body = Some(build_entry_body(&sig, counter, helper, 10000));
            let compiled_entry = generator
                .compile_function(&module, entry, OptLevel::Template)
                .map_err(|error| format!("template compile entry: {error}"))?;
            let owned_relocs = collect_relocs(&module, &compiled_entry)?;
            let reloc_refs: Vec<(u64, u32, &[u8], i64)> = owned_relocs
                .iter()
                .map(|(off, kind, name, addend)| (*off, *kind, name.as_slice(), *addend))
                .collect();
            loaded
                .patch_function(
                    base,
                    memory,
                    b"jit_entry",
                    &compiled_entry.code,
                    compiled_entry.align,
                    &reloc_refs,
                    &mut resolve,
                )
                .map_err(|error| format!("patch_function entry: {error}"))?;
            let got_entry = call_entry(7);
            let expected_entry = (7 + ROUNDS + 1) * 10000 + (7 * ROUNDS + ROUNDS + 1);
            if got_entry != expected_entry {
                return Err(format!("relocated entry patch: expected {expected_entry}, got {got_entry}"));
            }

            module.funcs[helper.index()].body = Some(build_helper_body(&sig, 1, 999));
            let obj_v2 = nanorust_backend::compile_module(&module, Target::X86_64Linux, OptLevel::Template)
                .map_err(|error| format!("compile v2 object: {error}"))?;
            let redirected = loaded
                .patch_objects_preserving_data(&[("v2.o", &obj_v2)], base, memory, &mut resolve)
                .map_err(|error| format!("patch_objects_preserving_data: {error}"))?;
            if redirected < 2 {
                return Err(format!("expected >=2 redirected functions, got {redirected}"));
            }
            let got_obj = call_entry(7);
            let expected_obj = (7 + ROUNDS + 2) * 10000 + (7 + 999);
            if got_obj != expected_obj {
                return Err(format!("object patch preserving statics: expected {expected_obj}, got {got_obj}"));
            }

            if verbose {
                let stats = |mut samples: Vec<u64>| -> (f64, f64, f64, f64) {
                    samples.sort_unstable();
                    let min = samples[0] as f64 / 1000.0;
                    let p50 = samples[samples.len() / 2] as f64 / 1000.0;
                    let p99 = samples[(samples.len() * 99) / 100] as f64 / 1000.0;
                    let mean = samples.iter().sum::<u64>() as f64 / (samples.len() as f64 * 1000.0);
                    (min, p50, p99, mean)
                };
                let (c_min, c_p50, c_p99, c_mean) = stats(compile_ns);
                let (p_min, p_p50, p_p99, p_mean) = stats(patch_ns);
                let (e_min, e_p50, e_p99, e_mean) = stats(patch_to_exec_ns);
                let (t_min, t_p50, t_p99, t_mean) = stats(total_ns);
                eprintln!(
                    "jit-hotpatch rounds={ROUNDS} from_image_us={:.2} compile_us(min/p50/p99/mean)={c_min:.2}/{c_p50:.2}/{c_p99:.2}/{c_mean:.2} patch_us={p_min:.2}/{p_p50:.2}/{p_p99:.2}/{p_mean:.2} patch_to_exec_us={e_min:.2}/{e_p50:.2}/{e_p99:.2}/{e_mean:.2} compile_patch_exec_us={t_min:.2}/{t_p50:.2}/{t_p99:.2}/{t_mean:.2} used_bytes={}",
                    img_ns as f64 / 1000.0,
                    loaded.used_bytes
                );
            }
            Ok(())
        })();

        unsafe {
            munmap(region, REGION_BYTES);
        }
        result
    }
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
pub fn verify_jit_hotpatch(verbose: bool) -> Result<(), String> {
    jit_verify::run(verbose)
}

#[cfg(not(all(target_os = "linux", target_arch = "x86_64")))]
pub fn verify_jit_hotpatch(_verbose: bool) -> Result<(), String> {
    Ok(())
}

pub fn default_plugin() -> PathBuf {
    PathBuf::from(format!("target/release/librustc_codegen_nanorust{}", std::env::consts::DLL_SUFFIX))
}
