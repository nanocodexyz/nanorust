use crate::Fallible;
use std::path::{Path, PathBuf};
use std::process::Command;

pub const REMOVED_ENV_PREFIXES: [&str; 6] = [
    "SCCACHE",
    "NANORUST_",
    "CARGO_BUILD_",
    "CARGO_TARGET_",
    "CARGO_PROFILE_",
    "CARGO_ENCODED_",
];
pub const REMOVED_ENV_CONTAINS: [&str; 2] = ["SHIPPY", "SCCACHE"];
pub const REMOVED_ENV_NAMES: [&str; 9] = [
    "RUSTC",
    "RUSTC_WRAPPER",
    "RUSTC_WORKSPACE_WRAPPER",
    "RUSTFLAGS",
    "RUSTDOCFLAGS",
    "RUSTUP_TOOLCHAIN",
    "CARGO_INCREMENTAL",
    "CARGO_TERM_COLOR",
    "XDG_CACHE_HOME",
];
pub const NANORUST_STORE_ENV: &str = "NANORUST_STORE";
pub const LINK_COMPONENT_FILE: &str = "link-components.log";
pub const NANORUST_DRIVER_DEFAULT: &str = "target/release/nanorust";

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub enum Compiler {
    Llvm,
    Nanorust,
    ColdFront,
}

impl Compiler {
    pub fn parse(name: &str) -> Fallible<Compiler> {
        match name {
            "llvm" => Ok(Compiler::Llvm),
            "nanorust" => Ok(Compiler::Nanorust),
            "cold-front" | "cold_front" | "nanorust-cold-front" => Ok(Compiler::ColdFront),
            _ => Err(format!("compiler {name:?} is not llvm, nanorust or cold-front")),
        }
    }

    pub fn name(self) -> &'static str {
        match self {
            Compiler::Llvm => "llvm",
            Compiler::Nanorust => "nanorust",
            Compiler::ColdFront => "cold-front",
        }
    }

    pub fn fallback_marker(self) -> Option<&'static str> {
        match self {
            Compiler::Llvm => None,
            Compiler::Nanorust | Compiler::ColdFront => Some(" built with LLVM"),
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub enum Profile {
    Debug,
    Release,
}

impl Profile {
    pub fn parse(name: &str) -> Fallible<Profile> {
        match name {
            "debug" => Ok(Profile::Debug),
            "release" => Ok(Profile::Release),
            _ => Err(format!("profile {name:?} is not debug or release")),
        }
    }

    pub fn name(self) -> &'static str {
        match self {
            Profile::Debug => "debug",
            Profile::Release => "release",
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Verb {
    Build,
    Test,
    Run,
}

#[derive(Clone, Debug)]
pub enum Nanorust {
    Driver(PathBuf),
    Backend(PathBuf),
}

#[derive(Clone)]
pub struct Tools {
    pub toolchain: String,
    pub cargo: PathBuf,
    pub rustc: PathBuf,
    pub nanorust: Option<Nanorust>,
    pub jobs: Option<u64>,
    pub env: Vec<(String, String)>,
    pub nanorust_env: Vec<(String, PathBuf)>,
    pub nanorust_refused: Option<String>,
    pub nanorust_backend_seen: Option<String>,
}

fn toolchain_tool(toolchain: &str, name: &str) -> PathBuf {
    let output = Command::new("rustup").args(["which", "--toolchain", toolchain, name]).output();
    match output {
        Ok(output) if output.status.success() => PathBuf::from(String::from_utf8_lossy(&output.stdout).trim()),
        _ => PathBuf::from(name),
    }
}

fn version(program: &Path, args: &[&str]) -> String {
    match Command::new(program).args(args).output() {
        Ok(output) => String::from_utf8_lossy(&output.stdout)
            .lines()
            .next()
            .unwrap_or("")
            .trim()
            .to_string(),
        Err(error) => format!("unavailable ({error})"),
    }
}

impl Tools {
    pub fn discover(
        toolchain: String,
        nanorust: Option<PathBuf>,
        jobs: Option<u64>,
        env: Vec<(String, String)>,
        nanorust_backend: Option<PathBuf>,
    ) -> Fallible<Tools> {
        let nanorust = match nanorust {
            Some(path) => {
                let path = std::path::absolute(&path).map_err(|error| format!("nanorust {}: {error}", path.display()))?;
                if !path.is_file() {
                    return Err(format!("nanorust {} is not a file", path.display()));
                }
                let name = path.file_name().map(|name| name.to_string_lossy().to_string()).unwrap_or_default();
                if name.ends_with(".so") || name.ends_with(".dylib") {
                    Some(Nanorust::Backend(path))
                } else {
                    Some(Nanorust::Driver(path))
                }
            }
            None => Some(PathBuf::from(NANORUST_DRIVER_DEFAULT))
                .filter(|path| path.is_file())
                .and_then(|path| std::path::absolute(path).ok())
                .map(Nanorust::Driver),
        };
        let mut nanorust_env = Vec::new();
        for name in ["NANORUST_HOME", "NANORUST_BACKEND"] {
            if let Some(value) = std::env::var_os(name).filter(|value| !value.is_empty()) {
                nanorust_env.push((name.to_string(), PathBuf::from(value)));
            }
        }
        if let Some(path) = nanorust_backend {
            let path = std::path::absolute(&path).map_err(|error| format!("nanorust backend {}: {error}", path.display()))?;
            if !path.is_file() {
                return Err(format!("nanorust backend {} is not a file", path.display()));
            }
            nanorust_env.retain(|(name, _)| name != "NANORUST_BACKEND");
            nanorust_env.push(("NANORUST_BACKEND".to_string(), path));
        }
        let cargo = toolchain_tool(&toolchain, "cargo");
        let rustc = toolchain_tool(&toolchain, "rustc");
        Ok(Tools {
            toolchain,
            cargo,
            rustc,
            nanorust,
            jobs,
            env,
            nanorust_env,
            nanorust_refused: None,
            nanorust_backend_seen: None,
        })
    }

    pub fn available(&self, compiler: Compiler) -> Result<(), String> {
        match compiler {
            Compiler::Llvm => Ok(()),
            Compiler::Nanorust if self.nanorust.is_none() => {
                Err("pass --nanorust PATH (the bin/nanorust driver or librustc_codegen_nanorust.so)".to_string())
            }
            Compiler::Nanorust => match &self.nanorust_refused {
                Some(reason) => Err(reason.clone()),
                None => Ok(()),
            },
            Compiler::ColdFront => match (&self.nanorust, &self.nanorust_refused) {
                (None, _) => Err("nanorust not built (run cargo build --release --bin nanorust or pass --nanorust PATH)".to_string()),
                (Some(Nanorust::Backend(_)), _) => Err(
                    "cold-front requires the nanorust driver binary (pass --nanorust PATH to nanorust, not the .so backend)".to_string(),
                ),
                (Some(Nanorust::Driver(_)), Some(reason)) => Err(reason.clone()),
                (Some(Nanorust::Driver(_)), None) => Ok(()),
            },
        }
    }

    pub fn check_nanorust_backend(&mut self) {
        let Some(Nanorust::Driver(driver)) = &self.nanorust else { return };
        let mut doctor = Command::new(driver);
        for name in removed_env_names() {
            doctor.env_remove(name);
        }
        doctor
            .env("RUSTUP_TOOLCHAIN", &self.toolchain)
            .env("NANORUST_TOOLCHAIN", &self.toolchain)
            .env("NANORUST_REMOTE", "off");
        for (name, value) in &self.nanorust_env {
            doctor.env(name, value);
        }
        for (name, value) in &self.env {
            doctor.env(name, value);
        }
        let output = match doctor.arg("doctor").output() {
            Ok(output) => output,
            Err(error) => {
                self.nanorust_refused = Some(format!("{} doctor: {error}", driver.display()));
                return;
            }
        };
        let text = String::from_utf8_lossy(&output.stdout).to_string() + &String::from_utf8_lossy(&output.stderr);
        let backend_line = text.lines().find(|line| line.split_whitespace().nth(1) == Some("backend"));
        match backend_line {
            Some(line) if line.trim_start().starts_with("pass") => {
                self.nanorust_backend_seen = line.split_whitespace().nth(2).map(str::to_string);
            }
            Some(line) => {
                self.nanorust_refused = Some(format!("nanorust doctor says {:?}: every crate would build with LLVM", line.trim()))
            }
            None => self.nanorust_refused = Some("nanorust doctor printed no backend line".to_string()),
        }
    }

    pub fn describe(&self) -> Vec<String> {
        let mut lines = Vec::new();
        lines.push(format!(
            "tool name=rustc toolchain={} path={} version={:?}",
            self.toolchain,
            self.rustc.display(),
            version(&self.rustc, &["-V"])
        ));
        lines.push(format!(
            "tool name=cargo path={} version={:?}",
            self.cargo.display(),
            version(&self.cargo, &["-V"])
        ));
        match &self.nanorust {
            Some(Nanorust::Driver(path)) => lines.push(format!(
                "tool name=nanorust mode=driver path={} backend={}",
                path.display(),
                self.nanorust_backend_seen.as_deref().unwrap_or("unchecked")
            )),
            Some(Nanorust::Backend(path)) => lines.push(format!("tool name=nanorust mode=backend path={}", path.display())),
            None => lines.push("tool name=nanorust path=none".to_string()),
        }
        lines.push(format!(
            "machine cpus={} jobs={} os={} arch={}",
            cpus(),
            self.jobs.map(|jobs| jobs.to_string()).unwrap_or_else(|| "default".to_string()),
            std::env::consts::OS,
            std::env::consts::ARCH
        ));
        lines
    }
}

pub fn cpus() -> usize {
    std::thread::available_parallelism().map(|count| count.get()).unwrap_or(1)
}

fn removed(name: &str) -> bool {
    REMOVED_ENV_NAMES.contains(&name)
        || REMOVED_ENV_PREFIXES.iter().any(|prefix| name.starts_with(prefix))
        || REMOVED_ENV_CONTAINS.iter().any(|part| name.contains(part))
}

pub fn removed_env_names() -> Vec<String> {
    let mut names: Vec<String> = std::env::vars_os()
        .map(|(name, _)| name.to_string_lossy().to_string())
        .filter(|name| removed(name))
        .collect();
    names.sort();
    names
}

pub struct Dirs<'a> {
    pub source: &'a Path,
    pub target: &'a Path,
    pub store: &'a Path,
    pub cache: &'a Path,
    pub env: &'a [(String, String)],
}

pub fn clean(command: &mut Command, tools: &Tools, dirs: &Dirs) {
    for name in removed_env_names() {
        command.env_remove(name);
    }
    command
        .current_dir(dirs.source)
        .env("RUSTUP_TOOLCHAIN", &tools.toolchain)
        .env("RUSTC", &tools.rustc)
        .env("RUSTC_WRAPPER", "")
        .env("CARGO_BUILD_RUSTC_WRAPPER", "")
        .env("RUSTC_WORKSPACE_WRAPPER", "")
        .env("CARGO_TARGET_DIR", dirs.target)
        .env("CARGO_TERM_COLOR", "never")
        .env("XDG_CACHE_HOME", dirs.cache);
    if let Some(jobs) = tools.jobs {
        command
            .env("CARGO_BUILD_JOBS", jobs.to_string())
            .env("RUST_TEST_THREADS", jobs.to_string())
            .env("NANORUST_MAX_THREADS", jobs.to_string());
    }
    for (name, value) in dirs.env.iter().chain(&tools.env) {
        command.env(name, value);
    }
}

pub fn command(tools: &Tools, compiler: Compiler, profile: Profile, verb: Verb, dirs: &Dirs, args: &[String]) -> Command {
    let verb_name = match verb {
        Verb::Build => "build",
        Verb::Test => "test",
        Verb::Run => "run",
    };
    let mut command = match (compiler, &tools.nanorust) {
        (Compiler::Nanorust | Compiler::ColdFront, Some(Nanorust::Driver(path))) => Command::new(path),
        _ => Command::new(&tools.cargo),
    };
    clean(&mut command, tools, dirs);
    command.arg(verb_name);
    if profile == Profile::Release {
        command.arg("--release");
    }
    command.args(args);
    if verb == Verb::Test {
        command.arg("--no-fail-fast");
    }
    match compiler {
        Compiler::Llvm => {}
        Compiler::Nanorust | Compiler::ColdFront => match &tools.nanorust {
            Some(Nanorust::Driver(_)) => {
                command
                    .envs(tools.nanorust_env.iter().map(|(name, value)| (name.as_str(), value.as_os_str())))
                    .env(NANORUST_STORE_ENV, dirs.store)
                    .env("NANORUST_REMOTE", "off")
                    .env("NANORUST_COMPONENTS", "1")
                    .env("NANORUST_LD_COMPONENT_LOG", dirs.cache.join(LINK_COMPONENT_FILE))
                    .env("NANORUST_TOOLCHAIN", &tools.toolchain);
                if compiler == Compiler::ColdFront {
                    command.env("NANORUST_COLD_FRONT", "1");
                }
                for (name, value) in &tools.env {
                    command.env(name, value);
                }
            }
            Some(Nanorust::Backend(path)) => {
                command.env("RUSTFLAGS", format!("-Zcodegen-backend={}", path.display()));
            }
            None => unreachable!("nanorust availability is checked before commands are built"),
        },
    }
    command
}

pub fn fetch(tools: &Tools, dirs: &Dirs, args: &[String]) -> Command {
    let mut command = Command::new(&tools.cargo);
    clean(&mut command, tools, dirs);
    command.arg("fetch");
    if args.iter().any(|arg| arg == "--locked") {
        command.arg("--locked");
    }
    command
}
