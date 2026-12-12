use crate::toolchain::{Build, COMPILE_TIMEOUT_SECONDS, CompileError, run_command};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::Duration;

pub const IDLE_SECONDS: u64 = 600;
pub const MEMORY_MAX_GIBIBYTES: u64 = 4;
pub const STOP_TIMEOUT_SECONDS: u64 = 60;
pub const VERSION_TIMEOUT_SECONDS: u64 = 30;
pub const REASON_BYTES_MAX: usize = 120;
const PACKAGE: &str = "main";
const NOT_BUILT: &str = "so it is not built:";
const STACK_FRAME: &str = "WithStack { error: ";

#[derive(Clone, Debug)]
pub struct Blaze {
    pub path: PathBuf,
    pub strict: bool,
}

pub fn discover(configured: Option<PathBuf>) -> Option<PathBuf> {
    let path = configured.unwrap_or_else(|| PathBuf::from("blaze"));
    let mut command = Command::new(&path);
    command.arg("--version");
    let outcome = run_command(&mut command, Duration::from_secs(VERSION_TIMEOUT_SECONDS)).ok()?;
    (outcome.status == "exit 0" && outcome.stdout.starts_with("blaze ")).then_some(path)
}

pub fn stop(path: &Path) {
    let mut command = Command::new(path);
    command.arg("stop");
    let _ = run_command(&mut command, Duration::from_secs(STOP_TIMEOUT_SECONDS));
}

fn manifest(build: &Build) -> String {
    format!(
        "[package]\nname = \"{PACKAGE}\"\nversion = \"0.0.0\"\nedition = \"2024\"\n\n[[bin]]\nname = \"{PACKAGE}\"\npath = \"main.rs\"\n\n[workspace]\n\n[profile.dev]\nopt-level = 0\noverflow-checks = {}\n",
        build.overflow_checks
    )
}

fn reason(output: &str) -> String {
    let mut lines = output.lines().map(str::trim);
    let mut found = lines.by_ref().find(|line| line.starts_with("error")).unwrap_or("no error line");
    if found.ends_with(NOT_BUILT) {
        let detail = lines.next().unwrap_or(found);
        found = detail.split_once(": ").map_or(detail, |(_, rest)| rest);
    }
    let mut text = found.replace(STACK_FRAME, "");
    if text.len() > REASON_BYTES_MAX {
        let mut end = REASON_BYTES_MAX;
        while !text.is_char_boundary(end) {
            end -= 1;
        }
        text.truncate(end);
    }
    text
}

fn refused(blaze: &Blaze, detail: String) -> CompileError {
    if blaze.strict {
        CompileError::Failed(detail)
    } else {
        CompileError::Unsupported(format!("blaze: {}", reason(&detail)))
    }
}

pub fn compile(blaze: &Blaze, dir: &Path, source: &str, build: &Build) -> Result<PathBuf, CompileError> {
    let _ = std::fs::remove_dir_all(dir);
    std::fs::create_dir_all(dir).map_err(|error| CompileError::Failed(format!("mkdir: {error}")))?;
    std::fs::write(dir.join("main.rs"), source).map_err(|error| CompileError::Failed(format!("write: {error}")))?;
    std::fs::write(dir.join("Cargo.toml"), manifest(build)).map_err(|error| CompileError::Failed(format!("write: {error}")))?;
    let mut command = Command::new(&blaze.path);
    command
        .current_dir(dir)
        .args(["build", "--color", "never"])
        .env("BLAZE_IDLE_SECS", IDLE_SECONDS.to_string())
        .env("BLAZE_MEMORY_MAX", format!("{MEMORY_MAX_GIBIBYTES}G"))
        .env_remove("CARGO_TARGET_DIR")
        .env_remove("CARGO_BUILD_TARGET_DIR");
    let output = run_command(&mut command, Duration::from_secs(COMPILE_TIMEOUT_SECONDS)).map_err(CompileError::Failed)?;
    if output.status == "timeout" {
        return Err(refused(blaze, "error: blaze build timed out".to_string()));
    }
    let binary = dir.join("target").join("debug").join(PACKAGE);
    if output.status != "exit 0" || !binary.exists() {
        return Err(refused(blaze, format!("{}\n{}", output.stderr, output.status)));
    }
    Ok(binary)
}
