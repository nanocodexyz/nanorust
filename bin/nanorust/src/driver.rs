use crate::config::{Config, installed_toolchain, nanorust_home};
use crate::wrapper::{cargo_home, workspace_root};
use std::collections::BTreeMap;
use std::fs;
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::Instant;

#[derive(Debug)]
pub struct Environment {
    pub toolchain: String,
    pub sysroot: PathBuf,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SubcommandKind {
    Intercepted,
    Passthrough,
}

#[derive(Clone, Debug)]
pub struct ParsedCargoInvocation {
    pub toolchain_override: Option<String>,
    pub subcommand: Option<String>,
    pub subcommand_index: Option<usize>,
    pub kind: SubcommandKind,
    pub cwd_override: Option<PathBuf>,
    pub manifest_path: Option<String>,
    pub cargo_args: Vec<String>,
}

#[derive(Default, Clone, Copy)]
struct DriverFlags {
    llvm: bool,
    no_store: bool,
    cold_front: bool,
    no_rustc: bool,
    trace_rustc: bool,
    jit: bool,
    native: bool,
    standalone: bool,
    daemon: bool,
}

#[derive(Default, Clone, Copy)]
struct BuildCounts {
    restored_local: u64,
    restored_remote: u64,
    compiled: u64,
    uncacheable: u64,
    failed: u64,
}

struct TelemetryRecord {
    subcommand: String,
    toolchain: String,
    mode: &'static str,
    why_here: Option<&'static str>,
    counts: BuildCounts,
    elapsed_ms: u64,
}

fn is_nanorust_driver_flag(arg: &str) -> bool {
    matches!(
        arg,
        "--llvm" | "--no-store" | "--cold-front" | "--no-rustc" | "--trace-rustc" | "--jit" | "--native" | "--standalone" | "--daemon"
    )
}

fn is_short_verbose_flag(arg: &str) -> bool {
    arg.len() >= 2 && arg.starts_with('-') && arg.as_bytes()[1..].iter().all(|byte| *byte == b'v')
}

fn join_cwd_override(current: Option<PathBuf>, next: &str) -> PathBuf {
    let next_path = PathBuf::from(next);
    if next_path.is_absolute() {
        return next_path;
    }
    match current {
        Some(base) => base.join(next_path),
        None => next_path,
    }
}

pub fn classify_subcommand(name: &str) -> SubcommandKind {
    match name {
        "build" | "b" | "check" | "c" | "test" | "t" | "run" | "r" | "bench" | "rustc" | "doc" | "d" | "rustdoc" | "clippy" | "nextest" => {
            SubcommandKind::Intercepted
        }
        _ => SubcommandKind::Passthrough,
    }
}

pub fn parse_cargo_invocation(args: &[String]) -> ParsedCargoInvocation {
    let mut toolchain_override = None;
    let mut subcommand = None;
    let mut subcommand_index = None;
    let mut kind = SubcommandKind::Passthrough;
    let mut cwd_override: Option<PathBuf> = None;
    let mut manifest_path: Option<String> = None;
    let mut cargo_args = Vec::with_capacity(args.len());

    let mut index = 0usize;
    if let Some(first) = args.first()
        && first.len() > 1
        && let Some(toolchain) = first.strip_prefix('+')
    {
        toolchain_override = Some(toolchain.to_string());
        index = 1;
    }

    while index < args.len() {
        let arg = args[index].as_str();
        if arg == "--" {
            cargo_args.extend(args[index..].iter().cloned());
            break;
        }
        if matches!(arg, "-V" | "--version" | "-h" | "--help" | "--list") {
            subcommand = Some(arg.to_string());
            subcommand_index = Some(cargo_args.len());
            kind = SubcommandKind::Passthrough;
            cargo_args.extend(args[index..].iter().cloned());
            break;
        }
        if arg == "--explain" {
            subcommand = Some("--explain".to_string());
            subcommand_index = Some(cargo_args.len());
            kind = SubcommandKind::Passthrough;
            cargo_args.extend(args[index..].iter().cloned());
            break;
        }
        if arg.starts_with("--explain=") {
            subcommand = Some("--explain".to_string());
            subcommand_index = Some(cargo_args.len());
            kind = SubcommandKind::Passthrough;
            cargo_args.extend(args[index..].iter().cloned());
            break;
        }
        if arg == "-C" {
            cargo_args.push(args[index].clone());
            if let Some(dir) = args.get(index + 1) {
                cwd_override = Some(join_cwd_override(cwd_override, dir));
                cargo_args.push(dir.clone());
                index += 2;
            } else {
                index += 1;
            }
            continue;
        }
        if let Some(rest) = arg.strip_prefix("-C")
            && !rest.is_empty()
        {
            let dir = rest.strip_prefix('=').unwrap_or(rest);
            if !dir.is_empty() {
                cwd_override = Some(join_cwd_override(cwd_override, dir));
            }
            cargo_args.push(args[index].clone());
            index += 1;
            continue;
        }
        if arg == "--manifest-path" {
            cargo_args.push(args[index].clone());
            if let Some(path) = args.get(index + 1) {
                manifest_path = Some(path.clone());
                cargo_args.push(path.clone());
                index += 2;
            } else {
                index += 1;
            }
            continue;
        }
        if let Some(path) = arg.strip_prefix("--manifest-path=") {
            manifest_path = Some(path.to_string());
            cargo_args.push(args[index].clone());
            index += 1;
            continue;
        }
        if matches!(arg, "--config" | "-Z" | "--color") {
            cargo_args.push(args[index].clone());
            if let Some(value) = args.get(index + 1) {
                cargo_args.push(value.clone());
                index += 2;
            } else {
                index += 1;
            }
            continue;
        }
        if arg.starts_with("--config=") || arg.starts_with("--color=") || (arg.starts_with("-Z") && arg.len() > 2) {
            cargo_args.push(args[index].clone());
            index += 1;
            continue;
        }
        if matches!(arg, "-q" | "--quiet" | "--verbose" | "--offline" | "--locked" | "--frozen") || is_short_verbose_flag(arg) {
            cargo_args.push(args[index].clone());
            index += 1;
            continue;
        }
        if arg.starts_with('-') {
            cargo_args.push(args[index].clone());
            index += 1;
            continue;
        }
        subcommand = Some(arg.to_string());
        subcommand_index = Some(cargo_args.len());
        kind = classify_subcommand(arg);
        cargo_args.push(args[index].clone());
        index += 1;
        let mut after_sep = false;
        while index < args.len() {
            let tail = args[index].as_str();
            if tail == "--" {
                after_sep = true;
                cargo_args.push(args[index].clone());
                index += 1;
                continue;
            }
            if !after_sep {
                if tail == "--manifest-path" {
                    cargo_args.push(args[index].clone());
                    if let Some(path) = args.get(index + 1) {
                        manifest_path = Some(path.clone());
                        cargo_args.push(path.clone());
                        index += 2;
                    } else {
                        index += 1;
                    }
                    continue;
                }
                if let Some(path) = tail.strip_prefix("--manifest-path=") {
                    manifest_path = Some(path.to_string());
                }
            }
            cargo_args.push(args[index].clone());
            index += 1;
        }
        break;
    }

    ParsedCargoInvocation {
        toolchain_override,
        subcommand,
        subcommand_index,
        kind,
        cwd_override,
        manifest_path,
        cargo_args,
    }
}

fn flag_takes_value(arg: &str) -> bool {
    matches!(
        arg,
        "-C" | "--config"
            | "-Z"
            | "--color"
            | "--manifest-path"
            | "--target"
            | "--target-dir"
            | "-p"
            | "--package"
            | "-F"
            | "--features"
            | "--bin"
            | "--example"
            | "--test"
            | "--bench"
            | "--exclude"
            | "--profile"
            | "-E"
            | "--filter-expr"
            | "--shard"
            | "--build-jobs"
            | "-j"
            | "--jobs"
            | "--sysroot"
            | "--socket"
            | "--sysroot-nrx"
    )
}

fn split_driver_flags(args: &[String]) -> (Vec<String>, DriverFlags) {
    let mut probe_args = Vec::with_capacity(args.len());
    let mut flags = DriverFlags::default();
    let mut passthrough = false;
    let mut skip_value = false;
    for arg in args {
        if skip_value {
            skip_value = false;
            probe_args.push(arg.clone());
            continue;
        }
        if !passthrough && is_nanorust_driver_flag(arg) {
            match arg.as_str() {
                "--llvm" => flags.llvm = true,
                "--no-store" => flags.no_store = true,
                "--cold-front" => flags.cold_front = true,
                "--no-rustc" => {
                    flags.no_rustc = true;
                    flags.cold_front = true;
                }
                "--trace-rustc" => flags.trace_rustc = true,
                "--jit" => flags.jit = true,
                "--native" => flags.native = true,
                "--standalone" => {
                    flags.standalone = true;
                    flags.native = true;
                }
                "--daemon" => {
                    flags.daemon = true;
                }
                _ => {}
            }
        } else {
            if arg == "--" {
                passthrough = true;
            } else if !passthrough && flag_takes_value(arg) {
                skip_value = true;
            }
            probe_args.push(arg.clone());
        }
    }
    let parsed_probe = parse_cargo_invocation(&probe_args);
    if parsed_probe.kind == SubcommandKind::Passthrough {
        (args.to_vec(), DriverFlags::default())
    } else {
        (probe_args, flags)
    }
}

#[cfg(target_os = "linux")]
fn set_pdeathsig(command: &mut Command) {
    use std::ffi::{c_int, c_ulong};
    use std::os::unix::process::CommandExt;
    const PR_SET_PDEATHSIG: c_int = 1;
    const SIGTERM: c_ulong = 15;
    unsafe extern "C" {
        fn getpid() -> c_int;
        fn getppid() -> c_int;
        fn prctl(option: c_int, arg2: c_ulong, arg3: c_ulong, arg4: c_ulong, arg5: c_ulong) -> c_int;
    }
    let parent_pid = unsafe { getpid() };
    unsafe {
        command.pre_exec(move || {
            if prctl(PR_SET_PDEATHSIG, SIGTERM, 0, 0, 0) != 0 {
                return Err(std::io::Error::last_os_error());
            }
            if getppid() != parent_pid {
                return Err(std::io::Error::new(std::io::ErrorKind::BrokenPipe, "parent exited"));
            }
            Ok(())
        });
    }
}

#[cfg(not(target_os = "linux"))]
fn set_pdeathsig(_command: &mut Command) {}

fn is_same_executable(a: &Path, b: &Path) -> bool {
    if a == b {
        return true;
    }
    match (fs::canonicalize(a), fs::canonicalize(b)) {
        (Ok(ca), Ok(cb)) => ca == cb,
        _ => false,
    }
}

fn is_instrumentation_wrapper(wrapper: &str) -> bool {
    let basename = Path::new(wrapper)
        .file_name()
        .and_then(|name| name.to_str())
        .unwrap_or(wrapper)
        .to_ascii_lowercase();
    ["cov", "sancov", "tarpaulin", "grcov", "mutants", "miri"]
        .iter()
        .any(|needle| basename.contains(needle))
}

fn foreign_wrapper_backoff(real_exe: &Path) -> Option<String> {
    let wrapper = std::env::var("RUSTC_WRAPPER").ok()?;
    let trimmed = wrapper.trim();
    if trimmed.is_empty() || is_same_executable(Path::new(trimmed), real_exe) {
        return None;
    }
    if crate::config::env_flag("NANORUST_RESPECT_FOREIGN_WRAPPER") || is_instrumentation_wrapper(trimmed) {
        return Some(trimmed.to_string());
    }
    None
}

fn parse_rust_toolchain_file(path: &Path) -> Option<String> {
    let text = fs::read_to_string(path).ok()?;
    if let Some(channel) = text.lines().find_map(|line| {
        let trimmed = line.trim();
        if trimmed.starts_with('#') {
            return None;
        }
        let (key, value) = trimmed.split_once('=')?;
        if key.trim() != "channel" {
            return None;
        }
        let value = value.split('#').next().unwrap_or(value).trim();
        let value = value.trim_matches('"').trim_matches('\'').trim();
        (!value.is_empty()).then(|| value.to_string())
    }) {
        return Some(channel);
    }
    for line in text.lines() {
        let trimmed = line.trim();
        if trimmed.is_empty() || trimmed.starts_with('#') || trimmed.starts_with('[') || trimmed.contains('=') {
            continue;
        }
        return Some(trimmed.to_string());
    }
    None
}

fn find_project_toolchain(start_dir: &Path) -> Option<String> {
    let start = fs::canonicalize(start_dir).unwrap_or_else(|_| start_dir.to_path_buf());
    for dir in start.ancestors() {
        for name in ["rust-toolchain.toml", "rust-toolchain"] {
            let candidate = dir.join(name);
            if candidate.is_file()
                && let Some(channel) = parse_rust_toolchain_file(&candidate)
            {
                return Some(channel);
            }
        }
    }
    None
}

fn effective_cwd(cwd_override: Option<&Path>) -> PathBuf {
    let base = std::env::current_dir().unwrap_or_else(|_| PathBuf::from("."));
    match cwd_override {
        Some(path) if path.is_absolute() => path.to_path_buf(),
        Some(path) => base.join(path),
        None => base,
    }
}

fn select_toolchain(parsed: &ParsedCargoInvocation, cwd: &Path) -> String {
    if let Some(toolchain) = &parsed.toolchain_override {
        return toolchain.clone();
    }
    if let Ok(name) = std::env::var("NANORUST_TOOLCHAIN")
        && !name.is_empty()
    {
        return name;
    }
    if let Ok(name) = std::env::var("RUSTUP_TOOLCHAIN")
        && !name.is_empty()
    {
        return name;
    }
    let search_dir = match parsed.manifest_path.as_deref() {
        Some(path) => {
            let candidate = Path::new(path);
            let joined = if candidate.is_absolute() {
                candidate.to_path_buf()
            } else {
                cwd.join(candidate)
            };
            if joined.is_file() {
                joined.parent().map(Path::to_path_buf).unwrap_or_else(|| cwd.to_path_buf())
            } else {
                joined
            }
        }
        None => cwd.to_path_buf(),
    };
    if let Some(toolchain) = find_project_toolchain(&search_dir) {
        return toolchain;
    }
    installed_toolchain(&nanorust_home())
}

fn resolve_cargo_binary(sysroot: Option<&Path>, real_exe: Option<&Path>) -> PathBuf {
    if let Some(sysroot) = sysroot {
        let candidate = sysroot.join("bin").join("cargo");
        if candidate.is_file() {
            return candidate;
        }
    }
    if let Ok(real_cargo) = std::env::var("NANORUST_REAL_CARGO")
        && !real_cargo.is_empty()
    {
        let candidate = PathBuf::from(real_cargo);
        if candidate.is_file() {
            return candidate;
        }
    }
    if let Some(from_env) = std::env::var_os("CARGO") {
        let candidate = PathBuf::from(from_env);
        if candidate.is_file() && real_exe.is_none_or(|exe| !is_same_executable(&candidate, exe)) {
            return candidate;
        }
    }
    PathBuf::from("cargo")
}

fn backend_driver_soname(config: &Config, backend: &Path) -> Option<String> {
    use std::os::unix::fs::MetadataExt;
    let metadata = fs::metadata(backend).ok()?;
    let mut hasher = nanorust::sha256::Sha256::new();
    hasher.field("path", backend.as_os_str().as_encoded_bytes());
    hasher.field("size", &metadata.size().to_le_bytes());
    hasher.field("mtime", &metadata.mtime_nsec().to_le_bytes());
    hasher.field("mtime-seconds", &metadata.mtime().to_le_bytes());
    let cached = config
        .home
        .join("backend")
        .join(format!("driver-so-{}", &hasher.finish().hex()[..16]));
    if let Ok(text) = fs::read_to_string(&cached) {
        let trimmed = text.trim();
        return (!trimmed.is_empty()).then(|| trimmed.to_string());
    }
    let bytes = fs::read(backend).ok()?;
    let prefix = b"librustc_driver-";
    let suffix = std::env::consts::DLL_SUFFIX.as_bytes();
    let found = bytes.windows(prefix.len()).enumerate().find_map(|(pos, window)| {
        if window != prefix {
            return None;
        }
        let rest = &bytes[pos + prefix.len()..];
        let hex_len = rest.iter().take_while(|byte| byte.is_ascii_hexdigit()).count();
        if !(8..=32).contains(&hex_len) {
            return None;
        }
        let after = &rest[hex_len..];
        if !after.starts_with(suffix) {
            return None;
        }
        let end = pos + prefix.len() + hex_len + suffix.len();
        if bytes.get(end).is_some_and(|byte| *byte != 0) {
            return None;
        }
        std::str::from_utf8(&bytes[pos..end]).ok().map(str::to_string)
    });
    let _ = fs::create_dir_all(config.home.join("backend"));
    let _ = crate::store::write_atomic(&cached, format!("{}\n", found.as_deref().unwrap_or("")).as_bytes(), 0o644);
    found
}

fn backend_matches_toolchain(config: &Config, tc: Option<&crate::toolchain::Toolchain>) -> bool {
    let Some(tc) = tc else {
        return true;
    };
    if !crate::config::is_nightly_rustc(&tc.version) {
        return false;
    }
    if let Some(expected_commit) = &config.backend_commit {
        return crate::config::commit_of(&tc.version) == Some(expected_commit.as_str());
    }
    if let Some(backend) = &config.backend
        && let Some(soname) = backend_driver_soname(config, backend)
    {
        return Path::new(&tc.sysroot).join("lib").join(soname).is_file();
    }
    true
}

fn telemetry_json_path() -> Option<PathBuf> {
    std::env::var_os("NANORUST_TELEMETRY_JSON")
        .filter(|value| !value.is_empty())
        .map(PathBuf::from)
}

fn telemetry_stderr_enabled() -> bool {
    crate::config::env_flag("NANORUST_TELEMETRY")
}

fn telemetry_enabled() -> bool {
    telemetry_json_path().is_some() || telemetry_stderr_enabled()
}

fn json_escape(input: &str) -> String {
    let mut out = String::with_capacity(input.len() + 2);
    out.push('"');
    for ch in input.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 => out.push_str(&format!("\\u{:04x}", c as u32)),
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

fn emit_telemetry(record: &TelemetryRecord) {
    if let Some(path) = telemetry_json_path() {
        let why_json = match record.why_here {
            Some(reason) => json_escape(reason),
            None => "null".to_string(),
        };
        let line = format!(
            "{{\"subcommand\":{},\"toolchain\":{},\"mode\":{},\"why_here\":{},\"restored_local\":{},\"restored_remote\":{},\"compiled\":{},\"uncacheable\":{},\"failed\":{},\"elapsed_ms\":{}}}\n",
            json_escape(&record.subcommand),
            json_escape(&record.toolchain),
            json_escape(record.mode),
            why_json,
            record.counts.restored_local,
            record.counts.restored_remote,
            record.counts.compiled,
            record.counts.uncacheable,
            record.counts.failed,
            record.elapsed_ms,
        );
        if let Some(parent) = path.parent()
            && !parent.as_os_str().is_empty()
        {
            let _ = fs::create_dir_all(parent);
        }
        if let Ok(mut file) = fs::OpenOptions::new().create(true).append(true).open(&path) {
            let _ = file.write_all(line.as_bytes());
        }
    }
    if telemetry_stderr_enabled() {
        eprintln!(
            "nanorust-telemetry: subcommand={} toolchain={} mode={} why_here={} restored_local={} restored_remote={} compiled={} uncacheable={} failed={} elapsed_ms={}",
            record.subcommand,
            record.toolchain,
            record.mode,
            record.why_here.unwrap_or("none"),
            record.counts.restored_local,
            record.counts.restored_remote,
            record.counts.compiled,
            record.counts.uncacheable,
            record.counts.failed,
            record.elapsed_ms,
        );
    }
}

fn rustup_toolchain_dir(toolchain: &str) -> Option<PathBuf> {
    let rustup_home = match std::env::var_os("RUSTUP_HOME") {
        Some(home) if !home.is_empty() => PathBuf::from(home),
        _ => crate::config::home_dir().join(".rustup"),
    };
    let host = nanorust::invocation::host_triple();
    for name in [format!("{toolchain}-{host}"), toolchain.to_string()] {
        let directory = rustup_home.join("toolchains").join(&name);
        if directory.join("bin").join("rustc").is_file() && directory.join("bin").join("cargo").is_file() {
            return Some(directory);
        }
    }
    None
}

pub fn locate_toolchain(toolchain: &str) -> Result<Environment, String> {
    if let Some(sysroot) = rustup_toolchain_dir(toolchain) {
        return Ok(Environment {
            toolchain: toolchain.to_string(),
            sysroot,
        });
    }
    let output = Command::new("rustup")
        .args(["run", toolchain, "rustc", "--print", "sysroot"])
        .env_remove("RUSTC_WRAPPER")
        .output()
        .map_err(|error| format!("cannot run rustup: {error}"))?;
    if !output.status.success() {
        return Err(format!(
            "toolchain {toolchain} unavailable: {}",
            String::from_utf8_lossy(&output.stderr).trim()
        ));
    }
    let sysroot = PathBuf::from(String::from_utf8_lossy(&output.stdout).trim());
    if !sysroot.join("bin").join("rustc").is_file() {
        return Err(format!("{} has no bin/rustc", sysroot.display()));
    }
    Ok(Environment {
        toolchain: toolchain.to_string(),
        sysroot,
    })
}

pub fn chosen_toolchain() -> String {
    match std::env::var("NANORUST_TOOLCHAIN") {
        Ok(name) if !name.is_empty() => name,
        _ => installed_toolchain(&nanorust_home()),
    }
}

fn manifest_has_section(text: &str, target: &str) -> bool {
    text.lines().any(|line| {
        let trimmed = line.trim();
        trimmed == target || trimmed.starts_with(&format!("{target}."))
    })
}

fn manifest_has_workspace_exclude(text: &str) -> bool {
    let mut in_ws = false;
    for line in text.lines() {
        let trimmed = line.trim();
        if trimmed.is_empty() || trimmed.starts_with('#') {
            continue;
        }
        if trimmed.starts_with('[') {
            in_ws = trimmed == "[workspace]";
            continue;
        }
        if in_ws
            && let Some((key, _)) = trimmed.split_once('=')
            && key.trim() == "exclude"
        {
            return true;
        }
    }
    false
}

fn manifest_has_no_deps(manifest_dir: &Path) -> bool {
    if manifest_dir.join("build.rs").is_file() {
        return false;
    }
    let Ok(text) = fs::read_to_string(manifest_dir.join("Cargo.toml")) else {
        return false;
    };
    let mut section = "";
    for line in text.lines() {
        let trimmed = line.trim();
        if trimmed.is_empty() || trimmed.starts_with('#') {
            continue;
        }
        if trimmed.starts_with('[') && trimmed.ends_with(']') {
            section = trimmed;
            if section == "[workspace]" || section.starts_with("[workspace.") {
                return false;
            }
            continue;
        }
        if matches!(section, "[dependencies]" | "[build-dependencies]" | "[dev-dependencies]") || section.ends_with(".dependencies]") {
            return false;
        }
    }
    true
}

fn workspace_of_fast(cwd: &Path, manifest_path: Option<&str>) -> Option<PathBuf> {
    let start = match manifest_path {
        Some(path) => {
            let candidate = Path::new(path);
            let joined = if candidate.is_absolute() {
                candidate.to_path_buf()
            } else {
                cwd.join(candidate)
            };
            let canonical = fs::canonicalize(&joined).unwrap_or(joined);
            if canonical.is_file() {
                canonical.parent()?.to_path_buf()
            } else {
                canonical
            }
        }
        None => fs::canonicalize(cwd).unwrap_or_else(|_| cwd.to_path_buf()),
    };
    let mut nearest: Option<PathBuf> = None;
    let mut workspace: Option<PathBuf> = None;
    let mut current: Option<&Path> = Some(start.as_path());
    while let Some(dir) = current {
        let manifest = dir.join("Cargo.toml");
        if manifest.is_file() {
            let text = fs::read_to_string(&manifest).ok()?;
            if nearest.is_none() {
                nearest = Some(dir.to_path_buf());
            }
            if manifest_has_section(&text, "[workspace]") {
                if nearest.as_deref() != Some(dir) && manifest_has_workspace_exclude(&text) {
                    return None;
                }
                workspace = Some(dir.to_path_buf());
                break;
            }
        }
        current = dir.parent();
    }
    workspace.or(nearest)
}

fn workspace_of(cargo: &Path, cwd: &Path, manifest_path: Option<&str>) -> Option<(PathBuf, String)> {
    let manifest_dir = match workspace_of_fast(cwd, manifest_path) {
        Some(dir) => dir,
        None => {
            let mut command = Command::new(cargo);
            command
                .args(["locate-project", "--workspace", "--message-format", "plain"])
                .current_dir(cwd);
            if let Some(path) = manifest_path {
                command.args(["--manifest-path", path]);
            }
            let output = command.output().ok()?;
            if !output.status.success() {
                return None;
            }
            let manifest = PathBuf::from(String::from_utf8_lossy(&output.stdout).trim());
            manifest.parent()?.to_path_buf()
        }
    };
    let base = workspace_root(&manifest_dir, &nanorust::roots::plain(&cargo_home()))?;
    let scoped = crate::worktree::workspace_scope(&manifest_dir);
    let ws = if scoped != manifest_dir {
        scoped.to_str().map(str::to_string).unwrap_or(base)
    } else {
        base
    };
    Some((manifest_dir, ws))
}

#[derive(Default)]
struct Summary {
    events: BTreeMap<String, u64>,
    backends: BTreeMap<String, u64>,
    fallbacks: Vec<String>,
    compile_ms: u128,
    script_runs: u64,
    script_hits: u64,
    script_ms: u128,
    remote_hits: u64,
}

fn read_summary(log: &Path) -> Option<Summary> {
    let text = fs::read_to_string(log).ok()?;
    let mut summary = Summary::default();
    for line in text.lines() {
        let mut parts = line.splitn(5, ' ');
        let (Some(event), Some(crate_name), Some(backend), Some(ms)) = (parts.next(), parts.next(), parts.next(), parts.next()) else {
            continue;
        };
        let detail = parts.next().unwrap_or("");
        if crate_name.starts_with("build_script_run:") {
            summary.script_runs += 1;
            if event == "hit" || event == "coalesced" {
                summary.script_hits += 1;
            } else {
                summary.script_ms += ms.parse::<u128>().unwrap_or(0);
            }
            continue;
        }
        *summary.events.entry(event.to_string()).or_default() += 1;
        if event == "hit" && detail.starts_with("remote") {
            summary.remote_hits += 1;
        }
        if event != "hit" && event != "coalesced" {
            *summary.backends.entry(backend.to_string()).or_default() += 1;
            summary.compile_ms += ms.parse::<u128>().unwrap_or(0);
        }
        if detail.contains("fallback: ") {
            summary.fallbacks.push(crate_name.to_string());
        }
    }
    Some(summary)
}

fn summary_counts(log: &Path) -> BuildCounts {
    let Some(summary) = read_summary(log) else {
        return BuildCounts::default();
    };
    let count = |name: &str| summary.events.get(name).copied().unwrap_or(0);
    let restored_total = count("hit") + count("coalesced");
    let restored_remote = summary.remote_hits;
    BuildCounts {
        restored_local: restored_total.saturating_sub(restored_remote),
        restored_remote,
        compiled: count("miss"),
        uncacheable: count("uncacheable") + count("unstored"),
        failed: count("failed"),
    }
}

pub fn summarize(log: &Path) -> Option<String> {
    let mut summary = read_summary(log)?;
    let total: u64 = summary.events.values().sum();
    if total == 0 && summary.script_runs == 0 {
        return None;
    }
    let count = |name: &str| summary.events.get(name).copied().unwrap_or(0);
    let mut sources = Vec::new();
    if summary.remote_hits > 0 {
        sources.push(format!("{} from remote", summary.remote_hits));
    }
    if count("coalesced") > 0 {
        sources.push(format!("{} after waiting on another agent's compile", count("coalesced")));
    }
    let remote = if sources.is_empty() {
        String::new()
    } else {
        format!(" ({})", sources.join(", "))
    };
    let mut line = format!(
        "nanorust: {total} crates: {} restored{remote}, {} compiled and stored, {} not cacheable",
        count("hit") + count("coalesced"),
        count("miss"),
        count("uncacheable") + count("unstored")
    );
    if count("failed") > 0 {
        line.push_str(&format!(", {} failed", count("failed")));
    }
    let backends: Vec<String> = summary.backends.iter().map(|(name, count)| format!("{count} {name}")).collect();
    if !backends.is_empty() {
        line.push_str(&format!(
            "; compiled: {} ({:.1}s summed)",
            backends.join(", "),
            summary.compile_ms as f64 / 1000.0
        ));
    }
    if summary.script_runs > 0 {
        line.push_str(&format!(
            "; build scripts: {} of {} runs restored ({:.1}s run)",
            summary.script_hits,
            summary.script_runs,
            summary.script_ms as f64 / 1000.0
        ));
    }
    summary.fallbacks.sort();
    summary.fallbacks.dedup();
    if !summary.fallbacks.is_empty() {
        line.push_str(&format!("; LLVM fallback: {}", summary.fallbacks.join(" ")));
    }
    Some(line)
}

fn host_crates(config: &Config, cargo: &Path, rustc: &Path, toolchain: &str, manifest_dir: &Path, cargo_args: &[String]) -> Option<String> {
    if manifest_has_no_deps(manifest_dir) {
        return Some(String::new());
    }
    let manifest_bytes = fs::read(manifest_dir.join("Cargo.toml")).ok();
    let lock_bytes = fs::read(manifest_dir.join("Cargo.lock")).ok();
    let hostset_cache_path = |lock_opt: Option<&[u8]>, toml_opt: Option<&[u8]>| -> Option<PathBuf> {
        let mut hasher = nanorust::sha256::Sha256::new();
        hasher.field("toolchain", toolchain.as_bytes());
        if let Some(lock) = lock_opt {
            hasher.field("lock", lock);
            if let Some(toml) = toml_opt {
                hasher.field("toml", toml);
            }
        } else {
            let toml = toml_opt?;
            hasher.field("ws", manifest_dir.as_os_str().as_encoded_bytes());
            hasher.field("toml", toml);
        }
        Some(config.home.join("hostsets").join(hasher.finish().hex()))
    };
    let cached = hostset_cache_path(lock_bytes.as_deref(), manifest_bytes.as_deref());
    if let Some(cached) = &cached
        && let Ok(text) = fs::read_to_string(cached)
    {
        return Some(text.trim().to_string());
    }
    let mut command = Command::new(cargo);
    command
        .args(["metadata", "--format-version", "1", "--manifest-path"])
        .arg(manifest_dir.join("Cargo.toml"))
        .args(
            cargo_args
                .iter()
                .take_while(|arg| arg.as_str() != "--")
                .filter(|arg| matches!(arg.as_str(), "--locked" | "--offline" | "--frozen")),
        )
        .env("RUSTUP_TOOLCHAIN", toolchain)
        .env("RUSTC", rustc)
        .env_remove("RUSTC_WRAPPER")
        .env_remove("CARGO_BUILD_RUSTC_WRAPPER")
        .env_remove("NANORUST_SHIM_ACTIVE")
        .stdin(std::process::Stdio::null())
        .stderr(std::process::Stdio::null());
    let output = command.output().ok().filter(|output| output.status.success())?;
    let names = nanorust::hostset::host_crates(&String::from_utf8_lossy(&output.stdout))
        .ok()?
        .join(",");
    let payload = format!("{names}\n");
    if let Some(cached) = &cached
        && let Some(parent) = cached.parent()
    {
        let _ = fs::create_dir_all(parent);
        let _ = crate::store::write_atomic(cached, payload.as_bytes(), 0o644);
    }
    if lock_bytes.is_none()
        && let Ok(post_lock) = fs::read(manifest_dir.join("Cargo.lock"))
        && let Some(post_cached) = hostset_cache_path(Some(&post_lock), manifest_bytes.as_deref())
        && let Some(parent) = post_cached.parent()
    {
        let _ = fs::create_dir_all(parent);
        let _ = crate::store::write_atomic(&post_cached, payload.as_bytes(), 0o644);
    }
    Some(names)
}

fn backend_delegates(config: &Config, backend: &Path) -> bool {
    use std::os::unix::fs::MetadataExt;
    let Ok(metadata) = fs::metadata(backend) else { return false };
    let mut hasher = nanorust::sha256::Sha256::new();
    hasher.field("path", backend.as_os_str().as_encoded_bytes());
    hasher.field("size", &metadata.size().to_le_bytes());
    hasher.field("mtime", &metadata.mtime_nsec().to_le_bytes());
    hasher.field("mtime-seconds", &metadata.mtime().to_le_bytes());
    let cached = config
        .home
        .join("backend")
        .join(format!("delegate-{}", &hasher.finish().hex()[..16]));
    if let Ok(text) = fs::read_to_string(&cached) {
        return text.trim() == "1";
    }
    let marker = b"NANORUST_DELEGATE_LLVM";
    let found = fs::read(backend).is_ok_and(|bytes| crate::store::contains_bytes(&bytes, marker));
    let _ = fs::create_dir_all(config.home.join("backend"));
    let _ = crate::store::write_atomic(&cached, if found { b"1\n" } else { b"0\n" }, 0o644);
    found
}

fn backend_digest_cached(config: &Config, backend: &Path) -> nanorust::sha256::Digest {
    use std::os::unix::fs::MetadataExt;
    if let Ok(metadata) = fs::metadata(backend) {
        let mut key_hasher = nanorust::sha256::Sha256::new();
        key_hasher.field("path", backend.as_os_str().as_encoded_bytes());
        key_hasher.field("size", &metadata.size().to_le_bytes());
        key_hasher.field("mtime", &metadata.mtime_nsec().to_le_bytes());
        key_hasher.field("mtime-seconds", &metadata.mtime().to_le_bytes());
        let cached = config
            .home
            .join("backend")
            .join(format!("digest-{}", &key_hasher.finish().hex()[..16]));
        if let Ok(text) = fs::read_to_string(&cached)
            && let Some(digest) = nanorust::sha256::Digest::from_hex(text.trim())
        {
            return digest;
        }
        let digest = nanorust::sha256::digest(&fs::read(backend).unwrap_or_default());
        let _ = fs::create_dir_all(config.home.join("backend"));
        let _ = crate::store::write_atomic(&cached, format!("{}\n", digest.hex()).as_bytes(), 0o644);
        return digest;
    }
    nanorust::sha256::digest(&fs::read(backend).unwrap_or_default())
}

fn rustdoc_link(exe: &Path) -> Option<PathBuf> {
    named_link(exe, "rustdoc")
}

fn native_link(home: &Path, exe: &Path, name: &str) -> Option<PathBuf> {
    let directory = home.join("native");
    fs::create_dir_all(&directory).ok()?;
    let link = directory.join(name);
    if fs::read_link(&link).ok().as_deref() == Some(exe) {
        return Some(link);
    }
    let temporary = directory.join(crate::store::temporary_name(name));
    std::os::unix::fs::symlink(exe, &temporary).ok()?;
    fs::rename(&temporary, &link).ok()?;
    Some(link)
}

fn named_link(exe: &Path, name: &str) -> Option<PathBuf> {
    let directory = exe.parent()?;
    let link = directory.join(name);
    let target = fs::read_link(exe).unwrap_or_else(|_| exe.to_path_buf());
    if fs::read_link(&link).ok().as_deref() == Some(target.as_path()) {
        return Some(link);
    }
    let temporary = directory.join(crate::store::temporary_name(name));
    std::os::unix::fs::symlink(&target, &temporary).ok()?;
    fs::rename(&temporary, &link).ok()?;
    Some(link)
}

pub struct Prepared {
    pub command: Command,
    pub log: PathBuf,
    pub cargo: PathBuf,
    pub toolchain: String,
    pub llvm: bool,
    pub why_here: Option<&'static str>,
}

fn choice_wrapper(config: &Config, exe: &Path, llvm: bool, ir_libraries: bool, llvm_linker: bool) -> Option<PathBuf> {
    let mut hasher = nanorust::sha256::Sha256::new();
    hasher.field("exe", exe.as_os_str().as_encoded_bytes());
    hasher.field(
        "mode",
        if llvm || config.mode == nanorust::policy::Mode::Llvm {
            b"llvm"
        } else {
            b"auto"
        },
    );
    if let Some(backend) = &config.backend {
        let installed = backend
            .parent()
            .filter(|parent| parent.parent() == Some(config.home.join("backend").as_path()))
            .and_then(|parent| parent.file_name()?.to_str())
            .and_then(nanorust::sha256::Digest::from_hex);
        let digest = installed.unwrap_or_else(|| backend_digest_cached(config, backend));
        hasher.field("backend", &digest.0);
    }
    let mut crates = config.llvm_crates.clone();
    crates.sort();
    for name in &crates {
        hasher.field("llvm-crate", name.as_bytes());
    }
    for name in [
        "NANORUST_THREADS",
        "NANORUST_RUSTC_FLAGS",
        "NANORUST_ATTEMPT_SECONDS",
        "NANORUST_HOST_UNITS",
        "NANORUST_OPT_GATE",
        "NANORUST_COLD_FRONT",
        "NANORUST_NO_RUSTC",
        "NANORUST_TRACE_RUSTC",
    ] {
        hasher.field(name, std::env::var(name).unwrap_or_default().as_bytes());
    }
    hasher.field("ir-libraries", &[u8::from(ir_libraries)]);
    hasher.field("llvm-linker", &[u8::from(llvm_linker)]);
    let stamp = hasher.finish().hex();
    let directory = config.home.join("wrappers").join(&stamp[..16]);
    let link = directory.join("nanorust");
    if fs::read_link(&link).ok().as_deref() == Some(exe) {
        return Some(link);
    }
    fs::create_dir_all(&directory).ok()?;
    let temporary = directory.join(crate::store::temporary_name("link"));
    std::os::unix::fs::symlink(exe, &temporary).ok()?;
    fs::rename(&temporary, &link).ok()?;
    Some(link)
}

pub fn cargo_command_with(
    cargo_args: &[String],
    llvm: bool,
    no_store: bool,
    llvm_crates: Option<&[String]>,
    ir_wanted: bool,
) -> Result<Prepared, String> {
    let parsed = parse_cargo_invocation(cargo_args);
    let cwd = effective_cwd(parsed.cwd_override.as_deref());
    let selected_toolchain = select_toolchain(&parsed, &cwd);
    prepare_cargo_command(&parsed, &cwd, &selected_toolchain, llvm, no_store, llvm_crates, ir_wanted)
}

fn prepare_cargo_command(
    parsed: &ParsedCargoInvocation,
    cwd: &Path,
    selected_toolchain: &str,
    llvm: bool,
    no_store: bool,
    llvm_crates: Option<&[String]>,
    ir_wanted: bool,
) -> Result<Prepared, String> {
    let environment = locate_toolchain(selected_toolchain)?;
    let real_exe = std::env::current_exe().map_err(|error| format!("cannot find own executable: {error}"))?;
    let cargo = resolve_cargo_binary(Some(&environment.sysroot), Some(&real_exe));
    let rustc = environment.sysroot.join("bin").join("rustc");
    if let Ok(wrapper) = std::env::var("RUSTC_WRAPPER")
        && !wrapper.is_empty()
        && !is_same_executable(Path::new(&wrapper), &real_exe)
    {
        eprintln!("nanorust: warning: RUSTC_WRAPPER={wrapper} replaced by nanorust");
    }
    let mut config = Config::from_env();
    if !no_store {
        crate::daemon::ensure(&config.home);
    }
    if let Some(crates) = llvm_crates {
        config.llvm_crates = crates.to_vec();
    }
    let tc_result = crate::toolchain::identify(&config.home, &rustc).ok();
    let mut effective_llvm = llvm || config.mode == nanorust::policy::Mode::Llvm;
    let why_here: Option<&'static str> = if effective_llvm {
        Some("llvm_flag")
    } else if config.backend.as_ref().is_none_or(|path| !path.is_file()) {
        effective_llvm = true;
        Some("no_backend")
    } else if !backend_matches_toolchain(&config, tc_result.as_ref()) {
        effective_llvm = true;
        Some("toolchain_abi")
    } else {
        None
    };
    let llvm_linker = why_here == Some("toolchain_abi");
    let ir_libraries = ir_wanted
        && !effective_llvm
        && config.llvm_crates.is_empty()
        && std::env::var("NANORUST_IR_LIBRARIES").is_ok_and(|value| value == "1");
    let exe = choice_wrapper(&config, &real_exe, effective_llvm, ir_libraries, llvm_linker).unwrap_or(real_exe.clone());
    let workspace = workspace_of(&cargo, cwd, parsed.manifest_path.as_deref());
    let logs = config.home.join("logs");
    let _ = fs::create_dir_all(&logs);
    let log = logs.join(format!(
        "build-{}-{}.log",
        std::process::id(),
        if effective_llvm { "llvm" } else { "nanorust" }
    ));
    let _ = fs::remove_file(&log);
    let mut command = Command::new(&cargo);
    command
        .args(&parsed.cargo_args)
        .env("RUSTUP_TOOLCHAIN", &environment.toolchain)
        .env("RUSTC", &rustc)
        .env("RUSTC_WRAPPER", &exe)
        .env("NANORUST_WRAPPER", "1")
        .env("NANORUST_BUILD_LOG", &log)
        .env_remove("CARGO_BUILD_RUSTC_WRAPPER")
        .env_remove("NANORUST_SHIM_ACTIVE");
    if !thp_allowed() && std::env::var_os("MIMALLOC_ALLOW_THP").is_none() {
        command.env("MIMALLOC_ALLOW_THP", "0");
    }
    if !full_debug_requested() {
        if std::env::var_os("CARGO_PROFILE_DEV_DEBUG").is_none() {
            command.env("CARGO_PROFILE_DEV_DEBUG", "line-tables-only");
        }
        if std::env::var_os("CARGO_PROFILE_TEST_DEBUG").is_none() {
            command.env("CARGO_PROFILE_TEST_DEBUG", "line-tables-only");
        }
    }
    if let Some((_, ws)) = &workspace {
        command.env("NANORUST_WS", ws);
    }
    let rustdoc = environment.sysroot.join("bin").join("rustdoc");
    if std::env::var_os("RUSTDOC").is_none()
        && let Some(link) = rustdoc_link(&exe)
    {
        command.env("RUSTDOC", link).env("NANORUST_RUSTDOC", &rustdoc);
    }
    let native_variables = [
        "CC",
        "CXX",
        "AR",
        "TARGET_CC",
        "TARGET_CXX",
        "TARGET_AR",
        "HOST_CC",
        "HOST_CXX",
        "HOST_AR",
    ];
    let custom_native = std::env::vars().any(|(name, _)| {
        native_variables.contains(&name.as_str()) || name.starts_with("CC_") || name.starts_with("CXX_") || name.starts_with("AR_")
    });
    if !effective_llvm
        && cfg!(target_os = "linux")
        && !custom_native
        && std::env::var("NANORUST_NATIVE_PIPELINE").map_or(true, |value| value != "0")
        && let (Some(cc), Some(cxx), Some(ar)) = (
            native_link(&config.home, &real_exe, "nanorust-cc"),
            native_link(&config.home, &real_exe, "nanorust-c++"),
            native_link(&config.home, &real_exe, "nanorust-ar"),
        )
    {
        command
            .env("CC", cc)
            .env("CXX", cxx)
            .env("AR", ar)
            .env("NANORUST_NATIVE_PENDING", "1");
    }
    let host_opt = std::env::var("NANORUST_HOST_OPT").map_or(true, |value| value != "0");
    let host_manifest = workspace
        .as_ref()
        .filter(|_| {
            host_opt && !effective_llvm && config.mode == nanorust::policy::Mode::Auto && std::env::var_os("NANORUST_HOST_CRATES").is_none()
        })
        .map(|(manifest_dir, _)| manifest_dir.as_path());
    let check_delegates = std::env::var_os("NANORUST_PIPELINE").is_none() && !effective_llvm;
    let (host_result, delegates, store_probe) = std::thread::scope(|scope| {
        let host_handle = host_manifest.map(|manifest_dir| {
            let started = Instant::now();
            let config = &config;
            let cargo = &cargo;
            let rustc = &rustc;
            let toolchain = &environment.toolchain;
            let cargo_args = parsed.cargo_args.as_slice();
            scope.spawn(move || {
                (
                    host_crates(config, cargo, rustc, toolchain, manifest_dir, cargo_args),
                    started.elapsed(),
                )
            })
        });
        let delegates_handle = (check_delegates && config.backend.is_some()).then(|| {
            let config = &config;
            let backend = config.backend.as_deref().expect("checked");
            scope.spawn(move || backend_delegates(config, backend))
        });
        let store_handle = config.store.as_deref().map(|store_dir| {
            let backend = config.backend.as_deref();
            scope.spawn(move || {
                let store = crate::store::Store::open(store_dir).ok()?;
                let backend_digest = backend.and_then(|b| store.file_digest(b).ok()).map(|d| d.hex());
                let linker_id = crate::toolchain::linker_identity(&store, None).ok();
                Some((backend_digest, linker_id))
            })
        });
        let host_result = host_handle.and_then(|h| h.join().ok());
        let delegates = delegates_handle.is_none_or(|h| h.join().unwrap_or(false));
        let store_probe = store_handle.and_then(|h| h.join().ok()).flatten();
        (host_result, delegates, store_probe)
    });
    if let Some((names, elapsed)) = host_result {
        if config.debug {
            eprintln!(
                "nanorust: debug: {} host crates built optimized ({:.2}s)",
                names
                    .as_deref()
                    .map_or(0, |names| names.split(',').filter(|name| !name.is_empty()).count()),
                elapsed.as_secs_f64()
            );
        }
        if let Some(names) = names {
            command.env("NANORUST_HOST_CRATES", names);
        }
    }
    if effective_llvm {
        command.env("NANORUST_MODE", "llvm");
    }
    if llvm_linker {
        command.env("NANORUST_LLVM_LINKER", "1");
    } else if !effective_llvm {
        crate::wrapper::ensure_linker_shim();
    }
    if llvm_crates.is_some() {
        command.env("NANORUST_LLVM_CRATES", config.llvm_crates.join(","));
    }
    if !ir_libraries {
        command.env("NANORUST_IR_LIBRARIES", "0");
    }
    if check_delegates && config.backend.is_some() && !delegates {
        command.env("NANORUST_PIPELINE", "0");
    }
    if no_store {
        command.env("NANORUST_NO_STORE", "1");
    }
    let requested_target = requested_target_triple(&parsed.cargo_args);
    if !no_store
        && !effective_llvm
        && crate::fnstore::enabled()
        && std::env::var_os(crate::fnstore::ENV_ROOT).is_none()
        && let Some(store) = &config.store
    {
        command.env(crate::fnstore::ENV_ROOT, crate::fnstore::root(store));
        if std::env::var_os(crate::fnstore::ENV_IDENTITIES).is_none() && crate::fnstore::identities_supported(requested_target.as_deref()) {
            command.env(crate::fnstore::ENV_IDENTITIES, "1");
        }
    }
    if let Some(tc) = tc_result {
        command
            .env("NANORUST_CACHED_RUSTC", &rustc)
            .env("NANORUST_CACHED_SYSROOT", &tc.sysroot)
            .env("NANORUST_CACHED_VERSION", &tc.version);
    }
    if let Some((backend_digest, linker_id)) = store_probe {
        if let (Some(backend), Some(digest)) = (&config.backend, backend_digest) {
            command
                .env("NANORUST_CACHED_BACKEND_PATH", backend)
                .env("NANORUST_CACHED_BACKEND_DIGEST", digest);
        }
        if let Some(linker_id) = linker_id {
            command
                .env("NANORUST_CACHED_LINKER_KEY", "cc")
                .env("NANORUST_CACHED_LINKER_ID", linker_id);
        }
    }
    set_pdeathsig(&mut command);
    Ok(Prepared {
        command,
        log,
        cargo,
        toolchain: environment.toolchain,
        llvm: effective_llvm,
        why_here,
    })
}

fn run_passthrough(parsed: &ParsedCargoInvocation, toolchain: &str, why_here: Option<&'static str>, clock: Instant) -> i32 {
    let real_exe = std::env::current_exe().ok();
    let environment = locate_toolchain(toolchain).ok();
    let cargo = resolve_cargo_binary(environment.as_ref().map(|env| env.sysroot.as_path()), real_exe.as_deref());
    let mut command = Command::new(&cargo);
    command.args(&parsed.cargo_args).env_remove("NANORUST_SHIM_ACTIVE");
    if let Some(env) = &environment {
        command.env("RUSTUP_TOOLCHAIN", &env.toolchain);
    } else if parsed.toolchain_override.is_some() {
        command.env("RUSTUP_TOOLCHAIN", toolchain);
    }
    if !telemetry_enabled() {
        #[cfg(unix)]
        {
            use std::os::unix::process::CommandExt;
            let error = command.exec();
            eprintln!("nanorust: cannot run {}: {error}", cargo.display());
            return 1;
        }
    }
    set_pdeathsig(&mut command);
    let code = match command.status() {
        Ok(status) => status.code().unwrap_or(1),
        Err(error) => {
            eprintln!("nanorust: cannot run {}: {error}", cargo.display());
            1
        }
    };
    emit_telemetry(&TelemetryRecord {
        subcommand: parsed.subcommand.clone().unwrap_or_default(),
        toolchain: environment.map_or_else(|| toolchain.to_string(), |env| env.toolchain),
        mode: "passthrough",
        why_here,
        counts: BuildCounts::default(),
        elapsed_ms: u64::try_from(clock.elapsed().as_millis()).unwrap_or(u64::MAX),
    });
    code
}

fn note_backend_change(config: &Config, llvm: bool) {
    if llvm || config.mode == nanorust::policy::Mode::Llvm {
        return;
    }
    let Some(backend) = &config.backend else { return };
    let current = backend.display().to_string();
    let record = config.home.join("backend").join("last-used");
    let previous = fs::read_to_string(&record).ok().map(|text| text.trim().to_string());
    if previous.as_deref() == Some(current.as_str()) {
        return;
    }
    if let Some(previous) = previous {
        eprintln!(
            "nanorust: note: the backend changed since the last build in {}: {previous} -> {current}",
            config.home.display()
        );
    }
    let _ = fs::create_dir_all(config.home.join("backend"));
    let _ = crate::store::write_atomic(&record, format!("{current}\n").as_bytes(), 0o644);
}

fn run_collecting(command: &mut Command) -> std::io::Result<(std::process::ExitStatus, crate::noop::Units)> {
    let mut child = command.spawn()?;
    let mut units = crate::noop::Units::default();
    if let Some(stdout) = child.stdout.take() {
        use std::io::BufRead;
        let mut out = std::io::stdout().lock();
        for line in std::io::BufReader::new(stdout).lines().map_while(Result::ok) {
            if line.starts_with("{\"reason\"") {
                units.take(&line);
            } else {
                let _ = writeln!(out, "{line}");
            }
        }
    }
    Ok((child.wait()?, units))
}

fn ir_marker(cargo_args: &[String], llvm: bool) -> Option<PathBuf> {
    let config = Config::from_env();
    let backend = config.backend.as_ref()?;
    let mut hasher = nanorust::sha256::Sha256::new();
    hasher.field("cwd", std::env::current_dir().ok()?.as_os_str().as_encoded_bytes());
    for arg in cargo_args {
        hasher.field("arg", arg.as_bytes());
    }
    hasher.field("llvm", &[u8::from(llvm)]);
    hasher.field("backend", backend.as_os_str().as_encoded_bytes());
    Some(config.home.join("ir-libraries-off").join(&hasher.finish().hex()[..32]))
}

pub(crate) fn thp_allowed() -> bool {
    std::env::var("NANORUST_ALLOW_THP").is_ok_and(|value| value == "1")
}

fn full_debug_requested() -> bool {
    std::env::var("NANORUST_FULL_DEBUG").is_ok_and(|value| value == "1")
}

#[cfg(target_os = "linux")]
unsafe extern "C" {
    fn prctl(
        option: std::ffi::c_int,
        arg2: std::ffi::c_ulong,
        arg3: std::ffi::c_ulong,
        arg4: std::ffi::c_ulong,
        arg5: std::ffi::c_ulong,
    ) -> std::ffi::c_int;
}

pub(crate) fn disable_thp() {
    if thp_allowed() {
        return;
    }
    #[cfg(target_os = "linux")]
    unsafe {
        let _ = prctl(41, 1, 0, 0, 0);
    }
}

fn cargo_available() -> bool {
    if let Ok(path_os) = std::env::var("PATH") {
        for dir in std::env::split_paths(&path_os) {
            if dir.as_os_str().is_empty() {
                continue;
            }
            let cand = dir.join("cargo");
            if cand.is_file() {
                return true;
            }
        }
    }
    if let Ok(home) = std::env::var("HOME") {
        let cand = PathBuf::from(home).join(".cargo").join("bin").join("cargo");
        if cand.is_file() {
            return true;
        }
    }
    false
}

pub fn cargo(args: &[String]) -> i32 {
    disable_thp();
    let clock = Instant::now();
    let (filtered_args, flags) = split_driver_flags(args);
    let parsed = parse_cargo_invocation(&filtered_args);
    let cwd = effective_cwd(parsed.cwd_override.as_deref());
    let force_standalone = flags.standalone || crate::config::env_flag("NANORUST_STANDALONE");
    let use_jit = flags.jit || crate::config::env_flag("NANORUST_TEST_JIT");
    let use_daemon = flags.daemon || crate::config::env_flag("NANORUST_JIT_DAEMON");
    let use_native = flags.native || force_standalone || crate::config::env_flag("NANORUST_NATIVE") || !cargo_available();
    if use_native
        && let Some(sub) = parsed.subcommand.as_deref()
        && matches!(sub, "build" | "b" | "check" | "c" | "run" | "r" | "test" | "t")
    {
        return crate::native_build::run_ext(sub, &filtered_args, &cwd, force_standalone, use_jit, use_daemon);
    }
    let selected_toolchain = select_toolchain(&parsed, &cwd);

    if parsed.kind == SubcommandKind::Passthrough {
        return run_passthrough(&parsed, &selected_toolchain, None, clock);
    }

    if let Ok(real_exe) = std::env::current_exe()
        && foreign_wrapper_backoff(&real_exe).is_some()
    {
        return run_passthrough(&parsed, &selected_toolchain, Some("foreign_wrapper"), clock);
    }

    let llvm = flags.llvm;
    let no_store = flags.no_store;
    if flags.no_rustc {
        unsafe {
            std::env::set_var("NANORUST_NO_RUSTC", "1");
            std::env::set_var("NANORUST_COLD_FRONT", "1");
        }
    } else if flags.cold_front {
        unsafe {
            std::env::set_var("NANORUST_COLD_FRONT", "1");
        }
    }
    if flags.trace_rustc {
        unsafe {
            std::env::set_var("NANORUST_TRACE_RUSTC", "1");
        }
    }

    let workspace_wrapper_active = std::env::var_os("RUSTC_WORKSPACE_WRAPPER").is_some_and(|value| !value.is_empty());
    let allow_fast_shortcuts = parsed.toolchain_override.is_none()
        && parsed.cwd_override.is_none()
        && !workspace_wrapper_active
        && matches!(
            parsed.subcommand.as_deref(),
            Some("build" | "b" | "check" | "c" | "test" | "t" | "run" | "r")
        );

    let subcommand_name = parsed.subcommand.clone().unwrap_or_default();
    let fast_mode = if llvm || Config::from_env().mode == nanorust::policy::Mode::Llvm {
        "llvm_cas"
    } else {
        "nanorust"
    };

    if allow_fast_shortcuts {
        let test_jit = if flags.jit || Config::from_env().test_jit {
            crate::runfast::JitTestMode::Force
        } else if std::env::var("NANORUST_TEST_JIT").ok().as_deref() == Some("0") {
            crate::runfast::JitTestMode::Off
        } else {
            crate::runfast::JitTestMode::Auto
        };
        if let Some(code) = crate::runfast::run(&parsed.cargo_args, llvm, no_store, test_jit) {
            emit_telemetry(&TelemetryRecord {
                subcommand: subcommand_name,
                toolchain: selected_toolchain,
                mode: fast_mode,
                why_here: None,
                counts: BuildCounts::default(),
                elapsed_ms: u64::try_from(clock.elapsed().as_millis()).unwrap_or(u64::MAX),
            });
            return code;
        }
    }

    let journal = allow_fast_shortcuts
        .then(|| crate::noop::plan_with_toolchain(&parsed.cargo_args, llvm, no_store, &selected_toolchain))
        .flatten();
    let mut stale_info: Option<crate::noop::StaleInfo> = None;
    let mut deferred_restore = false;
    if let Some(plan) = &journal {
        let hit = match crate::noop::fresh_with_hint(plan) {
            Ok(line) => Some(line),
            Err(info) => {
                let try_check_from_build = plan.is_check()
                    && (info.changed_rs.is_none()
                        || !crate::direct::units_path(plan).is_file()
                        || crate::direct::companion_build_newer(plan));
                if try_check_from_build {
                    match crate::direct::check_from_build(plan) {
                        crate::direct::Outcome::Built(line) => Some(line),
                        crate::direct::Outcome::Failed(code) => {
                            emit_telemetry(&TelemetryRecord {
                                subcommand: subcommand_name,
                                toolchain: selected_toolchain,
                                mode: fast_mode,
                                why_here: None,
                                counts: BuildCounts {
                                    failed: 1,
                                    ..BuildCounts::default()
                                },
                                elapsed_ms: u64::try_from(clock.elapsed().as_millis()).unwrap_or(u64::MAX),
                            });
                            return code;
                        }
                        crate::direct::Outcome::Cargo(reason) => {
                            if Config::from_env().debug {
                                eprintln!("nanorust: debug: check-from-build: {reason}");
                            }
                            if info.changed_rs.is_some() && crate::direct::units_path(plan).is_file() {
                                deferred_restore = true;
                                stale_info = Some(info);
                                None
                            } else {
                                let restored = crate::noop::restore_with_hint(plan, info.first_stale.as_deref());
                                if restored.is_none() {
                                    stale_info = Some(info);
                                }
                                restored
                            }
                        }
                    }
                } else if info.changed_rs.is_some() && crate::direct::units_path(plan).is_file() {
                    deferred_restore = true;
                    stale_info = Some(info);
                    None
                } else {
                    let restored = crate::noop::restore_with_hint(plan, info.first_stale.as_deref());
                    if restored.is_none() {
                        stale_info = Some(info);
                    }
                    restored
                }
            }
        };
        if let Some(line) = hit {
            eprintln!("{line}");
            emit_telemetry(&TelemetryRecord {
                subcommand: subcommand_name,
                toolchain: selected_toolchain,
                mode: fast_mode,
                why_here: None,
                counts: BuildCounts::default(),
                elapsed_ms: u64::try_from(clock.elapsed().as_millis()).unwrap_or(u64::MAX),
            });
            return 0;
        }
    }
    if let Some(plan) = &journal {
        match crate::direct::rebuild_with_hint(plan, stale_info.as_ref(), deferred_restore) {
            crate::direct::Outcome::Built(line) => {
                eprintln!("{line}");
                emit_telemetry(&TelemetryRecord {
                    subcommand: subcommand_name,
                    toolchain: selected_toolchain,
                    mode: fast_mode,
                    why_here: None,
                    counts: BuildCounts::default(),
                    elapsed_ms: u64::try_from(clock.elapsed().as_millis()).unwrap_or(u64::MAX),
                });
                return 0;
            }
            crate::direct::Outcome::Failed(code) => {
                emit_telemetry(&TelemetryRecord {
                    subcommand: subcommand_name,
                    toolchain: selected_toolchain,
                    mode: fast_mode,
                    why_here: None,
                    counts: BuildCounts {
                        failed: 1,
                        ..BuildCounts::default()
                    },
                    elapsed_ms: u64::try_from(clock.elapsed().as_millis()).unwrap_or(u64::MAX),
                });
                return code;
            }
            crate::direct::Outcome::Cargo(reason) => {
                if deferred_restore
                    && let Some(line) =
                        crate::noop::restore_with_hint(plan, stale_info.as_ref().and_then(|info| info.first_stale.as_deref()))
                {
                    eprintln!("{line}");
                    emit_telemetry(&TelemetryRecord {
                        subcommand: subcommand_name,
                        toolchain: selected_toolchain,
                        mode: fast_mode,
                        why_here: None,
                        counts: BuildCounts::default(),
                        elapsed_ms: u64::try_from(clock.elapsed().as_millis()).unwrap_or(u64::MAX),
                    });
                    return 0;
                }
                if Config::from_env().debug {
                    eprintln!("nanorust: debug: cargo runs: {reason}");
                }
            }
        }
    }

    let pre_lock: Option<PathBuf> = journal
        .as_ref()
        .and_then(|plan| plan.worktree())
        .map(|(_, manifest, _)| manifest.join("Cargo.lock"))
        .filter(|path| !path.exists());
    let ir_marker = ir_marker(&parsed.cargo_args, llvm);
    let ir_off = ir_marker.as_ref().is_some_and(|marker| marker.is_file());
    let mut prepared = match prepare_cargo_command(&parsed, &cwd, &selected_toolchain, llvm, no_store, None, !ir_off) {
        Ok(prepared) => prepared,
        Err(error) => {
            eprintln!("nanorust: {error}\nnanorust: run 'nanorust doctor'");
            emit_telemetry(&TelemetryRecord {
                subcommand: subcommand_name,
                toolchain: selected_toolchain,
                mode: fast_mode,
                why_here: None,
                counts: BuildCounts::default(),
                elapsed_ms: u64::try_from(clock.elapsed().as_millis()).unwrap_or(u64::MAX),
            });
            return 1;
        }
    };
    let effective_llvm = prepared.llvm;
    let effective_toolchain = prepared.toolchain.clone();
    let why_here = prepared.why_here;
    let mode_label = if effective_llvm { "llvm_cas" } else { "nanorust" };

    note_backend_change(&Config::from_env(), effective_llvm);
    let started_nanos = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .map_or(0, |elapsed| i64::try_from(elapsed.as_nanos()).unwrap_or(i64::MAX));
    let driver_env: Vec<(String, String)> = prepared
        .command
        .get_envs()
        .filter_map(|(name, value)| {
            let name = name.to_str()?;
            if crate::direct::DROPPED.contains(&name) {
                return None;
            }
            Some((name.to_string(), value?.to_str()?.to_string()))
        })
        .collect();
    let units_dir = journal
        .as_ref()
        .map(|plan| plan.path.with_extension(format!("units-{}", std::process::id())));
    if let Some(plan) = &journal {
        crate::noop::forget(plan);
        prepared
            .command
            .arg("--message-format=json-render-diagnostics")
            .stdout(std::process::Stdio::piped());
        if let Some(directory) = &units_dir
            && fs::create_dir_all(directory).is_ok()
        {
            prepared.command.env("NANORUST_UNITS_DIR", directory);
        }
    }
    let spool = (!no_store)
        .then(|| Config::from_env().store)
        .flatten()
        .and_then(|root| crate::wrapper::start_spool_worker(&root));
    if let Some(spool_ref) = &spool {
        prepared.command.env(crate::wrapper::ENV_RECORD_SPOOL, spool_ref.dir());
    }
    prepared.command.env("NANORUST_DRIVER_RETRY", "1");
    let (mut status, mut units) = match run_collecting(&mut prepared.command) {
        Ok(outcome) => outcome,
        Err(error) => {
            eprintln!("nanorust: cannot run {}: {error}", prepared.cargo.display());
            emit_telemetry(&TelemetryRecord {
                subcommand: subcommand_name,
                toolchain: effective_toolchain,
                mode: mode_label,
                why_here,
                counts: BuildCounts::default(),
                elapsed_ms: u64::try_from(clock.elapsed().as_millis()).unwrap_or(u64::MAX),
            });
            return 1;
        }
    };
    let mut log_text = fs::read_to_string(&prepared.log).unwrap_or_default();
    let initial_round = parse_round_log(&log_text);
    let mut lto_fallback = initial_round.lto_fallback;
    let mut seen_fallback_crates = initial_round.all_fallback_crates;
    let mut seen_failed_units = initial_round.failed_fallback_units.clone();
    let mut pending_failed_units = initial_round.failed_fallback_units;
    let mut cleanup_retries_left: usize = 1;
    let mut keep_going_added = false;
    for attempt in 0..RETRY_ROUNDS_MAX {
        if status.success() || lto_fallback || (attempt == 0 && pending_failed_units.is_empty()) {
            break;
        }
        if attempt == 0 && !keep_going_added && supports_keep_going(&parsed) {
            let mut retry_parsed = parsed.clone();
            retry_parsed.cargo_args = with_keep_going(&parsed);
            if journal.is_some() {
                retry_parsed.cargo_args.push("--message-format=json-render-diagnostics".to_string());
            }
            if let Ok(mut rebuilt) =
                prepare_cargo_command(&retry_parsed, &cwd, &selected_toolchain, effective_llvm, no_store, None, !ir_off)
            {
                if journal.is_some() {
                    rebuilt.command.stdout(std::process::Stdio::piped());
                    if let Some(directory) = &units_dir {
                        rebuilt.command.env("NANORUST_UNITS_DIR", directory);
                    }
                }
                if let Some(spool_ref) = &spool {
                    rebuilt.command.env(crate::wrapper::ENV_RECORD_SPOOL, spool_ref.dir());
                }
                rebuilt.command.env("NANORUST_DRIVER_RETRY", "1");
                rebuilt.log = prepared.log.clone();
                rebuilt.command.env("NANORUST_BUILD_LOG", &prepared.log);
                prepared = rebuilt;
                keep_going_added = true;
            }
        }
        let retry_crates: Vec<&str> = seen_fallback_crates.iter().map(String::as_str).collect();
        prepared.command.env("NANORUST_PIPELINE", "0");
        prepared.command.env("NANORUST_RETRY_LLVM_CRATES", retry_crates.join(","));
        let _ = fs::remove_file(&prepared.log);
        (status, units) = match run_collecting(&mut prepared.command) {
            Ok(outcome) => outcome,
            Err(error) => {
                eprintln!("nanorust: cannot run {}: {error}", prepared.cargo.display());
                emit_telemetry(&TelemetryRecord {
                    subcommand: subcommand_name,
                    toolchain: effective_toolchain,
                    mode: mode_label,
                    why_here,
                    counts: BuildCounts::default(),
                    elapsed_ms: u64::try_from(clock.elapsed().as_millis()).unwrap_or(u64::MAX),
                });
                return 1;
            }
        };
        log_text = fs::read_to_string(&prepared.log).unwrap_or_default();
        let next = parse_round_log(&log_text);
        lto_fallback = next.lto_fallback;
        seen_fallback_crates.extend(next.all_fallback_crates);
        if status.success() || lto_fallback {
            break;
        }
        let has_new_unit = !next.failed_fallback_units.is_subset(&seen_failed_units);
        let retired_prev = pending_failed_units.iter().any(|unit| next.succeeded_units.contains(unit));
        seen_failed_units.extend(next.failed_fallback_units.iter().cloned());
        pending_failed_units = next.failed_fallback_units;
        if has_new_unit || (!pending_failed_units.is_empty() && retired_prev) {
            continue;
        }
        if pending_failed_units.is_empty() && retired_prev && !next.failed_other_units.is_empty() && cleanup_retries_left > 0 {
            cleanup_retries_left -= 1;
            continue;
        }
        break;
    }
    if !status.success() && lto_fallback && std::env::var_os("NANORUST_IR_LIBRARIES").is_none() {
        let _ = fs::remove_file(&prepared.log);
        prepared = match prepare_cargo_command(&parsed, &cwd, &selected_toolchain, effective_llvm, no_store, None, false) {
            Ok(prepared) => prepared,
            Err(error) => {
                eprintln!("nanorust: {error}");
                emit_telemetry(&TelemetryRecord {
                    subcommand: subcommand_name,
                    toolchain: effective_toolchain,
                    mode: mode_label,
                    why_here,
                    counts: BuildCounts::default(),
                    elapsed_ms: u64::try_from(clock.elapsed().as_millis()).unwrap_or(u64::MAX),
                });
                return 1;
            }
        };
        if journal.is_some() {
            prepared
                .command
                .arg("--message-format=json-render-diagnostics")
                .stdout(std::process::Stdio::piped());
            if let Some(directory) = &units_dir {
                prepared.command.env("NANORUST_UNITS_DIR", directory);
            }
        }
        if !seen_fallback_crates.is_empty() {
            let retry_crates: Vec<&str> = seen_fallback_crates.iter().map(String::as_str).collect();
            prepared.command.env("NANORUST_RETRY_LLVM_CRATES", retry_crates.join(","));
        }
        if let Some(spool_ref) = &spool {
            prepared.command.env(crate::wrapper::ENV_RECORD_SPOOL, spool_ref.dir());
        }
        prepared.command.env("NANORUST_PIPELINE", "0");
        (status, units) = match run_collecting(&mut prepared.command) {
            Ok(outcome) => outcome,
            Err(error) => {
                eprintln!("nanorust: cannot run {}: {error}", prepared.cargo.display());
                emit_telemetry(&TelemetryRecord {
                    subcommand: subcommand_name,
                    toolchain: effective_toolchain,
                    mode: mode_label,
                    why_here,
                    counts: BuildCounts::default(),
                    elapsed_ms: u64::try_from(clock.elapsed().as_millis()).unwrap_or(u64::MAX),
                });
                return 1;
            }
        };
        if status.success()
            && let Some(marker) = &ir_marker
        {
            let _ = crate::store::write_atomic(marker, b"an LTO crate of this build links through LLVM\n", 0o644);
        }
    }
    if let Some(spool_handle) = spool {
        spool_handle.finish();
    }
    if let Some(plan) = &journal
        && status.success()
    {
        let generated_lock = pre_lock.as_deref().filter(|path| path.is_file());
        match crate::noop::record(plan, &units, started_nanos, units_dir.as_deref(), driver_env, generated_lock) {
            Ok(count) if Config::from_env().debug => eprintln!("nanorust: debug: journal of {count} inputs and outputs"),
            Ok(_) => {}
            Err(reason) if Config::from_env().debug => eprintln!("nanorust: debug: no journal: {reason}"),
            Err(_) => {}
        }
    }
    if let Some(directory) = &units_dir {
        let _ = fs::remove_dir_all(directory);
    }
    let counts = summary_counts(&prepared.log);
    if std::env::var("NANORUST_QUIET").is_err()
        && let Some(line) = summarize(&prepared.log)
    {
        eprintln!("{line}; wall {:.2}s", clock.elapsed().as_secs_f64());
    }
    emit_telemetry(&TelemetryRecord {
        subcommand: subcommand_name,
        toolchain: effective_toolchain,
        mode: mode_label,
        why_here,
        counts,
        elapsed_ms: u64::try_from(clock.elapsed().as_millis()).unwrap_or(u64::MAX),
    });
    let _ = fs::remove_file(&prepared.log);
    status.code().unwrap_or(1)
}

fn requested_target_triple(cargo_args: &[String]) -> Option<String> {
    let mut index = 0usize;
    while index < cargo_args.len() {
        let arg = &cargo_args[index];
        if arg == "--" {
            break;
        }
        if arg == "--target" {
            return cargo_args.get(index + 1).cloned();
        }
        if let Some(rest) = arg.strip_prefix("--target=") {
            return Some(rest.to_string());
        }
        index += 1;
    }
    None
}

const RETRY_ROUNDS_MAX: usize = 16;

#[derive(Default)]
struct RoundLog {
    failed_fallback_units: std::collections::BTreeSet<String>,
    failed_other_units: std::collections::BTreeSet<String>,
    all_fallback_crates: std::collections::BTreeSet<String>,
    succeeded_units: std::collections::BTreeSet<String>,
    lto_fallback: bool,
}

fn parse_round_log(log_text: &str) -> RoundLog {
    let mut round = RoundLog::default();
    for line in log_text.lines() {
        let mut parts = line.splitn(5, ' ');
        let (Some(event), Some(crate_name), Some(_backend), Some(_ms)) = (parts.next(), parts.next(), parts.next(), parts.next()) else {
            continue;
        };
        if crate_name.starts_with("build_script_run:") {
            continue;
        }
        let detail = parts.next().unwrap_or("");
        let unit = detail.split_whitespace().find_map(|token| token.strip_prefix("unit="));
        let unit_key = match unit {
            Some(id) if !id.is_empty() => format!("{crate_name}:{id}"),
            _ => crate_name.to_string(),
        };
        let has_fallback = detail.contains("fallback: ");
        if detail.contains("lto fallback: ") {
            round.lto_fallback = true;
        }
        if has_fallback {
            round.all_fallback_crates.insert(crate_name.to_string());
        }
        match event {
            "failed" => {
                if has_fallback {
                    round.failed_fallback_units.insert(unit_key);
                } else {
                    round.failed_other_units.insert(unit_key);
                }
            }
            "hit" | "miss" | "unstored" | "uncacheable" => {
                round.succeeded_units.insert(unit_key);
            }
            _ => {}
        }
    }
    round
}

pub fn supports_keep_going(parsed: &ParsedCargoInvocation) -> bool {
    let Some(subcommand) = parsed.subcommand.as_deref() else {
        return false;
    };
    if !matches!(subcommand, "build" | "b" | "check" | "c" | "test" | "t" | "bench" | "clippy") {
        return false;
    }
    let start = parsed.subcommand_index.map_or(0, |index| index + 1);
    for arg in parsed.cargo_args.iter().skip(start) {
        if arg == "--" {
            break;
        }
        if arg == "--keep-going" {
            return false;
        }
    }
    true
}

fn with_keep_going(parsed: &ParsedCargoInvocation) -> Vec<String> {
    let mut out = Vec::with_capacity(parsed.cargo_args.len() + 1);
    let mut inserted = false;
    for arg in &parsed.cargo_args {
        if !inserted && arg == "--" {
            out.push("--keep-going".to_string());
            inserted = true;
        }
        out.push(arg.clone());
    }
    if !inserted {
        out.push("--keep-going".to_string());
    }
    out
}
