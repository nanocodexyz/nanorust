use crate::config::Config;
use crate::store::{Store, append_line, io_at, mtime_nanos, replace_bytes, write_atomic};
use crate::toolchain::{self, Toolchain};
use nanorust::derive::{self, Facts, Identity, Kind, absolute, under};
use nanorust::invocation::{self, CrateType, Emit, Invocation};
use nanorust::key::{self, Action, Backend, Output};
use nanorust::policy::{self, Choice, Failure, LlvmReason};
use nanorust::roots::{Root, Roots};
use nanorust::sha256::Digest;
use std::fs;
use std::io::{BufRead, BufReader, Read, Write};
use std::os::unix::fs::PermissionsExt;
use std::os::unix::process::{CommandExt, ExitStatusExt};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::time::{Instant, SystemTime};

pub const REMAPPED_WS: &str = "/nanorust/ws";
pub const REMAPPED_TARGET: &str = "/nanorust/target";

fn append_ws_remaps(extra: &mut Vec<String>, ws: Option<&str>, cwd: &str, target: Option<&str>, nightly: bool) {
    let mut canonical_ws: Option<String> = None;
    if let Some(ws) = ws {
        extra.push(format!("--remap-path-prefix={ws}={REMAPPED_WS}"));
        if let Ok(canon) = fs::canonicalize(ws)
            && let Some(canon_str) = canon.to_str()
        {
            let plain = nanorust::roots::plain(canon_str);
            if plain != ws {
                extra.push(format!("--remap-path-prefix={plain}={REMAPPED_WS}"));
                canonical_ws = Some(plain);
            }
        }
        if nightly {
            let plain_cwd = nanorust::roots::plain(cwd);
            if Path::new(ws) == Path::new(&plain_cwd) {
                extra.push(format!("-Zremap-cwd-prefix={REMAPPED_WS}"));
            } else if under(&plain_cwd, ws) {
                let tail = plain_cwd[ws.len()..].trim_start_matches('/');
                if tail.is_empty() {
                    extra.push(format!("-Zremap-cwd-prefix={REMAPPED_WS}"));
                } else {
                    extra.push(format!("-Zremap-cwd-prefix={REMAPPED_WS}/{tail}"));
                }
            } else if let Some(canon) = &canonical_ws {
                if Path::new(canon) == Path::new(&plain_cwd) {
                    extra.push(format!("-Zremap-cwd-prefix={REMAPPED_WS}"));
                } else if under(&plain_cwd, canon) {
                    let tail = plain_cwd[canon.len()..].trim_start_matches('/');
                    if tail.is_empty() {
                        extra.push(format!("-Zremap-cwd-prefix={REMAPPED_WS}"));
                    } else {
                        extra.push(format!("-Zremap-cwd-prefix={REMAPPED_WS}/{tail}"));
                    }
                }
            }
        }
    }
    if let Some(target) = target
        && !ws.is_some_and(|w| under(target, w))
        && !canonical_ws.as_deref().is_some_and(|w| under(target, w))
    {
        extra.push(format!("--remap-path-prefix={target}={REMAPPED_TARGET}"));
        if let Ok(canon) = fs::canonicalize(target)
            && let Some(canon_str) = canon.to_str()
        {
            let plain = nanorust::roots::plain(canon_str);
            if plain != target && !ws.is_some_and(|w| under(&plain, w)) && !canonical_ws.as_deref().is_some_and(|w| under(&plain, w)) {
                extra.push(format!("--remap-path-prefix={plain}={REMAPPED_TARGET}"));
            }
        }
    }
}

pub fn rustdoc_like(program: &str) -> bool {
    Path::new(program)
        .file_name()
        .and_then(|name| name.to_str())
        .is_some_and(|name| name == "rustdoc" || name.starts_with("rustdoc-"))
}

pub fn run_rustdoc(rustdoc: &str, args: &[String]) -> i32 {
    let config = Config::from_env();
    let active = config.mode == policy::Mode::Auto && config.backend.as_ref().is_some_and(|path| path.is_file());
    let args = if active { invocation::without_lto(args) } else { args.to_vec() };
    if args.iter().any(|arg| arg == "--test") && std::env::var_os(crate::runfast::RECORD_VARIABLE).is_some() {
        crate::runfast::capture(true, rustdoc, &args);
        let error = rustc_command(rustdoc)
            .args(&args)
            .env_remove(crate::runfast::RECORD_VARIABLE)
            .exec();
        eprintln!("nanorust: cannot run {rustdoc}: {error}");
        return 1;
    }
    exec_plain(rustdoc, &args)
}

pub fn rustc_like(program: &str) -> bool {
    Path::new(program)
        .file_name()
        .and_then(|name| name.to_str())
        .is_some_and(|name| name == "rustc" || name.starts_with("rustc-"))
}

pub static WORKSPACE_WRAPPER: std::sync::OnceLock<String> = std::sync::OnceLock::new();

pub fn real_rustc(path: &str) -> bool {
    Path::new(path)
        .file_name()
        .and_then(|name| name.to_str())
        .is_some_and(|name| name == "rustc")
}

fn rustc_command(rustc: &str) -> Command {
    let mut command = match WORKSPACE_WRAPPER.get() {
        Some(wrapper) => {
            let mut command = Command::new(wrapper);
            command.arg(rustc);
            command
        }
        None => Command::new(rustc),
    };
    if let Some(sysroot) = sysroot_records() {
        command.env("NANORUST_RECORDS_SYSROOT", sysroot);
    }
    if !crate::driver::thp_allowed() && std::env::var_os("MIMALLOC_ALLOW_THP").is_none() {
        command.env("MIMALLOC_ALLOW_THP", "0");
    }
    command
}

fn sysroot_records() -> Option<&'static Path> {
    static RECORDS: std::sync::OnceLock<Option<PathBuf>> = std::sync::OnceLock::new();
    RECORDS
        .get_or_init(|| {
            let enabled = std::env::var("NANORUST_RECORDS").is_ok_and(|value| !value.is_empty() && value != "0");
            if !enabled || std::env::var_os("NANORUST_RECORDS_SYSROOT").is_some() {
                return None;
            }
            Config::from_env().store.map(|store| store.join("records"))
        })
        .as_deref()
}

fn exec_plain(rustc: &str, args: &[String]) -> i32 {
    let error = rustc_command(rustc).args(args).exec();
    eprintln!("nanorust: cannot run {rustc}: {error}");
    1
}

fn version_with_backend(rustc: &str, args: &[String]) -> i32 {
    let output = match rustc_command(rustc).args(args).output() {
        Ok(output) => output,
        Err(error) => {
            eprintln!("nanorust: cannot run {rustc}: {error}");
            return 1;
        }
    };
    let _ = std::io::stderr().write_all(&output.stderr);
    let mut stdout = output.stdout;
    if output.status.success() {
        let config = Config::from_env();
        let backend = match (&config.mode, &config.backend) {
            (policy::Mode::Llvm, _) | (_, None) => "llvm".to_string(),
            (policy::Mode::Auto, Some(path)) => match fs::read(path) {
                Ok(bytes) => format!("nanorust {}", nanorust::sha256::digest(&bytes)),
                Err(_) => "llvm".to_string(),
            },
        };
        let mut llvm_crates = config.llvm_crates.clone();
        llvm_crates.sort();
        if !stdout.ends_with(b"\n") && !stdout.is_empty() {
            stdout.push(b'\n');
        }
        let empty = invocation::parse(&["--crate-name".to_string(), "probe".to_string(), "probe.rs".to_string()]).ok();
        let frontend = empty.map(|probe| frontend_flags(&probe)).unwrap_or_default().join(" ");
        let attempt = attempt_limit().as_secs();
        stdout.extend_from_slice(
            format!(
                "nanorust-backend: {backend}\nnanorust-llvm-crates: {}\nnanorust-frontend: {frontend}\nnanorust-attempt-seconds: {attempt}\nnanorust-ir-libraries: {}\nnanorust-opt-gate: {}\n",
                llvm_crates.join(","),
                std::env::var("NANORUST_IR_LIBRARIES").is_ok_and(|value| value == "1"),
                std::env::var("NANORUST_OPT_GATE").unwrap_or_default()
            )
                .as_bytes(),
        );
    }
    let _ = std::io::stdout().write_all(&stdout);
    status_code(output.status)
}

struct Compiled {
    code: i32,
    stdout: Vec<u8>,
    stderr: Vec<u8>,
    backend: Backend,
    fallback: Option<String>,
}

fn status_code(status: std::process::ExitStatus) -> i32 {
    status.code().unwrap_or_else(|| 128 + status.signal().unwrap_or(0))
}

struct Buffered {
    raw: Option<i32>,
    code: i32,
    stdout: Vec<u8>,
    stderr: Vec<u8>,
}

pub const ATTEMPT_SECONDS_DEFAULT: u64 = 120;
pub const FRONTEND_THREADS_MAX: usize = 256;
pub const LIBRARY_FRONTEND_THREADS_MAX: usize = 16;
pub const SMALL_CRATE_SOURCE_BYTES_MAX: u64 = 32 * 1024;
pub const SMALL_CRATE_FILES_MAX: usize = 4;
pub const SMALL_CRATE_EXTERNS_MAX: usize = 16;
pub const LARGE_CRATE_SOURCE_BYTES_MIN: u64 = 128 * 1024;
pub const LARGE_CRATE_EXTERNS_MIN: usize = 32;

fn is_small_crate(invocation: &Invocation) -> bool {
    if invocation.is_build_script() {
        return true;
    }
    if invocation.externs.len() >= SMALL_CRATE_EXTERNS_MAX || invocation.source.is_empty() {
        return false;
    }
    let source = Path::new(&invocation.source);
    let Ok(meta) = fs::metadata(source) else {
        return false;
    };
    if meta.len() >= SMALL_CRATE_SOURCE_BYTES_MAX {
        return false;
    }
    let Some(parent) = source.parent() else {
        return true;
    };
    let Ok(entries) = fs::read_dir(parent) else {
        return false;
    };
    let mut rs_files = 0usize;
    for entry in entries.flatten() {
        let path = entry.path();
        if path.is_dir() {
            return false;
        }
        if path.extension().is_some_and(|ext| ext == "rs") {
            rs_files += 1;
            if rs_files > SMALL_CRATE_FILES_MAX {
                return false;
            }
        }
    }
    rs_files <= SMALL_CRATE_FILES_MAX
}

fn is_large_crate(invocation: &Invocation) -> bool {
    if invocation.links() || invocation.externs.len() >= LARGE_CRATE_EXTERNS_MIN {
        return true;
    }
    !invocation.source.is_empty() && fs::metadata(&invocation.source).is_ok_and(|meta| meta.len() >= LARGE_CRATE_SOURCE_BYTES_MIN)
}

fn frontend_flags(invocation: &Invocation) -> Vec<String> {
    let mut flags = Vec::new();
    let cap = if is_large_crate(invocation) {
        FRONTEND_THREADS_MAX
    } else {
        LIBRARY_FRONTEND_THREADS_MAX
    };
    let threads = match std::env::var("NANORUST_THREADS").ok().and_then(|text| text.parse::<usize>().ok()) {
        Some(threads) => threads,
        None if is_small_crate(invocation) => 1,
        None => crate::noop::max_workers().min(cap),
    };
    let user_threads = invocation.args.iter().any(|arg| arg.contains("threads="));
    if threads > 1 && !user_threads {
        flags.push(format!("-Zthreads={threads}"));
    }
    flags.extend(linker_flags(invocation));
    if let Ok(extra) = std::env::var("NANORUST_RUSTC_FLAGS") {
        flags.extend(extra.split_whitespace().map(str::to_string));
    }
    flags
}

fn linker_flags(invocation: &Invocation) -> Vec<String> {
    let mut flags = Vec::new();
    if mold_linker(invocation) {
        flags.push("-Clinker-features=-lld".to_string());
        flags.push("-Clink-arg=-fuse-ld=mold".to_string());
        if let Some(shim) = nanorust_linker_shim() {
            flags.push(format!("-Clink-arg=-B{}", shim.display()));
        }
    }
    flags
}

pub const MOLD_TARGET: &str = "x86_64-unknown-linux-gnu";

fn mold_linker(invocation: &Invocation) -> bool {
    if std::env::var("NANORUST_LINKER").is_ok_and(|value| value == "default") {
        return false;
    }
    let host = cfg!(all(target_os = "linux", target_arch = "x86_64", target_env = "gnu"));
    let target = invocation.target.as_deref().is_none_or(|target| target == MOLD_TARGET);
    let chosen = invocation.linker.is_some()
        || invocation.link_args.iter().any(|arg| arg.contains("fuse-ld"))
        || invocation
            .args
            .iter()
            .any(|arg| arg.contains("linker-features") || arg.contains("linker-flavor"));
    host && target && !chosen && (on_path("ld.mold") || nanorust_linker_shim().is_some())
}

pub const LINKER_SHIM_DIRECTORY: &str = "nanorust-ld-shim";

pub fn nanorust_linker() -> Option<std::path::PathBuf> {
    if std::env::var("NANORUST_LINKER").is_ok_and(|value| value == "default" || value == "mold") {
        return None;
    }
    let exe = std::env::current_exe().ok()?;
    let linker = exe.parent()?.join("nanorust-ld");
    linker.is_file().then_some(linker)
}

pub fn ensure_linker_shim() {
    let _ = nanorust_linker_shim();
}

fn nanorust_linker_shim() -> Option<std::path::PathBuf> {
    let linker = nanorust_linker()?;
    let directory = linker.parent()?.join(LINKER_SHIM_DIRECTORY);
    let shim = directory.join("ld.mold");
    if std::fs::read_link(&shim).ok().as_deref() == Some(linker.as_path()) {
        return Some(directory);
    }
    std::fs::create_dir_all(&directory).ok()?;
    let staged = directory.join(crate::store::temporary_name("ld.mold"));
    if std::os::unix::fs::symlink(&linker, &staged).is_err() {
        let _ = std::fs::remove_file(&staged);
        return None;
    }
    if std::fs::rename(&staged, &shim).is_err() {
        let _ = std::fs::remove_file(&staged);
        if std::fs::read_link(&shim).ok().as_deref() != Some(linker.as_path()) {
            return None;
        }
    }
    Some(directory)
}

fn on_path(program: &str) -> bool {
    let Some(path) = std::env::var_os("PATH") else { return false };
    std::env::split_paths(&path).any(|directory| directory.join(program).is_file())
}

fn attempt_limit() -> std::time::Duration {
    let seconds = std::env::var("NANORUST_ATTEMPT_SECONDS")
        .ok()
        .and_then(|text| text.parse::<u64>().ok())
        .unwrap_or(ATTEMPT_SECONDS_DEFAULT);
    std::time::Duration::from_secs(seconds.max(1))
}

#[cfg(unix)]
fn configure_child_process_group(command: &mut Command) {
    use std::os::unix::process::CommandExt;
    command.process_group(0);
}

#[cfg(not(unix))]
fn configure_child_process_group(_command: &mut Command) {}

fn kill_child_tree(pid: u32) {
    #[cfg(unix)]
    {
        let _ = Command::new("kill").args(["-KILL", "--", &format!("-{pid}")]).status();
    }
    let _ = Command::new("kill").args(["-KILL", &pid.to_string()]).status();
}

fn run_buffered(
    rustc: &str,
    args: &[String],
    extra: &[String],
    env: &[(&str, String)],
    rewrite: Option<(&str, &str)>,
) -> std::io::Result<Result<Buffered, u64>> {
    let limit = attempt_limit();
    let mut command = rustc_command(rustc);
    command
        .args(args)
        .args(extra)
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped());
    configure_child_process_group(&mut command);
    for (name, value) in env {
        command.env(name, value);
    }
    let mut child = command.spawn()?;
    let pid = child.id();
    let mut out_pipe = child.stdout.take().expect("piped stdout");
    let mut err_pipe = child.stderr.take().expect("piped stderr");
    let out_thread = std::thread::spawn(move || {
        let mut all = Vec::new();
        let _ = out_pipe.read_to_end(&mut all);
        all
    });
    let err_thread = std::thread::spawn(move || {
        let mut all = Vec::new();
        let _ = err_pipe.read_to_end(&mut all);
        all
    });
    let clock = Instant::now();
    let status = loop {
        if let Some(status) = child.try_wait()? {
            break status;
        }
        if clock.elapsed() >= limit {
            kill_child_tree(pid);
            let _ = child.kill();
            let _ = child.wait();
            let _ = out_thread.join();
            let _ = err_thread.join();
            return Ok(Err(limit.as_secs()));
        }
        std::thread::sleep(std::time::Duration::from_millis(20));
    };
    let mut stdout = out_thread.join().unwrap_or_default();
    let mut stderr = err_thread.join().unwrap_or_default();
    if let Some((from, to)) = rewrite {
        stdout = replace_bytes(&stdout, from.as_bytes(), to.as_bytes());
        stderr = replace_bytes(&stderr, from.as_bytes(), to.as_bytes());
    }
    Ok(Ok(Buffered {
        raw: status.code(),
        code: status_code(status),
        stdout,
        stderr,
    }))
}

struct Streamed {
    raw: Option<i32>,
    code: i32,
    stdout: Vec<u8>,
    stderr: Vec<u8>,
    held: Vec<u8>,
    timed_out: bool,
}

fn error_line(line: &[u8]) -> bool {
    !line.starts_with(b"{") || {
        let needle = br#""level":"error""#;
        line.windows(needle.len()).any(|window| window == needle)
    }
}

fn apply_rewrites(bytes: &[u8], rewrites: &[(&str, &str)]) -> Vec<u8> {
    let mut current = bytes.to_vec();
    for (from, to) in rewrites {
        current = replace_bytes(&current, from.as_bytes(), to.as_bytes());
    }
    current
}

struct StreamOpts<'a> {
    rewrites: &'a [(&'a str, &'a str)],
    skip: &'a std::collections::BTreeSet<Vec<u8>>,
    limit: Option<std::time::Duration>,
    hold_errors: bool,
}

fn run_streaming_with(
    rustc: &str,
    args: &[String],
    extra: &[String],
    env: &[(&str, String)],
    opts: &StreamOpts<'_>,
) -> std::io::Result<Streamed> {
    let StreamOpts {
        rewrites,
        skip,
        limit,
        hold_errors,
    } = *opts;
    let mut command = rustc_command(rustc);
    command
        .args(args)
        .args(extra)
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped());
    configure_child_process_group(&mut command);
    for (name, value) in env {
        command.env(name, value);
    }
    let mut child = command.spawn()?;
    let pid = child.id();
    let (done_sender, done_receiver) = std::sync::mpsc::channel::<()>();
    let watchdog = limit.map(|limit| {
        std::thread::spawn(move || {
            if done_receiver.recv_timeout(limit).is_err() {
                kill_child_tree(pid);
                return true;
            }
            false
        })
    });
    let out_rewrites: Vec<(Vec<u8>, Vec<u8>)> = rewrites
        .iter()
        .map(|(from, to)| (from.as_bytes().to_vec(), to.as_bytes().to_vec()))
        .collect();
    let child_out = child.stdout.take().expect("piped stdout");
    let out_thread = std::thread::spawn(move || {
        let mut reader = BufReader::new(child_out);
        let mut all = Vec::new();
        let mut line = Vec::new();
        loop {
            line.clear();
            match reader.read_until(b'\n', &mut line) {
                Ok(0) | Err(_) => break,
                Ok(_) => {}
            }
            let mut chunk = line.clone();
            for (from, to) in &out_rewrites {
                chunk = replace_bytes(&chunk, from, to);
            }
            let _ = std::io::stdout().write_all(&chunk);
            all.extend_from_slice(&chunk);
        }
        all
    });
    let mut reader = BufReader::new(child.stderr.take().expect("piped stderr"));
    let mut stderr = Vec::new();
    let mut held = Vec::new();
    let mut line = Vec::new();
    loop {
        line.clear();
        match reader.read_until(b'\n', &mut line) {
            Ok(0) | Err(_) => break,
            Ok(_) => {}
        }
        let rewritten = apply_rewrites(&line, rewrites);
        if hold_errors && error_line(&rewritten) {
            held.extend_from_slice(&rewritten);
        } else if !skip.contains(&rewritten) {
            let mut error = std::io::stderr();
            let _ = error.write_all(&rewritten);
            let _ = error.flush();
        }
        stderr.extend_from_slice(&rewritten);
    }
    let status = child.wait()?;
    let _ = done_sender.send(());
    let timed_out = watchdog.is_some_and(|thread| thread.join().unwrap_or(false));
    let stdout = out_thread.join().unwrap_or_default();
    Ok(Streamed {
        raw: status.code(),
        code: status_code(status),
        stdout,
        stderr,
        held,
        timed_out,
    })
}

fn native_dirs(args: &[String]) -> Vec<PathBuf> {
    let mut roots = Vec::new();
    let mut index = 0usize;
    while index < args.len() {
        let value = if args[index] == "-L" {
            index += 1;
            args.get(index).map(String::as_str)
        } else {
            args[index].strip_prefix("-L")
        };
        if let Some(value) = value {
            let path = if let Some(rest) = value.strip_prefix("native=").or_else(|| value.strip_prefix("all=")) {
                Some(rest)
            } else if !value.contains('=') && !value.is_empty() {
                Some(value)
            } else {
                None
            };
            if let Some(path) = path {
                roots.push(PathBuf::from(path));
            }
        }
        index += 1;
    }
    let mut out = Vec::new();
    let mut stack: Vec<(PathBuf, usize)> = roots.into_iter().map(|dir| (dir, 0)).collect();
    while let Some((dir, depth)) = stack.pop() {
        if out.len() >= 128 {
            break;
        }
        out.push(dir.clone());
        if depth >= 4 {
            continue;
        }
        if let Ok(entries) = fs::read_dir(&dir) {
            for entry in entries.flatten() {
                if entry.file_type().is_ok_and(|kind| kind.is_dir()) {
                    stack.push((entry.path(), depth + 1));
                }
            }
        }
    }
    out
}

fn requested_static_libs(args: &[String]) -> Vec<String> {
    let mut libs = Vec::new();
    let mut index = 0usize;
    while index < args.len() {
        let value = if args[index] == "-l" {
            index += 1;
            args.get(index).map(String::as_str)
        } else {
            args[index].strip_prefix("-l")
        };
        if let Some(value) = value {
            let rest = value
                .strip_prefix("static=")
                .or_else(|| value.strip_prefix("static:").and_then(|s| s.split_once('=').map(|(_, rhs)| rhs)));
            if let Some(spec) = rest {
                let name = spec.split(':').next().unwrap_or(spec);
                if !name.is_empty() {
                    libs.push(name.to_string());
                }
            }
        }
        index += 1;
    }
    libs
}

fn has_native_transient(dirs: &[PathBuf]) -> bool {
    crate::native::has_transient_in(dirs)
}

fn find_native_failure(dirs: &[PathBuf]) -> Option<PathBuf> {
    crate::native::find_failure_in(dirs)
}

fn static_lib_present(dirs: &[PathBuf], name: &str) -> bool {
    let unix_name = format!("lib{name}.a");
    let win_name = format!("{name}.lib");
    dirs.iter()
        .any(|dir| dir.join(&unix_name).is_file() || dir.join(&win_name).is_file())
}

fn wait_native(args: &[String]) {
    if !std::env::var("NANORUST_NATIVE_PENDING").is_ok_and(|value| value == "1") {
        return;
    }
    let dirs = native_dirs(args);
    if dirs.is_empty() {
        return;
    }
    if let Err(reason) = crate::native::wait_for(&dirs) {
        eprintln!("nanorust: warning: {reason}");
    }
    let libs = requested_static_libs(args);
    if !libs.is_empty() {
        let start = Instant::now();
        while libs.iter().any(|lib| !static_lib_present(&dirs, lib))
            && has_native_transient(&dirs)
            && start.elapsed() < std::time::Duration::from_secs(5)
        {
            std::thread::sleep(std::time::Duration::from_millis(10));
        }
    }
    if let Some(failed) = find_native_failure(&dirs) {
        eprintln!("nanorust: warning: background native compile failed: {}", failed.display());
        if let Ok(detail) = fs::read_to_string(&failed) {
            let trimmed = detail.trim();
            if !trimmed.is_empty() {
                eprintln!("{trimmed}");
            }
        }
    }
}

fn run_streaming(
    rustc: &str,
    args: &[String],
    extra: &[String],
    env: &[(&str, String)],
    rewrite: Option<(&str, &str)>,
) -> std::io::Result<(i32, Vec<u8>, Vec<u8>)> {
    wait_native(args);
    let rewrites: Vec<(&str, &str)> = rewrite.into_iter().collect();
    let empty_skip = std::collections::BTreeSet::new();
    let streamed = run_streaming_with(
        rustc,
        args,
        extra,
        env,
        &StreamOpts {
            rewrites: &rewrites,
            skip: &empty_skip,
            limit: None,
            hold_errors: false,
        },
    )?;
    Ok((streamed.code, streamed.stdout, streamed.stderr))
}

fn in_process_fallback(stderr: &[u8], crate_name: &str) -> Option<String> {
    let prefix = format!("{}{crate_name} built with LLVM: ", policy::WARNING_PREFIX);
    String::from_utf8_lossy(stderr)
        .lines()
        .find_map(|line| line.strip_prefix(&prefix).map(str::to_string))
}

fn extract_stderr_detail(json_line: bool, rest: &str) -> String {
    if !json_line {
        return rest.trim().to_string();
    }
    let mut out = String::new();
    let mut chars = rest.chars();
    while let Some(ch) = chars.next() {
        if ch == '\n' || ch == '\r' {
            break;
        }
        if ch == '\\' {
            if let Some(next) = chars.next() {
                match next {
                    '"' => out.push('"'),
                    '\\' => out.push('\\'),
                    'n' | 'r' => break,
                    other => {
                        out.push('\\');
                        out.push(other);
                    }
                }
            }
            continue;
        }
        if ch == '"' {
            break;
        }
        out.push(ch);
    }
    out.trim().to_string()
}

fn extract_typed_unsupported(stderr: &str) -> Option<String> {
    for line in stderr.lines() {
        let json_line = line.trim_start().starts_with('{');
        if let Some(start) = line.find("object writer: Unsupported") {
            let detail = extract_stderr_detail(json_line, &line[start..]);
            if !detail.is_empty() {
                return Some(detail);
            }
        }
        if let Some(start) = line.find("read: unsupported ") {
            let detail = extract_stderr_detail(json_line, &line[start..]);
            if !detail.is_empty() {
                return Some(detail);
            }
        }
        if let Some(start) = line.find("object: ") {
            let detail = extract_stderr_detail(json_line, &line[start..]);
            if detail.contains(" unsupported for ") {
                return Some(detail);
            }
        }
        if let Some(start) = line.find("nanorust backend failed on ") {
            let detail = extract_stderr_detail(json_line, &line[start..]);
            if detail.contains("Unsupported") || detail.contains("unsupported") {
                return Some(detail);
            }
        }
    }
    None
}

fn extract_backend_error(stderr: &str) -> Option<String> {
    for line in stderr.lines() {
        let json_line = line.trim_start().starts_with('{');
        if let Some(start) = line.find("nanorust backend failed on ") {
            let detail = extract_stderr_detail(json_line, &line[start..]);
            if !detail.is_empty() {
                return Some(detail);
            }
        }
    }
    None
}

fn classify_backend_failure(exit_code: Option<i32>, stderr: &str) -> Failure {
    match policy::classify(exit_code, stderr) {
        Failure::Source => {
            if let Some(reason) = extract_typed_unsupported(stderr) {
                Failure::Unsupported(reason)
            } else if let Some(reason) = extract_backend_error(stderr) {
                Failure::Backend(reason)
            } else {
                Failure::Source
            }
        }
        other => other,
    }
}

fn metadata_already_emitted(invocation: &Invocation, stderr: &[u8], out_dir: &Path) -> Option<PathBuf> {
    if !invocation.emits.contains(&Emit::Metadata) || invocation.out_dir.is_empty() {
        return None;
    }
    let marker = br#""emit":"metadata""#;
    if !stderr.windows(marker.len()).any(|window| window == marker) {
        return None;
    }
    let rmeta = out_dir.join(format!("lib{}.rmeta", invocation.stem()));
    fs::metadata(&rmeta).is_ok_and(|meta| meta.len() > 0).then_some(rmeta)
}

fn replace_out_dir(args: &[String], replacement: &str) -> Option<Vec<String>> {
    let mut out = Vec::with_capacity(args.len());
    let mut replaced = false;
    let mut index = 0usize;
    while index < args.len() {
        if args[index] == "--out-dir" && index + 1 < args.len() {
            out.push(args[index].clone());
            out.push(replacement.to_string());
            replaced = true;
            index += 2;
            continue;
        }
        if args[index].starts_with("--out-dir=") {
            out.push(format!("--out-dir={replacement}"));
            replaced = true;
            index += 1;
            continue;
        }
        out.push(args[index].clone());
        index += 1;
    }
    replaced.then_some(out)
}

fn run_staged_fallback(
    rustc: &str,
    args: &[String],
    extra: &[String],
    env: &[(&str, String)],
    rewrites: &[(&str, &str)],
) -> std::io::Result<Buffered> {
    let mut command = rustc_command(rustc);
    command
        .args(args)
        .args(extra)
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped());
    configure_child_process_group(&mut command);
    for (name, value) in env {
        command.env(name, value);
    }
    let output = command.output()?;
    let stdout = apply_rewrites(&output.stdout, rewrites);
    let stderr = apply_rewrites(&output.stderr, rewrites);
    Ok(Buffered {
        raw: output.status.code(),
        code: status_code(output.status),
        stdout,
        stderr,
    })
}

fn emit_unshown(stdout: &[u8], stderr: &[u8], shown: &std::collections::BTreeSet<Vec<u8>>) {
    let _ = std::io::stdout().write_all(stdout);
    let _ = std::io::stdout().flush();
    let mut out = std::io::stderr();
    for line in stderr.split_inclusive(|byte| *byte == b'\n') {
        if !shown.contains(line) {
            let _ = out.write_all(line);
        }
    }
    let _ = out.flush();
}

fn commit_staged_outputs(
    staging: &Path,
    out_dir: &Path,
    live_rmeta: &Path,
    rewrites: &[(&str, &str)],
    driver_retry: bool,
) -> std::io::Result<bool> {
    let mut rmeta_changed = false;
    let rmeta_name = live_rmeta.file_name();
    if let Some(rmeta_name) = rmeta_name {
        let staged_rmeta = staging.join(rmeta_name);
        if staged_rmeta.is_file() {
            let staged_bytes = fs::read(&staged_rmeta)?;
            let same = fs::read(live_rmeta).is_ok_and(|live_bytes| live_bytes == staged_bytes);
            if !same {
                if driver_retry {
                    let _ = fs::remove_dir_all(staging);
                    return Ok(true);
                }
                fs::rename(&staged_rmeta, live_rmeta)?;
                rmeta_changed = true;
            } else {
                let _ = fs::remove_file(&staged_rmeta);
            }
        }
    }
    for entry in fs::read_dir(staging)? {
        let entry = entry?;
        let name = entry.file_name();
        let src = entry.path();
        let dst = out_dir.join(&name);
        if Some(name.as_os_str()) == rmeta_name {
            continue;
        }
        if src.extension().is_some_and(|ext| ext == "d") && src.is_file() {
            let raw = fs::read(&src)?;
            let cleaned = apply_rewrites(&raw, rewrites);
            write_atomic(&dst, &cleaned, 0o644).map_err(|error| std::io::Error::other(error.to_string()))?;
            let _ = fs::remove_file(&src);
            continue;
        }
        if dst.is_dir() && src.is_dir() {
            let _ = fs::remove_dir_all(&dst);
        }
        fs::rename(&src, &dst)?;
    }
    let _ = fs::remove_dir_all(staging);
    Ok(rmeta_changed)
}

struct CompileSpec<'a> {
    rustc: &'a str,
    args: &'a [String],
    llvm_args: &'a [String],
    extra: &'a [String],
    env: &'a [(&'a str, String)],
    rewrite: Option<(&'a str, &'a str)>,
    invocation: &'a Invocation,
    cwd: &'a str,
    no_rustc: bool,
}

fn compile_pipelined(spec: &CompileSpec<'_>, backend: &str, retry: bool, on_fallback: &dyn Fn(&str)) -> Compiled {
    let CompileSpec {
        rustc,
        args,
        llvm_args,
        extra,
        env,
        rewrite,
        invocation,
        cwd,
        no_rustc,
    } = *spec;
    let crate_name = invocation.crate_name.as_str();
    let mut with_backend = extra.to_vec();
    with_backend.push(format!("-Zcodegen-backend={backend}"));
    let empty = std::collections::BTreeSet::new();
    let attempt_rewrites: Vec<(&str, &str)> = rewrite.into_iter().collect();
    let attempt = match run_streaming_with(
        rustc,
        args,
        &with_backend,
        env,
        &StreamOpts {
            rewrites: &attempt_rewrites,
            skip: &empty,
            limit: Some(attempt_limit()),
            hold_errors: true,
        },
    ) {
        Ok(attempt) => attempt,
        Err(error) => {
            eprintln!("nanorust: cannot run {rustc}: {error}");
            return Compiled {
                code: 1,
                stdout: Vec::new(),
                stderr: Vec::new(),
                backend: Backend::Nanorust,
                fallback: None,
            };
        }
    };
    if let Some(reason) = in_process_fallback(&attempt.stderr, crate_name) {
        if no_rustc {
            panic!("NANORUST_NO_RUSTC: nanorust backend delegated crate '{crate_name}' to LLVM ({reason}); refused silent fallback");
        }
        return Compiled {
            code: attempt.code,
            stdout: attempt.stdout,
            stderr: attempt.stderr,
            backend: Backend::Llvm,
            fallback: Some(reason),
        };
    }
    let show_held = |attempt: &Streamed| {
        let _ = std::io::stderr().write_all(&attempt.held);
    };
    let reason = if attempt.timed_out {
        format!("backend took over {}s", attempt_limit().as_secs())
    } else if attempt.code == 0 {
        show_held(&attempt);
        return Compiled {
            code: 0,
            stdout: attempt.stdout,
            stderr: attempt.stderr,
            backend: Backend::Nanorust,
            fallback: None,
        };
    } else {
        match classify_backend_failure(attempt.raw, &String::from_utf8_lossy(&attempt.stderr)) {
            Failure::Source => {
                show_held(&attempt);
                return Compiled {
                    code: attempt.code,
                    stdout: attempt.stdout,
                    stderr: attempt.stderr,
                    backend: Backend::Nanorust,
                    fallback: None,
                };
            }
            Failure::Unsupported(reason) => format!("unsupported: {reason}"),
            Failure::Backend(reason) => reason,
        }
    };
    if no_rustc {
        show_held(&attempt);
        panic!("NANORUST_NO_RUSTC: nanorust backend failed for crate '{crate_name}' ({reason}); refused LLVM fallback");
    }
    eprintln!("{}", policy::warning_line(crate_name, &reason));
    on_fallback(&reason);
    let shown: std::collections::BTreeSet<Vec<u8>> = attempt.stderr.split_inclusive(|byte| *byte == b'\n').map(<[u8]>::to_vec).collect();
    wait_native(args);
    let abs_out_dir = PathBuf::from(absolute(cwd, &invocation.out_dir));
    let live_rmeta = metadata_already_emitted(invocation, &attempt.stderr, &abs_out_dir);
    if retry {
        if live_rmeta.is_some() {
            eprintln!(
                "nanorust: warning: {crate_name}'s LTO flags change its crate hash under LLVM, so the driver builds again with it on LLVM"
            );
            return Compiled {
                code: PIPELINE_RETRY_EXIT,
                stdout: attempt.stdout,
                stderr: Vec::new(),
                backend: Backend::Llvm,
                fallback: Some(reason),
            };
        }
        return match run_streaming_with(
            rustc,
            llvm_args,
            extra,
            env,
            &StreamOpts {
                rewrites: &attempt_rewrites,
                skip: &shown,
                limit: None,
                hold_errors: false,
            },
        ) {
            Ok(rerun) => Compiled {
                code: rerun.code,
                stdout: rerun.stdout,
                stderr: rerun.stderr,
                backend: Backend::Llvm,
                fallback: Some(reason),
            },
            Err(error) => {
                eprintln!("nanorust: cannot run {rustc}: {error}");
                Compiled {
                    code: 1,
                    stdout: Vec::new(),
                    stderr: Vec::new(),
                    backend: Backend::Llvm,
                    fallback: Some(reason),
                }
            }
        };
    }
    let mut fallback_env = env.to_vec();
    fallback_env.push(("NANORUST_DELEGATE_LLVM", "1".to_string()));
    if let Some(live_rmeta) = live_rmeta {
        let staging_name = crate::store::temporary_name("nanorust-fallback");
        let staging_abs = abs_out_dir.join(&staging_name);
        let staging_arg = format!("{}/{staging_name}", invocation.out_dir.trim_end_matches('/'));
        if let Some(staged_args) = replace_out_dir(args, &staging_arg)
            && fs::create_dir(&staging_abs).is_ok()
        {
            let staging_abs_str = staging_abs.to_string_lossy().into_owned();
            let out_dir_abs_str = abs_out_dir.to_string_lossy().into_owned();
            let mut stage_rewrites: Vec<(&str, &str)> = vec![(staging_arg.as_str(), invocation.out_dir.as_str())];
            if staging_abs_str != staging_arg {
                stage_rewrites.push((staging_abs_str.as_str(), out_dir_abs_str.as_str()));
            }
            let mut stream_rewrites = stage_rewrites.clone();
            if let Some(pair) = rewrite {
                stream_rewrites.push(pair);
            }
            let driver_retry = std::env::var_os("NANORUST_DRIVER_RETRY").is_some();
            let outcome = run_staged_fallback(rustc, &staged_args, &with_backend, &fallback_env, &stream_rewrites);
            return match outcome {
                Ok(rerun) if rerun.code == 0 => {
                    match commit_staged_outputs(&staging_abs, &abs_out_dir, &live_rmeta, &stage_rewrites, driver_retry) {
                        Ok(true) if driver_retry => {
                            let changed_reason = format!("metadata-changed: {reason}");
                            on_fallback(&changed_reason);
                            eprintln!(
                                "nanorust: warning: {crate_name}'s metadata changed under LLVM fallback, so the driver builds again with it on LLVM"
                            );
                            Compiled {
                                code: PIPELINE_RETRY_EXIT,
                                stdout: rerun.stdout,
                                stderr: Vec::new(),
                                backend: Backend::Llvm,
                                fallback: Some(changed_reason),
                            }
                        }
                        Ok(_) => {
                            emit_unshown(&rerun.stdout, &rerun.stderr, &shown);
                            Compiled {
                                code: 0,
                                stdout: rerun.stdout,
                                stderr: rerun.stderr,
                                backend: Backend::Llvm,
                                fallback: Some(reason),
                            }
                        }
                        Err(error) => {
                            let _ = fs::remove_dir_all(&staging_abs);
                            eprintln!("nanorust: cannot commit fallback outputs for {crate_name}: {error}");
                            Compiled {
                                code: 1,
                                stdout: Vec::new(),
                                stderr: Vec::new(),
                                backend: Backend::Llvm,
                                fallback: Some(reason),
                            }
                        }
                    }
                }
                Ok(rerun) => {
                    let _ = fs::remove_dir_all(&staging_abs);
                    emit_unshown(&rerun.stdout, &rerun.stderr, &shown);
                    Compiled {
                        code: rerun.code,
                        stdout: rerun.stdout,
                        stderr: rerun.stderr,
                        backend: Backend::Llvm,
                        fallback: Some(reason),
                    }
                }
                Err(error) => {
                    let _ = fs::remove_dir_all(&staging_abs);
                    eprintln!("nanorust: cannot run {rustc}: {error}");
                    Compiled {
                        code: 1,
                        stdout: Vec::new(),
                        stderr: Vec::new(),
                        backend: Backend::Llvm,
                        fallback: Some(reason),
                    }
                }
            };
        }
    }
    match run_streaming_with(
        rustc,
        args,
        &with_backend,
        &fallback_env,
        &StreamOpts {
            rewrites: &attempt_rewrites,
            skip: &shown,
            limit: None,
            hold_errors: false,
        },
    ) {
        Ok(rerun) => Compiled {
            code: rerun.code,
            stdout: rerun.stdout,
            stderr: rerun.stderr,
            backend: Backend::Llvm,
            fallback: Some(reason),
        },
        Err(error) => {
            eprintln!("nanorust: cannot run {rustc}: {error}");
            Compiled {
                code: 1,
                stdout: Vec::new(),
                stderr: Vec::new(),
                backend: Backend::Llvm,
                fallback: Some(reason),
            }
        }
    }
}

fn emit(stdout: &[u8], stderr: &[u8]) {
    let _ = std::io::stdout().write_all(stdout);
    let _ = std::io::stdout().flush();
    let _ = std::io::stderr().write_all(stderr);
    let _ = std::io::stderr().flush();
}

fn compile(
    spec: &CompileSpec<'_>,
    choice: &Choice,
    backend: Option<&str>,
    remembered: Option<&str>,
    pipelined: bool,
    on_fallback: &dyn Fn(&str),
) -> Compiled {
    let CompileSpec {
        rustc,
        args,
        llvm_args,
        extra,
        env,
        rewrite,
        invocation,
        cwd: _,
        no_rustc,
    } = *spec;
    let crate_name = invocation.crate_name.as_str();
    if *choice == Choice::Nanorust
        && let Some(reason) = remembered
    {
        if no_rustc {
            panic!("NANORUST_NO_RUSTC: refused cached LLVM fallback for crate '{crate_name}': {reason}");
        }
        eprintln!("{}", policy::warning_line(crate_name, reason));
        let delegated = args == llvm_args && pipelined && backend.is_some();
        let (run_args, run_extra, run_env) = if delegated {
            let mut with_backend = extra.to_vec();
            with_backend.push(format!("-Zcodegen-backend={}", backend.expect("checked above")));
            let mut delegated_env = env.to_vec();
            delegated_env.push(("NANORUST_DELEGATE_LLVM", "1".to_string()));
            (args, with_backend, delegated_env)
        } else {
            (llvm_args, extra.to_vec(), env.to_vec())
        };
        return match run_streaming(rustc, run_args, &run_extra, &run_env, rewrite) {
            Ok((code, stdout, stderr)) => Compiled {
                code,
                stdout,
                stderr,
                backend: Backend::Llvm,
                fallback: Some(reason.to_string()),
            },
            Err(error) => {
                eprintln!("nanorust: cannot run {rustc}: {error}");
                Compiled {
                    code: 1,
                    stdout: Vec::new(),
                    stderr: Vec::new(),
                    backend: Backend::Llvm,
                    fallback: Some(reason.to_string()),
                }
            }
        };
    }
    if *choice == Choice::Nanorust && pipelined {
        return compile_pipelined(
            spec,
            backend.expect("nanorust choice has a backend"),
            args != llvm_args,
            on_fallback,
        );
    }
    if *choice == Choice::Nanorust {
        let backend = backend.expect("nanorust choice has a backend");
        let mut with_backend = extra.to_vec();
        with_backend.push(format!("-Zcodegen-backend={backend}"));
        let reason = match run_buffered(rustc, args, &with_backend, env, rewrite).and_then(|ran| {
            ran.map_err(|seconds| std::io::Error::new(std::io::ErrorKind::TimedOut, format!("backend took over {seconds}s")))
        }) {
            Ok(Buffered {
                code: 0, stdout, stderr, ..
            }) => {
                emit(&stdout, &stderr);
                return Compiled {
                    code: 0,
                    stdout,
                    stderr,
                    backend: Backend::Nanorust,
                    fallback: None,
                };
            }
            Ok(Buffered { raw, code, stdout, stderr }) => match classify_backend_failure(raw, &String::from_utf8_lossy(&stderr)) {
                Failure::Source => {
                    emit(&stdout, &stderr);
                    return Compiled {
                        code,
                        stdout,
                        stderr,
                        backend: Backend::Nanorust,
                        fallback: None,
                    };
                }
                Failure::Unsupported(reason) => {
                    if no_rustc {
                        emit(&stdout, &stderr);
                        panic!(
                            "NANORUST_NO_RUSTC: nanorust backend refused crate '{crate_name}' (unsupported: {reason}); refused LLVM fallback"
                        );
                    }
                    format!("unsupported: {reason}")
                }
                Failure::Backend(reason) => {
                    if no_rustc {
                        emit(&stdout, &stderr);
                        panic!("NANORUST_NO_RUSTC: nanorust backend failed for crate '{crate_name}' ({reason}); refused LLVM fallback");
                    }
                    reason
                }
            },
            Err(error) if error.kind() == std::io::ErrorKind::TimedOut => {
                if no_rustc {
                    panic!("NANORUST_NO_RUSTC: nanorust backend timed out for crate '{crate_name}' ({error}); refused LLVM fallback");
                }
                error.to_string()
            }
            Err(error) => {
                if no_rustc {
                    panic!("NANORUST_NO_RUSTC: cannot run rustc with backend for crate '{crate_name}': {error}");
                }
                format!("cannot run rustc with the backend: {error}")
            }
        };
        let line = policy::warning_line(crate_name, &reason);
        eprintln!("{line}");
        on_fallback(&reason);
        return match run_streaming(rustc, llvm_args, extra, env, rewrite) {
            Ok((code, stdout, stderr)) => Compiled {
                code,
                stdout,
                stderr,
                backend: Backend::Llvm,
                fallback: Some(reason),
            },
            Err(error) => {
                eprintln!("nanorust: cannot run {rustc}: {error}");
                Compiled {
                    code: 1,
                    stdout: Vec::new(),
                    stderr: Vec::new(),
                    backend: Backend::Llvm,
                    fallback: Some(reason),
                }
            }
        };
    }
    if no_rustc {
        panic!("NANORUST_NO_RUSTC: refused to compile crate '{crate_name}' with LLVM rustc");
    }
    match run_streaming(rustc, llvm_args, extra, env, rewrite) {
        Ok((code, stdout, stderr)) => Compiled {
            code,
            stdout,
            stderr,
            backend: Backend::Llvm,
            fallback: None,
        },
        Err(error) => {
            eprintln!("nanorust: cannot run {rustc}: {error}");
            Compiled {
                code: 1,
                stdout: Vec::new(),
                stderr: Vec::new(),
                backend: Backend::Llvm,
                fallback: None,
            }
        }
    }
}

struct Prepared {
    neutral: std::collections::BTreeSet<String>,
    syntax: Vec<u8>,
    deferred_neutral: Option<(String, &'static str, String)>,
    args: Vec<String>,
    roots: Roots,
    cwd: String,
    pre_key: Digest,
    relocatable: Digest,
    check_key: Option<Digest>,
    strip_lto: bool,
}

pub fn find_upwards(start: &Path, marker: &str) -> Option<PathBuf> {
    start
        .ancestors()
        .find(|directory| directory.join(marker).exists())
        .map(Path::to_path_buf)
}

pub fn cargo_home() -> String {
    match std::env::var("CARGO_HOME") {
        Ok(home) if !home.is_empty() => home,
        _ => crate::config::home_dir().join(".cargo").to_string_lossy().into_owned(),
    }
}

pub fn workspace_root(start: &Path, cargo_home: &str) -> Option<String> {
    let start_text = start.to_str()?;
    if under(start_text, cargo_home) {
        return None;
    }
    let home = crate::config::home_dir();
    let home = home.to_str().unwrap_or("/");
    let git = find_upwards(start, ".git").and_then(|path| path.to_str().map(str::to_string));
    let root = match git {
        Some(git) if !under(cargo_home, &git) && git != home && git != "/" => git,
        _ => start_text.to_string(),
    };
    Some(root)
}

pub(crate) fn discover_roots_with_env(
    invocation: &Invocation,
    toolchain: &Toolchain,
    cwd: &str,
    base_env: &std::collections::BTreeMap<String, String>,
    unit_env: &[(String, String)],
) -> Result<Roots, String> {
    let lookup = |name: &str| -> Option<&str> {
        unit_env
            .iter()
            .rev()
            .find(|(k, _)| k == name)
            .map(|(_, v)| v.as_str())
            .or_else(|| base_env.get(name).map(String::as_str))
    };
    let cargo_home_raw = lookup("CARGO_HOME")
        .filter(|value| !value.is_empty())
        .map(str::to_string)
        .unwrap_or_else(cargo_home);
    let cargo_home = nanorust::roots::plain(&cargo_home_raw);
    let mut given: Vec<(Root, String)> = Vec::new();
    let ws = match lookup("NANORUST_WS") {
        Some(ws) if !ws.is_empty() => Some(ws.to_string()),
        _ => workspace_root(Path::new(cwd), &cargo_home),
    };
    if let Some(ws) = ws {
        given.push((Root::Ws, nanorust::roots::plain(&ws)));
    }
    let out_dir = absolute(cwd, &invocation.out_dir);
    let target = find_upwards(Path::new(&out_dir), "CACHEDIR.TAG").ok_or("no CACHEDIR.TAG above the output directory")?;
    given.push((
        Root::Target,
        nanorust::roots::plain(target.to_str().ok_or("target directory is not UTF-8")?),
    ));
    given.push((Root::CargoHome, cargo_home));
    given.push((Root::Sysroot, nanorust::roots::plain(&toolchain.sysroot)));
    let mut unique: Vec<(Root, String)> = Vec::new();
    for (root, path) in given {
        if !unique.iter().any(|(_, seen)| *seen == path) {
            unique.push((root, path));
        }
    }
    Roots::new(&unique).map_err(|error| error.to_string())
}

fn discover_roots(invocation: &Invocation, toolchain: &Toolchain, cwd: &str) -> Result<Roots, String> {
    let cargo_home = nanorust::roots::plain(&cargo_home());
    let mut given: Vec<(Root, String)> = Vec::new();
    let ws = match std::env::var("NANORUST_WS") {
        Ok(ws) if !ws.is_empty() => Some(ws),
        _ => workspace_root(Path::new(cwd), &cargo_home),
    };
    if let Some(ws) = ws {
        given.push((Root::Ws, nanorust::roots::plain(&ws)));
    }
    let out_dir = absolute(cwd, &invocation.out_dir);
    let target = find_upwards(Path::new(&out_dir), "CACHEDIR.TAG").ok_or("no CACHEDIR.TAG above the output directory")?;
    given.push((
        Root::Target,
        nanorust::roots::plain(target.to_str().ok_or("target directory is not UTF-8")?),
    ));
    given.push((Root::CargoHome, cargo_home));
    given.push((Root::Sysroot, nanorust::roots::plain(&toolchain.sysroot)));
    let mut unique: Vec<(Root, String)> = Vec::new();
    for (root, path) in given {
        if !unique.iter().any(|(_, seen)| *seen == path) {
            unique.push((root, path));
        }
    }
    Roots::new(&unique).map_err(|error| error.to_string())
}

fn native_search_file(name: &str) -> bool {
    if name.contains(".so.") {
        return true;
    }
    let Some((_, ext)) = name.rsplit_once('.') else {
        return true;
    };
    matches!(
        ext,
        "a" | "so"
            | "dylib"
            | "lib"
            | "dll"
            | "rlib"
            | "tbd"
            | "o"
            | "obj"
            | "ld"
            | "lds"
            | "x"
            | "def"
            | "ver"
            | "exp"
            | "res"
            | "bc"
            | "sl"
            | "lo"
    )
}

pub struct Machine<'a> {
    pub store: &'a Store,
    pub ws_alias: Option<String>,
    pub target_root: Option<String>,
}

impl<'a> Machine<'a> {
    pub fn plain(store: &'a Store) -> Machine<'a> {
        Machine {
            store,
            ws_alias: None,
            target_root: None,
        }
    }

    pub fn for_roots(store: &'a Store, roots: &Roots) -> Machine<'a> {
        let target_root = roots.get(Root::Target).map(str::to_string);
        let ws_alias = roots
            .get(Root::Ws)
            .filter(|ws| store.ws_alias_allowed(ws, target_root.as_deref()))
            .map(|ws| store.ws_alias_path(ws));
        Machine {
            store,
            ws_alias,
            target_root,
        }
    }
}

impl Facts for Machine<'_> {
    fn variables(&self) -> Vec<(String, String)> {
        std::env::vars_os()
            .filter_map(|(name, value)| Some((name.into_string().ok()?, value.into_string().ok()?)))
            .collect()
    }

    fn variable(&self, name: &str) -> Option<String> {
        std::env::var(name).ok()
    }

    fn digest(&self, path: &str) -> Result<Digest, String> {
        if let (Some(alias), Some(target)) = (&self.ws_alias, &self.target_root)
            && under(path, target)
        {
            return self
                .store
                .file_digest_relocating(Path::new(path), alias)
                .map_err(|error| error.to_string());
        }
        self.store.file_digest(Path::new(path)).map_err(|error| error.to_string())
    }

    fn kind(&self, path: &str) -> Kind {
        match fs::metadata(path) {
            Ok(metadata) if metadata.is_dir() => Kind::Directory,
            Ok(metadata) if metadata.is_file() => Kind::File,
            _ => Kind::Missing,
        }
    }

    fn list(&self, directory: &str) -> Vec<(String, u64)> {
        let mut files: Vec<(String, u64)> = match fs::read_dir(directory) {
            Ok(entries) => entries
                .filter_map(Result::ok)
                .filter_map(|entry| {
                    let name = entry.file_name().into_string().ok()?;
                    if !native_search_file(&name) {
                        return None;
                    }
                    let metadata = fs::metadata(entry.path()).ok()?;
                    let path = entry.path().into_os_string().into_string().ok()?;
                    metadata.is_file().then_some((path, metadata.len()))
                })
                .collect(),
            Err(_) => Vec::new(),
        };
        files.sort();
        files
    }

    fn walk(&self, directory: &str, skip: &[&str]) -> Result<Vec<String>, String> {
        let mut files = Vec::new();
        let mut pending = vec![String::new()];
        while let Some(relative) = pending.pop() {
            let current = if relative.is_empty() {
                directory.to_string()
            } else {
                format!("{directory}/{relative}")
            };
            let entries = fs::read_dir(&current).map_err(|error| format!("{current}: {error}"))?;
            for entry in entries.filter_map(Result::ok) {
                let Ok(name) = entry.file_name().into_string() else {
                    return Err(format!("{current} has a name that is not UTF-8"));
                };
                let path = if relative.is_empty() {
                    name.clone()
                } else {
                    format!("{relative}/{name}")
                };
                let full = format!("{directory}/{path}");
                if name == ".git" || skip.iter().any(|skipped| under(&full, skipped)) {
                    continue;
                }
                match fs::metadata(&full) {
                    Ok(metadata) if metadata.is_dir() => pending.push(path),
                    Ok(metadata) if metadata.is_file() => files.push(path),
                    _ => {}
                }
                if files.len() > derive::TREE_FILES_MAX {
                    return Err(format!("{directory} has over {} files", derive::TREE_FILES_MAX));
                }
            }
        }
        files.sort();
        Ok(files)
    }

    fn identity(&self, digest: &Digest) -> Digest {
        fs::read_to_string(self.store.layout.identity(digest))
            .ok()
            .and_then(|text| Digest::from_hex(text.trim()))
            .unwrap_or(*digest)
    }

    fn modified_nanos(&self, path: &str) -> Result<i128, String> {
        fs::metadata(path)
            .map(|metadata| mtime_nanos(&metadata))
            .map_err(|error| format!("{path}: {error}"))
    }

    fn rlib_rmeta_digest(&self, path: &str) -> Option<Digest> {
        self.store.rlib_rmeta_digest(Path::new(path))
    }
}

pub(crate) struct EnvMachine<'a> {
    inner: Machine<'a>,
    base_env: &'a std::collections::BTreeMap<String, String>,
    unit_env: &'a [(String, String)],
    cached_backend: Option<(&'a str, Digest)>,
}

impl<'a> EnvMachine<'a> {
    pub(crate) fn for_roots(
        store: &'a Store,
        roots: &Roots,
        base_env: &'a std::collections::BTreeMap<String, String>,
        unit_env: &'a [(String, String)],
        cached_backend: Option<(&'a str, Digest)>,
    ) -> EnvMachine<'a> {
        EnvMachine {
            inner: Machine::for_roots(store, roots),
            base_env,
            unit_env,
            cached_backend,
        }
    }
}

impl Facts for EnvMachine<'_> {
    fn variables(&self) -> Vec<(String, String)> {
        let mut merged: std::collections::BTreeMap<&str, &str> = std::collections::BTreeMap::new();
        for (k, v) in self.base_env {
            if derive::keyed_variable(k) {
                merged.insert(k.as_str(), v.as_str());
            }
        }
        for (k, v) in self.unit_env {
            if !crate::direct::DROPPED.contains(&k.as_str()) && derive::keyed_variable(k) {
                merged.insert(k.as_str(), v.as_str());
            }
        }
        merged.into_iter().map(|(k, v)| (k.to_string(), v.to_string())).collect()
    }

    fn variable(&self, name: &str) -> Option<String> {
        if let Some((_, v)) = self
            .unit_env
            .iter()
            .rev()
            .find(|(k, _)| k == name && !crate::direct::DROPPED.contains(&k.as_str()))
        {
            return Some(v.clone());
        }
        self.base_env.get(name).cloned()
    }

    fn digest(&self, path: &str) -> Result<Digest, String> {
        if let Some((bpath, bdigest)) = self.cached_backend
            && path == bpath
        {
            return Ok(bdigest);
        }
        self.inner.digest(path)
    }

    fn kind(&self, path: &str) -> Kind {
        self.inner.kind(path)
    }

    fn list(&self, directory: &str) -> Vec<(String, u64)> {
        self.inner.list(directory)
    }

    fn walk(&self, directory: &str, skip: &[&str]) -> Result<Vec<String>, String> {
        self.inner.walk(directory, skip)
    }

    fn identity(&self, digest: &Digest) -> Digest {
        self.inner.identity(digest)
    }

    fn modified_nanos(&self, path: &str) -> Result<i128, String> {
        self.inner.modified_nanos(path)
    }

    fn rlib_rmeta_digest(&self, path: &str) -> Option<Digest> {
        self.inner.rlib_rmeta_digest(path)
    }
}

struct Plan<'a> {
    choice: &'a Choice,
    backend: Option<&'a Path>,
    strip_lto: bool,
    frontend: &'a [String],
}

fn prepare(store: &Store, invocation: &Invocation, toolchain: &Toolchain, plan: &Plan<'_>, cwd: &str) -> Result<Prepared, String> {
    if let Some(reason) = &invocation.uncacheable {
        return Err(reason.to_string());
    }
    if let Some(name) = policy::untracked_proc_macro(invocation) {
        return Err(format!("uses {name}, which reads files the compiler does not report"));
    }
    let roots = discover_roots(invocation, toolchain, cwd)?;
    let linker = if invocation.links() {
        toolchain::linker_identity(store, invocation.linker.as_deref())?
    } else {
        String::new()
    };
    let backend_identity = match plan.choice {
        Choice::Nanorust => {
            let path = plan.backend.expect("nanorust choice has a backend");
            let digest = store.file_digest(path).map_err(|error| format!("backend: {error}"))?;
            match std::env::var("NANORUST_OPT_GATE") {
                Ok(gate) if !gate.is_empty() => format!("nanorust {digest} {} gate {gate}", plan.frontend.join(" ")),
                _ => format!("nanorust {digest} {}", plan.frontend.join(" ")),
            }
        }
        Choice::Llvm(_) if plan.strip_lto => "llvm without lto".to_string(),
        Choice::Llvm(_) => "llvm".to_string(),
    };
    let backend_identity = match WORKSPACE_WRAPPER.get() {
        Some(wrapper) => {
            let digest = store
                .file_digest(Path::new(wrapper))
                .map_err(|error| format!("workspace wrapper: {error}"))?;
            format!("{backend_identity} through {digest}")
        }
        None => backend_identity,
    };
    let identity = Identity {
        toolchain: &toolchain.version,
        backend: &backend_identity,
        linker: &linker,
    };
    let machine = Machine::for_roots(store, &roots);
    let derived = derive::pre_key(invocation, &roots, cwd, &identity, &machine)?;
    let check_key = if invocation.emits.contains(&Emit::Metadata) || check_index_eligible(invocation) {
        derive::check_reuse_key(invocation, &roots, cwd, &toolchain.version, &machine).ok()
    } else {
        None
    };
    let root_file = nanorust_syntax::crate_table::normalize(&absolute(cwd, &invocation.source));
    let edition = crate::neutral::edition_of(&invocation.args);
    let edition_str = match edition {
        nanorust_syntax::Edition::E2015 => "2015",
        nanorust_syntax::Edition::E2018 => "2018",
        nanorust_syntax::Edition::E2021 => "2021",
        nanorust_syntax::Edition::E2024 => "2024",
    };
    let defer_neutral = !store.has_manifests(&derived.pre_key) && std::env::var_os(ENV_RECORD_SPOOL).is_some_and(|v| !v.is_empty());
    let (syntax, deferred_neutral) = match roots.get(Root::Ws) {
        Some(ws) if under(&root_file, ws) => {
            if defer_neutral {
                (crate::neutral::Syntax::default(), Some((root_file, edition_str, ws.to_string())))
            } else {
                (crate::neutral::analyze(&root_file, edition, ws), None)
            }
        }
        _ => (crate::neutral::Syntax::default(), None),
    };
    Ok(Prepared {
        neutral: syntax.eligible,
        syntax: syntax.record,
        deferred_neutral,
        args: derived.args,
        roots,
        cwd: cwd.to_string(),
        pre_key: derived.pre_key,
        relocatable: derived.relocatable,
        check_key,
        strip_lto: plan.strip_lto,
    })
}

pub const MONO_DIRECTORY: &str = "nanorust-mono";

fn syntax_table_path(store: &Store, prepared: &Prepared) -> PathBuf {
    store.layout.root.join("tables").join(prepared.pre_key.hex())
}

pub(crate) fn check_index_path(store: &Store, check_key: &Digest) -> PathBuf {
    store.layout.root.join("check-index").join(check_key.hex())
}

fn write_check_index(
    store: &Store,
    check_key: &Digest,
    pre_key: Digest,
    manifest: Digest,
    action_key: Digest,
    build_stem: &str,
    build_out_dir: &str,
) {
    let dir = store.layout.root.join("check-index");
    if fs::create_dir_all(&dir).is_err() {
        return;
    }
    let entry = key::CheckIndexEntry {
        pre_key,
        manifest,
        action_key,
        build_stem: build_stem.to_string(),
        build_out_dir: build_out_dir.to_string(),
    };
    let _ = write_atomic(&check_index_path(store, check_key), entry.encode().as_bytes(), 0o644);
}

pub(crate) fn is_pure_bin(invocation: &Invocation) -> bool {
    !invocation.crate_types.is_empty() && invocation.crate_types.iter().all(|kind| *kind == CrateType::Bin)
}

pub(crate) fn check_index_eligible(invocation: &Invocation) -> bool {
    !invocation.is_build_script()
        && invocation.emits.contains(&Emit::Link)
        && (invocation.emits.contains(&Emit::Metadata) || is_pure_bin(invocation))
}

fn json_escape_path(path: &str) -> String {
    path.replace('\\', "\\\\").replace('"', "\\\"")
}

pub(crate) fn rewrite_check_dep_info(
    text: &str,
    build_out_dir: &str,
    check_out_dir: &str,
    build_stem: &str,
    check_stem: &str,
    check_rmeta_name: &str,
    bin_mode: bool,
) -> String {
    let build_dep = format!("{build_out_dir}/{build_stem}.d");
    let check_dep = format!("{check_out_dir}/{check_stem}.d");
    let build_rmeta = format!("{build_out_dir}/lib{build_stem}.rmeta");
    let build_bin = format!("{build_out_dir}/{build_stem}");
    let check_rmeta = format!("{check_out_dir}/{check_rmeta_name}");
    let prefix = format!("{build_out_dir}/");
    let mut out = String::with_capacity(text.len() + 64);
    for line in text.split_inclusive('\n') {
        if let Some((target, rest)) = line.split_once(": ") {
            let trimmed = target.trim();
            if trimmed == build_dep {
                out.push_str(&check_dep);
                out.push_str(": ");
                out.push_str(rest);
                continue;
            }
            if trimmed == build_rmeta || (bin_mode && trimmed == build_bin) {
                out.push_str(&check_rmeta);
                out.push_str(": ");
                out.push_str(rest);
                continue;
            }
            if trimmed.starts_with(&prefix) {
                continue;
            }
        }
        out.push_str(line);
    }
    out
}

pub(crate) fn rewrite_check_stderr(
    text: &str,
    build_out_dir: &str,
    check_out_dir: &str,
    build_stem: &str,
    check_stem: &str,
    check_rmeta_name: &str,
    bin_mode: bool,
) -> String {
    let build_dep = json_escape_path(&format!("{build_out_dir}/{build_stem}.d"));
    let check_dep = json_escape_path(&format!("{check_out_dir}/{check_stem}.d"));
    let build_rmeta = json_escape_path(&format!("{build_out_dir}/lib{build_stem}.rmeta"));
    let check_rmeta = json_escape_path(&format!("{check_out_dir}/{check_rmeta_name}"));
    let mut out = String::with_capacity(text.len() + 64);
    for line in text.split_inclusive('\n') {
        if line.contains("\"$message_type\":\"artifact\"") {
            if line.contains("\"emit\":\"link\"") {
                if bin_mode {
                    out.push_str(&format!(
                        "{{\"$message_type\":\"artifact\",\"artifact\":\"{check_rmeta}\",\"emit\":\"metadata\"}}\n"
                    ));
                }
                continue;
            }
            let rewritten = line.replace(&build_dep, &check_dep).replace(&build_rmeta, &check_rmeta);
            out.push_str(&rewritten);
            continue;
        }
        out.push_str(line);
    }
    out
}

fn restore_check_reuse(
    store: &Store,
    invocation: &Invocation,
    prepared: &Prepared,
    check_key: &Digest,
) -> Result<(Backend, Vec<u8>, Vec<u8>), String> {
    let index_text = fs::read_to_string(check_index_path(store, check_key)).map_err(|_| "no check index".to_string())?;
    let entry = key::CheckIndexEntry::decode(&index_text).map_err(|error| format!("check index: {error:?}"))?;
    let manifest_path = store.layout.manifest(&entry.pre_key, &entry.manifest);
    let manifest = store.read_manifest(&manifest_path).map_err(|error| error.to_string())?;
    let machine = Machine::for_roots(store, &prepared.roots);
    let facts = crate::neutral::Neutral::new(&machine, &prepared.neutral);
    if manifest.digest() != entry.manifest || !derive::matches(&manifest, &prepared.roots, &prepared.cwd, &facts) {
        return Err("check manifest stale".to_string());
    }
    let Some(action) = store.read_action(&entry.action_key).map_err(|error| error.to_string())? else {
        return Err("check action missing".to_string());
    };
    let expected = invocation.outputs();
    let check_rmeta_name = expected
        .iter()
        .find(|(emit, _)| *emit == Emit::Metadata)
        .map(|(_, name)| name.as_str())
        .ok_or_else(|| "no metadata output".to_string())?;
    let stored_rmeta = action.outputs.iter().find(|output| output.name.ends_with(".rmeta"));
    let bin_mode = stored_rmeta.is_none();
    if let Some(stored_rmeta) = stored_rmeta {
        if !store.has_blob(&stored_rmeta.digest) {
            return Err(format!("rmeta blob {} missing", stored_rmeta.digest));
        }
    } else if !is_pure_bin(invocation) || action.outputs.is_empty() {
        return Err("action lacks rmeta".to_string());
    }
    let needs_dep_info = invocation.emits.contains(&Emit::DepInfo);
    if needs_dep_info {
        let Some(digest) = &action.dep_info else {
            return Err("action lacks dep-info".to_string());
        };
        if !store.has_blob(digest) {
            return Err(format!("dep-info blob {digest} missing"));
        }
    }
    let build_out_dir = prepared
        .roots
        .expand(&entry.build_out_dir)
        .map_err(|root| format!("check-index out-dir names {root}"))?;
    let check_out_dir = absolute(&prepared.cwd, &invocation.out_dir);
    let check_stem = invocation.stem();
    let out_dir = PathBuf::from(&check_out_dir);
    fs::create_dir_all(&out_dir).map_err(|error| io_at(&out_dir)(error).to_string())?;
    let rmeta_dest = out_dir.join(check_rmeta_name);
    if let Some(stored_rmeta) = stored_rmeta {
        store
            .restore_blob_for_ws(
                &stored_rmeta.digest,
                stored_rmeta.bytes,
                &rmeta_dest,
                stored_rmeta.executable,
                prepared.roots.get(Root::Ws),
            )
            .map_err(|error| error.to_string())?;
    } else {
        write_atomic(&rmeta_dest, b"", 0o644).map_err(|error| error.to_string())?;
    }
    if needs_dep_info && let Some(digest) = &action.dep_info {
        let raw = String::from_utf8(store.read_blob(digest).map_err(|error| error.to_string())?).map_err(|_| "dep-info is not UTF-8")?;
        let expanded = prepared.roots.expand(&raw).map_err(|root| format!("dep-info names {root}"))?;
        let rewritten = rewrite_check_dep_info(
            &expanded,
            &build_out_dir,
            &check_out_dir,
            &entry.build_stem,
            &check_stem,
            check_rmeta_name,
            bin_mode,
        );
        let path = out_dir.join(format!("{check_stem}.d"));
        write_atomic(&path, rewritten.as_bytes(), 0o644).map_err(|error| error.to_string())?;
    }
    let build_dep = format!("{build_out_dir}/{}.d", entry.build_stem);
    let check_dep = format!("{check_out_dir}/{check_stem}.d");
    let build_rmeta = format!("{build_out_dir}/lib{}.rmeta", entry.build_stem);
    let check_rmeta = format!("{check_out_dir}/{check_rmeta_name}");
    let expand_stdout = |bytes: &[u8]| -> Result<Vec<u8>, String> {
        let raw = std::str::from_utf8(bytes).map_err(|_| "stored stdout is not UTF-8")?;
        let expanded = prepared.roots.expand(raw).map_err(|root| format!("stdout names {root}"))?;
        Ok(expanded
            .replace(&build_dep, &check_dep)
            .replace(&build_rmeta, &check_rmeta)
            .into_bytes())
    };
    let expand_stderr = |bytes: &[u8]| -> Result<Vec<u8>, String> {
        let raw = std::str::from_utf8(bytes).map_err(|_| "stored stderr is not UTF-8")?;
        let expanded = prepared.roots.expand(raw).map_err(|root| format!("stderr names {root}"))?;
        Ok(rewrite_check_stderr(
            &expanded,
            &build_out_dir,
            &check_out_dir,
            &entry.build_stem,
            &check_stem,
            check_rmeta_name,
            bin_mode,
        )
        .into_bytes())
    };
    let stdout = expand_stdout(&action.stdout)?;
    let stderr = expand_stderr(&action.stderr)?;
    store.touch_action(&entry.action_key);
    Ok((action.backend, stdout, stderr))
}

fn lookup(store: &Store, prepared: &Prepared) -> Option<(Digest, Action, Digest, Digest)> {
    for (manifest_digest, path) in store.manifests(&prepared.pre_key) {
        let Ok(manifest) = store.read_manifest(&path) else { continue };
        let machine = Machine::for_roots(store, &prepared.roots);
        let facts = crate::neutral::Neutral::new(&machine, &prepared.neutral);
        if manifest.digest() != manifest_digest || !derive::matches(&manifest, &prepared.roots, &prepared.cwd, &facts) {
            continue;
        }
        let action_key = key::action_key(&prepared.pre_key, &manifest_digest);
        if let Ok(Some(action)) = store.read_action(&action_key) {
            let program = fs::read_to_string(store.layout.program(&action_key))
                .ok()
                .and_then(|text| Digest::from_hex(text.trim()))
                .unwrap_or_else(|| derive::program(&prepared.relocatable, &manifest, &facts));
            note_identities(store, &program, &action);
            return Some((action_key, action, program, manifest_digest));
        }
    }
    None
}

pub const RECORD_EXTENSION: &str = ".nrx";

fn fresh_record(invocation: &Invocation, out_dir: &Path, started: SystemTime) -> Option<String> {
    if std::env::var("NANORUST_RECORDS").map_or(true, |value| value.is_empty() || value == "0") {
        return None;
    }
    let name = format!("{}{RECORD_EXTENSION}", invocation.stem());
    let modified = fs::metadata(out_dir.join(&name)).ok()?.modified().ok()?;
    (modified >= started).then_some(name)
}

fn restore(store: &Store, invocation: &Invocation, prepared: &Prepared, action: &Action) -> Result<(Vec<u8>, Vec<u8>), String> {
    let expected = invocation.outputs();
    let mut names: Vec<&str> = expected
        .iter()
        .filter(|(emit, _)| *emit != Emit::DepInfo)
        .map(|(_, name)| name.as_str())
        .collect();
    names.sort();
    let stored: Vec<&str> = action
        .outputs
        .iter()
        .map(|output| output.name.as_str())
        .filter(|name| !name.ends_with(RECORD_EXTENSION) && !name.ends_with(".dwo"))
        .collect();
    if names != stored {
        return Err(format!("stored outputs {stored:?} are not {names:?}"));
    }
    for output in &action.outputs {
        if !store.has_blob(&output.digest) {
            return Err(format!("blob {} missing", output.digest));
        }
    }
    if let Some(digest) = &action.dep_info
        && !store.has_blob(digest)
    {
        return Err(format!("dep-info blob {digest} missing"));
    }
    let out_dir = PathBuf::from(absolute(&prepared.cwd, &invocation.out_dir));
    fs::create_dir_all(&out_dir).map_err(|error| io_at(&out_dir)(error).to_string())?;
    let drop_records = nanorust_sim_core::armed(nanorust_sim_core::Canary::ExportRecordNotRestored);
    for output in &action.outputs {
        if drop_records && output.name.ends_with(RECORD_EXTENSION) {
            continue;
        }
        store
            .restore_blob_for_ws(
                &output.digest,
                output.bytes,
                &out_dir.join(&output.name),
                output.executable,
                prepared.roots.get(Root::Ws),
            )
            .map_err(|error| error.to_string())?;
    }
    if let Some(digest) = &action.dep_info {
        let text = String::from_utf8(store.read_blob(digest).map_err(|error| error.to_string())?).map_err(|_| "dep-info is not UTF-8")?;
        let text = prepared
            .roots
            .expand(&text)
            .map_err(|root| format!("dep-info names {root}, which this build lacks"))?;
        let path = out_dir.join(format!("{}.d", invocation.stem()));
        write_atomic(&path, text.as_bytes(), 0o644).map_err(|error| error.to_string())?;
    }
    let expand = |bytes: &[u8]| -> Result<Vec<u8>, String> {
        let text = std::str::from_utf8(bytes).map_err(|_| "stored output is not UTF-8")?;
        Ok(prepared
            .roots
            .expand(text)
            .map_err(|root| format!("output names {root}, which this build lacks"))?
            .into_bytes())
    };
    Ok((expand(&action.stdout)?, expand(&action.stderr)?))
}

struct Recording {
    neutral: std::collections::BTreeSet<String>,
    roots: Roots,
    cwd: String,
    pre_key: Digest,
    relocatable: Digest,
    check_index: Option<(Digest, String, String)>,
    hold_all: bool,
    backend: Backend,
    fallback: Option<String>,
    stdout: Vec<u8>,
    stderr: Vec<u8>,
    started_nanos: i128,
}

fn recording(invocation: &Invocation, prepared: &Prepared, compiled: &Compiled, started: SystemTime) -> Recording {
    let check_index = if check_index_eligible(invocation) {
        prepared.check_key.map(|check_key| {
            let out_dir = absolute(&prepared.cwd, &invocation.out_dir);
            (check_key, invocation.stem(), prepared.roots.normalize(&out_dir))
        })
    } else {
        None
    };
    Recording {
        neutral: prepared.neutral.clone(),
        roots: prepared.roots.clone(),
        cwd: prepared.cwd.clone(),
        pre_key: prepared.pre_key,
        relocatable: prepared.relocatable,
        check_index,
        hold_all: invocation.bitcode_only && compiled.backend == Backend::Llvm && !prepared.strip_lto,
        backend: compiled.backend,
        fallback: compiled.fallback.clone(),
        stdout: compiled.stdout.clone(),
        stderr: compiled.stderr.clone(),
        started_nanos: started
            .duration_since(SystemTime::UNIX_EPOCH)
            .map_or(0, |elapsed| elapsed.as_nanos() as i128),
    }
}

fn record(
    store: &Store,
    invocation: &Invocation,
    prepared: &Prepared,
    compiled: &Compiled,
    started: SystemTime,
) -> Result<(String, Digest, Digest), String> {
    let clock = Instant::now();
    let mut rec = recording(invocation, prepared, compiled, started);
    if rec.neutral.is_empty()
        && let Some((root_file, edition_str, ws)) = &prepared.deferred_neutral
    {
        let edition = nanorust_syntax::Edition::parse(edition_str).unwrap_or(nanorust_syntax::Edition::E2015);
        let syntax = crate::neutral::analyze(root_file, edition, ws);
        if !syntax.record.is_empty() {
            let _ = write_atomic(&syntax_table_path(store, prepared), &syntax.record, 0o644);
        }
        rec.neutral = syntax.eligible;
    }
    let out_dir = PathBuf::from(absolute(&prepared.cwd, &invocation.out_dir));
    let mut held = [false; Root::COUNT];
    let mut outputs = Vec::new();
    let mut dep_info_text = None;
    let mut produced = invocation.outputs();
    if let Some(name) = fresh_record(invocation, &out_dir, started) {
        produced.push((Emit::Metadata, name));
    }
    for name in collect_split_dwo_outputs(invocation, &out_dir) {
        produced.push((Emit::Metadata, name));
    }
    for (emit, name) in produced {
        let path = out_dir.join(&name);
        if emit == Emit::DepInfo {
            dep_info_text = Some(fs::read_to_string(&path).map_err(|error| io_at(&path)(error).to_string())?);
            continue;
        }
        let metadata = fs::metadata(&path).map_err(|error| io_at(&path)(error).to_string())?;
        let ws_alias = (!invocation.test)
            .then(|| {
                prepared
                    .roots
                    .get(Root::Ws)
                    .filter(|ws| store.ws_alias_allowed(ws, prepared.roots.get(Root::Target)))
                    .map(|ws| store.ws_alias_path(ws))
            })
            .flatten();
        let (digest, bytes) = store
            .ingest_relocating(&path, &prepared.roots, &mut held, ws_alias.as_deref())
            .map_err(|error| error.to_string())?;
        outputs.push(Output {
            name,
            digest,
            bytes,
            executable: metadata.permissions().mode() & 0o111 != 0,
        });
    }
    let dep_info_text = dep_info_text.ok_or("no dep-info")?;
    conclude(store, &rec, outputs, held, &dep_info_text, clock)
}

fn conclude(
    store: &Store,
    recording: &Recording,
    mut outputs: Vec<Output>,
    mut held: [bool; Root::COUNT],
    dep_info_text: &str,
    clock: Instant,
) -> Result<(String, Digest, Digest), String> {
    outputs.sort_by(|left, right| left.name.cmp(&right.name));
    if recording.hold_all {
        held = [true; Root::COUNT];
    }
    let machine = Machine::for_roots(store, &recording.roots);
    let facts = crate::neutral::Neutral::new(&machine, &recording.neutral);
    let manifest = derive::manifest(
        dep_info_text,
        &recording.roots,
        &recording.cwd,
        &held,
        recording.started_nanos,
        &facts,
    )?;
    let dep_info = derive::round_trip(&recording.roots, dep_info_text)?;
    let dep_info = store.put_blob(dep_info.as_bytes()).map_err(|error| error.to_string())?;
    let text = |bytes: &[u8]| -> Result<Vec<u8>, String> {
        let text = std::str::from_utf8(bytes).map_err(|_| "compiler output is not UTF-8")?;
        Ok(derive::round_trip(&recording.roots, text)?.into_bytes())
    };
    let action = Action {
        backend: recording.backend,
        fallback: recording.fallback.clone(),
        outputs,
        dep_info: Some(dep_info),
        stdout: text(&recording.stdout)?,
        stderr: text(&recording.stderr)?,
    };
    let manifest_digest = manifest.digest();
    let action_key = key::action_key(&recording.pre_key, &manifest_digest);
    store.write_action(&action_key, &action).map_err(|error| error.to_string())?;
    store
        .write_manifest(&recording.pre_key, &manifest)
        .map_err(|error| error.to_string())?;
    let pins: Vec<&str> = manifest.pins.iter().map(|(root, _)| root.name()).collect();
    let mut detail = format!("store={}ms", clock.elapsed().as_millis());
    if !pins.is_empty() {
        detail.push_str(&format!(" pinned={}", pins.join(",")));
    }
    let program = derive::program(&recording.relocatable, &manifest, &facts);
    let program_path = store.layout.program(&action_key);
    if !program_path.is_file() {
        let _ = store.write_atomic_checked(&program_path, format!("{}\n", program.hex()).as_bytes(), 0o644);
    }
    note_identities(store, &program, &action);
    if let Some((check_key, build_stem, build_out_dir)) = &recording.check_index {
        write_check_index(
            store,
            check_key,
            recording.pre_key,
            manifest_digest,
            action_key,
            build_stem,
            build_out_dir,
        );
    }
    Ok((detail, program, manifest_digest))
}

pub const DETACHED_RECORD_BYTES_MIN: u64 = 64 * 1024 * 1024;
pub const DETACHED_RECORD_HINT: &str = "nanorust-record";
pub const DETACHED_RECORD_SCHEMA: &str = "nanorust-detached-record-v2";
pub const DETACHED_RECORD_SCHEMA_V3: &str = "nanorust-detached-record-v3";
pub const DETACHED_OUTPUTS_MAX: usize = 64;
pub(crate) const ENV_RECORD_SPOOL: &str = "NANORUST_RECORD_SPOOL";
static SPOOL_SEQ: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);

pub(crate) struct SpoolHandle {
    root: PathBuf,
    stop: std::sync::Arc<std::sync::atomic::AtomicBool>,
    worker: Option<std::thread::JoinHandle<()>>,
}

impl SpoolHandle {
    pub(crate) fn dir(&self) -> &Path {
        &self.root
    }

    pub(crate) fn finish(mut self) {
        self.stop.store(true, std::sync::atomic::Ordering::Release);
        if let Some(worker) = self.worker.take() {
            let _ = worker.join();
        }
        let _ = fs::remove_dir_all(&self.root);
    }
}

impl Drop for SpoolHandle {
    fn drop(&mut self) {
        self.stop.store(true, std::sync::atomic::Ordering::Release);
        if let Some(worker) = self.worker.take() {
            let _ = worker.join();
        }
        let _ = fs::remove_dir_all(&self.root);
    }
}

pub(crate) fn start_spool_worker(store_root: &Path) -> Option<SpoolHandle> {
    if std::env::var("NANORUST_DETACHED_RECORD").is_ok_and(|v| v == "0") {
        return None;
    }
    let store = Store::open(store_root).ok()?;
    let root = store.layout.tmp().join(crate::store::temporary_name("spool"));
    let staging = root.join("staging");
    let ready = root.join("ready");
    if fs::create_dir_all(&staging).is_err() || fs::create_dir_all(&ready).is_err() {
        let _ = fs::remove_dir_all(&root);
        return None;
    }
    let stop = std::sync::Arc::new(std::sync::atomic::AtomicBool::new(false));
    let stop_worker = stop.clone();
    let ready_worker = ready;
    let worker = std::thread::spawn(move || {
        let drain_once = |store: &Store, ready_dir: &Path| -> usize {
            let Ok(entries) = fs::read_dir(ready_dir) else {
                return 0;
            };
            let mut jobs: Vec<PathBuf> = entries.filter_map(Result::ok).map(|e| e.path()).filter(|p| p.is_dir()).collect();
            if jobs.is_empty() {
                return 0;
            }
            jobs.sort();
            let count = jobs.len();
            for job in jobs {
                let _ = recorded_job_with_store(store, &job);
                let _ = fs::remove_dir_all(&job);
            }
            count
        };
        loop {
            let processed = drain_once(&store, &ready_worker);
            if processed > 0 {
                continue;
            }
            if stop_worker.load(std::sync::atomic::Ordering::Acquire) {
                let _ = drain_once(&store, &ready_worker);
                break;
            }
            std::thread::sleep(std::time::Duration::from_millis(2));
        }
    });
    Some(SpoolHandle {
        root,
        stop,
        worker: Some(worker),
    })
}

fn collect_split_dwo_outputs(invocation: &Invocation, out_dir: &Path) -> Vec<String> {
    if invocation.split_debuginfo.as_deref() != Some("unpacked") || invocation.os() != invocation::Os::Linux {
        return Vec::new();
    }
    let prefix = format!("{}.", invocation.stem());
    let Ok(entries) = fs::read_dir(out_dir) else {
        return Vec::new();
    };
    let mut found = Vec::new();
    for entry in entries.flatten() {
        let Ok(file_type) = entry.file_type() else {
            continue;
        };
        if !file_type.is_file() {
            continue;
        }
        let Ok(name) = entry.file_name().into_string() else {
            continue;
        };
        if name.starts_with(&prefix) && name.ends_with(".dwo") && plain_file_name(&name) {
            found.push(name);
        }
    }
    found.sort();
    found
}

fn detachable(invocation: &Invocation, prepared: &Prepared) -> bool {
    let setting = std::env::var("NANORUST_DETACHED_RECORD").unwrap_or_default();
    if invocation.is_build_script() || setting == "0" {
        return false;
    }
    if setting == "all" {
        return true;
    }
    let out_dir = PathBuf::from(absolute(&prepared.cwd, &invocation.out_dir));
    let mut bytes: u64 = invocation
        .outputs()
        .iter()
        .filter(|(emit, _)| *emit != Emit::DepInfo)
        .filter_map(|(_, name)| fs::metadata(out_dir.join(name)).ok())
        .map(|metadata| metadata.len())
        .sum();
    for name in collect_split_dwo_outputs(invocation, &out_dir) {
        if let Ok(metadata) = fs::metadata(out_dir.join(name)) {
            bytes = bytes.saturating_add(metadata.len());
        }
    }
    bytes >= DETACHED_RECORD_BYTES_MIN
}

fn plain_file_name(name: &str) -> bool {
    !name.is_empty() && name != "." && name != ".." && !name.contains('/') && !name.contains('\n')
}

fn flight_key(prepared: &Prepared) -> Digest {
    let ws = prepared.roots.get(Root::Ws);
    let sources: Vec<(String, u128)> = match nanorust_syntax::crate_table::Record::parse(&prepared.syntax) {
        Ok(record) => (0..record.file_count())
            .map(|at| {
                let (path, hash, _) = record.file(at);
                let relative = ws.and_then(|ws| path.strip_prefix(ws)).unwrap_or(path);
                (relative.to_string(), hash)
            })
            .collect(),
        Err(_) => Vec::new(),
    };
    nanorust::flight::lease_key(&prepared.pre_key, &sources)
}

fn remote_flight_key(prepared: &Prepared) -> Digest {
    let roots = prepared.roots.entries();
    let sources: Vec<(String, u128)> = match nanorust_syntax::crate_table::Record::parse(&prepared.syntax) {
        Ok(record) => (0..record.file_count())
            .map(|at| {
                let (path, hash, _) = record.file(at);
                let neutral = roots
                    .iter()
                    .filter_map(|(root, prefix)| path.strip_prefix(prefix.as_str()).map(|rest| (prefix.len(), root, rest)))
                    .max_by_key(|(length, _, _)| *length)
                    .map_or_else(|| path.to_string(), |(_, root, rest)| format!("{}{rest}", root.placeholder()));
                (neutral, hash)
            })
            .collect(),
        Err(_) => Vec::new(),
    };
    nanorust::flight::lease_key(&prepared.pre_key, &sources)
}

fn detach_record(
    store: &Store,
    invocation: &Invocation,
    prepared: &Prepared,
    compiled: &Compiled,
    started: SystemTime,
    lease: Option<&mut crate::lease::Lease>,
) -> Result<(), String> {
    let out_dir = PathBuf::from(absolute(&prepared.cwd, &invocation.out_dir));
    let same_device = {
        use std::os::unix::fs::MetadataExt;
        match (fs::metadata(store.layout.tmp()), fs::metadata(&out_dir)) {
            (Ok(a), Ok(b)) => a.dev() == b.dev(),
            _ => true,
        }
    };
    let staged = if same_device {
        store.layout.tmp().join(crate::store::temporary_name(DETACHED_RECORD_HINT))
    } else {
        out_dir.join(crate::store::temporary_name(DETACHED_RECORD_HINT))
    };
    let job = if fs::create_dir(&staged).is_ok() {
        staged
    } else {
        let fallback = out_dir.join(crate::store::temporary_name(DETACHED_RECORD_HINT));
        fs::create_dir(&fallback).map_err(|error| io_at(&fallback)(error).to_string())?;
        fallback
    };
    let written = (|| -> Result<(), String> {
        let recording = recording(invocation, prepared, compiled, started);
        let mut text = format!(
            "{DETACHED_RECORD_SCHEMA}\n{}\n{}\n{}\n{}\n{}\n{}\n{}\n",
            recording.cwd,
            recording.pre_key.hex(),
            recording.relocatable.hex(),
            u8::from(recording.hold_all),
            recording.backend.name(),
            recording.started_nanos,
            recording.fallback.as_deref().unwrap_or("").replace('\n', " "),
        );
        text.push_str(&format!("{}\n", u8::from(recording.fallback.is_some())));
        text.push_str(&format!("{}\n", recording.roots.entries().len()));
        for (root, path) in recording.roots.entries() {
            text.push_str(&format!("{} {path}\n", root.name()));
        }
        text.push_str(&format!("{}\n", recording.neutral.len()));
        for path in &recording.neutral {
            if path.contains('\n') {
                return Err(format!("source path {path:?}"));
            }
            text.push_str(&format!("{path}\n"));
        }
        match &recording.check_index {
            Some((check_key, build_stem, build_out_dir)) => {
                text.push_str(&format!("1\n{}\n{build_stem}\n{build_out_dir}\n", check_key.hex()));
            }
            None => text.push_str("0\n"),
        }
        let mut dep_info = false;
        let mut produced = invocation.outputs();
        if let Some(name) = fresh_record(invocation, &out_dir, started) {
            produced.push((Emit::Metadata, name));
        }
        for name in collect_split_dwo_outputs(invocation, &out_dir) {
            produced.push((Emit::Metadata, name));
        }
        for (emit, name) in produced {
            let path = out_dir.join(&name);
            if !plain_file_name(&name) {
                return Err(format!("output name {name:?}"));
            }
            if emit == Emit::DepInfo {
                fs::copy(&path, job.join("dep-info")).map_err(|error| io_at(&path)(error).to_string())?;
                dep_info = true;
                continue;
            }
            let pinned = job.join(format!("o-{name}"));
            if invocation.links() {
                crate::store::copy_file_fast(&path, &pinned).map_err(|error| io_at(&path)(error).to_string())?;
            } else if fs::hard_link(&path, &pinned).is_err() {
                crate::store::copy_file_fast(&path, &pinned).map_err(|error| io_at(&path)(error).to_string())?;
            }
            let metadata = fs::metadata(&pinned).map_err(|error| io_at(&pinned)(error).to_string())?;
            text.push_str(&format!(
                "{} {} {} {name}\n",
                u8::from(metadata.permissions().mode() & 0o111 != 0),
                metadata.len(),
                mtime_nanos(&metadata)
            ));
        }
        if !dep_info {
            return Err("no dep-info".to_string());
        }
        fs::write(job.join("stdout"), &recording.stdout).map_err(|error| error.to_string())?;
        fs::write(job.join("stderr"), &recording.stderr).map_err(|error| error.to_string())?;
        fs::write(job.join("job"), text).map_err(|error| error.to_string())?;
        let exe = std::env::current_exe().map_err(|error| error.to_string())?;
        let mut command = Command::new(exe);
        if let Some(lease) = &lease {
            lease.pass_to(&mut command);
        }
        crate::mirror::pass_lease(&mut command);
        command
            .arg("__record")
            .arg(&job)
            .env_remove("NANORUST_WRAPPER")
            .stdin(Stdio::null())
            .stdout(Stdio::null())
            .stderr(Stdio::null())
            .process_group(0)
            .spawn()
            .map(drop)
            .map_err(|error| error.to_string())
    })();
    if written.is_ok() {
        crate::mirror::lease_handed();
    }
    if written.is_ok()
        && let Some(lease) = lease
    {
        lease.handed_off();
    }
    if written.is_err() {
        let _ = fs::remove_dir_all(&job);
    }
    written
}

pub fn run_record(args: &[String]) -> i32 {
    let _lease = crate::lease::inherited();
    let _remote = crate::mirror::inherit_lease();
    let [job] = args else { return 2 };
    let job = PathBuf::from(job);
    let named = job
        .file_name()
        .and_then(|name| name.to_str())
        .is_some_and(|name| name.starts_with(&format!(".{DETACHED_RECORD_HINT}.")) && name.ends_with(".tmp"));
    if !named {
        return 2;
    }
    let code = match recorded_job(&job) {
        Ok(()) => 0,
        Err(_) => 1,
    };
    let _ = fs::remove_dir_all(&job);
    code
}

fn enqueue_spool_record(
    spool_dir: &Path,
    invocation: &Invocation,
    prepared: &Prepared,
    compiled: &Compiled,
    started: SystemTime,
) -> Result<(), String> {
    if invocation.is_build_script() || std::env::var("NANORUST_DETACHED_RECORD").is_ok_and(|v| v == "0") {
        return Err("spool disabled".to_string());
    }
    let out_dir = PathBuf::from(absolute(&prepared.cwd, &invocation.out_dir));
    let seq = SPOOL_SEQ.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    let id = format!(
        "{:08}-{}-{seq}",
        std::process::id(),
        crate::store::temporary_name(DETACHED_RECORD_HINT)
    );
    let staging = spool_dir.join("staging").join(&id);
    let ready = spool_dir.join("ready").join(&id);
    fs::create_dir(&staging).map_err(|error| io_at(&staging)(error).to_string())?;
    let written = (|| -> Result<(), String> {
        let recording = recording(invocation, prepared, compiled, started);
        let mut text = format!(
            "{DETACHED_RECORD_SCHEMA_V3}\n{}\n{}\n{}\n{}\n{}\n{}\n{}\n",
            recording.cwd,
            recording.pre_key.hex(),
            recording.relocatable.hex(),
            u8::from(recording.hold_all),
            recording.backend.name(),
            recording.started_nanos,
            recording.fallback.as_deref().unwrap_or("").replace('\n', " "),
        );
        text.push_str(&format!("{}\n", u8::from(recording.fallback.is_some())));
        text.push_str(&format!("{}\n", recording.roots.entries().len()));
        for (root, path) in recording.roots.entries() {
            text.push_str(&format!("{} {path}\n", root.name()));
        }
        text.push_str(&format!("{}\n", recording.neutral.len()));
        for path in &recording.neutral {
            if path.contains('\n') {
                return Err(format!("source path {path:?}"));
            }
            text.push_str(&format!("{path}\n"));
        }
        match &prepared.deferred_neutral {
            Some((root_file, edition_str, ws)) if !root_file.contains('\n') && !ws.contains('\n') => {
                text.push_str(&format!("1\n{root_file}\n{edition_str}\n{ws}\n"));
            }
            _ => text.push_str("0\n"),
        }
        match &recording.check_index {
            Some((check_key, build_stem, build_out_dir)) => {
                text.push_str(&format!("1\n{}\n{build_stem}\n{build_out_dir}\n", check_key.hex()));
            }
            None => text.push_str("0\n"),
        }
        let mut dep_info = false;
        let mut produced = invocation.outputs();
        if let Some(name) = fresh_record(invocation, &out_dir, started) {
            produced.push((Emit::Metadata, name));
        }
        for name in collect_split_dwo_outputs(invocation, &out_dir) {
            produced.push((Emit::Metadata, name));
        }
        for (emit, name) in produced {
            let path = out_dir.join(&name);
            if !plain_file_name(&name) {
                return Err(format!("output name {name:?}"));
            }
            if emit == Emit::DepInfo {
                fs::copy(&path, staging.join("dep-info")).map_err(|error| io_at(&path)(error).to_string())?;
                dep_info = true;
                continue;
            }
            let pinned = staging.join(format!("o-{name}"));
            if fs::hard_link(&path, &pinned).is_err() {
                crate::store::copy_file_fast(&path, &pinned).map_err(|error| io_at(&path)(error).to_string())?;
            }
            let metadata = fs::metadata(&pinned).map_err(|error| io_at(&pinned)(error).to_string())?;
            text.push_str(&format!(
                "{} {} {} {name}\n",
                u8::from(metadata.permissions().mode() & 0o111 != 0),
                metadata.len(),
                mtime_nanos(&metadata)
            ));
        }
        if !dep_info {
            return Err("no dep-info".to_string());
        }
        fs::write(staging.join("stdout"), &recording.stdout).map_err(|error| error.to_string())?;
        fs::write(staging.join("stderr"), &recording.stderr).map_err(|error| error.to_string())?;
        fs::write(staging.join("job"), text).map_err(|error| error.to_string())?;
        fs::rename(&staging, &ready).map_err(|error| io_at(&ready)(error).to_string())
    })();
    if written.is_err() {
        let _ = fs::remove_dir_all(&staging);
    }
    written
}

fn recorded_job(job: &Path) -> Result<(), String> {
    let config = Config::from_env();
    let root = config.store.ok_or("store disabled")?;
    let store = Store::open_existing(&root).map_err(|error| error.to_string())?;
    recorded_job_with_store(&store, job)
}

fn recorded_job_with_store(store: &Store, job: &Path) -> Result<(), String> {
    let clock = Instant::now();
    let text = fs::read_to_string(job.join("job")).map_err(|error| error.to_string())?;
    let mut lines = text.lines();
    let mut next = || lines.next().ok_or_else(|| "short job".to_string());
    let schema = next()?;
    let is_v3 = schema == DETACHED_RECORD_SCHEMA_V3;
    if !is_v3 && schema != DETACHED_RECORD_SCHEMA {
        return Err("job schema".to_string());
    }
    let cwd = next()?.to_string();
    let pre_key = Digest::from_hex(next()?).ok_or("pre-key")?;
    let relocatable = Digest::from_hex(next()?).ok_or("relocatable")?;
    let hold_all = next()? == "1";
    let backend = match next()? {
        "llvm" => Backend::Llvm,
        "nanorust" => Backend::Nanorust,
        _ => return Err("backend".to_string()),
    };
    let started_nanos: i128 = next()?.parse().map_err(|_| "started")?;
    let fallback_text = next()?.to_string();
    let fallback = (next()? == "1").then_some(fallback_text);
    let root_count: usize = next()?.parse().map_err(|_| "roots")?;
    let mut given = Vec::with_capacity(root_count);
    for _ in 0..root_count.min(Root::ALL.len()) {
        let (name, path) = next()?.split_once(' ').ok_or("root")?;
        given.push((Root::parse(name).ok_or("root name")?, path.to_string()));
    }
    let roots = Roots::new(&given).map_err(|error| format!("{error:?}"))?;
    let neutral_count: usize = next()?.parse().map_err(|_| "neutral sources")?;
    let mut neutral = std::collections::BTreeSet::new();
    for _ in 0..neutral_count.min(crate::neutral::SOURCES_MAX) {
        neutral.insert(next()?.to_string());
    }
    let deferred_neutral = if is_v3 && next()? == "1" {
        let root_file = next()?.to_string();
        let edition_str = next()?.to_string();
        let ws = next()?.to_string();
        Some((root_file, edition_str, ws))
    } else {
        None
    };
    let check_index = if next()? == "1" {
        let check_key = Digest::from_hex(next()?).ok_or("check-key")?;
        let build_stem = next()?.to_string();
        let build_out_dir = next()?.to_string();
        Some((check_key, build_stem, build_out_dir))
    } else {
        None
    };
    let mut pinned: Vec<(bool, u64, i128, String)> = Vec::new();
    for line in lines.by_ref() {
        let mut parts = line.splitn(4, ' ');
        let (Some(executable), Some(bytes), Some(mtime), Some(name)) = (parts.next(), parts.next(), parts.next(), parts.next()) else {
            return Err("output line".to_string());
        };
        if !plain_file_name(name) || pinned.len() >= DETACHED_OUTPUTS_MAX {
            return Err("output name".to_string());
        }
        pinned.push((
            executable == "1",
            bytes.parse().map_err(|_| "bytes")?,
            mtime.parse().map_err(|_| "mtime")?,
            name.to_string(),
        ));
    }
    if neutral.is_empty()
        && let Some((root_file, edition_str, ws)) = &deferred_neutral
    {
        let edition = nanorust_syntax::Edition::parse(edition_str).unwrap_or(nanorust_syntax::Edition::E2015);
        let syntax = crate::neutral::analyze(root_file, edition, ws);
        if !syntax.record.is_empty() {
            let _ = write_atomic(&store.layout.root.join("tables").join(pre_key.hex()), &syntax.record, 0o644);
        }
        neutral = syntax.eligible;
    }
    let mut held = [false; Root::COUNT];
    let mut outputs = Vec::with_capacity(pinned.len());
    for (executable, bytes, mtime, name) in pinned {
        let path = job.join(format!("o-{name}"));
        let metadata = fs::metadata(&path).map_err(|error| error.to_string())?;
        if metadata.len() != bytes || mtime_nanos(&metadata) != mtime {
            return Err(format!("{name} changed after the compile"));
        }
        let ws_alias = roots
            .get(Root::Ws)
            .filter(|ws| store.ws_alias_allowed(ws, roots.get(Root::Target)))
            .map(|ws| store.ws_alias_path(ws));
        let (digest, ingested) = store
            .ingest_relocating(&path, &roots, &mut held, ws_alias.as_deref())
            .map_err(|error| error.to_string())?;
        let after = fs::metadata(&path).map_err(|error| error.to_string())?;
        if ingested != bytes || after.len() != bytes || mtime_nanos(&after) != mtime {
            return Err(format!("{name} changed while it was stored"));
        }
        outputs.push(Output {
            name,
            digest,
            bytes,
            executable,
        });
    }
    let mut dep_info_text = fs::read_to_string(job.join("dep-info")).map_err(|error| error.to_string())?;
    if nanorust_sim_core::armed(nanorust_sim_core::Canary::DetachedRecordDropsInputs) {
        dep_info_text = dep_info_text
            .lines()
            .next()
            .and_then(|line| line.split_once(": "))
            .map(|(target, _)| {
                format!(
                    "{target}:
"
                )
            })
            .unwrap_or_default();
    }
    let recording = Recording {
        neutral,
        roots,
        cwd,
        pre_key,
        relocatable,
        check_index,
        hold_all,
        backend,
        fallback,
        stdout: fs::read(job.join("stdout")).map_err(|error| error.to_string())?,
        stderr: fs::read(job.join("stderr")).map_err(|error| error.to_string())?,
        started_nanos,
    };
    let (_, _, manifest) = conclude(store, &recording, outputs, held, &dep_info_text, clock)?;
    crate::mirror::spawn_push(&pre_key, &manifest);
    Ok(())
}

fn note_identities(store: &Store, program: &Digest, action: &Action) {
    for output in &action.outputs {
        let path = store.layout.identity(&output.digest);
        if path.is_file() {
            continue;
        }
        let identity = derive::output_identity(program, &output.name).hex();
        let _ = store.write_atomic_checked(&path, format!("{identity}\n").as_bytes(), 0o644);
    }
}

fn launch_through_store(invocation: &Invocation, prepared: &Prepared, program: &Digest) {
    if !invocation.is_build_script() || !invocation.links() || std::env::var("NANORUST_SCRIPTS").is_ok_and(|value| value == "0") {
        return;
    }
    let script = PathBuf::from(absolute(&prepared.cwd, &invocation.out_dir)).join(invocation.stem());
    if let Err(error) = crate::buildscript::install_launcher(&script, program) {
        eprintln!("nanorust: warning: cannot wrap build script {}: {error}", script.display());
    }
}

pub(crate) fn log_event_backend(
    config: &Config,
    store: Option<&Store>,
    event: &str,
    crate_name: &str,
    backend_name: &str,
    elapsed_ms: u128,
    detail: &str,
) {
    let detail = detail.replace('\n', " ");
    let line = format!("{event} {crate_name} {backend_name} {elapsed_ms} {detail}");
    if let Some(path) = &config.build_log {
        append_line(path, &line);
    }
    if let Some(store) = store {
        store.append_event(&line);
    }
    if config.debug {
        eprintln!("nanorust: debug: {line}");
    }
}

pub(crate) fn unit_id(invocation: &Invocation) -> Option<String> {
    invocation.codegen_option("metadata").filter(|value| !value.is_empty()).or_else(|| {
        let trimmed = invocation.extra_filename.trim_start_matches('-');
        (!trimmed.is_empty()).then(|| trimmed.to_string())
    })
}

fn log_event(
    config: &Config,
    store: Option<&Store>,
    event: &str,
    invocation: &Invocation,
    backend: Backend,
    elapsed_ms: u128,
    detail: &str,
) {
    if let Some(unit) = unit_id(invocation) {
        let tagged = if detail.is_empty() {
            format!("unit={unit}")
        } else {
            format!("{detail} unit={unit}")
        };
        log_event_backend(config, store, event, &invocation.crate_name, backend.name(), elapsed_ms, &tagged);
    } else {
        log_event_backend(config, store, event, &invocation.crate_name, backend.name(), elapsed_ms, detail);
    }
}

pub const HOST_OPT_LEVEL: &str = "2";

fn retry_llvm_crate(crate_name: &str) -> bool {
    std::env::var("NANORUST_RETRY_LLVM_CRATES")
        .ok()
        .is_some_and(|list| list.split(',').any(|name| name == crate_name))
}

fn host_speed(args: &[String]) -> Option<Vec<String>> {
    let crates = std::env::var("NANORUST_HOST_CRATES").ok()?;
    let invocation = invocation::parse(args).ok()?;
    let config = Config::from_env();
    let host_unit = invocation.is_build_script() || invocation.is_proc_macro();
    let listed = crates.split(',').any(|name| name == invocation.crate_name) || (host_unit && !config.host_units_llvm);
    if !listed || invocation.test || invocation.target.is_some() || (host_unit && config.host_units_llvm) || !invocation.generates_code() {
        return None;
    }
    let llvm_listed = config.llvm_crates.iter().any(|name| name == &invocation.crate_name || name == "*");
    if invocation.codegen_backend.is_some() || config.mode == policy::Mode::Llvm || llvm_listed || retry_llvm_crate(&invocation.crate_name)
    {
        return None;
    }
    let unoptimized = invocation.codegen_option("opt-level").is_none_or(|level| level == "0");
    let undebugged = invocation
        .codegen_option("debuginfo")
        .is_none_or(|level| matches!(level.as_str(), "0" | "none" | "false" | "no" | "n"));
    if !unoptimized || !undebugged {
        return None;
    }
    let mut rewritten = args.to_vec();
    rewritten.push("-C".to_string());
    rewritten.push(format!("opt-level={HOST_OPT_LEVEL}"));
    if invocation.codegen_option("lto").is_none() {
        rewritten.push("-C".to_string());
        rewritten.push("lto=off".to_string());
    }
    if invocation.codegen_option("debug-assertions").is_none() {
        rewritten.push("-C".to_string());
        rewritten.push("debug-assertions=on".to_string());
    }
    Some(rewritten)
}

fn disable_incremental_linker(invocation: &Invocation) -> bool {
    if std::env::var_os("NANORUST_LD_INCREMENTAL").is_some() {
        return false;
    }
    let optimized = invocation
        .codegen_option("opt-level")
        .is_some_and(|level| !level.is_empty() && level != "0");
    invocation.incremental.is_none() || invocation.is_build_script() || invocation.is_proc_macro() || optimized
}

pub const IR_ONLY_EXIT: i32 = 101;
pub const PIPELINE_RETRY_EXIT: i32 = 101;

fn ir_only_dependencies(invocation: &Invocation, compiled: &Compiled, backend_active: bool) -> bool {
    let ir_libraries = std::env::var("NANORUST_IR_LIBRARIES").is_ok_and(|value| value == "1");
    let lto_llvm = invocation.lto && invocation.links() && backend_active && compiled.backend == Backend::Llvm;
    if lto_llvm && ir_libraries && compiled.code == 0 {
        eprintln!(
            "nanorust: warning: {} links with LTO through LLVM, but its libraries hold nanorust IR only; the driver builds again with NANORUST_IR_LIBRARIES=0",
            invocation.crate_name
        );
        return true;
    }
    false
}

fn fallback_detail(invocation: &Invocation, compiled: &Compiled, backend_active: bool) -> String {
    let lto = invocation.lto && backend_active && compiled.backend == Backend::Llvm;
    match (&compiled.fallback, lto) {
        (Some(reason), true) => format!("lto fallback: {reason}"),
        (Some(reason), false) => format!("fallback: {reason}"),
        (None, true) => "lto fallback: built with LLVM".to_string(),
        (None, false) => String::new(),
    }
}

pub const UNIT_FIELD: char = '\u{1f}';
pub const UNIT_RECORD: char = '\u{1e}';

fn note_unit(rustc: &str, args: &[String]) {
    let Some(directory) = std::env::var_os("NANORUST_UNITS_DIR") else {
        return;
    };
    let Ok(invocation) = invocation::parse(args) else { return };
    let Some(cwd) = std::env::current_dir().ok().and_then(|path| path.to_str().map(str::to_string)) else {
        return;
    };
    let clean = |text: &str| !text.contains(UNIT_FIELD) && !text.contains(UNIT_RECORD);
    if !clean(&cwd) || !clean(rustc) || !args.iter().all(|arg| clean(arg)) {
        return;
    }
    let env: Vec<String> = std::env::vars()
        .filter(|(name, value)| !crate::direct::DROPPED.contains(&name.as_str()) && clean(name) && clean(value))
        .map(|(name, value)| format!("{name}={value}"))
        .collect();
    let out_dir = absolute(&cwd, &invocation.out_dir);
    let outputs: Vec<String> = invocation
        .outputs()
        .into_iter()
        .map(|(_, name)| format!("{out_dir}/{name}"))
        .collect();
    let mut argv = Vec::with_capacity(args.len() + 1);
    argv.push(rustc.to_string());
    argv.extend(args.iter().cloned());
    let sep = UNIT_FIELD.to_string();
    let outputs_joined = outputs.join(&sep);
    let text = format!(
        "{cwd}{UNIT_RECORD}{}{UNIT_RECORD}{}{UNIT_RECORD}{outputs_joined}",
        argv.join(&sep),
        env.join(&sep),
    );
    let key = nanorust::sha256::digest(outputs_joined.as_bytes()).hex();
    let dir = Path::new(&directory);
    let target = dir.join(&key[..32]);
    if fs::write(&target, text.as_bytes()).is_err() {
        let _ = fs::create_dir_all(dir);
        let _ = fs::write(&target, text.as_bytes());
    }
}

pub fn run(rustc: &str, args: &[String]) -> i32 {
    crate::driver::disable_thp();
    let host_args = host_speed(args);
    let args = host_args.as_deref().unwrap_or(args);
    note_unit(rustc, args);
    let invocation = match invocation::parse(args) {
        Ok(invocation) => invocation,
        Err(_) if args.iter().any(|arg| arg == "-vV") => return version_with_backend(rustc, args),
        Err(_) => return exec_plain(rustc, args),
    };
    let config = Config::from_env();
    let clock = Instant::now();
    let started = SystemTime::now();
    let toolchain = toolchain::identify(&config.home, Path::new(rustc));
    let nightly = toolchain.as_ref().is_ok_and(|tc| crate::config::is_nightly_rustc(&tc.version));
    let backend_matches = match (&config.backend_commit, &toolchain) {
        (Some(commit), Ok(toolchain)) => nightly && crate::config::commit_of(&toolchain.version) == Some(commit.as_str()),
        (Some(_), Err(_)) => false,
        (None, Ok(_)) => nightly,
        (None, Err(_)) => true,
    };
    let user_backend = invocation.codegen_backend.is_some();
    let choice = if user_backend {
        Choice::Llvm(LlvmReason::Requested)
    } else {
        policy::choose(
            &invocation,
            config.mode,
            config.backend.as_ref().is_some_and(|path| path.is_file()) && backend_matches,
            &config.llvm_crates,
            config.host_units_llvm,
        )
    };
    let backend = config.backend.as_deref();
    let backend_active =
        !user_backend && config.mode == policy::Mode::Auto && config.backend.as_ref().is_some_and(|path| path.is_file()) && backend_matches;
    let strip_lto = backend_active && (invocation.lto || invocation.bitcode_only);
    let pipelined = std::env::var("NANORUST_PIPELINE").map_or(true, |value| value != "0");
    let frontend = if choice == Choice::Nanorust {
        frontend_flags(&invocation)
    } else if matches!(choice, Choice::Llvm(LlvmReason::Requested | LlvmReason::NoBackend))
        && crate::config::env_flag("NANORUST_LLVM_LINKER")
    {
        linker_flags(&invocation)
    } else {
        Vec::new()
    };
    let llvm_args = if strip_lto { invocation::without_lto(args) } else { args.to_vec() };
    let cwd = std::env::current_dir().ok().and_then(|path| path.to_str().map(str::to_string));
    let store = config.store.as_deref().and_then(|root| match Store::open(root) {
        Ok(store) => Some(store),
        Err(error) => {
            if config.debug {
                eprintln!("nanorust: debug: store unavailable: {error}");
            }
            None
        }
    });
    wait_native(args);
    let prepared = match (&store, &toolchain, &cwd) {
        (Some(store), Ok(toolchain), Some(cwd)) => prepare(
            store,
            &invocation,
            toolchain,
            &Plan {
                choice: &choice,
                backend,
                strip_lto,
                frontend: &frontend,
            },
            cwd,
        ),
        (None, _, _) => Err("store disabled".to_string()),
        (_, Err(error), _) => Err(error.to_string()),
        (_, _, None) => Err("working directory is not UTF-8".to_string()),
    };
    let mut extra: Vec<String> = frontend.clone();
    if let Ok(prepared) = &prepared {
        append_ws_remaps(
            &mut extra,
            prepared.roots.get(Root::Ws),
            &prepared.cwd,
            prepared.roots.get(Root::Target),
            nightly,
        );
        if nightly && !invocation.args.iter().any(|arg| arg.contains("binary-dep-depinfo")) {
            extra.push("-Zbinary-dep-depinfo".to_string());
        }
        if let Some(store) = store.as_ref()
            && std::env::var_os("NANORUST_STORE").is_none()
        {
            unsafe { std::env::set_var("NANORUST_STORE", &store.layout.root) };
        }
        if invocation.incremental.is_none()
            && let Some(target) = prepared.roots.get(Root::Target)
        {
            let directory = Path::new(target).join(MONO_DIRECTORY);
            if fs::create_dir_all(&directory).is_ok() {
                unsafe { std::env::set_var("NANORUST_MONO_DIR", &directory) };
            }
        }
    }
    let cold_export = config.cold_front || config.trace_rustc;
    let records_requested = std::env::var("NANORUST_RECORDS").is_ok_and(|value| !value.is_empty() && value != "0");
    let incremental_disabled = std::env::var("CARGO_INCREMENTAL").is_ok_and(|value| value == "0");
    let unoptimized = invocation
        .codegen_option("opt-level")
        .is_none_or(|level| level.is_empty() || level == "0");
    let eligible_export = !invocation.is_build_script() && !invocation.is_proc_macro() && (unoptimized || cold_export);
    let workspace_export = invocation.incremental.is_some() && !incremental_disabled;
    let export_on = crate::fastpath::enabled()
        && std::env::var_os("NANORUST_EXPORT").is_none()
        && eligible_export
        && (records_requested || workspace_export || cold_export);
    if export_on {
        let export_target_dir = prepared
            .as_ref()
            .ok()
            .and_then(|p| p.roots.get(Root::Target).map(str::to_string))
            .or_else(|| {
                let base_cwd = cwd.as_deref().unwrap_or(".");
                if !invocation.out_dir.is_empty() {
                    let out_dir = absolute(base_cwd, &invocation.out_dir);
                    if let Some(found) = find_upwards(Path::new(&out_dir), "CACHEDIR.TAG")
                        && let Some(text) = found.to_str()
                    {
                        return Some(nanorust::roots::plain(text));
                    }
                }
                std::env::var("CARGO_TARGET_DIR")
                    .ok()
                    .filter(|v| !v.is_empty())
                    .map(|dir| nanorust::roots::plain(&absolute(base_cwd, &dir)))
            });
        if let Some(target) = export_target_dir.as_deref() {
            let directory = crate::fastpath::export_directory(target);
            if fs::create_dir_all(&directory).is_ok() {
                unsafe {
                    std::env::set_var("NANORUST_EXPORT", &directory);
                    if std::env::var_os("NANORUST_EXPORT_EXTERN").is_none() {
                        std::env::set_var("NANORUST_EXPORT_EXTERN", "missing");
                    }
                    if std::env::var_os("NANORUST_EXPORT_SHARDS").is_none() {
                        std::env::set_var("NANORUST_EXPORT_SHARDS", "0");
                    }
                }
            }
        }
    }
    let store_ref = store.as_ref();
    let backend_argument = if choice == Choice::Nanorust {
        backend.map(|path| toolchain::backend_argument(store_ref, toolchain.as_ref().ok(), path))
    } else {
        None
    };
    let fallback_memo = match (&choice, store_ref, backend) {
        (Choice::Nanorust, Some(store), Some(path)) => store.file_digest(path).ok().map(|digest| {
            let args = match &prepared {
                Ok(prepared) => prepared.args.clone(),
                Err(_) => key::key_args(&invocation.args),
            };
            store.layout.fallback(&key::fallback_key(&digest, &invocation.crate_name, &args))
        }),
        _ => None,
    };
    let remembered = fallback_memo
        .as_ref()
        .and_then(|path| fs::read_to_string(path).ok())
        .map(|text| text.trim().to_string())
        .filter(|reason| !reason.is_empty())
        .or_else(|| retry_llvm_crate(&invocation.crate_name).then(|| "failed nanorust in earlier pass".to_string()));
    let remember_reason = |reason: &str| {
        if remembered.is_none()
            && let Some(path) = &fallback_memo
        {
            let _ = write_atomic(path, format!("{reason}\n").as_bytes(), 0o644);
        }
    };
    let remember = |compiled: &Compiled| {
        if let Some(reason) = &compiled.fallback {
            remember_reason(reason);
        }
    };
    match (&prepared, store_ref) {
        (Ok(prepared), Some(store)) => {
            let mirror = crate::mirror::from_env(&config.home);
            let mut found = lookup(store, prepared);
            let mut remote_hit = false;
            if found.is_none()
                && let Some(mirror) = &mirror
                && mirror.pull_manifests(store, &prepared.pre_key).is_ok_and(|pulled| pulled > 0)
            {
                found = lookup(store, prepared);
                remote_hit = found.is_some();
            }
            let mut waited_ms = None;
            let mut lease = None;
            let mut remote_scope = None;
            let mut flight_detail = String::new();
            if found.is_none() && !should_try_cold_front(&config, &invocation) {
                let mut local_waited = 0;
                match crate::lease::single_flight(store, &flight_key(prepared), || lookup(store, prepared)) {
                    crate::lease::Flown::Coalesced {
                        found: hit,
                        waited_ms: waited,
                    } => {
                        found = Some(hit);
                        waited_ms = Some(waited);
                    }
                    crate::lease::Flown::Compile {
                        lease: held,
                        waited_ms: waited,
                    } => {
                        lease = held;
                        local_waited = waited;
                        if waited > 0 {
                            flight_detail = format!(" waited={waited}ms");
                        }
                    }
                }
                if found.is_none()
                    && let Some(mirror) = &mirror
                {
                    let fresh = local_waited == 0;
                    let pulled = || {
                        let _ = mirror.pull_manifests(store, &prepared.pre_key);
                        lookup(store, prepared)
                    };
                    match crate::mirror::remote_flight(mirror, &prepared.pre_key, &remote_flight_key(prepared), fresh, pulled) {
                        crate::mirror::Met::Coalesced {
                            found: hit,
                            waited_ms: waited,
                        } => {
                            found = Some(hit);
                            waited_ms = Some(local_waited + waited);
                            remote_hit = true;
                        }
                        crate::mirror::Met::Compile { scope, waited_ms: waited } => {
                            remote_scope = scope;
                            if waited > 0 {
                                flight_detail = format!(" waited={}ms remote-waited={waited}ms", local_waited + waited);
                            }
                        }
                    }
                }
            }
            if let Some((action_key, action, program, manifest_digest)) = found {
                if let Some(mirror) = &mirror {
                    let mut blobs: Vec<Digest> = action.outputs.iter().map(|output| output.digest).collect();
                    blobs.extend(action.dep_info);
                    if let Err(error) = mirror.pull_blobs(store, &prepared.pre_key, &blobs)
                        && config.debug
                    {
                        eprintln!("nanorust: debug: {}: {error}", invocation.crate_name);
                    }
                }
                match restore(store, &invocation, prepared, &action) {
                    Ok((stdout, stderr)) => {
                        store.touch_action(&action_key);
                        if check_index_eligible(&invocation)
                            && let Some(check_key) = prepared.check_key
                        {
                            let out_dir = absolute(&prepared.cwd, &invocation.out_dir);
                            write_check_index(
                                store,
                                &check_key,
                                prepared.pre_key,
                                manifest_digest,
                                action_key,
                                &invocation.stem(),
                                &prepared.roots.normalize(&out_dir),
                            );
                        }
                        if !prepared.syntax.is_empty() {
                            let _ = write_atomic(&syntax_table_path(store, prepared), &prepared.syntax, 0o644);
                        }
                        if choice == Choice::Nanorust
                            && let Some(inc) = invocation.incremental.as_deref()
                            && let Some(backend_path) = backend
                            && let Ok(backend_digest) = store.file_digest(backend_path)
                        {
                            let identity = crate::incremental::Identity {
                                toolchain: toolchain.as_ref().map_or("", |t| t.version.as_str()),
                                backend: &backend_digest,
                                frontend: &frontend,
                                args: &prepared.args,
                            };
                            crate::incremental::write_seed_key_if_present(store, &identity, &invocation.crate_name, inc, &prepared.cwd);
                        }
                        if let Some(reason) = &action.fallback {
                            eprintln!("{}", policy::warning_line(&invocation.crate_name, reason));
                        }
                        launch_through_store(&invocation, prepared, &program);
                        emit(&stdout, &stderr);
                        let mut detail = action
                            .fallback
                            .as_deref()
                            .map(|reason| format!("{}fallback: {reason}", if invocation.lto { "lto " } else { "" }))
                            .unwrap_or_default();
                        if let Some(waited) = waited_ms {
                            detail = format!("waited={waited}ms {detail}");
                        }
                        if remote_hit {
                            detail = format!("remote {detail}");
                        }
                        log_event(
                            &config,
                            Some(store),
                            if waited_ms.is_some() { "coalesced" } else { "hit" },
                            &invocation,
                            action.backend,
                            clock.elapsed().as_millis(),
                            &detail,
                        );
                        return 0;
                    }
                    Err(reason) => {
                        log_event(&config, Some(store), "restore-failed", &invocation, action.backend, 0, &reason);
                    }
                }
            }
            if invocation.emits.contains(&Emit::Metadata)
                && !invocation.generates_code()
                && let Some(check_key) = prepared.check_key
                && let Ok((backend, stdout, stderr)) = restore_check_reuse(store, &invocation, prepared, &check_key)
            {
                emit(&stdout, &stderr);
                log_event(
                    &config,
                    Some(store),
                    "hit",
                    &invocation,
                    backend,
                    clock.elapsed().as_millis(),
                    "check-reuse",
                );
                return 0;
            }
            let tables = syntax_table_path(store, prepared);
            let previous_table = fs::read(&tables).ok().filter(|_| !prepared.syntax.is_empty());
            let edit = previous_table
                .as_ref()
                .and_then(|previous| crate::neutral::classify(previous, &prepared.syntax));
            let edit_detail = edit.as_ref().map(|class| format!(" edit={}", class.name())).unwrap_or_default() + &flight_detail;
            let lineage = crate::incremental::begin(
                store,
                choice == Choice::Nanorust,
                toolchain.as_ref().map_or("", |toolchain| toolchain.version.as_str()),
                backend,
                &frontend,
                &prepared.args,
                &invocation.crate_name,
                invocation.incremental.as_deref(),
                &prepared.cwd,
            );
            let ws_alias = (!invocation.test)
                .then(|| {
                    prepared
                        .roots
                        .get(Root::Ws)
                        .filter(|ws| store.ws_alias_allowed(ws, prepared.roots.get(Root::Target)))
                        .and_then(|ws| store.ensure_ws_alias(ws).ok().map(|alias| (ws.to_string(), alias)))
                })
                .flatten();
            let mut extra_env: Vec<(&str, String)> = Vec::new();
            if disable_incremental_linker(&invocation) {
                extra_env.push(("NANORUST_LD_INCREMENTAL", "0".to_string()));
            }
            if !crate::fnstore::identities_supported(invocation.target.as_deref()) {
                extra_env.push((crate::fnstore::ENV_IDENTITIES, "0".to_string()));
            }
            if lease.is_some() || remote_scope.is_some() {
                extra_env.push((crate::lease::ENV_LEASE_HELD, "1".to_string()));
            }
            let mut compile_extra = extra.clone();
            if let Some((ws, alias)) = &ws_alias {
                compile_extra.push(format!("--remap-path-prefix={alias}={REMAPPED_WS}"));
                for name in ["CARGO_MANIFEST_DIR", "CARGO_MANIFEST_PATH"] {
                    if let Ok(value) = std::env::var(name)
                        && under(&value, ws)
                    {
                        extra_env.push((name, format!("{alias}{}", &value[ws.len()..])));
                    }
                }
            }
            if should_try_cold_front(&config, &invocation) {
                match try_cold_front(&config, &invocation, args, &prepared.cwd, rustc) {
                    ColdFrontOutcome::Compiled {
                        elapsed_ms,
                        bodies,
                        lowered,
                        monomorphized,
                        stderr,
                    } => {
                        if !prepared.syntax.is_empty() {
                            let _ = write_atomic(&tables, &prepared.syntax, 0o644);
                        }
                        let cold_compiled = Compiled {
                            code: 0,
                            stdout: Vec::new(),
                            stderr,
                            backend: Backend::Nanorust,
                            fallback: None,
                        };
                        let recorded = record(store, &invocation, prepared, &cold_compiled, started);
                        if let Ok((_, program, manifest)) = &recorded {
                            launch_through_store(&invocation, prepared, program);
                            crate::mirror::spawn_push(&prepared.pre_key, manifest);
                        }
                        match recorded {
                            Ok((store_detail, _, _)) => {
                                let detail = format!(
                                    "{store_detail} cold-front bodies={bodies} lowered={lowered} mono={monomorphized}{edit_detail}"
                                );
                                log_event_backend(
                                    &config,
                                    Some(store),
                                    "miss",
                                    &invocation.crate_name,
                                    "cold-front",
                                    elapsed_ms,
                                    &detail,
                                );
                            }
                            Err(reason) => {
                                let detail =
                                    format!("{reason} cold-front bodies={bodies} lowered={lowered} mono={monomorphized}{edit_detail}");
                                log_event_backend(
                                    &config,
                                    Some(store),
                                    "unstored",
                                    &invocation.crate_name,
                                    "cold-front",
                                    elapsed_ms,
                                    &detail,
                                );
                            }
                        }
                        return 0;
                    }
                    ColdFrontOutcome::Skipped {
                        crate_name,
                        source,
                        reason,
                    } => {
                        enforce_rustc_policy(&config, &crate_name, &source, &reason);
                    }
                }
            }
            let rewrite = ws_alias.as_ref().map(|(ws, alias)| (alias.as_str(), ws.as_str()));
            let compiled = compile(
                &CompileSpec {
                    rustc,
                    args,
                    llvm_args: &llvm_args,
                    extra: &compile_extra,
                    env: &extra_env,
                    rewrite,
                    invocation: &invocation,
                    cwd: &prepared.cwd,
                    no_rustc: config.no_rustc,
                },
                &choice,
                backend_argument.as_deref(),
                remembered.as_deref(),
                pipelined,
                &remember_reason,
            );
            if compiled.code == 0
                && let Some((ws, alias)) = &ws_alias
            {
                let out_dir = PathBuf::from(absolute(&prepared.cwd, &invocation.out_dir));
                for (emit, name) in invocation.outputs() {
                    if emit == Emit::DepInfo {
                        let dep_path = out_dir.join(&name);
                        if let Ok(text) = fs::read_to_string(&dep_path)
                            && text.contains(alias.as_str())
                        {
                            let cleaned = text.replace(alias.as_str(), ws.as_str());
                            let _ = write_atomic(&dep_path, cleaned.as_bytes(), 0o644);
                        }
                    }
                }
            }
            remember(&compiled);
            let elapsed = clock.elapsed().as_millis();
            if let Some(lineage) = &lineage
                && compiled.code == 0
                && compiled.backend == Backend::Nanorust
            {
                crate::incremental::finish(lineage, elapsed);
            }
            let fallback = fallback_detail(&invocation, &compiled, backend_active);
            if ir_only_dependencies(&invocation, &compiled, backend_active) {
                log_event(&config, Some(store), "failed", &invocation, compiled.backend, elapsed, &fallback);
                return IR_ONLY_EXIT;
            }
            if compiled.code != 0 {
                log_event(&config, Some(store), "failed", &invocation, compiled.backend, elapsed, &fallback);
                return compiled.code;
            }
            if !prepared.syntax.is_empty() {
                let _ = write_atomic(&tables, &prepared.syntax, 0o644);
            }
            if let Some(spool_dir) = std::env::var_os(ENV_RECORD_SPOOL).filter(|v| !v.is_empty()).map(PathBuf::from)
                && enqueue_spool_record(&spool_dir, &invocation, prepared, &compiled, started).is_ok()
            {
                log_event(
                    &config,
                    Some(store),
                    "miss",
                    &invocation,
                    compiled.backend,
                    elapsed,
                    &format!("store=spooled{edit_detail} {fallback}"),
                );
                return 0;
            }
            if detachable(&invocation, prepared) && detach_record(store, &invocation, prepared, &compiled, started, lease.as_mut()).is_ok()
            {
                log_event(
                    &config,
                    Some(store),
                    "miss",
                    &invocation,
                    compiled.backend,
                    elapsed,
                    &format!("store=detached{edit_detail} {fallback}"),
                );
                return 0;
            }
            let recorded = record(store, &invocation, prepared, &compiled, started);
            if let Ok((_, program, manifest)) = &recorded {
                launch_through_store(&invocation, prepared, program);
                crate::mirror::spawn_push(&prepared.pre_key, manifest);
            }
            match recorded {
                Ok((detail, _, _)) => log_event(
                    &config,
                    Some(store),
                    "miss",
                    &invocation,
                    compiled.backend,
                    elapsed,
                    &format!("{detail}{edit_detail} {fallback}"),
                ),
                Err(reason) => log_event(
                    &config,
                    Some(store),
                    "unstored",
                    &invocation,
                    compiled.backend,
                    elapsed,
                    &format!("{reason} {fallback}"),
                ),
            }
            0
        }
        (Err(reason), _) => {
            let cold_cwd = cwd.as_deref().unwrap_or(".");
            if should_try_cold_front(&config, &invocation) {
                match try_cold_front(&config, &invocation, args, cold_cwd, rustc) {
                    ColdFrontOutcome::Compiled {
                        elapsed_ms,
                        bodies,
                        lowered,
                        monomorphized,
                        ..
                    } => {
                        let detail = format!("cold-front bodies={bodies} lowered={lowered} mono={monomorphized} {reason}");
                        log_event_backend(
                            &config,
                            store_ref,
                            "uncacheable",
                            &invocation.crate_name,
                            "cold-front",
                            elapsed_ms,
                            &detail,
                        );
                        return 0;
                    }
                    ColdFrontOutcome::Skipped {
                        crate_name,
                        source,
                        reason: skip_reason,
                    } => {
                        enforce_rustc_policy(&config, &crate_name, &source, &skip_reason);
                    }
                }
            }
            let mut extra_env: Vec<(&str, String)> = Vec::new();
            if disable_incremental_linker(&invocation) {
                extra_env.push(("NANORUST_LD_INCREMENTAL", "0".to_string()));
            }
            if !crate::fnstore::identities_supported(invocation.target.as_deref()) {
                extra_env.push((crate::fnstore::ENV_IDENTITIES, "0".to_string()));
            }
            let compiled = compile(
                &CompileSpec {
                    rustc,
                    args,
                    llvm_args: &llvm_args,
                    extra: &extra,
                    env: &extra_env,
                    rewrite: None,
                    invocation: &invocation,
                    cwd: cold_cwd,
                    no_rustc: config.no_rustc,
                },
                &choice,
                backend_argument.as_deref(),
                remembered.as_deref(),
                pipelined,
                &remember_reason,
            );
            remember(&compiled);
            let elapsed = clock.elapsed().as_millis();
            let event = if compiled.code == 0 { "uncacheable" } else { "failed" };
            let fallback = format!(" {}", fallback_detail(&invocation, &compiled, backend_active));
            if ir_only_dependencies(&invocation, &compiled, backend_active) {
                log_event(&config, store_ref, "failed", &invocation, compiled.backend, elapsed, &fallback);
                return IR_ONLY_EXIT;
            }
            log_event(
                &config,
                store_ref,
                event,
                &invocation,
                compiled.backend,
                elapsed,
                &format!("{reason}{fallback}"),
            );
            compiled.code
        }
        (Ok(_), None) => unreachable!("prepared without a store"),
    }
}

pub(crate) enum ColdFrontOutcome {
    Compiled {
        elapsed_ms: u128,
        bodies: usize,
        lowered: usize,
        monomorphized: usize,
        stderr: Vec<u8>,
    },
    Skipped {
        crate_name: String,
        source: String,
        reason: String,
    },
}

fn is_cold_front_opt_disallowed(invocation: &Invocation) -> bool {
    invocation
        .codegen_option("opt-level")
        .is_some_and(|level| matches!(level.as_str(), "1" | "2" | "3" | "s" | "z"))
}

fn is_cold_front_eligible(invocation: &Invocation) -> bool {
    if !cfg!(target_os = "linux") {
        return false;
    }
    if invocation.test
        || invocation.is_build_script()
        || invocation.is_proc_macro()
        || invocation.target.is_some()
        || is_cold_front_opt_disallowed(invocation)
        || invocation.source.is_empty()
        || !invocation.source.ends_with(".rs")
    {
        return false;
    }
    let has_bin = invocation.crate_types.is_empty() || invocation.crate_types.contains(&CrateType::Bin);
    let has_lib = invocation
        .crate_types
        .iter()
        .any(|ct| matches!(ct, CrateType::Lib | CrateType::Rlib));
    let all_supported = invocation
        .crate_types
        .iter()
        .all(|ct| matches!(ct, CrateType::Bin | CrateType::Lib | CrateType::Rlib));
    all_supported && !(has_bin && has_lib)
}

fn cold_front_explicitly_disabled() -> bool {
    std::env::var("NANORUST_COLD_FRONT").is_ok_and(|value| {
        let trimmed = value.trim();
        trimmed == "0" || trimmed.eq_ignore_ascii_case("false") || trimmed.eq_ignore_ascii_case("off")
    })
}

pub(crate) fn is_default_cold_front_eligible(invocation: &Invocation) -> bool {
    if !is_cold_front_eligible(invocation) || invocation.externs.len() >= SMALL_CRATE_EXTERNS_MAX {
        return false;
    }
    let is_bin = invocation.crate_types.is_empty() || invocation.crate_types.contains(&CrateType::Bin);
    if is_bin {
        return true;
    }
    !invocation.emits.contains(&Emit::Metadata)
}

pub(crate) struct DirectRustcExtra {
    pub extra: Vec<String>,
    pub extra_env: Vec<(&'static str, String)>,
    pub backend: Backend,
    pub strip_lto: bool,
}

pub(crate) fn direct_rustc_extra(
    config: &Config,
    toolchain: &Toolchain,
    invocation: &Invocation,
    backend_argument: Option<&str>,
) -> Option<DirectRustcExtra> {
    if WORKSPACE_WRAPPER.get().is_some()
        || invocation.codegen_backend.is_some()
        || std::env::var("NANORUST_HOST_CRATES").is_ok_and(|v| !v.is_empty())
        || std::env::var("NANORUST_NATIVE_PENDING").is_ok_and(|v| v == "1")
        || retry_llvm_crate(&invocation.crate_name)
    {
        return None;
    }
    let nightly = crate::config::is_nightly_rustc(&toolchain.version);
    let backend_matches = match &config.backend_commit {
        Some(commit) => nightly && crate::config::commit_of(&toolchain.version) == Some(commit.as_str()),
        None => nightly,
    };
    let backend_ok = config.backend.as_ref().is_some_and(|path| path.is_file()) && backend_matches;
    let choice = policy::choose(invocation, config.mode, backend_ok, &config.llvm_crates, config.host_units_llvm);
    let backend_active = config.mode == policy::Mode::Auto && backend_ok;
    let strip_lto = backend_active && (invocation.lto || invocation.bitcode_only);
    let mut extra = if choice == Choice::Nanorust {
        frontend_flags(invocation)
    } else if matches!(choice, Choice::Llvm(LlvmReason::Requested | LlvmReason::NoBackend))
        && crate::config::env_flag("NANORUST_LLVM_LINKER")
    {
        linker_flags(invocation)
    } else {
        Vec::new()
    };
    let backend_kind = if choice == Choice::Nanorust {
        let arg = backend_argument?;
        extra.push(format!("-Zcodegen-backend={arg}"));
        Backend::Nanorust
    } else {
        Backend::Llvm
    };
    let mut extra_env: Vec<(&'static str, String)> = Vec::new();
    if disable_incremental_linker(invocation) {
        extra_env.push(("NANORUST_LD_INCREMENTAL", "0".to_string()));
    }
    if !crate::fnstore::identities_supported(invocation.target.as_deref()) {
        extra_env.push((crate::fnstore::ENV_IDENTITIES, "0".to_string()));
    }
    if !crate::driver::thp_allowed() && std::env::var_os("MIMALLOC_ALLOW_THP").is_none() {
        extra_env.push(("MIMALLOC_ALLOW_THP", "0".to_string()));
    }
    if let Some(sysroot) = sysroot_records() {
        extra_env.push(("NANORUST_RECORDS_SYSROOT", sysroot.to_string_lossy().into_owned()));
    }
    Some(DirectRustcExtra {
        extra,
        extra_env,
        backend: backend_kind,
        strip_lto,
    })
}

pub(crate) fn is_source_failure(raw: Option<i32>, stderr: &[u8]) -> bool {
    matches!(classify_backend_failure(raw, &String::from_utf8_lossy(stderr)), Failure::Source)
}

pub(crate) fn should_try_cold_front(config: &Config, invocation: &Invocation) -> bool {
    if config.no_rustc || config.trace_rustc {
        return true;
    }
    if cold_front_explicitly_disabled() {
        return false;
    }
    if config.mode == policy::Mode::Llvm {
        return false;
    }
    if config.llvm_crates.iter().any(|name| name == "*" || name == &invocation.crate_name) {
        return false;
    }
    if config.cold_front {
        return is_cold_front_eligible(invocation);
    }
    is_default_cold_front_eligible(invocation)
}

pub(crate) fn enforce_rustc_policy(config: &Config, crate_name: &str, source: &str, reason: &str) {
    if config.trace_rustc {
        eprintln!("nanorust: trace-rustc crate={crate_name} src={source} reason={reason}");
    }
    if config.no_rustc {
        panic!("NANORUST_NO_RUSTC: refused to spawn rustc for crate '{crate_name}' ({source}): {reason}");
    }
}

fn cold_host_cfg() -> Vec<(String, Option<String>)> {
    let mut cfgs = vec![
        ("unix".to_string(), None),
        ("debug_assertions".to_string(), None),
        ("overflow_checks".to_string(), None),
        ("target_os".to_string(), Some(std::env::consts::OS.to_string())),
        ("target_family".to_string(), Some(std::env::consts::FAMILY.to_string())),
        ("target_arch".to_string(), Some(std::env::consts::ARCH.to_string())),
        ("target_env".to_string(), Some("gnu".to_string())),
        ("target_endian".to_string(), Some("little".to_string())),
        ("target_pointer_width".to_string(), Some("64".to_string())),
        ("target_vendor".to_string(), Some("unknown".to_string())),
        ("target_abi".to_string(), Some(String::new())),
        ("panic".to_string(), Some("unwind".to_string())),
    ];
    for width in ["8", "16", "32", "64", "ptr"] {
        cfgs.push(("target_has_atomic".to_string(), Some(width.to_string())));
        cfgs.push(("target_has_atomic_load_store".to_string(), Some(width.to_string())));
        cfgs.push(("target_has_atomic_equal_alignment".to_string(), Some(width.to_string())));
    }
    if std::env::consts::ARCH == "x86_64" {
        cfgs.push(("target_feature".to_string(), Some("fxsr".to_string())));
        cfgs.push(("target_feature".to_string(), Some("sse".to_string())));
        cfgs.push(("target_feature".to_string(), Some("sse2".to_string())));
    } else if std::env::consts::ARCH == "aarch64" {
        cfgs.push(("target_feature".to_string(), Some("neon".to_string())));
    }
    cfgs
}

fn parse_cold_cfgs(args: &[String]) -> Vec<(String, Option<String>)> {
    let mut cfgs = cold_host_cfg();
    let mut index = 0usize;
    while index < args.len() {
        let cg = if args[index] == "-C" {
            args.get(index + 1).map(String::as_str)
        } else {
            args[index].strip_prefix("-C")
        };
        if let Some(opt) = cg {
            if matches!(opt, "debug-assertions=off" | "debug-assertions=no" | "debug-assertions=n") {
                cfgs.retain(|(k, _)| k != "debug_assertions");
            } else if matches!(opt, "overflow-checks=off" | "overflow-checks=no" | "overflow-checks=n") {
                cfgs.retain(|(k, _)| k != "overflow_checks");
            } else if opt == "panic=abort" {
                cfgs.retain(|(k, _)| k != "panic");
                cfgs.push(("panic".to_string(), Some("abort".to_string())));
            }
        }
        let spec = if args[index] == "--cfg" {
            index += 1;
            args.get(index).map(String::as_str)
        } else {
            args[index].strip_prefix("--cfg=")
        };
        if let Some(raw) = spec {
            let parsed = if let Some((k, v)) = raw.split_once('=') {
                (k.trim().to_string(), Some(v.trim().trim_matches('"').to_string()))
            } else {
                (raw.trim().to_string(), None)
            };
            if !parsed.0.is_empty() && !cfgs.contains(&parsed) {
                cfgs.push(parsed);
            }
        }
        index += 1;
    }
    cfgs
}

fn parse_cold_edition(args: &[String]) -> nanorust_syntax::Edition {
    let mut index = 0usize;
    while index < args.len() {
        let value = if args[index] == "--edition" {
            index += 1;
            args.get(index).map(String::as_str)
        } else {
            args[index].strip_prefix("--edition=")
        };
        if let Some(ed) = value {
            return match ed {
                "2015" => nanorust_syntax::Edition::E2015,
                "2018" => nanorust_syntax::Edition::E2018,
                "2021" => nanorust_syntax::Edition::E2021,
                "2024" => nanorust_syntax::Edition::E2024,
                _ => nanorust_syntax::Edition::E2021,
            };
        }
        index += 1;
    }
    nanorust_syntax::Edition::E2021
}

fn parse_explicit_output(args: &[String]) -> Option<String> {
    let mut index = 0usize;
    while index < args.len() {
        if args[index] == "-o" {
            return args.get(index + 1).cloned();
        }
        if let Some(rest) = args[index].strip_prefix("-o")
            && !rest.is_empty()
        {
            return Some(rest.to_string());
        }
        index += 1;
    }
    None
}

fn cold_opt_level_disallowed(invocation: &Invocation, args: &[String]) -> Option<String> {
    if args.iter().any(|arg| arg == "-O") {
        return Some("opt-level=2".to_string());
    }
    if let Some(level) = invocation.codegen_option("opt-level")
        && matches!(level.as_str(), "1" | "2" | "3" | "s" | "z")
    {
        return Some(format!("opt-level={level}"));
    }
    None
}

fn sysroot_export_rank(dir: &Path) -> Option<(u64, u128, PathBuf)> {
    let entries = fs::read_dir(dir).ok()?;
    let mut core_bytes = 0u64;
    let mut std_bytes = 0u64;
    let mut newest_ns = 0u128;
    for entry in entries.flatten() {
        let name = entry.file_name();
        let Some(name) = name.to_str() else {
            continue;
        };
        if !name.ends_with(".nrx") {
            continue;
        }
        let Ok(meta) = entry.metadata() else {
            continue;
        };
        let mtime_ns = meta
            .modified()
            .ok()
            .and_then(|t| t.duration_since(std::time::UNIX_EPOCH).ok())
            .map(|d| d.as_nanos())
            .unwrap_or(0);
        if mtime_ns > newest_ns {
            newest_ns = mtime_ns;
        }
        if name.starts_with("core") {
            core_bytes = core_bytes.max(meta.len());
        } else if name.starts_with("std") {
            std_bytes = std_bytes.max(meta.len());
        }
    }
    if core_bytes == 0 && std_bytes == 0 {
        return None;
    }
    Some((core_bytes.saturating_add(std_bytes), newest_ns, dir.to_path_buf()))
}

fn discover_sysroot_export(home: &Path) -> Option<PathBuf> {
    if let Ok(env_dir) = std::env::var("NANORUST_SYSROOT_EXPORT")
        && !env_dir.is_empty()
    {
        let path = PathBuf::from(env_dir);
        if path.is_dir() {
            return Some(path);
        }
    }
    let mut bases = vec![home.join("sysroot-export")];
    if let Some(store) = std::env::var_os("NANORUST_STORE").filter(|v| !v.is_empty()) {
        bases.push(PathBuf::from(store).join("nrx-cache"));
    } else {
        bases.push(home.join("store").join("nrx-cache"));
    }
    let mut ranked: Vec<(u64, u128, PathBuf)> = Vec::new();
    for base in bases {
        let Ok(entries) = fs::read_dir(&base) else {
            continue;
        };
        for entry in entries.flatten() {
            let path = entry.path();
            if path.is_dir()
                && let Some(item) = sysroot_export_rank(&path)
            {
                ranked.push(item);
            }
        }
    }
    ranked.sort();
    ranked.pop().map(|(_, _, path)| path)
}

type SysrootNrxEntries = Vec<(String, &'static [u8])>;

static SYSROOT_NRX_CACHE: std::sync::OnceLock<(PathBuf, SysrootNrxEntries)> = std::sync::OnceLock::new();

fn load_sysroot_nrx(home: &Path) -> Vec<(String, &'static [u8])> {
    let Some(dir) = discover_sysroot_export(home) else {
        return Vec::new();
    };
    if let Some((cached_dir, cached)) = SYSROOT_NRX_CACHE.get()
        && *cached_dir == dir
    {
        return cached.clone();
    }
    let mut files: Vec<PathBuf> = fs::read_dir(&dir)
        .ok()
        .into_iter()
        .flatten()
        .flatten()
        .map(|entry| entry.path())
        .filter(|path| path.extension().and_then(|ext| ext.to_str()) == Some("nrx"))
        .collect();
    files.sort();
    let mut seen = std::collections::HashSet::new();
    let mut loaded = Vec::with_capacity(files.len());
    for file in files {
        let Some(bytes) = nanorust_front::import::map_file(&file) else {
            continue;
        };
        let Ok(rec) = nanorust_export::Record::parse(bytes) else {
            continue;
        };
        let krate = rec.krate().to_string();
        if seen.insert(krate.clone()) {
            loaded.push((krate, bytes));
        }
    }
    let _ = SYSROOT_NRX_CACHE.set((dir, loaded.clone()));
    loaded
}

fn load_cold_dep_records(
    home: &Path,
    cwd: &str,
    invocation: &Invocation,
    skip_ws_crates: &std::collections::BTreeSet<String>,
    prefer_rustc_ws_export: bool,
) -> (
    Vec<&'static [u8]>,
    std::collections::BTreeSet<String>,
    std::collections::BTreeMap<String, String>,
) {
    let extern_names: std::collections::BTreeSet<&str> = invocation.externs.iter().map(|ext| ext.name.as_str()).collect();
    let mut preferred_stems: std::collections::BTreeMap<String, String> = std::collections::BTreeMap::new();
    let mut export_dirs: Vec<PathBuf> = Vec::new();
    if let Ok(export_dir) = std::env::var("NANORUST_EXPORT")
        && !export_dir.is_empty()
    {
        export_dirs.push(PathBuf::from(export_dir));
    }
    if let Ok(target_dir) = std::env::var("CARGO_TARGET_DIR")
        && !target_dir.is_empty()
    {
        let cand = PathBuf::from(absolute(cwd, &target_dir)).join("nanorust-export");
        if cand.is_dir() {
            export_dirs.push(cand);
        }
    }
    if !invocation.out_dir.is_empty() {
        let out_dir = PathBuf::from(absolute(cwd, &invocation.out_dir));
        for anc in out_dir.ancestors().skip(1).take(7) {
            let cand = anc.join("nanorust-export");
            if cand.is_dir() {
                export_dirs.push(cand);
            }
        }
    }
    let mut candidate_files: Vec<PathBuf> = Vec::new();
    for ext in &invocation.externs {
        if let Some(path) = &ext.path {
            let resolved = PathBuf::from(absolute(cwd, path));
            if let Some(stem) = resolved.file_stem().and_then(|s| s.to_str()) {
                let stripped = stem.strip_prefix("lib").unwrap_or(stem);
                preferred_stems.insert(stripped.to_string(), ext.name.clone());
                if let Some((base_name, _)) = stripped.rsplit_once('-') {
                    preferred_stems.entry(base_name.to_string()).or_insert_with(|| ext.name.clone());
                }
            }
            let beside = resolved.with_extension("nrx");
            if beside.is_file() {
                candidate_files.push(beside);
            }
            if let Some(parent) = resolved.parent() {
                let by_name = parent.join(format!("{}.nrx", ext.name));
                if by_name.is_file() {
                    candidate_files.push(by_name);
                }
            }
            for anc in resolved.ancestors().skip(1).take(7) {
                let cand = anc.join("nanorust-export");
                if cand.is_dir() {
                    export_dirs.push(cand);
                    break;
                }
            }
        }
    }
    export_dirs.sort();
    export_dirs.dedup();
    for dir in export_dirs {
        if let Ok(entries) = fs::read_dir(&dir) {
            for entry in entries.flatten() {
                let path = entry.path();
                if path.extension().and_then(|ext| ext.to_str()) == Some("nrx") {
                    candidate_files.push(path);
                }
            }
        }
    }
    candidate_files.sort();
    candidate_files.dedup();
    let mut aliases = std::collections::BTreeMap::new();
    for ext in &invocation.externs {
        if let Some(path) = &ext.path {
            let resolved = PathBuf::from(absolute(cwd, path));
            if let Some(stem) = resolved.file_stem().and_then(|s| s.to_str()) {
                let stripped = stem.strip_prefix("lib").unwrap_or(stem);
                let real = stripped.rsplit_once('-').map_or(stripped, |(base, _)| base);
                if !real.is_empty() && real != ext.name {
                    aliases.insert(ext.name.clone(), real.to_string());
                }
            }
        }
    }
    struct ChosenDep {
        rank_match: u8,
        mono_rows: usize,
        size: usize,
        path: PathBuf,
        bytes: &'static [u8],
        alias: Option<String>,
        from_rustc_export: bool,
    }
    let mut by_krate: std::collections::BTreeMap<String, Vec<PathBuf>> = std::collections::BTreeMap::new();
    for path in candidate_files {
        let Some(stem) = path.file_stem().and_then(|s| s.to_str()) else {
            continue;
        };
        let raw_guess = stem.rsplit_once('-').map_or(stem, |(base, _)| base);
        by_krate.entry(raw_guess.to_string()).or_default().push(path.clone());
        let stripped = stem.strip_prefix("lib").unwrap_or(stem);
        let guess = stripped.rsplit_once('-').map_or(stripped, |(base, _)| base);
        if guess != raw_guess {
            by_krate.entry(guess.to_string()).or_default().push(path.clone());
        }
        if let Some(alias_krate) = preferred_stems.get(stem).or_else(|| preferred_stems.get(stripped))
            && alias_krate != guess
            && alias_krate != raw_guess
        {
            by_krate.entry(alias_krate.clone()).or_default().push(path);
        }
    }
    let sysroot_list = load_sysroot_nrx(home);
    let mut sysroot_map: std::collections::BTreeMap<String, &'static [u8]> = std::collections::BTreeMap::new();
    for (krate, bytes) in &sysroot_list {
        sysroot_map.entry(krate.clone()).or_insert(*bytes);
    }
    let mut needed: std::collections::BTreeSet<String> = std::collections::BTreeSet::new();
    let mut queue: std::collections::VecDeque<String> = std::collections::VecDeque::new();
    let enqueue = |name: String, needed: &mut std::collections::BTreeSet<String>, queue: &mut std::collections::VecDeque<String>| {
        if !name.is_empty() && needed.insert(name.clone()) {
            queue.push_back(name);
        }
    };
    for std_name in ["core", "alloc", "std"] {
        enqueue(std_name.to_string(), &mut needed, &mut queue);
    }
    for ext in &invocation.externs {
        if ext
            .path
            .as_deref()
            .is_some_and(|p| p.ends_with(".so") || p.ends_with(".dylib") || p.ends_with(".dll"))
        {
            continue;
        }
        enqueue(ext.name.clone(), &mut needed, &mut queue);
        if let Some(real) = aliases.get(&ext.name) {
            enqueue(real.clone(), &mut needed, &mut queue);
        }
    }
    for ws in skip_ws_crates {
        enqueue(ws.clone(), &mut needed, &mut queue);
    }
    let mut chosen: std::collections::BTreeMap<String, ChosenDep> = std::collections::BTreeMap::new();
    let mut scanned_records: std::collections::BTreeSet<String> = std::collections::BTreeSet::new();
    while let Some(want) = queue.pop_front() {
        if !scanned_records.insert(want.clone()) {
            continue;
        }
        if let Some(paths) = by_krate.get(&want) {
            for path in paths {
                let Some(bytes) = nanorust_front::import::map_file(path) else {
                    continue;
                };
                let Ok(rec) = nanorust_export::Record::parse(bytes) else {
                    continue;
                };
                let krate = rec.krate().to_string();
                if krate == invocation.crate_name && !extern_names.contains(krate.as_str()) {
                    continue;
                }
                let from_rustc_export = path.parent().and_then(|p| p.file_name()).and_then(|n| n.to_str()) == Some("nanorust-export");
                let stem_opt = path.file_stem().and_then(|s| s.to_str());
                let alias = stem_opt
                    .and_then(|stem| preferred_stems.get(stem).cloned())
                    .or_else(|| preferred_stems.get(&krate).cloned());
                let stem_match = stem_opt.is_some_and(|stem| preferred_stems.contains_key(stem));
                let candidate = ChosenDep {
                    rank_match: u8::from(stem_match),
                    mono_rows: rec.rows(nanorust_export::S::MonoDef),
                    size: bytes.len(),
                    path: path.clone(),
                    bytes,
                    alias,
                    from_rustc_export,
                };
                match chosen.get(&krate) {
                    Some(prev)
                        if (prev.rank_match, prev.mono_rows, prev.size, &prev.path)
                            >= (candidate.rank_match, candidate.mono_rows, candidate.size, &candidate.path) => {}
                    _ => {
                        chosen.insert(krate, candidate);
                    }
                }
            }
        }
        let rec_bytes = chosen.get(&want).map(|dep| dep.bytes).or_else(|| sysroot_map.get(&want).copied());
        if let Some(bytes) = rec_bytes
            && let Ok(rec) = nanorust_export::Record::parse(bytes)
        {
            let dk_rows = rec.rows(nanorust_export::S::DefKrate);
            let mut seen_sids = std::collections::HashSet::with_capacity(32);
            let mut last_sid = u32::MAX;
            for row in 0..dk_rows {
                let sid = rec.u32(nanorust_export::S::DefKrate, row);
                if sid != last_sid {
                    last_sid = sid;
                    if seen_sids.insert(sid) {
                        let dep_krate = rec.str(sid);
                        if dep_krate != invocation.crate_name || extern_names.contains(dep_krate) {
                            enqueue(dep_krate.to_string(), &mut needed, &mut queue);
                        }
                    }
                }
            }
        }
    }
    for name in skip_ws_crates {
        let keep = prefer_rustc_ws_export && chosen.get(name).is_some_and(|dep| dep.from_rustc_export);
        if !keep {
            chosen.remove(name);
        }
    }
    let mut seen = std::collections::BTreeSet::new();
    for (alias_name, real_name) in &aliases {
        if skip_ws_crates.contains(real_name) && !chosen.contains_key(real_name) {
            seen.insert(alias_name.clone());
        }
    }
    let mut records = Vec::with_capacity(chosen.len() + 24);
    for (krate, ChosenDep { bytes, alias, .. }) in chosen {
        if let Some(alias_name) = alias
            && alias_name != krate
        {
            seen.insert(alias_name.clone());
            aliases.insert(alias_name, krate.clone());
        }
        if seen.insert(krate) {
            records.push(bytes);
        }
    }
    for (krate, bytes) in sysroot_list {
        if (krate != invocation.crate_name || extern_names.contains(krate.as_str())) && seen.insert(krate) {
            records.push(bytes);
        }
    }
    (records, seen, aliases)
}

fn extract_inline_path(rhs: &str) -> Option<&str> {
    let idx = rhs.find("path")?;
    let rest = &rhs[idx + 4..];
    let (_, after_eq) = rest.split_once('=')?;
    let trimmed_val = after_eq.trim();
    let q1 = trimmed_val.find('"')?;
    let q2 = trimmed_val[q1 + 1..].find('"')?;
    Some(&trimmed_val[q1 + 1..q1 + 1 + q2])
}

fn find_workspace_dep_paths(start_dir: &Path) -> std::collections::BTreeMap<String, PathBuf> {
    let mut out = std::collections::BTreeMap::new();
    for anc in start_dir.ancestors() {
        let manifest = anc.join("Cargo.toml");
        let Ok(text) = fs::read_to_string(&manifest) else {
            continue;
        };
        if !text.contains("[workspace]") && !text.contains("[workspace.dependencies]") {
            continue;
        }
        let mut section = "";
        for raw in text.lines() {
            let trimmed = raw.split('#').next().unwrap_or("").trim();
            if trimmed.is_empty() {
                continue;
            }
            if trimmed.starts_with('[') && trimmed.ends_with(']') {
                section = trimmed;
                continue;
            }
            if section == "[workspace.dependencies]"
                && let Some((lhs, rhs)) = trimmed.split_once('=')
                && let Some(rel) = extract_inline_path(rhs)
            {
                let key = lhs.trim().trim_matches('"').to_string();
                let joined = anc.join(rel);
                if let Ok(canon) = fs::canonicalize(&joined) {
                    out.insert(key, canon);
                }
            }
        }
        break;
    }
    out
}

fn cold_manifest_dep_paths(
    manifest_dir: &Path,
    ws_deps: &std::collections::BTreeMap<String, PathBuf>,
) -> (Option<String>, PathBuf, Vec<PathBuf>) {
    let manifest = manifest_dir.join("Cargo.toml");
    let default_lib = manifest_dir.join("src").join("lib.rs");
    let Ok(text) = fs::read_to_string(&manifest) else {
        return (None, default_lib, Vec::new());
    };
    let mut section = "";
    let mut pkg_name: Option<String> = None;
    let mut lib_name: Option<String> = None;
    let mut lib_path: Option<PathBuf> = None;
    let mut dep_dirs = Vec::new();
    for raw in text.lines() {
        let trimmed = raw.split('#').next().unwrap_or("").trim();
        if trimmed.is_empty() {
            continue;
        }
        if trimmed.starts_with('[') && trimmed.ends_with(']') {
            section = trimmed;
            continue;
        }
        if section == "[package]" {
            if let Some((k, v)) = trimmed.split_once('=')
                && k.trim() == "name"
            {
                pkg_name = Some(v.trim().trim_matches('"').replace('-', "_"));
            }
        } else if section == "[lib]" {
            if let Some((k, v)) = trimmed.split_once('=') {
                match k.trim() {
                    "name" => lib_name = Some(v.trim().trim_matches('"').replace('-', "_")),
                    "path" => lib_path = Some(manifest_dir.join(v.trim().trim_matches('"'))),
                    _ => {}
                }
            }
        } else if (section == "[dependencies]" || (section.starts_with('[') && section.ends_with(".dependencies]")))
            && let Some((lhs, rhs)) = trimmed.split_once('=')
        {
            let key = lhs.trim().trim_matches('"');
            let dep_key = key.strip_suffix(".workspace").unwrap_or(key);
            if let Some(rel) = extract_inline_path(rhs) {
                let joined = manifest_dir.join(rel);
                if let Ok(canon) = fs::canonicalize(&joined) {
                    dep_dirs.push(canon);
                }
            } else if (key.ends_with(".workspace") || rhs.contains("workspace"))
                && let Some(ws_path) = ws_deps.get(dep_key)
            {
                dep_dirs.push(ws_path.clone());
            }
        }
    }
    (lib_name.or(pkg_name), lib_path.unwrap_or(default_lib), dep_dirs)
}

fn cold_workspace_deps(root_path: &Path) -> Vec<(String, PathBuf)> {
    let mut cur = root_path.parent();
    let mut manifest_dir = None;
    while let Some(dir) = cur {
        if dir.join("Cargo.toml").is_file() {
            manifest_dir = fs::canonicalize(dir).ok();
            break;
        }
        cur = dir.parent();
    }
    let Some(start_dir) = manifest_dir else {
        return Vec::new();
    };
    let ws_deps = find_workspace_dep_paths(&start_dir);
    let mut visited = std::collections::HashSet::new();
    let mut order = Vec::new();
    visited.insert(start_dir.clone());
    fn visit(
        dir: &Path,
        ws_deps: &std::collections::BTreeMap<String, PathBuf>,
        visited: &mut std::collections::HashSet<PathBuf>,
        order: &mut Vec<(String, PathBuf)>,
        include_self: bool,
    ) {
        let (name, lib_rs, deps) = cold_manifest_dep_paths(dir, ws_deps);
        for dep in deps {
            if visited.insert(dep.clone()) {
                visit(&dep, ws_deps, visited, order, true);
            }
        }
        if include_self
            && let Some(crate_name) = name
            && lib_rs.is_file()
        {
            order.push((crate_name, lib_rs));
        }
    }
    let (_, start_lib_rs, _) = cold_manifest_dep_paths(&start_dir, &ws_deps);
    let root_canon = fs::canonicalize(root_path).ok();
    let lib_canon = fs::canonicalize(&start_lib_rs).ok();
    let include_self = lib_canon.is_some() && root_canon != lib_canon;
    visit(&start_dir, &ws_deps, &mut visited, &mut order, include_self);
    order
}

fn cold_cargo_env(root_path: &Path) -> std::collections::BTreeMap<String, String> {
    let mut env_vars = std::collections::BTreeMap::new();
    for (k, v) in std::env::vars() {
        if k.starts_with("CARGO_") || k == "OUT_DIR" {
            env_vars.insert(k, v);
        }
    }
    let mut cur = root_path.parent();
    while let Some(dir) = cur {
        let manifest = dir.join("Cargo.toml");
        if let Ok(text) = fs::read_to_string(&manifest) {
            let mut in_pkg = false;
            for line in text.lines() {
                let trimmed = line.trim();
                if trimmed.starts_with('[') {
                    in_pkg = trimmed == "[package]";
                    continue;
                }
                if !in_pkg {
                    continue;
                }
                if let Some((k, v)) = trimmed.split_once('=') {
                    let key = k.trim();
                    let val = v.trim().trim_matches('"');
                    match key {
                        "name" => {
                            env_vars.entry("CARGO_PKG_NAME".to_string()).or_insert_with(|| val.to_string());
                        }
                        "version" => {
                            env_vars.entry("CARGO_PKG_VERSION".to_string()).or_insert_with(|| val.to_string());
                        }
                        "description" => {
                            env_vars
                                .entry("CARGO_PKG_DESCRIPTION".to_string())
                                .or_insert_with(|| val.to_string());
                        }
                        "authors" => {
                            env_vars.entry("CARGO_PKG_AUTHORS".to_string()).or_insert_with(|| val.to_string());
                        }
                        _ => {}
                    }
                }
            }
            if let Some(dir_str) = dir.to_str() {
                env_vars
                    .entry("CARGO_MANIFEST_DIR".to_string())
                    .or_insert_with(|| dir_str.to_string());
            }
            break;
        }
        cur = dir.parent();
    }
    env_vars
}

fn format_cold_refusals(program: &nanorust_front::program::ColdProgram, missing_deps: &[String]) -> String {
    let mut parts = Vec::new();
    if program.signature_errors > 0 {
        parts.push(format!("sig_err={}", program.signature_errors));
    }
    if !program.refused.is_empty() {
        parts.push(format!("refused={}", program.refused.len()));
    }
    if program.unresolved_extern_calls > 0 {
        parts.push(format!("unresolved_ext={}", program.unresolved_extern_calls));
    }
    if !missing_deps.is_empty() {
        parts.push(format!("missing_deps=[{}]", missing_deps.join(",")));
    }
    if !program.refused.is_empty() {
        let mut counts: std::collections::BTreeMap<String, usize> = std::collections::BTreeMap::new();
        for (_, err) in &program.refused {
            *counts.entry(format!("{err:?}")).or_default() += 1;
        }
        let mut ranked: Vec<(usize, String)> = counts.into_iter().map(|(msg, count)| (count, msg)).collect();
        ranked.sort_by(|a, b| b.0.cmp(&a.0).then_with(|| a.1.cmp(&b.1)));
        let top: Vec<String> = ranked.iter().take(2).map(|(count, msg)| format!("{count}x {msg}")).collect();
        let (first_fn, _) = &program.refused[0];
        parts.push(format!("top=[{}]; first={first_fn}", top.join(", ")));
    }
    if !program.unresolved_extern_counts.is_empty() {
        let mut ranked: Vec<(usize, &str)> = program
            .unresolved_extern_counts
            .iter()
            .map(|(path, count)| (*count, path.as_str()))
            .collect();
        ranked.sort_by(|a, b| b.0.cmp(&a.0).then_with(|| a.1.cmp(b.1)));
        let top: Vec<String> = ranked.iter().take(12).map(|(count, path)| format!("{count}x {path}")).collect();
        parts.push(format!("top_ext=[{}]", top.join(", ")));
    }
    format!("nanorust-front: {}", parts.join(" "))
}

fn wrap_void_main_for_bin(module: &mut nanorust_ir::Module) {
    let Some(main_idx) = module
        .funcs
        .iter()
        .position(|func| func.name == "main" && func.linkage == nanorust_ir::Linkage::Export && func.body.is_some())
    else {
        return;
    };
    if !module.funcs[main_idx].sig.returns.is_empty() || !module.funcs[main_idx].sig.params.is_empty() {
        return;
    }
    module.funcs[main_idx].name = "__nanorust_user_main".to_string();
    module.funcs[main_idx].linkage = nanorust_ir::Linkage::Local;
    let user_main_id = nanorust_ir::FuncId::new(main_idx);
    let wrapper_sig = nanorust_ir::Signature::new(&[], &[nanorust_ir::Type::I32]);
    let mut builder = nanorust_ir::FunctionBuilder::new(&wrapper_sig);
    builder.call(user_main_id, &[], &[]);
    let zero = builder.iconst(nanorust_ir::Type::I32, 0);
    builder.ret(&[zero]);
    module.funcs.push(nanorust_ir::Function {
        name: "main".to_string(),
        sig: wrapper_sig,
        linkage: nanorust_ir::Linkage::Export,
        visibility: nanorust_ir::Visibility::Default,
        target_features: 0,
        inline: nanorust_ir::InlineHint::None,
        cold: false,
        body: Some(builder.finish()),
    });
}

fn extract_elf64_defined_globals(obj: &[u8]) -> Vec<String> {
    if obj.len() < 64 || &obj[0..4] != b"\x7fELF" || obj[4] != 2 || obj[5] != 1 {
        return Vec::new();
    }
    let read_u16 = |off: usize| -> u16 { u16::from_le_bytes([obj[off], obj[off + 1]]) };
    let read_u32 = |off: usize| -> u32 { u32::from_le_bytes([obj[off], obj[off + 1], obj[off + 2], obj[off + 3]]) };
    let read_u64 = |off: usize| -> u64 {
        u64::from_le_bytes([
            obj[off],
            obj[off + 1],
            obj[off + 2],
            obj[off + 3],
            obj[off + 4],
            obj[off + 5],
            obj[off + 6],
            obj[off + 7],
        ])
    };
    let e_shoff = read_u64(40) as usize;
    let e_shentsize = read_u16(58) as usize;
    let e_shnum = read_u16(60) as usize;
    if e_shoff == 0 || e_shentsize < 64 || e_shnum == 0 {
        return Vec::new();
    }
    let mut out = Vec::new();
    for idx in 0..e_shnum {
        let sh = e_shoff.saturating_add(idx.saturating_mul(e_shentsize));
        if sh + 64 > obj.len() {
            break;
        }
        let sh_type = read_u32(sh + 4);
        if sh_type != 2 {
            continue;
        }
        let sym_off = read_u64(sh + 24) as usize;
        let sym_size = read_u64(sh + 32) as usize;
        let sym_link = read_u32(sh + 40) as usize;
        let sym_entsize = read_u64(sh + 56) as usize;
        if sym_entsize < 24 || sym_link >= e_shnum {
            continue;
        }
        let str_sh = e_shoff.saturating_add(sym_link.saturating_mul(e_shentsize));
        if str_sh + 64 > obj.len() {
            continue;
        }
        let str_off = read_u64(str_sh + 24) as usize;
        let str_size = read_u64(str_sh + 32) as usize;
        if str_off + str_size > obj.len() || sym_off + sym_size > obj.len() {
            continue;
        }
        let strtab = &obj[str_off..str_off + str_size];
        let count = sym_size / sym_entsize;
        for s in 0..count {
            let ent = sym_off + s * sym_entsize;
            let st_name = read_u32(ent) as usize;
            let st_info = obj[ent + 4];
            let st_shndx = read_u16(ent + 6);
            let bind = st_info >> 4;
            if (bind == 1 || bind == 2) && st_shndx != 0 && st_name < strtab.len() {
                let tail = &strtab[st_name..];
                let len = tail.iter().position(|&b| b == 0).unwrap_or(tail.len());
                if len > 0
                    && let Ok(name) = std::str::from_utf8(&tail[..len])
                {
                    out.push(name.to_string());
                }
            }
        }
    }
    out.sort();
    out.dedup();
    out
}

fn push_ar_header(out: &mut Vec<u8>, name: &str, mode: &str, size: usize) {
    let mut header = [b' '; 60];
    let name_bytes = name.as_bytes();
    let copy_len = name_bytes.len().min(16);
    header[..copy_len].copy_from_slice(&name_bytes[..copy_len]);
    header[16] = b'0';
    header[28] = b'0';
    header[34] = b'0';
    let mode_bytes = mode.as_bytes();
    header[40..40 + mode_bytes.len().min(8)].copy_from_slice(&mode_bytes[..mode_bytes.len().min(8)]);
    let size_text = size.to_string();
    let size_bytes = size_text.as_bytes();
    header[48..48 + size_bytes.len().min(10)].copy_from_slice(&size_bytes[..size_bytes.len().min(10)]);
    header[58] = 0x60;
    header[59] = b'\n';
    out.extend_from_slice(&header);
}

fn build_gnu_archive(obj: &[u8]) -> Vec<u8> {
    let symbols = extract_elf64_defined_globals(obj);
    let sym_names_bytes: usize = symbols.iter().map(|s| s.len() + 1).sum();
    let symtab_size = if symbols.is_empty() {
        0
    } else {
        4 + symbols.len() * 4 + sym_names_bytes
    };
    let symtab_padded = symtab_size + (symtab_size & 1);
    let obj_offset: u32 = if symbols.is_empty() { 8 } else { (8 + 60 + symtab_padded) as u32 };
    let total_cap = 8 + (if symtab_size > 0 { 60 + symtab_padded } else { 0 }) + 60 + obj.len() + 1;
    let mut out = Vec::with_capacity(total_cap);
    out.extend_from_slice(b"!<arch>\n");
    if !symbols.is_empty() {
        push_ar_header(&mut out, "/", "0", symtab_size);
        out.extend_from_slice(&(symbols.len() as u32).to_be_bytes());
        for _ in &symbols {
            out.extend_from_slice(&obj_offset.to_be_bytes());
        }
        for sym in &symbols {
            out.extend_from_slice(sym.as_bytes());
            out.push(0);
        }
        if symtab_size & 1 == 1 {
            out.push(b'\n');
        }
    }
    push_ar_header(&mut out, "cgu0.rcgu.o/", "100644", obj.len());
    out.extend_from_slice(obj);
    if obj.len() & 1 == 1 {
        out.push(b'\n');
    }
    out
}

fn discover_alloc_shim_prefix(syslib: &Path) -> Option<String> {
    let entries = fs::read_dir(syslib).ok()?;
    let std_rlib = entries.flatten().map(|entry| entry.path()).find(|path| {
        path.file_name()
            .and_then(|n| n.to_str())
            .is_some_and(|n| n.starts_with("libstd-") && n.ends_with(".rlib"))
    })?;
    let bytes = fs::read(&std_rlib).ok()?;
    let needle = b"11___rdl_alloc\0";
    let pos = bytes.windows(needle.len()).position(|w| w == needle)?;
    let start = bytes[..pos]
        .iter()
        .rposition(|&b| b == 0 || b == b'\n' || b == b' ')
        .map_or(0, |idx| idx + 1);
    std::str::from_utf8(&bytes[start..pos]).ok().map(str::to_string)
}

fn discover_std_symbol_by_suffix(syslib: &Path, needle: &[u8]) -> Option<String> {
    let entries = fs::read_dir(syslib).ok()?;
    let std_rlib = entries.flatten().map(|entry| entry.path()).find(|path| {
        path.file_name()
            .and_then(|n| n.to_str())
            .is_some_and(|n| n.starts_with("libstd-") && n.ends_with(".rlib"))
    })?;
    let bytes = fs::read(&std_rlib).ok()?;
    let pos = bytes.windows(needle.len()).position(|w| w == needle)?;
    let start = bytes[..pos]
        .iter()
        .rposition(|&b| b == 0 || b == b'\n' || b == b' ')
        .map_or(0, |idx| idx + 1);
    let end = pos + needle.len() - 1;
    std::str::from_utf8(&bytes[start..end]).ok().map(str::to_string)
}

static ALLOC_SHIM_PREFIX_CACHE: std::sync::OnceLock<(PathBuf, Option<String>)> = std::sync::OnceLock::new();
static CATCH_UNWIND_CLEANUP_CACHE: std::sync::OnceLock<(PathBuf, Option<String>)> = std::sync::OnceLock::new();

fn cached_catch_unwind_cleanup(syslib: &Path) -> Option<String> {
    if let Some((cached_dir, cached)) = CATCH_UNWIND_CLEANUP_CACHE.get()
        && *cached_dir == syslib
    {
        return cached.clone();
    }
    let found = discover_std_symbol_by_suffix(syslib, b"9panicking12catch_unwind7cleanup\0");
    let _ = CATCH_UNWIND_CLEANUP_CACHE.set((syslib.to_path_buf(), found.clone()));
    found
}
static ALLOC_SHIM_CACHE: std::sync::OnceLock<(PathBuf, Vec<u8>)> = std::sync::OnceLock::new();

fn cached_alloc_shim_prefix(syslib: &Path) -> Option<String> {
    if let Some((cached_dir, cached)) = ALLOC_SHIM_PREFIX_CACHE.get()
        && *cached_dir == syslib
    {
        return cached.clone();
    }
    let found = discover_alloc_shim_prefix(syslib);
    let _ = ALLOC_SHIM_PREFIX_CACHE.set((syslib.to_path_buf(), found.clone()));
    found
}

fn alloc_shim_object(syslib: &Path) -> Result<Vec<u8>, String> {
    if let Some((cached_dir, cached)) = ALLOC_SHIM_CACHE.get()
        && *cached_dir == syslib
    {
        return Ok(cached.clone());
    }
    let prefix = discover_alloc_shim_prefix(syslib).ok_or_else(|| "cannot locate ___rdl_alloc prefix in libstd".to_string())?;
    let mut module = nanorust_ir::Module::new();
    let add_forward = |module: &mut nanorust_ir::Module,
                       import_name: String,
                       export_name: String,
                       params: &[nanorust_ir::Type],
                       ret: &[nanorust_ir::Type]| {
        let sig = nanorust_ir::Signature::new(params, ret);
        let import_id = nanorust_ir::FuncId::new(module.funcs.len());
        module.funcs.push(nanorust_ir::Function {
            name: import_name,
            sig: sig.clone(),
            linkage: nanorust_ir::Linkage::Import,
            visibility: nanorust_ir::Visibility::Default,
            target_features: 0,
            inline: nanorust_ir::InlineHint::None,
            cold: false,
            body: None,
        });
        let mut builder = nanorust_ir::FunctionBuilder::new(&sig);
        let args = builder.block_params(builder.entry_block()).to_vec();
        let results = builder.call(import_id, &args, ret);
        builder.ret(&results);
        module.funcs.push(nanorust_ir::Function {
            name: export_name,
            sig,
            linkage: nanorust_ir::Linkage::Export,
            visibility: nanorust_ir::Visibility::Default,
            target_features: 0,
            inline: nanorust_ir::InlineHint::None,
            cold: false,
            body: Some(builder.finish()),
        });
    };
    add_forward(
        &mut module,
        format!("{prefix}11___rdl_alloc"),
        format!("{prefix}12___rust_alloc"),
        &[nanorust_ir::Type::I64, nanorust_ir::Type::I64],
        &[nanorust_ir::Type::I64],
    );
    add_forward(
        &mut module,
        format!("{prefix}13___rdl_dealloc"),
        format!("{prefix}14___rust_dealloc"),
        &[nanorust_ir::Type::I64, nanorust_ir::Type::I64, nanorust_ir::Type::I64],
        &[],
    );
    add_forward(
        &mut module,
        format!("{prefix}13___rdl_realloc"),
        format!("{prefix}14___rust_realloc"),
        &[
            nanorust_ir::Type::I64,
            nanorust_ir::Type::I64,
            nanorust_ir::Type::I64,
            nanorust_ir::Type::I64,
        ],
        &[nanorust_ir::Type::I64],
    );
    add_forward(
        &mut module,
        format!("{prefix}18___rdl_alloc_zeroed"),
        format!("{prefix}19___rust_alloc_zeroed"),
        &[nanorust_ir::Type::I64, nanorust_ir::Type::I64],
        &[nanorust_ir::Type::I64],
    );
    for panic_name in [
        "panic_const_add_overflow",
        "panic_const_sub_overflow",
        "panic_const_mul_overflow",
        "panic_const_div_overflow",
        "panic_const_rem_overflow",
        "panic_const_div_by_zero",
        "panic_const_rem_by_zero",
        "panic_const_neg_overflow",
        "panic_const_shl_overflow",
        "panic_const_shr_overflow",
        "panic_bounds_check",
        "panic_nounwind",
        "panic_fmt",
        "panic",
    ] {
        let sig = nanorust_ir::Signature::new(&[], &[]);
        let mut builder = nanorust_ir::FunctionBuilder::new(&sig);
        builder.trap();
        module.funcs.push(nanorust_ir::Function {
            name: panic_name.to_string(),
            sig,
            linkage: nanorust_ir::Linkage::Export,
            visibility: nanorust_ir::Visibility::Default,
            target_features: 0,
            inline: nanorust_ir::InlineHint::None,
            cold: true,
            body: Some(builder.finish()),
        });
    }
    let sig = nanorust_ir::Signature::new(&[], &[]);
    let mut builder = nanorust_ir::FunctionBuilder::new(&sig);
    builder.ret(&[]);
    module.funcs.push(nanorust_ir::Function {
        name: format!("{prefix}35___rust_no_alloc_shim_is_unstable_v2"),
        sig,
        linkage: nanorust_ir::Linkage::Export,
        visibility: nanorust_ir::Visibility::Default,
        target_features: 0,
        inline: nanorust_ir::InlineHint::None,
        cold: false,
        body: Some(builder.finish()),
    });
    let obj = nanorust_front::patch::compile_object(&module)?;
    let _ = ALLOC_SHIM_CACHE.set((syslib.to_path_buf(), obj.clone()));
    Ok(obj)
}

fn sysroot_lib_dir(rustc: &str, allow_rustc_probe: bool) -> Option<PathBuf> {
    let host = invocation::host_triple();
    if let Ok(cached) = std::env::var("NANORUST_CACHED_SYSROOT")
        && !cached.is_empty()
    {
        let candidate = PathBuf::from(cached).join("lib").join("rustlib").join(host).join("lib");
        if candidate.is_dir() {
            return Some(candidate);
        }
    }
    let rustc_path = fs::canonicalize(rustc).unwrap_or_else(|_| PathBuf::from(rustc));
    if let Some(sysroot) = rustc_path.parent().and_then(Path::parent) {
        let candidate = sysroot.join("lib").join("rustlib").join(host).join("lib");
        if candidate.is_dir() {
            return Some(candidate);
        }
    }
    let rustup_home = std::env::var_os("RUSTUP_HOME")
        .map(PathBuf::from)
        .or_else(|| std::env::var_os("HOME").map(|h| PathBuf::from(h).join(".rustup")));
    if let Some(toolchains_dir) = rustup_home.map(|h| h.join("toolchains"))
        && let Ok(entries) = fs::read_dir(&toolchains_dir)
    {
        let mut dirs: Vec<PathBuf> = entries.flatten().map(|e| e.path()).filter(|p| p.is_dir()).collect();
        dirs.sort_by(|a, b| {
            let rank = |p: &Path| -> u8 {
                let name = p.file_name().and_then(|n| n.to_str()).unwrap_or("");
                if name.starts_with(crate::config::PINNED_TOOLCHAIN) {
                    0
                } else if name.starts_with("nightly") {
                    1
                } else {
                    2
                }
            };
            rank(a).cmp(&rank(b)).then_with(|| b.cmp(a))
        });
        for dir in dirs {
            let candidate = dir.join("lib").join("rustlib").join(host).join("lib");
            if candidate.is_dir() {
                return Some(candidate);
            }
        }
    }
    if !allow_rustc_probe {
        return None;
    }
    let output = Command::new(rustc)
        .args(["--print", "sysroot"])
        .env_remove("RUSTC_WRAPPER")
        .output()
        .ok()?;
    if !output.status.success() {
        return None;
    }
    let printed = PathBuf::from(String::from_utf8_lossy(&output.stdout).trim());
    let fallback = printed.join("lib").join("rustlib").join(host).join("lib");
    fallback.is_dir().then_some(fallback)
}

fn ordered_sysroot_rlibs(syslib: &Path) -> Vec<PathBuf> {
    let prefixes = [
        "libstd-",
        "libpanic_unwind-",
        "libobject-",
        "libmemchr-",
        "libaddr2line-",
        "libgimli-",
        "librustc_demangle-",
        "libstd_detect-",
        "libhashbrown-",
        "librustc_std_workspace_alloc-",
        "libminiz_oxide-",
        "libadler2-",
        "libunwind-",
        "libcfg_if-",
        "liblibc-",
        "liballoc-",
        "librustc_std_workspace_core-",
        "libcore-",
        "libcompiler_builtins-",
    ];
    let mut entries: Vec<PathBuf> = fs::read_dir(syslib)
        .ok()
        .into_iter()
        .flatten()
        .flatten()
        .map(|entry| entry.path())
        .filter(|path| path.extension().and_then(|ext| ext.to_str()) == Some("rlib"))
        .collect();
    entries.sort();
    let mut out = Vec::with_capacity(prefixes.len());
    for prefix in prefixes {
        if let Some(found) = entries
            .iter()
            .find(|path| path.file_name().and_then(|n| n.to_str()).is_some_and(|n| n.starts_with(prefix)))
        {
            out.push(found.clone());
        }
    }
    out
}

fn ensure_ld_dir(home: &Path) -> Option<PathBuf> {
    let ld = nanorust_linker()?;
    let dir = home.join("native").join("cold-ld");
    fs::create_dir_all(&dir).ok()?;
    let link = dir.join("ld");
    if fs::read_link(&link).ok().as_deref() != Some(ld.as_path()) {
        let tmp = dir.join(crate::store::temporary_name("ld"));
        std::os::unix::fs::symlink(&ld, &tmp).ok()?;
        fs::rename(&tmp, &link).ok()?;
    }
    Some(dir)
}

fn link_cold_binary(
    config: &Config,
    rustc: &str,
    cwd: &str,
    invocation: &Invocation,
    out_dir: &Path,
    obj_bytes: &[u8],
    bin_out: &Path,
) -> Result<(), String> {
    let syslib = sysroot_lib_dir(rustc, !config.no_rustc).ok_or_else(|| "cannot locate rustc sysroot lib directory".to_string())?;
    let shim_bytes = alloc_shim_object(&syslib)?;
    let sysroot_rlibs = ordered_sysroot_rlibs(&syslib);
    if sysroot_rlibs.is_empty() {
        return Err("no sysroot rlibs found".to_string());
    }
    let tmp_obj = out_dir.join(crate::store::temporary_name("cold.o"));
    let tmp_shim = out_dir.join(crate::store::temporary_name("shim.o"));
    write_atomic(&tmp_obj, obj_bytes, 0o644).map_err(|e| e.to_string())?;
    write_atomic(&tmp_shim, &shim_bytes, 0o644).map_err(|e| e.to_string())?;
    let mut cmd = Command::new("cc");
    if let Some(ld_dir) = ensure_ld_dir(&config.home) {
        cmd.arg(format!("-B{}", ld_dir.display()));
    }
    cmd.arg(&tmp_obj).arg(&tmp_shim);
    let mut ext_rlibs: Vec<PathBuf> = Vec::new();
    for ext in &invocation.externs {
        if let Some(path) = &ext.path {
            let resolved = PathBuf::from(absolute(cwd, path));
            if resolved.extension().and_then(|e| e.to_str()) == Some("rlib") && resolved.is_file() {
                ext_rlibs.push(resolved);
            }
        }
    }
    let mut dep_rlibs: Vec<PathBuf> = Vec::new();
    for sp in &invocation.search_paths {
        let resolved_dir = PathBuf::from(absolute(cwd, &sp.path));
        if let Ok(entries) = fs::read_dir(&resolved_dir) {
            for entry in entries.flatten() {
                let p = entry.path();
                if p.extension().and_then(|e| e.to_str()) == Some("rlib") && p.is_file() && !ext_rlibs.contains(&p) {
                    dep_rlibs.push(p);
                }
            }
        }
    }
    dep_rlibs.sort();
    dep_rlibs.dedup();
    if !ext_rlibs.is_empty() || !dep_rlibs.is_empty() {
        cmd.arg("-Wl,--start-group");
        for rlib in &ext_rlibs {
            cmd.arg(rlib);
        }
        for rlib in &dep_rlibs {
            cmd.arg(rlib);
        }
        for rlib in &sysroot_rlibs {
            cmd.arg(rlib);
        }
        cmd.arg("-Wl,--end-group");
    } else {
        for rlib in &sysroot_rlibs {
            cmd.arg(rlib);
        }
    }
    cmd.args([
        "-Wl,-Bdynamic",
        "-lgcc_s",
        "-lutil",
        "-lrt",
        "-lpthread",
        "-lm",
        "-ldl",
        "-lc",
        "-o",
    ])
    .arg(bin_out)
    .stdin(Stdio::null());
    let output = cmd.output();
    let _ = fs::remove_file(&tmp_obj);
    let _ = fs::remove_file(&tmp_shim);
    let output = output.map_err(|e| format!("failed to run linker cc: {e}"))?;
    if !output.status.success() {
        let stderr = String::from_utf8_lossy(&output.stderr);
        let first = stderr.lines().take(6).collect::<Vec<_>>().join(" | ");
        return Err(format!("cold link failed: {first}"));
    }
    let _ = fs::set_permissions(bin_out, fs::Permissions::from_mode(0o755));
    Ok(())
}

fn emit_cargo_artifact_json(args: &[String], path: &Path, emit: &str) -> Option<String> {
    let wants_json = args.iter().any(|arg| arg.starts_with("--json=") && arg.contains("artifacts"));
    if !wants_json {
        return None;
    }
    let raw = path.to_string_lossy();
    let escaped = raw.replace('\\', "\\\\").replace('"', "\\\"");
    let line = format!("{{\"$message_type\":\"artifact\",\"artifact\":\"{escaped}\",\"emit\":\"{emit}\"}}");
    eprintln!("{line}");
    Some(line)
}

fn write_cold_dep_info(dep_path: &Path, primary_out: &Path, sources: &[PathBuf]) -> Result<(), String> {
    let mut sorted: Vec<String> = sources.iter().map(|p| p.to_string_lossy().replace(' ', "\\ ")).collect();
    sorted.sort();
    sorted.dedup();
    let target = primary_out.to_string_lossy().replace(' ', "\\ ");
    let mut content = String::with_capacity(target.len() + sorted.len() * 48 + 4);
    content.push_str(&target);
    content.push(':');
    for src in &sorted {
        content.push(' ');
        content.push_str(src);
    }
    content.push('\n');
    write_atomic(dep_path, content.as_bytes(), 0o644).map_err(|e| e.to_string())
}

pub(crate) fn try_cold_front(config: &Config, invocation: &Invocation, args: &[String], cwd: &str, rustc: &str) -> ColdFrontOutcome {
    let started = Instant::now();
    let crate_name = invocation.crate_name.clone();
    let source_display = invocation.source.clone();
    let skip = |reason: String| ColdFrontOutcome::Skipped {
        crate_name: crate_name.clone(),
        source: source_display.clone(),
        reason,
    };
    if !cfg!(target_os = "linux") {
        return skip("ineligible: cold-front requires Linux ELF host".to_string());
    }
    if invocation.is_proc_macro() {
        return skip("ineligible: proc-macro".to_string());
    }
    if invocation.is_build_script() {
        return skip("ineligible: build script".to_string());
    }
    if invocation.test {
        return skip("ineligible: test harness".to_string());
    }
    if let Some(opt) = cold_opt_level_disallowed(invocation, args) {
        return skip(format!("ineligible: {opt}"));
    }
    if invocation.target.is_some() {
        return skip("ineligible: cross-target".to_string());
    }
    let crate_types: Vec<CrateType> = if invocation.crate_types.is_empty() {
        vec![CrateType::Bin]
    } else {
        invocation.crate_types.clone()
    };
    if crate_types
        .iter()
        .any(|ct| !matches!(ct, CrateType::Bin | CrateType::Lib | CrateType::Rlib))
    {
        return skip(format!("ineligible: crate-types={crate_types:?}"));
    }
    let is_bin = crate_types.contains(&CrateType::Bin);
    let is_lib = crate_types.iter().any(|ct| matches!(ct, CrateType::Lib | CrateType::Rlib));
    if is_bin && is_lib {
        return skip("ineligible: mixed bin and lib crate-types".to_string());
    }
    if is_lib && !config.no_rustc && !config.trace_rustc && invocation.emits.contains(&Emit::Metadata) {
        return skip(
            "deferred to rustc for .rmeta compatibility with downstream rustc crates (set NANORUST_NO_RUSTC=1 to force pure cold-front)"
                .to_string(),
        );
    }
    if invocation.source.is_empty() || !invocation.source.ends_with(".rs") {
        return skip("ineligible: missing .rs source root".to_string());
    }
    let root_path = PathBuf::from(absolute(cwd, &invocation.source));
    let edition = parse_cold_edition(args);
    let cfg = parse_cold_cfgs(args);
    let ws_specs = cold_workspace_deps(&root_path);
    let ws_dep_names: std::collections::BTreeSet<String> = ws_specs.iter().map(|(name, _)| name.clone()).collect();
    let (mut dep_records, mut loaded_dep_names, mut extern_aliases) =
        load_cold_dep_records(&config.home, cwd, invocation, &ws_dep_names, true);
    let compute_missing = |loaded: &std::collections::BTreeSet<String>| -> Vec<String> {
        invocation
            .externs
            .iter()
            .filter(|ext| {
                !ext.path
                    .as_deref()
                    .is_some_and(|p| p.ends_with(".so") || p.ends_with(".dylib") || p.ends_with(".dll"))
            })
            .map(|ext| ext.name.clone())
            .filter(|name| !loaded.contains(name) && !ws_dep_names.contains(name))
            .collect()
    };
    let mut missing_deps = compute_missing(&loaded_dep_names);
    if !missing_deps.is_empty() {
        let pending_rmetas: Vec<(String, PathBuf)> = invocation
            .externs
            .iter()
            .filter(|ext| missing_deps.iter().any(|m| m == &ext.name))
            .filter_map(|ext| {
                let p = ext.path.as_deref()?;
                p.ends_with(".rmeta").then(|| (ext.name.clone(), PathBuf::from(absolute(cwd, p))))
            })
            .collect();
        if !pending_rmetas.is_empty() {
            let wait_start = Instant::now();
            let wait_limit = std::time::Duration::from_millis(3000);
            while !missing_deps.is_empty() && wait_start.elapsed() < wait_limit {
                let still_in_flight = pending_rmetas.iter().any(|(name, rmeta)| {
                    if !missing_deps.iter().any(|m| m == name) {
                        return false;
                    }
                    let rlib_done = rmeta.with_extension("rlib").is_file();
                    let nrx_beside = rmeta.with_extension("nrx").is_file();
                    !rlib_done && !nrx_beside
                });
                if !still_in_flight {
                    break;
                }
                std::thread::sleep(std::time::Duration::from_millis(5));
                (dep_records, loaded_dep_names, extern_aliases) = load_cold_dep_records(&config.home, cwd, invocation, &ws_dep_names, true);
                missing_deps = compute_missing(&loaded_dep_names);
            }
            if !missing_deps.is_empty() {
                (dep_records, loaded_dep_names, extern_aliases) = load_cold_dep_records(&config.home, cwd, invocation, &ws_dep_names, true);
                missing_deps = compute_missing(&loaded_dep_names);
            }
        }
    }
    if !missing_deps.is_empty() && !config.no_rustc {
        return skip(format!("missing_deps=[{}]", missing_deps.join(", ")));
    }
    let source_text = match fs::read_to_string(&root_path) {
        Ok(text) => text,
        Err(error) => return skip(format!("cannot read {}: {error}", root_path.display())),
    };
    let env_vars = cold_cargo_env(&root_path);
    let disk_read = |path: &str| fs::read(path).ok();
    let menv = nanorust_front::macros::MacroEnv {
        env: Some(&env_vars),
        read_file: Some(&disk_read),
    };
    let mut macro_lib = nanorust_syntax::expand::Library::default();
    if !dep_records.is_empty() {
        nanorust_front::program::load_dep_macros(&dep_records, &mut macro_lib, edition);
    }
    let mut loaded_sources: Vec<PathBuf> = vec![root_path.clone()];
    let root_canon = fs::canonicalize(&root_path).ok();
    let root_dir_canon = root_path.parent().and_then(|dir| fs::canonicalize(dir).ok());
    let shares_dir = root_dir_canon.as_ref().is_some_and(|rd| {
        ws_specs
            .iter()
            .any(|(_, dep_root)| dep_root.parent().and_then(|dir| fs::canonicalize(dir).ok()).as_ref() == Some(rd))
    });
    let mut macro_use_mods: std::collections::BTreeSet<String> = nanorust_front::program::collect_macro_use_modules(&source_text)
        .into_iter()
        .collect();
    let mut raw_sources: Vec<(PathBuf, String)> = Vec::new();
    if !shares_dir && let Some(root_dir) = root_path.parent() {
        let mut stack = vec![root_dir.to_path_buf()];
        while let Some(dir) = stack.pop() {
            let Ok(entries) = fs::read_dir(&dir) else { continue };
            let mut paths: Vec<PathBuf> = entries.filter_map(|e| e.ok().map(|e| e.path())).collect();
            paths.sort();
            for path in paths {
                if path.is_dir() {
                    stack.push(path);
                } else if path.extension().and_then(|e| e.to_str()) == Some("rs")
                    && let Ok(text) = fs::read_to_string(&path)
                {
                    if text.contains("macro_use") {
                        for m in nanorust_front::program::collect_macro_use_modules(&text) {
                            macro_use_mods.insert(m);
                        }
                    }
                    if path != root_path {
                        raw_sources.push((path, text));
                    }
                }
            }
        }
        if source_text.contains("macro_rules!") {
            macro_lib.add_crate_source_edition("crate", "", &source_text, edition);
        }
        for (path, text) in &raw_sources {
            if text.contains("macro_rules!") {
                let rel = path.strip_prefix(root_dir).ok().and_then(|r| r.to_str()).unwrap_or("");
                let module = nanorust_syntax::expand::module_of(rel);
                macro_lib.add_crate_source_edition("crate", &module, text, edition);
                let leaf = module.rsplit("::").next().unwrap_or(&module);
                if !module.is_empty() && (macro_use_mods.contains(&module) || macro_use_mods.contains(leaf)) {
                    macro_lib.add_crate_source_edition("crate", "", text, edition);
                }
            }
        }
    } else if source_text.contains("macro_rules!") {
        macro_lib.add_crate_source_edition("crate", "", &source_text, edition);
    }
    let mut workspace_deps: Vec<nanorust_front::program::WorkspaceDep> = Vec::with_capacity(ws_specs.len());
    let mut exported_macros: Vec<(String, String, String)> = Vec::new();
    for (dep_name, dep_root) in ws_specs {
        let already_in_nrx = loaded_dep_names.contains(&dep_name);
        let Ok(dep_root_src) = fs::read_to_string(&dep_root) else {
            continue;
        };
        if already_in_nrx {
            if dep_root_src.contains("macro_rules!") {
                macro_lib.add_crate_source_edition(&dep_name, "", &dep_root_src, edition);
                exported_macros.push((dep_name.clone(), String::new(), dep_root_src));
            }
            continue;
        }
        loaded_sources.push(dep_root.clone());
        let mut dep_lib = nanorust_syntax::expand::Library::default();
        if !already_in_nrx {
            for (ecrate, emod, etext) in &exported_macros {
                dep_lib.add_crate_source_edition(ecrate, emod, etext, edition);
            }
        }
        let mut dep_files_raw = Vec::new();
        let mut dep_macro_use: std::collections::BTreeSet<String> = nanorust_front::program::collect_macro_use_modules(&dep_root_src)
            .into_iter()
            .collect();
        if let Some(dep_dir) = dep_root.parent() {
            let mut stack = vec![dep_dir.to_path_buf()];
            while let Some(dir) = stack.pop() {
                let Ok(entries) = fs::read_dir(&dir) else { continue };
                let mut paths: Vec<PathBuf> = entries.filter_map(|e| e.ok().map(|e| e.path())).collect();
                paths.sort();
                for path in paths {
                    if path.is_dir() {
                        stack.push(path);
                    } else if path.extension().and_then(|e| e.to_str()) == Some("rs")
                        && root_canon
                            .as_ref()
                            .is_none_or(|rc| fs::canonicalize(&path).ok().as_ref() != Some(rc))
                        && let Ok(text) = fs::read_to_string(&path)
                    {
                        if text.contains("macro_use") {
                            for m in nanorust_front::program::collect_macro_use_modules(&text) {
                                dep_macro_use.insert(m);
                            }
                        }
                        if !already_in_nrx && path != dep_root {
                            dep_files_raw.push((path, text));
                        }
                    }
                }
            }
            if dep_root_src.contains("macro_rules!") {
                if !already_in_nrx {
                    dep_lib.add_crate_source_edition("crate", "", &dep_root_src, edition);
                }
                macro_lib.add_crate_source_edition(&dep_name, "", &dep_root_src, edition);
                exported_macros.push((dep_name.clone(), String::new(), dep_root_src.clone()));
            }
            for (path, text) in &dep_files_raw {
                if text.contains("macro_rules!") {
                    let rel = path.strip_prefix(dep_dir).ok().and_then(|r| r.to_str()).unwrap_or("");
                    let module = nanorust_syntax::expand::module_of(rel);
                    if !already_in_nrx {
                        dep_lib.add_crate_source_edition("crate", &module, text, edition);
                        let leaf = module.rsplit("::").next().unwrap_or(&module);
                        if !module.is_empty() && (dep_macro_use.contains(&module) || dep_macro_use.contains(leaf)) {
                            dep_lib.add_crate_source_edition("crate", "", text, edition);
                        }
                    }
                    macro_lib.add_crate_source_edition(&dep_name, &module, text, edition);
                    exported_macros.push((dep_name.clone(), module, text.clone()));
                }
            }
        }
        if already_in_nrx {
            continue;
        }
        let dep_lib_ref = (!dep_lib.is_empty()).then_some(&dep_lib);
        let dep_root_str = dep_root.to_string_lossy().into_owned();
        let dep_root_sf =
            nanorust_front::program::expand_file_with_library(&dep_root_str, &dep_root_src, edition, true, Some(&cfg), &menv, dep_lib_ref);
        let mut dep_map = std::collections::BTreeMap::new();
        for (path, text) in dep_files_raw {
            loaded_sources.push(path.clone());
            let path_str = path.to_string_lossy().into_owned();
            let sf = nanorust_front::program::expand_file_with_library(&path_str, &text, edition, true, Some(&cfg), &menv, dep_lib_ref);
            dep_map.insert(path, sf);
        }
        workspace_deps.push(nanorust_front::program::WorkspaceDep {
            name: dep_name,
            root: dep_root_sf,
            files: dep_map,
        });
    }
    let lib_ref = (!macro_lib.is_empty()).then_some(&macro_lib);
    let root_str = root_path.to_string_lossy().into_owned();
    let root = nanorust_front::program::expand_file_with_library(&root_str, &source_text, edition, true, Some(&cfg), &menv, lib_ref);
    let mut preloaded = std::collections::HashMap::with_capacity(raw_sources.len());
    for (path, text) in raw_sources {
        let path_str = path.to_string_lossy().into_owned();
        let sf = nanorust_front::program::expand_file_with_library(&path_str, &text, edition, true, Some(&cfg), &menv, lib_ref);
        preloaded.insert(path, sf);
    }
    let mut load = |parent: &str, name: &str, prefix: &str| -> Option<nanorust_front::collect::SourceFile> {
        let parent_path = Path::new(parent);
        let dir = parent_path.parent()?;
        let stem = parent_path.file_stem()?.to_str()?;
        let base = if matches!(stem, "lib" | "main" | "mod") {
            dir.to_path_buf()
        } else {
            dir.join(stem)
        };
        let mut candidates = vec![base.join(format!("{name}.rs")), base.join(name).join("mod.rs")];
        let mut inline_segs: Vec<&str> = prefix
            .split("::")
            .filter_map(|seg| seg.strip_prefix("mod "))
            .filter(|seg| !seg.is_empty())
            .collect();
        if inline_segs.last().copied() == Some(name) {
            inline_segs.pop();
        }
        if !inline_segs.is_empty() {
            let mut sub = dir.to_path_buf();
            for seg in &inline_segs {
                sub.push(seg);
            }
            candidates.push(sub.join(format!("{name}.rs")));
            candidates.push(sub.join(name).join("mod.rs"));
            if !matches!(stem, "lib" | "main" | "mod") {
                let mut sub2 = dir.join(stem);
                for seg in &inline_segs {
                    sub2.push(seg);
                }
                candidates.push(sub2.join(format!("{name}.rs")));
                candidates.push(sub2.join(name).join("mod.rs"));
            }
        }
        for candidate in candidates {
            if let Some(sf) = preloaded.remove(&candidate) {
                loaded_sources.push(candidate);
                return Some(sf);
            }
            if let Ok(text) = fs::read_to_string(&candidate) {
                loaded_sources.push(candidate.clone());
                let path_str = candidate.to_string_lossy().into_owned();
                return Some(nanorust_front::program::expand_file_with_library(
                    &path_str,
                    &text,
                    edition,
                    true,
                    Some(&cfg),
                    &menv,
                    lib_ref,
                ));
            }
        }
        let target_rs = format!("{name}.rs");
        let mut fallback_matches: Vec<PathBuf> = preloaded
            .keys()
            .filter(|p| {
                p.starts_with(dir)
                    && (p.file_name().and_then(|n| n.to_str()) == Some(target_rs.as_str())
                        || (p.file_name().and_then(|n| n.to_str()) == Some("mod.rs")
                            && p.parent().and_then(|par| par.file_name()).and_then(|n| n.to_str()) == Some(name)))
            })
            .cloned()
            .collect();
        fallback_matches.sort();
        if let Some(found) = fallback_matches.into_iter().next()
            && let Some(sf) = preloaded.remove(&found)
        {
            loaded_sources.push(found);
            return Some(sf);
        }
        None
    };
    let mut panic_symbols = std::collections::BTreeMap::new();
    if let Some(syslib) = sysroot_lib_dir(rustc, !config.no_rustc)
        && let Some(prefix) = cached_alloc_shim_prefix(&syslib)
    {
        panic_symbols.insert(
            "__rust_alloc".to_string(),
            (
                format!("{prefix}12___rust_alloc"),
                nanorust_ir::Signature::new(&[nanorust_ir::Type::I64, nanorust_ir::Type::I64], &[nanorust_ir::Type::Ptr]),
            ),
        );
        panic_symbols.insert(
            "__rust_dealloc".to_string(),
            (
                format!("{prefix}14___rust_dealloc"),
                nanorust_ir::Signature::new(&[nanorust_ir::Type::Ptr, nanorust_ir::Type::I64, nanorust_ir::Type::I64], &[]),
            ),
        );
        panic_symbols.insert(
            "__rust_realloc".to_string(),
            (
                format!("{prefix}14___rust_realloc"),
                nanorust_ir::Signature::new(
                    &[
                        nanorust_ir::Type::Ptr,
                        nanorust_ir::Type::I64,
                        nanorust_ir::Type::I64,
                        nanorust_ir::Type::I64,
                    ],
                    &[nanorust_ir::Type::Ptr],
                ),
            ),
        );
        panic_symbols.insert(
            "__rust_alloc_zeroed".to_string(),
            (
                format!("{prefix}19___rust_alloc_zeroed"),
                nanorust_ir::Signature::new(&[nanorust_ir::Type::I64, nanorust_ir::Type::I64], &[nanorust_ir::Type::Ptr]),
            ),
        );
        if let Some(cleanup_sym) = cached_catch_unwind_cleanup(&syslib) {
            panic_symbols.insert(
                "__std_catch_unwind_cleanup".to_string(),
                (
                    cleanup_sym,
                    nanorust_ir::Signature::new(&[nanorust_ir::Type::Ptr], &[nanorust_ir::Type::Ptr, nanorust_ir::Type::Ptr]),
                ),
            );
        }
    }
    let cold_config = nanorust_front::program::ColdConfig {
        crate_name: crate_name.clone(),
        cfg: Some(cfg.clone()),
        overflow_checks: true,
        panic_symbols,
        workspace_deps,
    };
    let full_diag = crate::config::env_flag("NANORUST_FRONT_VERBOSE");
    let fail_fast = !config.no_rustc && !full_diag;
    let built = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        nanorust_front::program::build_crate_with_deps_timed_aliases(root, &mut load, dep_records, cold_config, &extern_aliases, fail_fast)
    }));
    let (mut program, _) = match built {
        Ok(Ok(built)) => built,
        Ok(Err(error)) => return skip(format!("nanorust-front error: {error:?}")),
        Err(payload) => {
            let msg = payload
                .downcast_ref::<&str>()
                .copied()
                .or_else(|| payload.downcast_ref::<String>().map(String::as_str))
                .unwrap_or("unknown panic");
            return skip(format!("nanorust-front panicked: {msg}"));
        }
    };
    if program.signature_errors > 0 || !program.refused.is_empty() || program.unresolved_extern_calls > 0 {
        return skip(format_cold_refusals(&program, &missing_deps));
    }
    if is_lib && !config.no_rustc && invocation.emits.contains(&Emit::Metadata) {
        return skip(format!(
            "cold-front compiled cleanly (bodies={} lowered={} mono={}), deferred to rustc for .rmeta compatibility with downstream rustc crates (set NANORUST_NO_RUSTC=1 to force pure cold-front)",
            program.bodies, program.lowered, program.monomorphized
        ));
    }
    if is_bin {
        wrap_void_main_for_bin(&mut program.module);
    }
    let obj_bytes = match nanorust_front::patch::compile_object(&program.module) {
        Ok(bytes) if bytes.len() >= 64 && &bytes[0..4] == b"\x7fELF" => bytes,
        Ok(_) => return skip("nanorust-front emitted invalid ELF object".to_string()),
        Err(error) => return skip(format!("compile_object failed: {error}")),
    };
    let explicit_out = parse_explicit_output(args).map(|p| PathBuf::from(absolute(cwd, &p)));
    let out_dir = if !invocation.out_dir.is_empty() {
        PathBuf::from(absolute(cwd, &invocation.out_dir))
    } else if let Some(out) = &explicit_out {
        out.parent().unwrap_or_else(|| Path::new(cwd)).to_path_buf()
    } else {
        PathBuf::from(cwd)
    };
    if let Err(error) = fs::create_dir_all(&out_dir) {
        return skip(format!("cannot create out_dir {}: {error}", out_dir.display()));
    }
    let mut dep_paths = Vec::new();
    let mut primary_out: Option<PathBuf> = None;
    let mut emitted_artifacts: Vec<(PathBuf, &'static str)> = Vec::new();
    if let Some(out_path) = explicit_out {
        if out_path.extension().and_then(|ext| ext.to_str()) == Some("o") {
            if let Err(error) = write_atomic(&out_path, &obj_bytes, 0o644) {
                return skip(format!("cannot write {}: {error}", out_path.display()));
            }
        } else if is_bin {
            if let Err(error) = link_cold_binary(config, rustc, cwd, invocation, &out_dir, &obj_bytes, &out_path) {
                return skip(error);
            }
        } else {
            let archive = build_gnu_archive(&obj_bytes);
            if let Err(error) = write_atomic(&out_path, &archive, 0o644) {
                return skip(format!("cannot write {}: {error}", out_path.display()));
            }
        }
        primary_out = Some(out_path.clone());
        emitted_artifacts.push((out_path, "link"));
    } else {
        let outputs = invocation.outputs();
        if outputs.is_empty() {
            return skip("no output paths derived from invocation".to_string());
        }
        let mut rlib_cache: Option<Vec<u8>> = None;
        for (emit, name) in outputs {
            let path = out_dir.join(&name);
            match emit {
                Emit::DepInfo => {
                    dep_paths.push(path);
                }
                Emit::Metadata => {
                    let archive = rlib_cache.get_or_insert_with(|| build_gnu_archive(&obj_bytes));
                    if let Err(error) = write_atomic(&path, archive, 0o644) {
                        return skip(format!("cannot write {}: {error}", path.display()));
                    }
                    if primary_out.is_none() {
                        primary_out = Some(path.clone());
                    }
                    emitted_artifacts.push((path, "metadata"));
                }
                Emit::Link => {
                    if is_bin {
                        if let Err(error) = link_cold_binary(config, rustc, cwd, invocation, &out_dir, &obj_bytes, &path) {
                            return skip(error);
                        }
                    } else {
                        let archive = rlib_cache.get_or_insert_with(|| build_gnu_archive(&obj_bytes));
                        if let Err(error) = write_atomic(&path, archive, 0o644) {
                            return skip(format!("cannot write {}: {error}", path.display()));
                        }
                    }
                    primary_out = Some(path.clone());
                    emitted_artifacts.push((path, "link"));
                }
            }
        }
    }
    if is_lib && let Some(primary) = primary_out.as_deref() {
        let mut nrx_bytes = Vec::new();
        nanorust_front::program::emit_nrx_record_into(&mut program, &crate_name, &mut nrx_bytes);
        if !nrx_bytes.is_empty() {
            let nrx_beside = primary.with_extension("nrx");
            let _ = write_atomic(&nrx_beside, &nrx_bytes, 0o644);
        }
    }
    if let Some(primary) = primary_out.as_deref() {
        for dep_path in dep_paths {
            if let Err(error) = write_cold_dep_info(&dep_path, primary, &loaded_sources) {
                return skip(format!("cannot write dep-info {}: {error}", dep_path.display()));
            }
            emitted_artifacts.push((dep_path, "dep-info"));
        }
    }
    let mut stderr = Vec::new();
    for (path, emit) in &emitted_artifacts {
        if let Some(line) = emit_cargo_artifact_json(args, path, emit) {
            stderr.extend_from_slice(line.as_bytes());
            stderr.push(b'\n');
        }
    }
    ColdFrontOutcome::Compiled {
        elapsed_ms: started.elapsed().as_millis(),
        bodies: program.bodies,
        lowered: program.lowered,
        monomorphized: program.monomorphized,
        stderr,
    }
}
