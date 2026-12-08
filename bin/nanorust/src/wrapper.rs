use crate::config::Config;
use crate::store::{Store, append_line, io_at, mtime_nanos, replace_bytes, write_atomic};
use crate::toolchain::{self, Toolchain};
use nanorust::derive::{self, Facts, Identity, Kind, absolute, under};
use nanorust::invocation::{self, Emit, Invocation};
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
                std::env::var("NANORUST_IR_LIBRARIES").map_or(true, |value| value != "0"),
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

pub const ATTEMPT_SECONDS_DEFAULT: u64 = 600;
pub const FRONTEND_THREADS_MAX: usize = 8;

fn frontend_flags(invocation: &Invocation) -> Vec<String> {
    let mut flags = Vec::new();
    let threads = match std::env::var("NANORUST_THREADS").ok().and_then(|text| text.parse::<usize>().ok()) {
        Some(threads) => threads,
        None => std::thread::available_parallelism()
            .map_or(1, |cores| cores.get())
            .min(FRONTEND_THREADS_MAX),
    };
    let user_threads = invocation.args.iter().any(|arg| arg.contains("threads="));
    if threads > 1 && !user_threads {
        flags.push(format!("-Zthreads={threads}"));
    }
    if mold_linker(invocation) {
        flags.push("-Clinker-features=-lld".to_string());
        flags.push("-Clink-arg=-fuse-ld=mold".to_string());
        if let Some(shim) = nanorust_linker_shim() {
            flags.push(format!("-Clink-arg=-B{}", shim.display()));
        }
    }
    if let Ok(extra) = std::env::var("NANORUST_RUSTC_FLAGS") {
        flags.extend(extra.split_whitespace().map(str::to_string));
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

fn nanorust_linker_shim() -> Option<std::path::PathBuf> {
    let linker = nanorust_linker()?;
    let directory = linker.parent()?.join(LINKER_SHIM_DIRECTORY);
    let shim = directory.join("ld.mold");
    if std::fs::read_link(&shim).ok().as_deref() == Some(linker.as_path()) {
        return Some(directory);
    }
    std::fs::create_dir_all(&directory).ok()?;
    let staged = directory.join(format!("ld.mold.{}", std::process::id()));
    let _ = std::fs::remove_file(&staged);
    std::os::unix::fs::symlink(&linker, &staged).ok()?;
    std::fs::rename(&staged, &shim).ok()?;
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
    for (name, value) in env {
        command.env(name, value);
    }
    let mut child = command.spawn()?;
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

#[allow(clippy::too_many_arguments)]
fn run_streaming_with(
    rustc: &str,
    args: &[String],
    extra: &[String],
    env: &[(&str, String)],
    rewrite: Option<(&str, &str)>,
    skip: &std::collections::BTreeSet<Vec<u8>>,
    limit: Option<std::time::Duration>,
    hold_errors: bool,
) -> std::io::Result<Streamed> {
    let mut command = rustc_command(rustc);
    command.args(args).args(extra).stdout(Stdio::piped()).stderr(Stdio::piped());
    for (name, value) in env {
        command.env(name, value);
    }
    let mut child = command.spawn()?;
    let pid = child.id();
    let (done_sender, done_receiver) = std::sync::mpsc::channel::<()>();
    let watchdog = limit.map(|limit| {
        std::thread::spawn(move || {
            if done_receiver.recv_timeout(limit).is_err() {
                let _ = Command::new("kill").args(["-KILL", &pid.to_string()]).status();
                return true;
            }
            false
        })
    });
    let out_rewrite = rewrite.map(|(from, to)| (from.as_bytes().to_vec(), to.as_bytes().to_vec()));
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
            let chunk = match &out_rewrite {
                Some((from, to)) => replace_bytes(&line, from, to),
                None => line.clone(),
            };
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
        let rewritten = match rewrite {
            Some((from, to)) => replace_bytes(&line, from.as_bytes(), to.as_bytes()),
            None => line.clone(),
        };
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
    let mut out = Vec::new();
    let mut index = 0usize;
    while index < args.len() {
        let value = if args[index] == "-L" {
            index += 1;
            args.get(index).map(String::as_str)
        } else {
            args[index].strip_prefix("-L")
        };
        if let Some(path) = value.and_then(|value| value.strip_prefix("native=").or_else(|| value.strip_prefix("all="))) {
            out.push(PathBuf::from(path));
        }
        index += 1;
    }
    out
}

fn wait_native(args: &[String]) {
    if std::env::var("NANORUST_NATIVE_PENDING").is_ok_and(|value| value == "1")
        && let Err(reason) = crate::native::wait_for(&native_dirs(args))
    {
        eprintln!("nanorust: warning: {reason}");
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
    let streamed = run_streaming_with(rustc, args, extra, env, rewrite, &std::collections::BTreeSet::new(), None, false)?;
    Ok((streamed.code, streamed.stdout, streamed.stderr))
}

fn in_process_fallback(stderr: &[u8], crate_name: &str) -> Option<String> {
    let prefix = format!("{}{crate_name} built with LLVM: ", policy::WARNING_PREFIX);
    String::from_utf8_lossy(stderr)
        .lines()
        .find_map(|line| line.strip_prefix(&prefix).map(str::to_string))
}

#[allow(clippy::too_many_arguments)]
fn compile_pipelined(
    rustc: &str,
    args: &[String],
    extra: &[String],
    env: &[(&str, String)],
    rewrite: Option<(&str, &str)>,
    backend: &str,
    crate_name: &str,
    retry: bool,
) -> Compiled {
    let mut with_backend = extra.to_vec();
    with_backend.push(format!("-Zcodegen-backend={backend}"));
    let empty = std::collections::BTreeSet::new();
    let attempt = match run_streaming_with(rustc, args, &with_backend, env, rewrite, &empty, Some(attempt_limit()), true) {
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
        match policy::classify(attempt.raw, &String::from_utf8_lossy(&attempt.stderr)) {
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
    eprintln!("{}", policy::warning_line(crate_name, &reason));
    if retry {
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
    let shown: std::collections::BTreeSet<Vec<u8>> = attempt.stderr.split_inclusive(|byte| *byte == b'\n').map(<[u8]>::to_vec).collect();
    wait_native(args);
    let mut fallback_env = env.to_vec();
    fallback_env.push(("NANORUST_DELEGATE_LLVM", "1".to_string()));
    match run_streaming_with(rustc, args, &with_backend, &fallback_env, rewrite, &shown, None, false) {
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

#[allow(clippy::too_many_arguments)]
fn compile(
    rustc: &str,
    args: &[String],
    llvm_args: &[String],
    extra: &[String],
    env: &[(&str, String)],
    rewrite: Option<(&str, &str)>,
    choice: &Choice,
    backend: Option<&str>,
    crate_name: &str,
    remembered: Option<&str>,
    pipelined: bool,
) -> Compiled {
    if *choice == Choice::Nanorust
        && let Some(reason) = remembered
    {
        eprintln!("{}", policy::warning_line(crate_name, reason));
        return match run_streaming(rustc, llvm_args, extra, env, rewrite) {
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
            rustc,
            args,
            extra,
            env,
            rewrite,
            backend.expect("nanorust choice has a backend"),
            crate_name,
            args != llvm_args,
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
            Ok(Buffered { raw, code, stdout, stderr }) => match policy::classify(raw, &String::from_utf8_lossy(&stderr)) {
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
                Failure::Unsupported(reason) => format!("unsupported: {reason}"),
                Failure::Backend(reason) => reason,
            },
            Err(error) if error.kind() == std::io::ErrorKind::TimedOut => error.to_string(),
            Err(error) => format!("cannot run rustc with the backend: {error}"),
        };
        let line = policy::warning_line(crate_name, &reason);
        eprintln!("{line}");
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
    args: Vec<String>,
    roots: Roots,
    cwd: String,
    pre_key: Digest,
    relocatable: Digest,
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
    let derived = derive::pre_key(invocation, &roots, cwd, &identity, &Machine::for_roots(store, &roots))?;
    let root_file = nanorust_syntax::crate_table::normalize(&absolute(cwd, &invocation.source));
    let syntax = match roots.get(Root::Ws) {
        Some(ws) if under(&root_file, ws) => crate::neutral::analyze(&root_file, crate::neutral::edition_of(&invocation.args), ws),
        _ => crate::neutral::Syntax::default(),
    };
    Ok(Prepared {
        neutral: syntax.eligible,
        syntax: syntax.record,
        args: derived.args,
        roots,
        cwd: cwd.to_string(),
        pre_key: derived.pre_key,
        relocatable: derived.relocatable,
        strip_lto: plan.strip_lto,
    })
}

pub const MONO_DIRECTORY: &str = "nanorust-mono";

fn syntax_table_path(store: &Store, prepared: &Prepared) -> PathBuf {
    store.layout.root.join("tables").join(prepared.pre_key.hex())
}

fn lookup(store: &Store, prepared: &Prepared) -> Option<(Digest, Action, Digest)> {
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
            return Some((action_key, action, program));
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
        .filter(|name| !name.ends_with(RECORD_EXTENSION))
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
    hold_all: bool,
    backend: Backend,
    fallback: Option<String>,
    stdout: Vec<u8>,
    stderr: Vec<u8>,
    started_nanos: i128,
}

fn recording(invocation: &Invocation, prepared: &Prepared, compiled: &Compiled, started: SystemTime) -> Recording {
    Recording {
        neutral: prepared.neutral.clone(),
        roots: prepared.roots.clone(),
        cwd: prepared.cwd.clone(),
        pre_key: prepared.pre_key,
        relocatable: prepared.relocatable,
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
    let out_dir = PathBuf::from(absolute(&prepared.cwd, &invocation.out_dir));
    let mut held = [false; 4];
    let mut outputs = Vec::new();
    let mut dep_info_text = None;
    let mut produced = invocation.outputs();
    if let Some(name) = fresh_record(invocation, &out_dir, started) {
        produced.push((Emit::Metadata, name));
    }
    for (emit, name) in produced {
        let path = out_dir.join(&name);
        if emit == Emit::DepInfo {
            dep_info_text = Some(fs::read_to_string(&path).map_err(|error| io_at(&path)(error).to_string())?);
            continue;
        }
        let metadata = fs::metadata(&path).map_err(|error| io_at(&path)(error).to_string())?;
        let ws_alias = prepared
            .roots
            .get(Root::Ws)
            .filter(|ws| store.ws_alias_allowed(ws, prepared.roots.get(Root::Target)))
            .map(|ws| store.ws_alias_path(ws));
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
    conclude(
        store,
        &recording(invocation, prepared, compiled, started),
        outputs,
        held,
        &dep_info_text,
        clock,
    )
}

fn conclude(
    store: &Store,
    recording: &Recording,
    mut outputs: Vec<Output>,
    mut held: [bool; 4],
    dep_info_text: &str,
    clock: Instant,
) -> Result<(String, Digest, Digest), String> {
    outputs.sort_by(|left, right| left.name.cmp(&right.name));
    if recording.hold_all {
        held = [true; 4];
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
    Ok((detail, program, manifest_digest))
}

pub const DETACHED_RECORD_BYTES_MIN: u64 = 64 * 1024 * 1024;
pub const DETACHED_RECORD_HINT: &str = "nanorust-record";
pub const DETACHED_RECORD_SCHEMA: &str = "nanorust-detached-record-v1";
pub const DETACHED_OUTPUTS_MAX: usize = 64;

fn detachable(invocation: &Invocation, prepared: &Prepared) -> bool {
    let setting = std::env::var("NANORUST_DETACHED_RECORD").unwrap_or_default();
    if invocation.is_build_script() || setting == "0" {
        return false;
    }
    if setting == "all" {
        return true;
    }
    let out_dir = PathBuf::from(absolute(&prepared.cwd, &invocation.out_dir));
    let bytes: u64 = invocation
        .outputs()
        .iter()
        .filter(|(emit, _)| *emit != Emit::DepInfo)
        .filter_map(|(_, name)| fs::metadata(out_dir.join(name)).ok())
        .map(|metadata| metadata.len())
        .sum();
    bytes >= DETACHED_RECORD_BYTES_MIN
}

fn plain_file_name(name: &str) -> bool {
    !name.is_empty() && name != "." && name != ".." && !name.contains('/') && !name.contains('\n')
}

fn detach_record(
    store: &Store,
    invocation: &Invocation,
    prepared: &Prepared,
    compiled: &Compiled,
    started: SystemTime,
) -> Result<(), String> {
    let out_dir = PathBuf::from(absolute(&prepared.cwd, &invocation.out_dir));
    let staged = store.layout.tmp().join(crate::store::temporary_name(DETACHED_RECORD_HINT));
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
        let mut dep_info = false;
        let mut produced = invocation.outputs();
        if let Some(name) = fresh_record(invocation, &out_dir, started) {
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
        Command::new(exe)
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
    if written.is_err() {
        let _ = fs::remove_dir_all(&job);
    }
    written
}

pub fn run_record(args: &[String]) -> i32 {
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

fn recorded_job(job: &Path) -> Result<(), String> {
    let clock = Instant::now();
    let text = fs::read_to_string(job.join("job")).map_err(|error| error.to_string())?;
    let mut lines = text.lines();
    let mut next = || lines.next().ok_or_else(|| "short job".to_string());
    if next()? != DETACHED_RECORD_SCHEMA {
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
    let config = Config::from_env();
    let root = config.store.ok_or("store disabled")?;
    let store = Store::open_existing(&root).map_err(|error| error.to_string())?;
    let mut held = [false; 4];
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
        hold_all,
        backend,
        fallback,
        stdout: fs::read(job.join("stdout")).map_err(|error| error.to_string())?,
        stderr: fs::read(job.join("stderr")).map_err(|error| error.to_string())?,
        started_nanos,
    };
    let (_, _, manifest) = conclude(&store, &recording, outputs, held, &dep_info_text, clock)?;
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

fn log_event(
    config: &Config,
    store: Option<&Store>,
    event: &str,
    invocation: &Invocation,
    backend: Backend,
    elapsed_ms: u128,
    detail: &str,
) {
    let detail = detail.replace('\n', " ");
    let line = format!("{event} {} {} {elapsed_ms} {detail}", invocation.crate_name, backend.name());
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

pub const HOST_OPT_LEVEL: &str = "2";

fn host_speed(args: &[String]) -> Option<Vec<String>> {
    let crates = std::env::var("NANORUST_HOST_CRATES").ok()?;
    let invocation = invocation::parse(args).ok()?;
    let config = Config::from_env();
    let host_unit = invocation.is_build_script() || invocation.is_proc_macro();
    let listed = crates.split(',').any(|name| name == invocation.crate_name) || (host_unit && !config.host_units_llvm);
    if !listed || invocation.test || (host_unit && config.host_units_llvm) || !invocation.generates_code() {
        return None;
    }
    let llvm_listed = config.llvm_crates.iter().any(|name| name == &invocation.crate_name || name == "*");
    if invocation.codegen_backend.is_some() || config.mode == policy::Mode::Llvm || llvm_listed {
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
    let ir_libraries = std::env::var("NANORUST_IR_LIBRARIES").map_or(true, |value| value != "0");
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
    let clean = |text: &str| !text.contains(UNIT_FIELD) && !text.contains(UNIT_RECORD) && !text.contains('\n');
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
    note_unit(rustc, args);
    let host_args = host_speed(args);
    let args = host_args.as_deref().unwrap_or(args);
    let invocation = match invocation::parse(args) {
        Ok(invocation) => invocation,
        Err(_) if args.iter().any(|arg| arg == "-vV") => return version_with_backend(rustc, args),
        Err(_) => return exec_plain(rustc, args),
    };
    let config = Config::from_env();
    let clock = Instant::now();
    let started = SystemTime::now();
    let toolchain = toolchain::identify(&config.home, Path::new(rustc));
    let backend_matches = match (&config.backend_commit, &toolchain) {
        (Some(commit), Ok(toolchain)) => crate::config::commit_of(&toolchain.version) == Some(commit.as_str()),
        (Some(_), Err(_)) => false,
        (None, _) => true,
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
        if let Some(ws) = prepared.roots.get(Root::Ws) {
            extra.push(crate::incremental::ws_remap(ws, &prepared.cwd, REMAPPED_WS));
        }
        if let Some(target) = prepared.roots.get(Root::Target)
            && !prepared.roots.get(Root::Ws).is_some_and(|ws| under(target, ws))
        {
            extra.push(format!("--remap-path-prefix={target}={REMAPPED_TARGET}"));
        }
        if !invocation.args.iter().any(|arg| arg.contains("binary-dep-depinfo")) {
            extra.push("-Zbinary-dep-depinfo".to_string());
        }
        if crate::fastpath::enabled()
            && let Some(target) = prepared.roots.get(Root::Target)
        {
            let directory = crate::fastpath::export_directory(target);
            if fs::create_dir_all(&directory).is_ok() {
                unsafe {
                    std::env::set_var("NANORUST_EXPORT", &directory);
                    std::env::set_var("NANORUST_EXPORT_EXTERN", "missing");
                }
            }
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
        .filter(|reason| !reason.is_empty());
    let remember = |compiled: &Compiled| {
        if remembered.is_none()
            && let (Some(path), Some(reason)) = (&fallback_memo, &compiled.fallback)
        {
            let _ = write_atomic(
                path,
                format!(
                    "{reason}
"
                )
                .as_bytes(),
                0o644,
            );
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
            if let Some((action_key, action, program)) = found {
                if let Some(mirror) = &mirror {
                    let mut blobs: Vec<Digest> = action.outputs.iter().map(|output| output.digest).collect();
                    blobs.extend(action.dep_info);
                    if let Err(error) = mirror.pull_blobs(store, &blobs)
                        && config.debug
                    {
                        eprintln!("nanorust: debug: {}: {error}", invocation.crate_name);
                    }
                }
                match restore(store, &invocation, prepared, &action) {
                    Ok((stdout, stderr)) => {
                        store.touch_action(&action_key);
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
                        if remote_hit {
                            detail = format!("remote {detail}");
                        }
                        log_event(
                            &config,
                            Some(store),
                            "hit",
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
            let tables = syntax_table_path(store, prepared);
            let previous_table = fs::read(&tables).ok().filter(|_| !prepared.syntax.is_empty());
            let edit = previous_table
                .as_ref()
                .and_then(|previous| crate::neutral::classify(previous, &prepared.syntax));
            if std::env::var("NANORUST_FASTPATH_DRY_RUN").is_ok_and(|value| value == "1")
                && crate::fastpath::enabled()
                && let (Some(crate::neutral::EditClass::Functions(_)), Some(previous), Some(incremental), Some(target)) =
                    (&edit, &previous_table, &invocation.incremental, prepared.roots.get(Root::Target))
                && let Some(session) =
                    crate::fastpath::latest_session(Path::new(&absolute(&prepared.cwd, incremental)), &invocation.crate_name)
            {
                let changed = crate::neutral::changed_functions(previous, &prepared.syntax);
                let root_file = absolute(&prepared.cwd, &invocation.source);
                let overflow = invocation
                    .args
                    .iter()
                    .any(|arg| arg == "overflow-checks=on" || arg == "debug-assertions=on" || arg.ends_with("overflow-checks=on"));
                match crate::fastpath::dry_run(&session, &crate::fastpath::export_directory(target), &root_file, &changed, overflow) {
                    Ok(run) => {
                        eprintln!(
                            "nanorust: fastpath dry run: {}: {} bodies ours, {} refused; {} of {} changed functions refused; {} ms",
                            invocation.crate_name,
                            run.accepted,
                            run.refused,
                            run.changed_refused.len(),
                            run.changed,
                            run.millis
                        );
                        for line in run.changed_refused.iter().take(crate::fastpath::REASONS_SHOWN_MAX) {
                            eprintln!("nanorust: fastpath refused {line}");
                        }
                    }
                    Err(error) => eprintln!("nanorust: fastpath dry run: {}: {error}", invocation.crate_name),
                }
            }
            let edit_detail = edit.as_ref().map(|class| format!(" edit={}", class.name())).unwrap_or_default();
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
            let ws_alias = prepared
                .roots
                .get(Root::Ws)
                .filter(|ws| store.ws_alias_allowed(ws, prepared.roots.get(Root::Target)))
                .and_then(|ws| store.ensure_ws_alias(ws).ok().map(|alias| (ws.to_string(), alias)));
            let mut alias_env: Vec<(&str, String)> = Vec::new();
            if disable_incremental_linker(&invocation) {
                alias_env.push(("NANORUST_LD_INCREMENTAL", "0".to_string()));
            }
            let mut compile_extra = extra.clone();
            if let Some((ws, alias)) = &ws_alias {
                compile_extra.push(format!("--remap-path-prefix={alias}={REMAPPED_WS}"));
                for name in ["CARGO_MANIFEST_DIR", "CARGO_MANIFEST_PATH"] {
                    if let Ok(value) = std::env::var(name)
                        && under(&value, ws)
                    {
                        alias_env.push((name, format!("{alias}{}", &value[ws.len()..])));
                    }
                }
            }
            let rewrite = ws_alias.as_ref().map(|(ws, alias)| (alias.as_str(), ws.as_str()));
            let compiled = compile(
                rustc,
                args,
                &llvm_args,
                &compile_extra,
                &alias_env,
                rewrite,
                &choice,
                backend_argument.as_deref(),
                &invocation.crate_name,
                remembered.as_deref(),
                pipelined,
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
            if detachable(&invocation, prepared) && detach_record(store, &invocation, prepared, &compiled, started).is_ok() {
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
            let mut extra_env: Vec<(&str, String)> = Vec::new();
            if disable_incremental_linker(&invocation) {
                extra_env.push(("NANORUST_LD_INCREMENTAL", "0".to_string()));
            }
            let compiled = compile(
                rustc,
                args,
                &llvm_args,
                &extra,
                &extra_env,
                None,
                &choice,
                backend_argument.as_deref(),
                &invocation.crate_name,
                remembered.as_deref(),
                pipelined,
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
