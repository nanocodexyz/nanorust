use std::fs;
use std::io::Write;
use std::os::unix::process::CommandExt;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::time::{Duration, Instant};

pub const PENDING: &str = ".nanorust-pending";
pub const COMPILING: &str = ".nanorust-compiling";
pub const FAILED: &str = ".nanorust-failed";
pub const QUEUE: &str = ".nanorust-queue";
pub const FINALIZING: &str = ".nanorust-finalizing";

pub fn is_transient_name(name: &str) -> bool {
    name.ends_with(PENDING)
        || name.ends_with(COMPILING)
        || name.ends_with(QUEUE)
        || name.ends_with(FINALIZING)
        || name.ends_with(".nanorust-tmp.o")
        || name.ends_with(".nanorust-tmp.a")
}

fn background_disabled() -> bool {
    std::env::var("NANORUST_NATIVE_BG").is_ok_and(|value| value == "0")
        || std::env::var("NANORUST_NATIVE_PIPELINE").is_ok_and(|value| value == "0")
}
pub const POLL: Duration = Duration::from_millis(20);
pub const WAIT_SECONDS_DEFAULT: u64 = 1800;
pub const SOURCE_EXTENSIONS: [&str; 7] = ["c", "cc", "cpp", "cxx", "S", "s", "C"];
pub const RECORD: char = '\u{1e}';

pub fn pipeline_on() -> bool {
    std::env::var("NANORUST_NATIVE_PENDING").is_ok_and(|value| value == "1")
}

fn with_suffix(path: &Path, suffix: &str) -> PathBuf {
    let mut text = path.as_os_str().to_owned();
    text.push(suffix);
    PathBuf::from(text)
}

fn exec(program: &str, args: &[String]) -> i32 {
    let error = Command::new(program).args(args).exec();
    eprintln!("nanorust: cannot run {program}: {error}");
    1
}

fn real(name: &str, fallback: &str) -> String {
    std::env::var(name)
        .ok()
        .filter(|value| !value.is_empty())
        .unwrap_or_else(|| fallback.to_string())
}

fn has_function_like_define(args: &[String]) -> bool {
    let mut iter = args.iter();
    while let Some(arg) = iter.next() {
        let def = if arg == "-D" {
            match iter.next() {
                Some(next) => next.as_str(),
                None => break,
            }
        } else if let Some(rest) = arg.strip_prefix("-D") {
            rest
        } else {
            continue;
        };
        let name = def.split('=').next().unwrap_or(def);
        if name.contains('(') {
            return true;
        }
    }
    false
}

fn backgroundable(args: &[String]) -> Option<(usize, PathBuf)> {
    if !args.iter().any(|arg| arg == "-c") || has_function_like_define(args) {
        return None;
    }
    let out_dir = PathBuf::from(std::env::var_os("OUT_DIR")?);
    let index = args.iter().position(|arg| arg == "-o")? + 1;
    let output = PathBuf::from(args.get(index)?);
    if output.extension().is_none_or(|extension| extension != "o") || !output.starts_with(&out_dir) {
        return None;
    }
    let sources: Vec<&String> = args
        .iter()
        .filter(|arg| {
            !arg.starts_with('-')
                && Path::new(arg)
                    .extension()
                    .is_some_and(|extension| SOURCE_EXTENSIONS.iter().any(|known| extension == *known))
        })
        .collect();
    if sources.len() != 1 {
        return None;
    }
    let name = output.file_name()?.to_str()?;
    let hashed = name.len() > 19 && name.as_bytes()[16] == b'-' && name[..16].bytes().all(|byte| byte.is_ascii_hexdigit());
    (hashed && Path::new(sources[0]).is_file()).then_some((index, output))
}

pub fn cc(invoked: &str, args: &[String]) -> i32 {
    let compiler = if invoked.ends_with("c++") {
        real("NANORUST_REAL_CXX", "c++")
    } else {
        real("NANORUST_REAL_CC", "cc")
    };
    if background_disabled() {
        return exec(&compiler, args);
    }
    let Some((index, output)) = backgroundable(args) else {
        if !args.iter().any(|arg| arg == "-c" || arg == "-E" || arg == "-S")
            && let Some(out_dir) = std::env::var_os("OUT_DIR")
            && let Err(reason) = wait_for_objects(&PathBuf::from(out_dir))
        {
            eprintln!("nanorust: warning: {reason}");
        }
        return exec(&compiler, args);
    };
    let compiling = with_suffix(&output, COMPILING);
    let _ = fs::remove_file(with_suffix(&output, FAILED));
    if fs::write(&compiling, b"").is_err() {
        return exec(&compiler, args);
    }
    let Ok(exe) = std::env::current_exe() else {
        let _ = fs::remove_file(&compiling);
        return exec(&compiler, args);
    };
    let mut child_args = vec!["__native-cc".to_string(), compiler.clone(), index.to_string()];
    child_args.extend(args.iter().cloned());
    let spawned = Command::new(exe)
        .args(&child_args)
        .env_remove("NANORUST_WRAPPER")
        .stdin(Stdio::null())
        .stdout(Stdio::null())
        .stderr(Stdio::null())
        .process_group(0)
        .spawn();
    match spawned {
        Ok(_) => 0,
        Err(_) => {
            let _ = fs::remove_file(&compiling);
            exec(&compiler, args)
        }
    }
}

pub fn run_cc(args: &[String]) -> i32 {
    let (Some(compiler), Some(index)) = (args.first(), args.get(1).and_then(|text| text.parse::<usize>().ok())) else {
        return 2;
    };
    let mut command_args: Vec<String> = args[2..].to_vec();
    let Some(output) = command_args.get(index).map(PathBuf::from) else {
        return 2;
    };
    let temporary = with_suffix(&output, ".nanorust-tmp.o");
    command_args[index] = temporary.to_string_lossy().into_owned();
    let result = Command::new(compiler).args(&command_args).stdin(Stdio::null()).output();
    let code = match result {
        Ok(result) if result.status.success() && fs::rename(&temporary, &output).is_ok() => 0,
        Ok(result) => {
            let mut text = result.stderr;
            text.extend_from_slice(&result.stdout);
            let _ = fs::write(with_suffix(&output, FAILED), &text);
            1
        }
        Err(error) => {
            let _ = fs::write(with_suffix(&output, FAILED), error.to_string());
            1
        }
    };
    let _ = fs::remove_file(&temporary);
    let _ = fs::remove_file(with_suffix(&output, COMPILING));
    code
}

fn pending_objects(args: &[String]) -> bool {
    args.iter().any(|arg| with_suffix(Path::new(arg), COMPILING).exists())
}

fn archive_of(args: &[String]) -> Option<PathBuf> {
    let operation = args.first()?;
    if operation.starts_with('-') && operation.len() > 1 && !operation.chars().skip(1).all(|c| c.is_ascii_alphabetic()) {
        return None;
    }
    args.iter().skip(1).find(|arg| !arg.starts_with('-')).map(PathBuf::from)
}

pub fn ar(args: &[String]) -> i32 {
    let archiver = real("NANORUST_REAL_AR", "ar");
    if background_disabled() {
        return exec(&archiver, args);
    }
    let Some(archive) = archive_of(args) else {
        return exec(&archiver, args);
    };
    let pending = with_suffix(&archive, PENDING);
    if !pending.exists() && !pending_objects(args) {
        return exec(&archiver, args);
    }
    let queue = with_suffix(&archive, QUEUE);
    let lock = match fs::File::options().create(true).append(true).open(&queue) {
        Ok(file) => file,
        Err(_) => return exec(&archiver, args),
    };
    if lock.lock().is_err() {
        return exec(&archiver, args);
    }
    let fresh = fs::File::options().write(true).create_new(true).open(&pending).is_ok();
    let line = format!("{}\n", args.join(&RECORD.to_string()));
    if (&lock).write_all(line.as_bytes()).is_err() {
        return 1;
    }
    if fresh {
        let parent = std::os::unix::process::parent_id();
        let Ok(exe) = std::env::current_exe() else { return 1 };
        let spawned = Command::new(exe)
            .args(["__native-ar", &archiver, &archive.to_string_lossy(), &parent.to_string()])
            .env_remove("NANORUST_WRAPPER")
            .stdin(Stdio::null())
            .stdout(Stdio::null())
            .stderr(Stdio::null())
            .process_group(0)
            .spawn();
        if spawned.is_err() {
            let _ = fs::remove_file(&pending);
            return 1;
        }
    }
    0
}

fn alive(pid: u32) -> bool {
    Path::new(&format!("/proc/{pid}")).exists()
}

fn take_queue(queue: &Path) -> Vec<Vec<String>> {
    let Ok(file) = fs::File::options().read(true).write(true).open(queue) else {
        return Vec::new();
    };
    if file.lock().is_err() {
        return Vec::new();
    }
    let text = fs::read_to_string(queue).unwrap_or_default();
    let _ = file.set_len(0);
    text.lines()
        .filter(|line| !line.is_empty())
        .map(|line| line.split(RECORD).map(str::to_string).collect())
        .collect()
}

pub fn run_ar(args: &[String]) -> i32 {
    let (Some(archiver), Some(archive), Some(parent)) = (
        args.first(),
        args.get(1).map(PathBuf::from),
        args.get(2).and_then(|text| text.parse::<u32>().ok()),
    ) else {
        return 2;
    };
    let pending = with_suffix(&archive, PENDING);
    let queue = with_suffix(&archive, QUEUE);
    let temporary = with_suffix(&archive, ".nanorust-tmp.a");
    let _ = fs::remove_file(&temporary);
    if archive.exists() {
        let _ = fs::copy(&archive, &temporary);
    }
    let archive_text = archive.to_string_lossy().into_owned();
    let temporary_text = temporary.to_string_lossy().into_owned();
    let mut failed = false;
    loop {
        let commands = take_queue(&queue);
        if commands.is_empty() {
            if !alive(parent) {
                let commands = take_queue(&queue);
                if commands.is_empty() {
                    break;
                }
                failed |= !run_commands(archiver, &commands, &archive_text, &temporary_text);
                continue;
            }
            std::thread::sleep(POLL);
            continue;
        }
        failed |= !run_commands(archiver, &commands, &archive_text, &temporary_text);
    }
    if !failed && temporary.exists() {
        failed = fs::rename(&temporary, &archive).is_err();
    }
    let _ = fs::remove_file(&temporary);
    let _ = fs::remove_file(&queue);
    let _ = fs::remove_file(&pending);
    if failed { 1 } else { 0 }
}

fn run_commands(archiver: &str, commands: &[Vec<String>], archive: &str, temporary: &str) -> bool {
    let mut ok = true;
    for command in commands {
        while command.iter().any(|arg| with_suffix(Path::new(arg), COMPILING).exists()) {
            std::thread::sleep(POLL);
        }
        if command.iter().any(|arg| with_suffix(Path::new(arg), FAILED).exists()) {
            ok = false;
            continue;
        }
        let rewritten: Vec<String> = command
            .iter()
            .map(|arg| if arg == archive { temporary.to_string() } else { arg.clone() })
            .collect();
        ok &= Command::new(archiver)
            .args(&rewritten)
            .stdin(Stdio::null())
            .stdout(Stdio::null())
            .stderr(Stdio::null())
            .status()
            .is_ok_and(|status| status.success());
    }
    ok
}

fn finalizing_alive(path: &Path) -> bool {
    let Ok(text) = fs::read_to_string(path) else {
        return false;
    };
    match text.trim().parse::<u32>() {
        Ok(pid) => alive(pid),
        Err(_) => true,
    }
}

pub fn pending_in(directories: &[PathBuf]) -> Vec<PathBuf> {
    let mut out = Vec::new();
    let mut stack: Vec<PathBuf> = directories.to_vec();
    while let Some(directory) = stack.pop() {
        let Ok(entries) = fs::read_dir(&directory) else { continue };
        for entry in entries.filter_map(Result::ok) {
            let name = entry.file_name();
            let name = name.to_string_lossy();
            if name.ends_with(PENDING) || name.ends_with(COMPILING) {
                out.push(entry.path());
            } else if name.ends_with(FINALIZING) {
                let path = entry.path();
                if finalizing_alive(&path) {
                    out.push(path);
                } else {
                    let _ = fs::remove_file(&path);
                }
            } else if entry.file_type().is_ok_and(|kind| kind.is_dir()) {
                stack.push(entry.path());
            }
        }
    }
    out.sort();
    out
}

pub fn find_failure_in(directories: &[PathBuf]) -> Option<PathBuf> {
    let mut found = Vec::new();
    let mut stack: Vec<PathBuf> = directories.to_vec();
    while let Some(directory) = stack.pop() {
        let Ok(entries) = fs::read_dir(&directory) else { continue };
        for entry in entries.filter_map(Result::ok) {
            let name = entry.file_name();
            if name.to_string_lossy().ends_with(FAILED) {
                found.push(entry.path());
            } else if entry.file_type().is_ok_and(|kind| kind.is_dir()) {
                stack.push(entry.path());
            }
        }
    }
    found.sort();
    found.into_iter().next()
}

pub fn has_transient_in(directories: &[PathBuf]) -> bool {
    let mut stack: Vec<PathBuf> = directories.to_vec();
    while let Some(directory) = stack.pop() {
        let Ok(entries) = fs::read_dir(&directory) else { continue };
        for entry in entries.filter_map(Result::ok) {
            let name = entry.file_name();
            let text = name.to_string_lossy();
            if text.ends_with(FAILED) || is_transient_name(&text) {
                return true;
            }
            if entry.file_type().is_ok_and(|kind| kind.is_dir()) {
                stack.push(entry.path());
            }
        }
    }
    false
}

fn compiling_under(directory: &Path) -> bool {
    let mut stack = vec![directory.to_path_buf()];
    while let Some(current) = stack.pop() {
        let Ok(entries) = fs::read_dir(&current) else { continue };
        for entry in entries.filter_map(Result::ok) {
            if entry.file_name().to_string_lossy().ends_with(COMPILING) {
                return true;
            }
            if entry.file_type().is_ok_and(|kind| kind.is_dir()) {
                stack.push(entry.path());
            }
        }
    }
    false
}

fn wait_for_objects(directory: &Path) -> Result<(), String> {
    let clock = Instant::now();
    while compiling_under(directory) {
        if clock.elapsed().as_secs() >= WAIT_SECONDS_DEFAULT {
            return Err(format!("native compiles under {} still pending", directory.display()));
        }
        std::thread::sleep(POLL);
    }
    Ok(())
}

pub fn wait_for(directories: &[PathBuf]) -> Result<(), String> {
    let limit = std::env::var("NANORUST_NATIVE_PENDING_SECONDS")
        .ok()
        .and_then(|text| text.parse::<u64>().ok())
        .unwrap_or(WAIT_SECONDS_DEFAULT);
    let clock = Instant::now();
    loop {
        let pending = pending_in(directories);
        if pending.is_empty() {
            return Ok(());
        }
        if clock.elapsed().as_secs() >= limit {
            return Err(format!("native build still pending after {limit}s: {}", pending[0].display()));
        }
        std::thread::sleep(POLL);
    }
}
