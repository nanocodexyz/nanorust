use nanorust::json::{self, Value};
use nanorust::sha256::Sha256;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::fs;
use std::io::{IsTerminal, Write};
use std::os::unix::fs::MetadataExt;
use std::os::unix::process::CommandExt;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

pub const RUNNER: &str = "nanorust-runner";
pub const RECORD_VARIABLE: &str = "NANORUST_RUN_RECORD";
pub const MAGIC: &str = "NRR3";
pub const FIELD: char = '\u{1f}';
pub const INVOCATIONS_MAX: usize = 4096;
pub const STATUS_WIDTH: usize = 12;

#[derive(Clone, Copy, PartialEq, Eq)]
enum Mode {
    Run,
    Test,
}

struct Invocation {
    doc: bool,
    label: String,
    hint: String,
    program: String,
    cwd: String,
    args: Vec<String>,
    env: Vec<(String, Option<String>)>,
}

struct Captured {
    doc: bool,
    program: String,
    cwd: String,
    args: Vec<String>,
    env: BTreeMap<String, String>,
}

#[derive(Default)]
struct Target {
    label: String,
    hint: String,
    package: String,
}

fn runner_variable() -> String {
    format!(
        "CARGO_TARGET_{}_RUNNER",
        nanorust::invocation::host_triple().to_uppercase().replace('-', "_")
    )
}

fn project_runner(cwd: &Path) -> bool {
    cwd.ancestors().any(|directory| {
        [
            directory.join(".cargo").join("config.toml"),
            directory.join(".cargo").join("config"),
        ]
        .iter()
        .any(|path| fs::read_to_string(path).is_ok_and(|text| text.contains("runner")))
    }) || std::env::vars().any(|(name, _)| name.starts_with("CARGO_TARGET_") && name.ends_with("_RUNNER"))
}

fn record_path(journal: &Path, mode: Mode, args: &[String]) -> PathBuf {
    let mut hasher = nanorust::sha256::Sha256::new();
    hasher.field("mode", &[u8::from(mode == Mode::Test)]);
    for arg in args {
        hasher.field("arg", arg.as_bytes());
    }
    journal.with_extension(format!("run-{}", &hasher.finish().hex()[..16]))
}

fn color() -> bool {
    match std::env::var("CARGO_TERM_COLOR").as_deref() {
        Ok("always") => true,
        Ok("never") => false,
        _ => std::io::stderr().is_terminal(),
    }
}

fn status(word: &str, text: &str) {
    if color() {
        eprintln!("\x1b[1m\x1b[92m{word:>STATUS_WIDTH$}\x1b[0m {text}");
    } else {
        eprintln!("{word:>STATUS_WIDTH$} {text}");
    }
}

fn error(text: &str) {
    if color() {
        eprintln!("\x1b[1m\x1b[91merror\x1b[0m\x1b[1m:\x1b[0m {text}");
    } else {
        eprintln!("error: {text}");
    }
}

fn shell_word(word: &str) -> String {
    let plain = !word.is_empty()
        && word
            .chars()
            .all(|c| c.is_ascii_alphanumeric() || matches!(c, '-' | '_' | '=' | '/' | ',' | '.' | '+' | ':' | '@' | '%'));
    if plain {
        word.to_string()
    } else {
        format!("'{}'", word.replace('\'', "'\\''"))
    }
}

fn relative(path: &str, base: &Path) -> String {
    Path::new(path)
        .strip_prefix(base)
        .map_or_else(|_| path.to_string(), |rest| rest.to_string_lossy().into_owned())
}

fn shape(paths: &[String]) -> String {
    let mut hasher = nanorust::sha256::Sha256::new();
    for path in paths {
        let stamp = crate::noop::stamp(Path::new(path));
        hasher.field("path", path.as_bytes());
        hasher.field("size", &stamp.size.to_le_bytes());
        hasher.field("mtime", &stamp.mtime.to_le_bytes());
        hasher.field("ctime", &stamp.ctime.to_le_bytes());
        hasher.field("inode", &stamp.inode.to_le_bytes());
    }
    hasher.finish().hex()
}

fn shape_paths(captured: &[Captured], cwd: &Path) -> Vec<String> {
    let mut paths: BTreeSet<String> = BTreeSet::new();
    for invocation in captured {
        if let Some(directory) = invocation.env.get("CARGO_MANIFEST_DIR") {
            let directory = Path::new(directory);
            paths.insert(directory.join("Cargo.toml").to_string_lossy().into_owned());
            for sub in crate::noop::TARGET_DIRS {
                paths.insert(directory.join(sub).to_string_lossy().trim_end_matches('/').to_string());
            }
        }
    }
    for root in cwd.ancestors() {
        for file in crate::noop::PROJECT_FILES {
            paths.insert(root.join(file).to_string_lossy().into_owned());
        }
    }
    paths.into_iter().collect()
}

fn escape_field(text: &str) -> String {
    let mut out = String::with_capacity(text.len());
    for ch in text.chars() {
        match ch {
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            FIELD => out.push_str("\\u"),
            other => out.push(other),
        }
    }
    out
}

fn unescape_field(text: &str) -> Option<String> {
    let mut out = String::with_capacity(text.len());
    let mut chars = text.chars();
    while let Some(ch) = chars.next() {
        if ch == '\\' {
            match chars.next()? {
                '\\' => out.push('\\'),
                'n' => out.push('\n'),
                'r' => out.push('\r'),
                'u' => out.push(FIELD),
                _ => return None,
            }
        } else {
            out.push(ch);
        }
    }
    Some(out)
}

fn encode(paths: &[String], invocations: &[Invocation]) -> Option<String> {
    let field = FIELD.to_string();
    let encoded_paths: Vec<String> = paths.iter().map(|path| escape_field(path)).collect();
    let mut out = format!("{MAGIC}\n{}\n{}\n", shape(paths), encoded_paths.join(&field));
    for invocation in invocations {
        let mut fields = vec![
            if invocation.doc { "1" } else { "0" }.to_string(),
            escape_field(&invocation.label),
            escape_field(&invocation.hint),
            escape_field(&invocation.program),
            escape_field(&invocation.cwd),
            invocation.args.len().to_string(),
        ];
        fields.extend(invocation.args.iter().map(|arg| escape_field(arg)));
        for (name, value) in &invocation.env {
            let entry = match value {
                Some(value) => format!("{name}={value}"),
                None => name.clone(),
            };
            fields.push(escape_field(&entry));
        }
        out.push_str(&fields.join(&field));
        out.push('\n');
    }
    Some(out)
}

fn decode(text: &str) -> Option<Vec<Invocation>> {
    let mut lines = text.lines();
    if lines.next()? != MAGIC {
        return None;
    }
    let digest = lines.next()?;
    let paths_line = lines.next()?;
    let paths: Vec<String> = if paths_line.is_empty() {
        Vec::new()
    } else {
        paths_line.split(FIELD).map(unescape_field).collect::<Option<Vec<String>>>()?
    };
    if shape(&paths) != digest && !nanorust_sim_core::armed(nanorust_sim_core::Canary::RunIgnoresShape) {
        return None;
    }
    let mut invocations = Vec::new();
    for line in lines {
        let fields: Vec<String> = line.split(FIELD).map(unescape_field).collect::<Option<Vec<String>>>()?;
        if fields.len() < 6 {
            return None;
        }
        let count: usize = fields[5].parse().ok()?;
        let args_end = 6 + count;
        if fields.len() < args_end || !Path::new(&fields[3]).is_file() {
            return None;
        }
        invocations.push(Invocation {
            doc: fields[0] == "1",
            label: fields[1].clone(),
            hint: fields[2].clone(),
            program: fields[3].clone(),
            cwd: fields[4].clone(),
            args: fields[6..args_end].to_vec(),
            env: fields[args_end..]
                .iter()
                .map(|entry| match entry.split_once('=') {
                    Some((name, value)) => (name.to_string(), Some(value.to_string())),
                    None => (entry.clone(), None),
                })
                .collect(),
        });
    }
    Some(invocations)
}

pub fn capture(doc: bool, program: &str, args: &[String]) {
    let Some(directory) = std::env::var_os(RECORD_VARIABLE) else {
        return;
    };
    let directory = PathBuf::from(directory);
    let cwd = std::env::current_dir()
        .map(|path| path.to_string_lossy().into_owned())
        .unwrap_or_default();
    let mut fields = vec![
        if doc { "doc" } else { "exec" }.to_string(),
        escape_field(program),
        escape_field(&cwd),
        args.len().to_string(),
    ];
    fields.extend(args.iter().map(|arg| escape_field(arg)));
    let mut clean = true;
    for (name, value) in std::env::vars_os() {
        match (name.into_string(), value.into_string()) {
            (Ok(name), Ok(value)) if name != RECORD_VARIABLE => {
                fields.push(escape_field(&format!("{name}={value}")));
            }
            (Ok(_), Ok(_)) => {}
            _ => clean = false,
        }
    }
    let nanos = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .map_or(0, |elapsed| elapsed.as_nanos());
    let name = if clean {
        format!("{nanos:024}-{}", std::process::id())
    } else {
        "poison".to_string()
    };
    let _ = fs::write(directory.join(name), fields.join(&FIELD.to_string()));
}

fn collect(directory: &Path) -> Option<Vec<Captured>> {
    let mut names: Vec<String> = fs::read_dir(directory)
        .ok()?
        .filter_map(|entry| entry.ok()?.file_name().into_string().ok())
        .collect();
    if names.iter().any(|name| name == "poison") || names.len() > INVOCATIONS_MAX {
        return None;
    }
    names.sort();
    let mut captured = Vec::new();
    for name in names {
        let text = fs::read_to_string(directory.join(&name)).ok()?;
        let fields: Vec<String> = text.split(FIELD).map(unescape_field).collect::<Option<Vec<String>>>()?;
        if fields.len() < 4 {
            return None;
        }
        let count: usize = fields[3].parse().ok()?;
        let args_end = 4 + count;
        if fields.len() < args_end {
            return None;
        }
        captured.push(Captured {
            doc: fields[0] == "doc",
            program: fields[1].clone(),
            cwd: fields[2].clone(),
            args: fields[4..args_end].to_vec(),
            env: fields[args_end..]
                .iter()
                .filter_map(|entry| entry.split_once('='))
                .map(|(name, value)| (name.to_string(), value.to_string()))
                .collect(),
        });
    }
    Some(captured)
}

fn package_name(package_id: &str, manifest: &str) -> String {
    let fallback = || {
        Path::new(manifest)
            .parent()
            .and_then(Path::file_name)
            .map(|name| name.to_string_lossy().into_owned())
            .unwrap_or_default()
    };
    match package_id.rsplit_once('#') {
        Some((source, rest)) => match rest.split_once('@') {
            Some((name, _)) => name.to_string(),
            None => source.rsplit('/').next().map_or_else(fallback, str::to_string),
        },
        None => package_id.split(' ').next().map_or_else(fallback, str::to_string),
    }
}

fn targets(pre: &[String], subcommand: usize, llvm: bool, no_store: bool, cwd: &Path) -> Option<BTreeMap<String, Target>> {
    let mut args = pre.to_vec();
    args.insert(subcommand + 1, "--no-run".to_string());
    let mut prepared = crate::driver::cargo_command_with(&args, llvm, no_store, None, true).ok()?;
    prepared
        .command
        .arg("--message-format=json")
        .stdout(Stdio::piped())
        .stderr(Stdio::null());
    let output = prepared.command.output().ok()?;
    let _ = fs::remove_file(&prepared.log);
    if !output.status.success() {
        return None;
    }
    let text = |value: &Value, key: &str| value.get(key).and_then(Value::text).map(str::to_string);
    let mut out = BTreeMap::new();
    for line in String::from_utf8_lossy(&output.stdout).lines() {
        let Ok(message) = json::parse(line) else { continue };
        if message.get("reason").and_then(Value::text) != Some("compiler-artifact") {
            continue;
        }
        let test = message.get("profile").and_then(|profile| profile.get("test")) == Some(&Value::Bool(true));
        let (Some(executable), Some(target), true) = (text(&message, "executable"), message.get("target"), test) else {
            continue;
        };
        let manifest = text(&message, "manifest_path").unwrap_or_default();
        let root = Path::new(&manifest).parent().map_or_else(PathBuf::new, Path::to_path_buf);
        let kinds: Vec<&str> = target
            .get("kind")
            .map_or(&[][..], Value::list)
            .iter()
            .filter_map(Value::text)
            .collect();
        let name = text(target, "name").unwrap_or_default();
        let source = relative(&text(target, "src_path").unwrap_or_default(), &root);
        let shown = relative(&executable, cwd);
        let (label, hint) = match kinds.first().copied() {
            Some("test") => (format!("{source} ({shown})"), format!("--test {name}")),
            Some("bench") => (format!("{source} ({shown})"), format!("--bench {name}")),
            Some("bin") => (format!("unittests {source} ({shown})"), format!("--bin {name}")),
            Some("example") => (format!("unittests {source} ({shown})"), format!("--example {name}")),
            _ => (format!("unittests {source} ({shown})"), "--lib".to_string()),
        };
        let package = package_name(&text(&message, "package_id").unwrap_or_default(), &manifest);
        out.insert(executable, Target { label, hint, package });
    }
    Some(out)
}

fn strip_post_args(doc: bool, args: &[String], post: &[String], quiet: bool) -> Option<Vec<String>> {
    if doc {
        if post.is_empty() {
            return Some(args.to_vec());
        }
        let needle: Vec<&str> = post.iter().flat_map(|arg| ["--test-args", arg.as_str()]).collect();
        let pos = args
            .windows(needle.len())
            .rposition(|window| window.iter().zip(&needle).all(|(a, b)| a.as_str() == *b))?;
        let mut base = Vec::with_capacity(args.len() - needle.len());
        base.extend_from_slice(&args[..pos]);
        base.extend_from_slice(&args[pos + needle.len()..]);
        return Some(base);
    }
    let mut base = args.to_vec();
    if quiet && !base.ends_with(post) && base.last().map(String::as_str) == Some("--quiet") {
        base.pop();
    }
    if !post.is_empty() {
        if !base.ends_with(post) {
            return None;
        }
        base.truncate(base.len() - post.len());
    }
    if quiet && base.last().map(String::as_str) == Some("--quiet") {
        base.pop();
    }
    Some(base)
}

fn invocations(
    captured: &[Captured],
    targets: &BTreeMap<String, Target>,
    mode: Mode,
    pre: &[String],
    post: &[String],
) -> Option<Vec<Invocation>> {
    let quiet = pre.iter().any(|arg| arg == "-q" || arg == "--quiet");
    let current: BTreeMap<String, String> = std::env::vars_os()
        .filter_map(|(name, value)| Some((name.into_string().ok()?, value.into_string().ok()?)))
        .collect();
    let packages: BTreeSet<&str> = targets.values().map(|target| target.package.as_str()).collect();
    let several = packages.len() > 1;
    let runner = runner_variable();
    let mut out = Vec::new();
    for invocation in captured {
        let (label, hint, package) = if invocation.doc {
            let name = invocation
                .args
                .windows(2)
                .find(|pair| pair[0] == "--crate-name")
                .map_or_else(String::new, |pair| pair[1].clone());
            let package = invocation.env.get("CARGO_PKG_NAME").cloned().unwrap_or_default();
            (name, "--doc".to_string(), package)
        } else {
            let target = targets.get(&invocation.program)?;
            (target.label.clone(), target.hint.clone(), target.package.clone())
        };
        let hint = if several { format!("-p {package} {hint}") } else { hint };
        let mut env: Vec<(String, Option<String>)> = invocation
            .env
            .iter()
            .filter(|(name, value)| **name != runner && current.get(*name) != Some(*value))
            .map(|(name, value)| (name.clone(), Some(value.clone())))
            .collect();
        env.extend(
            current
                .keys()
                .filter(|name| !invocation.env.contains_key(*name) && *name != RECORD_VARIABLE)
                .map(|name| (name.clone(), None)),
        );
        let args = match mode {
            Mode::Run => Vec::new(),
            Mode::Test => strip_post_args(invocation.doc, &invocation.args, post, quiet)?,
        };
        out.push(Invocation {
            doc: invocation.doc,
            label,
            hint,
            program: invocation.program.clone(),
            cwd: invocation.cwd.clone(),
            args,
            env,
        });
    }
    Some(out)
}

fn command(invocation: &Invocation, args: &[String]) -> Command {
    let mut command = Command::new(&invocation.program);
    command.args(args).current_dir(&invocation.cwd);
    for (name, value) in &invocation.env {
        match value {
            Some(value) => command.env(name, value),
            None => command.env_remove(name),
        };
    }
    command
}

fn test_replay_args(invocation: &Invocation, post: &[String], quiet: bool) -> Vec<String> {
    let mut run_args = invocation.args.clone();
    if invocation.doc {
        for arg in post {
            run_args.push("--test-args".to_string());
            run_args.push(arg.clone());
        }
        if quiet
            && !run_args
                .windows(2)
                .any(|pair| pair[0] == "--test-args" && (pair[1] == "-q" || pair[1] == "--quiet"))
        {
            run_args.push("--test-args".to_string());
            run_args.push("--quiet".to_string());
        }
    } else {
        run_args.extend(post.iter().cloned());
        if quiet && !run_args.iter().any(|arg| arg == "-q" || arg == "--quiet") {
            run_args.push("--quiet".to_string());
        }
    }
    run_args
}

fn replay(mode: Mode, invocations: &[Invocation], pre: &[String], post: &[String], cwd: &Path) -> i32 {
    let quiet = pre.iter().any(|arg| arg == "-q" || arg == "--quiet");
    if mode == Mode::Run {
        let Some(invocation) = invocations.first() else { return 1 };
        if !quiet {
            let mut words = vec![shell_word(&relative(&invocation.program, cwd))];
            words.extend(post.iter().map(|arg| shell_word(arg)));
            status("Running", &format!("`{}`", words.join(" ")));
        }
        let error = command(invocation, post).exec();
        eprintln!("nanorust: cannot run {}: {error}", invocation.program);
        return 1;
    }
    let fail_fast = !pre.iter().any(|arg| arg == "--no-fail-fast");
    let mut failed: Vec<&str> = Vec::new();
    for invocation in invocations {
        if !quiet {
            status(if invocation.doc { "Doc-tests" } else { "Running" }, &invocation.label);
        }
        let run_args = test_replay_args(invocation, post, quiet);
        let passed = command(invocation, &run_args).status().is_ok_and(|status| status.success());
        if passed {
            continue;
        }
        if fail_fast {
            let what = if invocation.doc { "doctest" } else { "test" };
            error(&format!("{what} failed, to rerun pass `{}`", invocation.hint));
            return 101;
        }
        failed.push(&invocation.hint);
    }
    if failed.is_empty() {
        return 0;
    }
    let plural = if failed.len() == 1 { "" } else { "s" };
    let list: Vec<String> = failed.iter().map(|hint| format!("    `{hint}`")).collect();
    error(&format!("{} target{plural} failed:\n{}", failed.len(), list.join("\n")));
    101
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum JitTestMode {
    Off,
    Auto,
    Force,
}

pub fn run(args: &[String], llvm: bool, no_store: bool, jit: JitTestMode) -> Option<i32> {
    let subcommand = args.iter().position(|arg| !arg.starts_with('-') && !arg.starts_with('+'))?;
    let mode = match args[subcommand].as_str() {
        "run" | "r" => Mode::Run,
        "test" | "t" => Mode::Test,
        _ => return None,
    };
    if mode == Mode::Test {
        match jit {
            JitTestMode::Force => return Some(run_jit(args, subcommand, llvm, no_store)),
            JitTestMode::Auto => {
                if !llvm
                    && std::env::var("NANORUST_JOURNAL").ok().as_deref() != Some("0")
                    && let Some(code) = try_run_jit_auto(args, subcommand, no_store)
                {
                    return Some(code);
                }
            }
            JitTestMode::Off => {}
        }
    }
    if std::env::var("NANORUST_JOURNAL").is_ok_and(|value| value == "0") {
        return None;
    }
    let split = args.iter().position(|arg| arg == "--").unwrap_or(args.len());
    let (pre, post) = (&args[..split], args.get(split + 1..).unwrap_or(&[]));
    if pre.iter().any(|arg| {
        arg.starts_with("--message-format")
            || arg.starts_with("--target")
            || matches!(arg.as_str(), "-h" | "--help" | "--no-run" | "--doc" | "-v" | "-vv" | "--verbose")
    }) {
        return None;
    }
    let cwd = std::env::current_dir().ok()?;
    if project_runner(&cwd) {
        return None;
    }
    let mut build_args = pre.to_vec();
    match mode {
        Mode::Run => build_args[subcommand] = "build".to_string(),
        Mode::Test => build_args.insert(subcommand + 1, "--no-run".to_string()),
    }
    let plan = crate::noop::plan(&build_args, llvm, no_store)?;
    let record = match mode {
        Mode::Run | Mode::Test => record_path(&plan.path, mode, pre),
    };
    let mut driver_args: Vec<String> = Vec::new();
    if llvm {
        driver_args.push("--llvm".to_string());
    }
    if no_store {
        driver_args.push("--no-store".to_string());
    }
    driver_args.extend(build_args);
    let built = crate::driver::cargo(&driver_args);
    if built != 0 {
        return Some(built);
    }
    if let Some(invocations) = fs::read_to_string(&record).ok().and_then(|text| decode(&text))
        && (mode == Mode::Test || invocations.len() == 1)
    {
        return Some(replay(mode, &invocations, pre, post, &cwd));
    }
    let config = crate::config::Config::from_env();
    let runner = native_runner(&config.home)?;
    let raw = record.with_extension("raw");
    let _ = fs::remove_dir_all(&raw);
    fs::create_dir_all(&raw).ok()?;
    let mut cargo_args = pre.to_vec();
    cargo_args.push("--".to_string());
    cargo_args.extend(post.iter().cloned());
    let mut prepared = crate::driver::cargo_command_with(&cargo_args, llvm, no_store, None, true).ok()?;
    prepared.command.env(runner_variable(), &runner).env(RECORD_VARIABLE, &raw);
    let code = prepared.command.status().ok()?.code().unwrap_or(1);
    let _ = fs::remove_file(&prepared.log);
    let captured = collect(&raw);
    let _ = fs::remove_dir_all(&raw);
    let _ = fs::remove_file(&record);
    let Some(captured) = captured.filter(|captured| code == 0 && (mode == Mode::Test || captured.len() == 1)) else {
        return Some(code);
    };
    let targets = match mode {
        Mode::Run => Some(
            captured
                .iter()
                .map(|invocation| (invocation.program.clone(), Target::default()))
                .collect(),
        ),
        Mode::Test => targets(pre, subcommand, llvm, no_store, &cwd),
    };
    if let Some(text) = targets
        .and_then(|targets| invocations(&captured, &targets, mode, pre, post))
        .and_then(|invocations| encode(&shape_paths(&captured, &cwd), &invocations))
    {
        let _ = crate::store::write_atomic(&record, text.as_bytes(), 0o644);
    }
    Some(code)
}

fn native_runner(home: &Path) -> Option<PathBuf> {
    let exe = std::env::current_exe().ok()?;
    let directory = home.join("native");
    fs::create_dir_all(&directory).ok()?;
    let link = directory.join(RUNNER);
    if fs::read_link(&link).ok().as_deref() == Some(exe.as_path()) {
        return Some(link);
    }
    let temporary = directory.join(crate::store::temporary_name(RUNNER));
    std::os::unix::fs::symlink(&exe, &temporary).ok()?;
    fs::rename(&temporary, &link).ok()?;
    Some(link)
}

pub fn runner(args: &[String]) -> i32 {
    let Some(binary) = args.first() else { return 2 };
    let absolute = fs::canonicalize(binary).unwrap_or_else(|_| PathBuf::from(binary));
    capture(false, &absolute.to_string_lossy(), &args[1..]);
    let error = Command::new(binary).args(&args[1..]).env_remove(RECORD_VARIABLE).exec();
    eprintln!("nanorust: cannot run {binary}: {error}");
    1
}

const JIT_SESSION_MAGIC: &str = "NRJITSESS1";
const JIT_SESSION_FILE: &str = "session.txt";
const JIT_BASE_SYNTAX_FILE: &str = "base-syntax.bin";
const JIT_SRC_STAMPS_FILE: &str = "src-stamps.txt";
const JIT_PASS_CACHE_FILE: &str = "pass-cache.txt";
const JIT_DELTA_DIR: &str = "deltas";
const JIT_OBJS_DIR: &str = "objs";
const JIT_INC_DIR: &str = "inc";
const JIT_NRX_CACHE_DIR: &str = "jit-nrx-cache";
const JIT_BACKEND_FILE: &str = "librustc_codegen_nanorust.so";

fn is_jit_input_path(arg: &str) -> bool {
    !arg.starts_with('-')
        && (arg.ends_with(".o")
            || arg.ends_with(".rlib")
            || arg.ends_with(".a")
            || arg.ends_with(".so")
            || arg.ends_with(".dylib")
            || arg.ends_with(".nr"))
}

fn find_jit_binary() -> Result<PathBuf, String> {
    if let Ok(exe) = std::env::current_exe()
        && let Some(dir) = exe.parent()
    {
        let sibling = dir.join("nanorust-jit");
        if sibling.is_file() {
            return Ok(sibling);
        }
    }
    if let Some(paths) = std::env::var_os("PATH") {
        for dir in std::env::split_paths(&paths) {
            let candidate = dir.join("nanorust-jit");
            if candidate.is_file() {
                return Ok(candidate);
            }
        }
    }
    Err("nanorust test --jit: sibling nanorust-jit binary not found (build or install nanorust-jit alongside nanorust)".to_string())
}

fn find_jit_backend() -> Option<PathBuf> {
    let config = crate::config::Config::from_env();
    if let Some(backend) = config.backend
        && backend.is_file()
    {
        return Some(backend);
    }
    if let Ok(exe) = std::env::current_exe()
        && let Some(dir) = exe.parent()
    {
        let sibling = dir.join(JIT_BACKEND_FILE);
        if sibling.is_file() {
            return Some(sibling);
        }
    }
    None
}

struct JitToolchain {
    name: String,
    rustc: PathBuf,
    std_so: PathBuf,
    sysroot_rlibs: Vec<PathBuf>,
}

fn find_jit_toolchain() -> Option<JitToolchain> {
    let chosen = crate::driver::chosen_toolchain();
    let env = crate::driver::locate_toolchain(&chosen).ok()?;
    let rustc = env.sysroot.join("bin").join("rustc");
    if !rustc.is_file() {
        return None;
    }
    let host = nanorust::invocation::host_triple();
    let lib_dir = env.sysroot.join("lib").join("rustlib").join(host).join("lib");
    let entries = fs::read_dir(&lib_dir).ok()?;
    let mut std_sos: Vec<PathBuf> = Vec::new();
    let mut sysroot_rlibs: Vec<PathBuf> = Vec::new();
    for entry in entries.flatten() {
        let path = entry.path();
        let Some(name) = path.file_name().and_then(|n| n.to_str()) else {
            continue;
        };
        if name.starts_with("libstd-") && name.ends_with(std::env::consts::DLL_SUFFIX) {
            std_sos.push(path);
        } else if (name.starts_with("libtest-") || name.starts_with("libgetopts-")) && name.ends_with(".rlib") {
            sysroot_rlibs.push(path);
        }
    }
    std_sos.sort();
    sysroot_rlibs.sort();
    let std_so = std_sos.pop()?;
    if !sysroot_rlibs
        .iter()
        .any(|p| p.file_name().and_then(|n| n.to_str()).is_some_and(|n| n.starts_with("libtest-")))
    {
        return None;
    }
    Some(JitToolchain {
        name: env.toolchain,
        rustc,
        std_so,
        sysroot_rlibs,
    })
}

struct ParsedJitArgs {
    lib_only: bool,
    manifest_path: Option<String>,
    package: Option<String>,
    filter: Option<String>,
    exact: bool,
    ignored_only: bool,
    include_ignored: bool,
    list_only: bool,
    all: bool,
    json: bool,
    quiet: bool,
    nocapture: bool,
    test_threads: Option<usize>,
    extra_jit_flags: Vec<String>,
}

fn parse_jit_test_args(pre: &[String], post: &[String], subcommand: usize, forced: bool) -> Option<ParsedJitArgs> {
    let mut out = ParsedJitArgs {
        lib_only: false,
        manifest_path: None,
        package: None,
        filter: None,
        exact: false,
        ignored_only: false,
        include_ignored: false,
        list_only: false,
        all: false,
        json: false,
        quiet: false,
        nocapture: false,
        test_threads: None,
        extra_jit_flags: Vec::new(),
    };
    let mut idx = subcommand + 1;
    while idx < pre.len() {
        let arg = &pre[idx];
        match arg.as_str() {
            "--lib" => out.lib_only = true,
            "-q" | "--quiet" => out.quiet = true,
            "--offline" | "--frozen" | "--locked" => {}
            "--manifest-path" => {
                idx += 1;
                out.manifest_path = Some(pre.get(idx)?.clone());
            }
            "-p" | "--package" => {
                idx += 1;
                out.package = Some(pre.get(idx)?.clone());
            }
            "--color" => {
                idx += 1;
                let _ = pre.get(idx)?;
            }
            "--list" if forced => out.list_only = true,
            "--all" if forced => out.all = true,
            "--json" if forced => out.json = true,
            "--filter" if forced => {
                idx += 1;
                out.filter = Some(pre.get(idx)?.clone());
            }
            "--changed" | "--changed-symbol" | "--entry" if forced => {
                out.extra_jit_flags.push(arg.clone());
                idx += 1;
                out.extra_jit_flags.push(pre.get(idx)?.clone());
            }
            _ if arg.starts_with("--manifest-path=") => {
                out.manifest_path = Some(arg.strip_prefix("--manifest-path=")?.to_string());
            }
            _ if arg.starts_with("--package=") => {
                out.package = Some(arg.strip_prefix("--package=")?.to_string());
            }
            _ if arg.starts_with("--color=") => {}
            _ if forced && arg.starts_with("--filter=") => {
                out.filter = Some(arg.strip_prefix("--filter=")?.to_string());
            }
            _ if !arg.starts_with('-') => {
                if out.filter.is_some() {
                    return None;
                }
                out.filter = Some(arg.clone());
            }
            _ => return None,
        }
        idx += 1;
    }
    let mut pidx = 0usize;
    while pidx < post.len() {
        let arg = &post[pidx];
        match arg.as_str() {
            "--exact" => out.exact = true,
            "--ignored" => out.ignored_only = true,
            "--include-ignored" => out.include_ignored = true,
            "--list" => out.list_only = true,
            "--quiet" | "-q" => out.quiet = true,
            "--nocapture" | "--show-output" => out.nocapture = true,
            "--all" if forced => out.all = true,
            "--json" if forced => out.json = true,
            "--test-threads" => {
                pidx += 1;
                out.test_threads = Some(post.get(pidx)?.parse::<usize>().ok()?.max(1));
            }
            "--color" => {
                pidx += 1;
                let _ = post.get(pidx)?;
            }
            "--format" => {
                pidx += 1;
                if post.get(pidx).map(String::as_str) != Some("pretty") {
                    return None;
                }
            }
            "--filter" if forced => {
                pidx += 1;
                out.filter = Some(post.get(pidx)?.clone());
            }
            _ if arg.starts_with("--test-threads=") => {
                let raw = arg.strip_prefix("--test-threads=")?;
                out.test_threads = Some(raw.parse::<usize>().ok()?.max(1));
            }
            _ if arg.starts_with("--color=") => {}
            _ if arg == "--format=pretty" => {}
            _ if forced && arg.starts_with("--filter=") => {
                out.filter = Some(arg.strip_prefix("--filter=")?.to_string());
            }
            _ if !arg.starts_with('-') => {
                if out.filter.is_some() {
                    return None;
                }
                out.filter = Some(arg.clone());
            }
            _ => return None,
        }
        pidx += 1;
    }
    Some(out)
}

struct JitPkgInfo {
    ws_dir: PathBuf,
    pkg_dir: PathBuf,
    target_dir: PathBuf,
    crate_name: String,
    edition_str: String,
    edition: nanorust_syntax::Edition,
    root_file: PathBuf,
    no_deps: bool,
}

fn parse_manifest_pkg(manifest_path: &Path) -> Option<(String, String, bool, bool, bool)> {
    let text = fs::read_to_string(manifest_path).ok()?;
    let mut section = String::new();
    let mut name: Option<String> = None;
    let mut edition = "2021".to_string();
    let mut has_deps = false;
    let mut has_custom_lib = false;
    let mut has_extra_targets = false;
    for line in text.lines() {
        let trimmed = line.trim();
        if trimmed.is_empty() || trimmed.starts_with('#') {
            continue;
        }
        if trimmed.starts_with('[') && trimmed.ends_with(']') {
            section = trimmed.to_string();
            if section == "[workspace]" || section.starts_with("[workspace.") {
                has_deps = true;
            }
            if matches!(section.as_str(), "[[bin]]" | "[[test]]" | "[[example]]" | "[[bench]]") {
                has_extra_targets = true;
            }
            continue;
        }
        if matches!(section.as_str(), "[dependencies]" | "[dev-dependencies]" | "[build-dependencies]")
            || section.ends_with(".dependencies]")
        {
            has_deps = true;
            continue;
        }
        let Some((k, v)) = trimmed.split_once('=') else {
            continue;
        };
        let key = k.trim();
        let val = v.trim();
        if section == "[package]" {
            if key == "name" {
                name = Some(val.trim_matches('"').replace('-', "_"));
            } else if key == "edition" {
                let clean = val.trim_matches('"');
                if !clean.is_empty() && !clean.starts_with('{') {
                    edition = clean.to_string();
                }
            }
        } else if section == "[lib]" && matches!(key, "path" | "proc-macro" | "crate-type" | "test" | "name") {
            has_custom_lib = true;
        }
    }
    let name = name?;
    Some((name, edition, has_deps, has_custom_lib, has_extra_targets))
}

fn parse_edition_enum(raw: &str) -> nanorust_syntax::Edition {
    match raw {
        "2015" => nanorust_syntax::Edition::E2015,
        "2018" => nanorust_syntax::Edition::E2018,
        "2024" => nanorust_syntax::Edition::E2024,
        _ => nanorust_syntax::Edition::E2021,
    }
}

fn dir_has_rs_files(dir: &Path) -> bool {
    if !dir.is_dir() {
        return false;
    }
    let mut stack = vec![dir.to_path_buf()];
    while let Some(cur) = stack.pop() {
        let Ok(rd) = fs::read_dir(&cur) else { continue };
        for entry in rd.flatten() {
            let path = entry.path();
            if path.is_dir() {
                stack.push(path);
            } else if path.extension().and_then(|e| e.to_str()) == Some("rs") {
                return true;
            }
        }
    }
    false
}

fn src_has_doctests(src_dir: &Path) -> bool {
    let mut stack = vec![src_dir.to_path_buf()];
    while let Some(cur) = stack.pop() {
        let Ok(entries) = fs::read_dir(&cur) else { continue };
        for entry in entries.flatten() {
            let path = entry.path();
            if path.is_dir() {
                stack.push(path);
            } else if path.extension().and_then(|e| e.to_str()) == Some("rs")
                && let Ok(text) = fs::read_to_string(&path)
                && text.lines().any(|line| {
                    let trimmed = line.trim_start();
                    (trimmed.starts_with("///") || trimmed.starts_with("//!")) && trimmed.contains("```")
                })
            {
                return true;
            }
        }
    }
    false
}

fn jit_workspace_dir(cwd: &Path, manifest_path: Option<&str>) -> Option<(PathBuf, PathBuf)> {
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
    let mut pkg_dir: Option<PathBuf> = None;
    let mut ws_dir: Option<PathBuf> = None;
    let mut cur: Option<&Path> = Some(start.as_path());
    while let Some(dir) = cur {
        let manifest = dir.join("Cargo.toml");
        if manifest.is_file() {
            if pkg_dir.is_none() {
                pkg_dir = Some(dir.to_path_buf());
            }
            if let Ok(text) = fs::read_to_string(&manifest)
                && text.lines().any(|line| line.trim() == "[workspace]")
            {
                ws_dir = Some(dir.to_path_buf());
                break;
            }
        }
        cur = dir.parent();
    }
    let pkg = pkg_dir?;
    let ws = ws_dir.unwrap_or_else(|| pkg.clone());
    Some((ws, pkg))
}

fn resolve_jit_pkg(cwd: &Path, parsed: &ParsedJitArgs) -> Option<JitPkgInfo> {
    let (ws_dir, pkg_dir) = jit_workspace_dir(cwd, parsed.manifest_path.as_deref())?;
    let manifest = pkg_dir.join("Cargo.toml");
    let (crate_name, edition_str, has_deps, has_custom_lib, has_extra_targets) = parse_manifest_pkg(&manifest)?;
    if let Some(pkg) = parsed.package.as_deref()
        && pkg.replace('-', "_") != crate_name
    {
        return None;
    }
    if has_custom_lib {
        return None;
    }
    let root_file = pkg_dir.join("src").join("lib.rs");
    if !root_file.is_file() {
        return None;
    }
    let src_dir = pkg_dir.join("src");
    if !parsed.lib_only
        && (has_extra_targets
            || src_dir.join("main.rs").is_file()
            || dir_has_rs_files(&src_dir.join("bin"))
            || dir_has_rs_files(&pkg_dir.join("tests"))
            || src_has_doctests(&src_dir))
    {
        return None;
    }
    let no_deps = !has_deps && !pkg_dir.join("build.rs").is_file() && ws_dir == pkg_dir;
    let target_dir = std::env::var_os("CARGO_TARGET_DIR")
        .filter(|v| !v.is_empty())
        .map(PathBuf::from)
        .unwrap_or_else(|| ws_dir.join("target"));
    let edition = parse_edition_enum(&edition_str);
    Some(JitPkgInfo {
        ws_dir,
        pkg_dir,
        target_dir,
        crate_name,
        edition_str,
        edition,
        root_file,
        no_deps,
    })
}

fn file_stamp_string(path: &Path) -> Option<String> {
    let meta = fs::metadata(path).ok()?;
    let mtime = crate::store::mtime_nanos(&meta);
    Some(format!("{}:{mtime}", meta.size()))
}

fn manifest_stamp(pkg: &JitPkgInfo) -> Option<String> {
    let mut parts = Vec::new();
    let pkg_toml = pkg.pkg_dir.join("Cargo.toml");
    parts.push(format!("pkg={}", file_stamp_string(&pkg_toml)?));
    let ws_toml = pkg.ws_dir.join("Cargo.toml");
    if ws_toml != pkg_toml
        && let Some(stamp) = file_stamp_string(&ws_toml)
    {
        parts.push(format!("ws={stamp}"));
    }
    let lock = pkg.ws_dir.join("Cargo.lock");
    if let Some(stamp) = file_stamp_string(&lock) {
        parts.push(format!("lock={stamp}"));
    }
    Some(parts.join(";"))
}

fn collect_rs_stamps(src_dir: &Path) -> BTreeMap<String, (u64, i128)> {
    let mut out = BTreeMap::new();
    let mut stack = vec![src_dir.to_path_buf()];
    while let Some(cur) = stack.pop() {
        let Ok(entries) = fs::read_dir(&cur) else { continue };
        for entry in entries.flatten() {
            let path = entry.path();
            if path.is_dir() {
                stack.push(path);
            } else if path.extension().and_then(|e| e.to_str()) == Some("rs")
                && let Ok(meta) = entry.metadata()
            {
                let key = nanorust_syntax::crate_table::normalize(&path.to_string_lossy());
                out.insert(key, (meta.size(), crate::store::mtime_nanos(&meta)));
            }
        }
    }
    out
}

fn encode_rs_stamps(stamps: &BTreeMap<String, (u64, i128)>) -> String {
    let mut out = String::new();
    for (path, (size, mtime)) in stamps {
        out.push_str(path);
        out.push('\t');
        out.push_str(&size.to_string());
        out.push('\t');
        out.push_str(&mtime.to_string());
        out.push('\n');
    }
    out
}

fn decode_rs_stamps(text: &str) -> Option<BTreeMap<String, (u64, i128)>> {
    let mut out = BTreeMap::new();
    for line in text.lines() {
        if line.is_empty() {
            continue;
        }
        let mut parts = line.split('\t');
        let path = parts.next()?.to_string();
        let size = parts.next()?.parse::<u64>().ok()?;
        let mtime = parts.next()?.parse::<i128>().ok()?;
        out.insert(path, (size, mtime));
    }
    Some(out)
}

struct JitSession {
    manifest_stamp: String,
    inc_dir: Option<PathBuf>,
    export_dir: Option<PathBuf>,
    base_objs: Vec<PathBuf>,
    active_deltas: Vec<PathBuf>,
    rlibs: Vec<PathBuf>,
    shared_libs: Vec<PathBuf>,
}

impl JitSession {
    fn encode(&self) -> String {
        let mut out = String::new();
        out.push_str(JIT_SESSION_MAGIC);
        out.push('\n');
        out.push_str("manifest\t");
        out.push_str(&self.manifest_stamp);
        out.push('\n');
        if let Some(dir) = &self.inc_dir {
            out.push_str("inc\t");
            out.push_str(&dir.to_string_lossy());
            out.push('\n');
        }
        if let Some(dir) = &self.export_dir {
            out.push_str("export\t");
            out.push_str(&dir.to_string_lossy());
            out.push('\n');
        }
        for path in &self.base_objs {
            out.push_str("base\t");
            out.push_str(&path.to_string_lossy());
            out.push('\n');
        }
        for path in &self.active_deltas {
            out.push_str("delta\t");
            out.push_str(&path.to_string_lossy());
            out.push('\n');
        }
        for path in &self.rlibs {
            out.push_str("rlib\t");
            out.push_str(&path.to_string_lossy());
            out.push('\n');
        }
        for path in &self.shared_libs {
            out.push_str("lib\t");
            out.push_str(&path.to_string_lossy());
            out.push('\n');
        }
        out
    }

    fn decode(text: &str) -> Option<JitSession> {
        let mut lines = text.lines();
        if lines.next()? != JIT_SESSION_MAGIC {
            return None;
        }
        let mut manifest_stamp = String::new();
        let mut inc_dir = None;
        let mut export_dir = None;
        let mut base_objs = Vec::new();
        let mut active_deltas = Vec::new();
        let mut rlibs = Vec::new();
        let mut shared_libs = Vec::new();
        for line in lines {
            let (tag, val) = line.split_once('\t')?;
            match tag {
                "manifest" => manifest_stamp = val.to_string(),
                "inc" => inc_dir = Some(PathBuf::from(val)),
                "export" => export_dir = Some(PathBuf::from(val)),
                "base" => base_objs.push(PathBuf::from(val)),
                "delta" => active_deltas.push(PathBuf::from(val)),
                "rlib" => rlibs.push(PathBuf::from(val)),
                "lib" => shared_libs.push(PathBuf::from(val)),
                _ => return None,
            }
        }
        if manifest_stamp.is_empty() || base_objs.is_empty() || shared_libs.is_empty() {
            return None;
        }
        Some(JitSession {
            manifest_stamp,
            inc_dir,
            export_dir,
            base_objs,
            active_deltas,
            rlibs,
            shared_libs,
        })
    }

    fn files_valid(&self) -> bool {
        self.base_objs.iter().all(|p| p.is_file())
            && self.active_deltas.iter().all(|p| p.is_file())
            && self.rlibs.iter().all(|p| p.is_file())
            && self.shared_libs.iter().all(|p| p.is_file())
    }
}

fn jit_session_dir(pkg: &JitPkgInfo, tc: &JitToolchain) -> PathBuf {
    let mut hasher = Sha256::new();
    hasher.field("ws", pkg.ws_dir.to_string_lossy().as_bytes());
    hasher.field("pkg", pkg.pkg_dir.to_string_lossy().as_bytes());
    hasher.field("crate", pkg.crate_name.as_bytes());
    hasher.field("tc", tc.name.as_bytes());
    hasher.field("std", tc.std_so.to_string_lossy().as_bytes());
    pkg.target_dir
        .join(".nanorust")
        .join("jit-sessions")
        .join(&hasher.finish().hex()[..24])
}

fn seed_nrx_cache(src_dir: &Path, dst_dir: &Path) {
    let Ok(entries) = fs::read_dir(src_dir) else { return };
    let _ = fs::create_dir_all(dst_dir);
    for entry in entries.flatten() {
        let path = entry.path();
        let Some(name) = path.file_name().and_then(|n| n.to_str()) else {
            continue;
        };
        if !name.ends_with(".nrx") {
            continue;
        }
        let target = dst_dir.join(name);
        if target.exists() {
            continue;
        }
        if fs::hard_link(&path, &target).is_err() {
            let _ = fs::copy(&path, &target);
        }
    }
}

fn is_sysroot_nrx(name: &str) -> bool {
    const SYSROOT_CRATES: &[&str] = &[
        "addr2line-",
        "adler2-",
        "alloc-",
        "cfg_if-",
        "compiler_builtins-",
        "core-",
        "getopts-",
        "gimli-",
        "hashbrown-",
        "libc-",
        "memchr-",
        "miniz_oxide-",
        "object-",
        "panic_abort-",
        "panic_unwind-",
        "proc_macro-",
        "rustc_demangle-",
        "rustc_std_workspace_",
        "std-",
        "std_detect-",
        "test-",
        "unwind-",
    ];
    name.ends_with(".nrx") && SYSROOT_CRATES.iter().any(|prefix| name.starts_with(prefix))
}

fn save_sysroot_nrx_cache(export_dir: &Path, cache_dir: &Path) {
    let Ok(entries) = fs::read_dir(export_dir) else { return };
    let _ = fs::create_dir_all(cache_dir);
    for entry in entries.flatten() {
        let path = entry.path();
        let Some(name) = path.file_name().and_then(|n| n.to_str()) else {
            continue;
        };
        if !is_sysroot_nrx(name) {
            continue;
        }
        let target = cache_dir.join(name);
        if target.exists() {
            continue;
        }
        if fs::hard_link(&path, &target).is_err() {
            let _ = fs::copy(&path, &target);
        }
    }
}

fn newest_session_subdir(inc_root: &Path, crate_name: &str) -> Option<PathBuf> {
    let prefix = format!("{crate_name}-");
    let entries = fs::read_dir(inc_root).ok()?;
    let mut best: Option<(i128, PathBuf)> = None;
    for entry in entries.flatten() {
        let path = entry.path();
        if !path.is_dir() {
            continue;
        }
        let Some(name) = path.file_name().and_then(|n| n.to_str()) else {
            continue;
        };
        if !name.starts_with(&prefix) {
            continue;
        }
        let Ok(subs) = fs::read_dir(&path) else { continue };
        for sub in subs.flatten() {
            let sp = sub.path();
            let Some(sn) = sp.file_name().and_then(|n| n.to_str()) else {
                continue;
            };
            if !sp.is_dir() || !sn.starts_with("s-") || sn.ends_with("-working") {
                continue;
            }
            if let Ok(meta) = sub.metadata() {
                let mtime = crate::store::mtime_nanos(&meta);
                if best.as_ref().is_none_or(|(b, _)| mtime > *b) {
                    best = Some((mtime, sp));
                }
            }
        }
    }
    best.map(|(_, p)| p)
}

fn bytes_contain_slice(haystack: &[u8], needle: &[u8]) -> bool {
    if needle.is_empty() || haystack.len() < needle.len() {
        return false;
    }
    haystack.windows(needle.len()).any(|w| w == needle)
}

fn session_dir_has_test_harness(dir: &Path) -> bool {
    let Ok(entries) = fs::read_dir(dir) else {
        return false;
    };
    let mut objs: Vec<PathBuf> = entries
        .flatten()
        .map(|e| e.path())
        .filter(|p| p.extension().and_then(|e| e.to_str()) == Some("o"))
        .collect();
    objs.sort();
    for obj in objs {
        if let Ok(bytes) = fs::read(&obj)
            && (bytes_contain_slice(&bytes, b"test_main_static") || bytes_contain_slice(&bytes, b"test_main_env_args"))
        {
            return true;
        }
    }
    false
}

fn syntax_root_matches(dir: &Path, root_file: &Path) -> bool {
    let syntax_path = dir.join("nanorust-syntax.bin");
    let Ok(bytes) = fs::read(&syntax_path) else {
        return false;
    };
    let Ok(rec) = nanorust_syntax::crate_table::Record::parse(&bytes) else {
        return false;
    };
    let rec_root = rec.root();
    let norm_root = nanorust_syntax::crate_table::normalize(&root_file.to_string_lossy());
    rec_root == norm_root || rec_root.ends_with("/src/lib.rs") || rec_root == "src/lib.rs"
}

fn find_test_inc_session(inc_root: &Path, crate_name: &str, root_file: &Path) -> Option<PathBuf> {
    let prefix = format!("{crate_name}-");
    let entries = fs::read_dir(inc_root).ok()?;
    let mut candidates: Vec<(bool, i128, PathBuf)> = Vec::new();
    for entry in entries.flatten() {
        let path = entry.path();
        if !path.is_dir() {
            continue;
        }
        let Some(name) = path.file_name().and_then(|n| n.to_str()) else {
            continue;
        };
        if !name.starts_with(&prefix) {
            continue;
        }
        let Ok(subs) = fs::read_dir(&path) else { continue };
        let mut newest_sub: Option<(i128, PathBuf)> = None;
        for sub in subs.flatten() {
            let sp = sub.path();
            let Some(sn) = sp.file_name().and_then(|n| n.to_str()) else {
                continue;
            };
            if !sp.is_dir() || !sn.starts_with("s-") || sn.ends_with("-working") {
                continue;
            }
            if let Ok(meta) = sub.metadata() {
                let mtime = crate::store::mtime_nanos(&meta);
                if newest_sub.as_ref().is_none_or(|(b, _)| mtime > *b) {
                    newest_sub = Some((mtime, sp));
                }
            }
        }
        if let Some((mtime, sp)) = newest_sub
            && session_dir_has_test_harness(&sp)
        {
            let root_ok = syntax_root_matches(&sp, root_file);
            candidates.push((root_ok, mtime, sp));
        }
    }
    candidates.sort_by(|a, b| b.0.cmp(&a.0).then_with(|| b.1.cmp(&a.1)).then_with(|| a.2.cmp(&b.2)));
    candidates.into_iter().next().map(|(_, _, p)| p)
}

fn collect_dir_objects(dir: &Path) -> Vec<PathBuf> {
    let Ok(entries) = fs::read_dir(dir) else {
        return Vec::new();
    };
    let mut objs: Vec<PathBuf> = entries
        .flatten()
        .map(|e| e.path())
        .filter(|p| p.is_file() && p.extension().and_then(|e| e.to_str()) == Some("o"))
        .collect();
    objs.sort();
    objs
}

fn collect_dep_rlibs(target_dir: &Path, crate_name: &str, sysroot_rlibs: &[PathBuf]) -> Vec<PathBuf> {
    let mut rlibs = BTreeSet::new();
    let self_prefix = format!("lib{crate_name}-");
    let build_dir = target_dir.join("debug").join("build");
    if let Ok(pkgs) = fs::read_dir(&build_dir) {
        for pkg in pkgs.flatten() {
            let ppath = pkg.path();
            if !ppath.is_dir() {
                continue;
            }
            let Ok(hashes) = fs::read_dir(&ppath) else { continue };
            for hash in hashes.flatten() {
                let out_dir = hash.path().join("out");
                let Ok(files) = fs::read_dir(&out_dir) else { continue };
                for f in files.flatten() {
                    let fp = f.path();
                    let Some(name) = fp.file_name().and_then(|n| n.to_str()) else {
                        continue;
                    };
                    if name.ends_with(".rlib") && !name.starts_with(&self_prefix) && fp.is_file() {
                        rlibs.insert(fp);
                    }
                }
            }
        }
    }
    let deps_dir = target_dir.join("debug").join("deps");
    if let Ok(files) = fs::read_dir(&deps_dir) {
        for f in files.flatten() {
            let fp = f.path();
            let Some(name) = fp.file_name().and_then(|n| n.to_str()) else {
                continue;
            };
            if name.ends_with(".rlib") && !name.starts_with(&self_prefix) && fp.is_file() {
                rlibs.insert(fp);
            }
        }
    }
    for sr in sysroot_rlibs {
        rlibs.insert(sr.clone());
    }
    rlibs.into_iter().collect()
}

fn jit_last_segment(key: &str) -> &str {
    key.rsplit("::").next().unwrap_or(key)
}

fn has_inline_always_for_fn(path: &str, fn_name: &str) -> bool {
    let Ok(text) = fs::read_to_string(path) else {
        return false;
    };
    let needle = format!("fn {fn_name}");
    let lines: Vec<&str> = text.lines().collect();
    for (idx, line) in lines.iter().enumerate() {
        if line.contains(&needle) {
            let start = idx.saturating_sub(4);
            if lines[start..=idx].iter().any(|prev| prev.contains("inline(always)")) {
                return true;
            }
        }
    }
    false
}

fn load_jit_panic_symbols(inc_dir: &Path) -> HashMap<String, (String, nanorust_ir::Signature)> {
    let path = inc_dir.join("nanorust-panics.txt");
    let Ok(text) = fs::read_to_string(&path) else {
        return HashMap::new();
    };
    let mut table = HashMap::new();
    for line in text.lines() {
        let mut parts = line.splitn(3, '\t');
        let (Some(name), Some(symbol), Some(sig)) = (parts.next(), parts.next(), parts.next()) else {
            return HashMap::new();
        };
        let Some(sig) = nanorust_front::import::parse_sig(sig) else {
            return HashMap::new();
        };
        table.insert(name.to_string(), (symbol.to_string(), sig));
    }
    table
}

fn load_jit_dep_nrx(local_static: &'static [u8], inc_dir: &Path, export_dir: &Path, crate_name: &str) -> Vec<&'static [u8]> {
    let mut deps: Vec<&'static [u8]> = Vec::new();
    let mut queue: Vec<&'static [u8]> = vec![local_static];
    let mut seen_stable: HashSet<u64> = HashSet::new();
    if let Ok(local_rec) = nanorust_export::Record::open(local_static) {
        seen_stable.insert(local_rec.stable_crate_id());
    }
    if let Ok(entries) = fs::read_dir(inc_dir) {
        let mut shard_paths: Vec<PathBuf> = entries
            .flatten()
            .map(|e| e.path())
            .filter(|p| p.is_file() && p.extension().and_then(|e| e.to_str()) == Some("nrm"))
            .collect();
        shard_paths.sort();
        for path in shard_paths {
            if let Some(mapped) = nanorust_front::import::map_file(&path) {
                deps.push(mapped);
                queue.push(mapped);
            }
        }
    }
    let Ok(entries) = fs::read_dir(export_dir) else {
        return deps;
    };
    let mut by_krate: BTreeMap<String, Vec<PathBuf>> = BTreeMap::new();
    for entry in entries.flatten() {
        let path = entry.path();
        if !path.is_file() {
            continue;
        }
        let Some(stem) = path.file_stem().and_then(|s| s.to_str()) else {
            continue;
        };
        if path.extension().and_then(|e| e.to_str()) != Some("nrx") {
            continue;
        }
        let Some((krate, _)) = stem.rsplit_once('-') else {
            continue;
        };
        if krate == crate_name {
            continue;
        }
        by_krate.entry(krate.to_string()).or_default().push(path);
    }
    for list in by_krate.values_mut() {
        list.sort();
    }
    let mut needed: BTreeSet<String> = ["core", "alloc", "std", "test"].into_iter().map(str::to_string).collect();
    let mut visited_krates: BTreeSet<String> = BTreeSet::new();
    while let Some(buf) = queue.pop() {
        if let Ok(rec) = nanorust_export::Record::open(buf) {
            let mut seen_ids: HashSet<u32> = HashSet::new();
            for d in 0..rec.defs() {
                let str_id = rec.u32(nanorust_export::section::S::DefKrate, d);
                if seen_ids.insert(str_id) {
                    needed.insert(rec.str(str_id).to_string());
                }
            }
        }
        let pending: Vec<String> = needed.difference(&visited_krates).cloned().collect();
        for krate in pending {
            visited_krates.insert(krate.clone());
            if let Some(paths) = by_krate.get(&krate) {
                for path in paths {
                    if let Some(mapped) = nanorust_front::import::map_file(path)
                        && let Ok(rec) = nanorust_export::Record::open(mapped)
                        && seen_stable.insert(rec.stable_crate_id())
                    {
                        deps.push(mapped);
                        queue.push(mapped);
                    }
                }
            }
        }
    }
    deps
}

fn default_test_cfg() -> Vec<(String, Option<String>)> {
    vec![
        ("unix".to_string(), None),
        ("target_family".to_string(), Some("unix".to_string())),
        ("target_os".to_string(), Some("linux".to_string())),
        ("target_env".to_string(), Some("gnu".to_string())),
        ("target_pointer_width".to_string(), Some("64".to_string())),
        ("target_endian".to_string(), Some("little".to_string())),
        (
            "target_arch".to_string(),
            Some(if cfg!(target_arch = "aarch64") {
                "aarch64".to_string()
            } else {
                "x86_64".to_string()
            }),
        ),
        ("debug_assertions".to_string(), None),
        ("test".to_string(), None),
    ]
}

enum DeltaCompileResult {
    Unchanged,
    Delta(PathBuf),
    RebuildNeeded,
}

fn try_jit_delta_compile(pkg: &JitPkgInfo, session: &JitSession, session_dir: &Path) -> DeltaCompileResult {
    let Some(inc_dir) = session.inc_dir.as_deref() else {
        return DeltaCompileResult::RebuildNeeded;
    };
    let Some(export_dir) = session.export_dir.as_deref() else {
        return DeltaCompileResult::RebuildNeeded;
    };
    let export_bin = inc_dir.join("nanorust-export.bin");
    let Some(export_stamp) = file_stamp_string(&export_bin) else {
        return DeltaCompileResult::RebuildNeeded;
    };
    let base_syntax_path = session_dir.join(JIT_BASE_SYNTAX_FILE);
    let Ok(base_syntax_bytes) = fs::read(&base_syntax_path) else {
        return DeltaCompileResult::RebuildNeeded;
    };
    let Ok(base_rec) = nanorust_syntax::crate_table::Record::parse(&base_syntax_bytes) else {
        return DeltaCompileResult::RebuildNeeded;
    };
    let root_str = nanorust_syntax::crate_table::normalize(&pkg.root_file.to_string_lossy());
    let Ok(new_table) = nanorust_syntax::crate_table::build(&root_str, pkg.edition, "", &mut nanorust_front::splice::DiskSources) else {
        return DeltaCompileResult::RebuildNeeded;
    };
    let mut new_syntax_bytes = Vec::new();
    nanorust_syntax::crate_table::encode(&new_table, &mut new_syntax_bytes);
    let Ok(new_rec) = nanorust_syntax::crate_table::Record::parse(&new_syntax_bytes) else {
        return DeltaCompileResult::RebuildNeeded;
    };
    let mut diff_changes = Vec::new();
    nanorust_syntax::crate_table::diff(&base_rec, &new_rec, &mut diff_changes);
    if diff_changes.is_empty() {
        return DeltaCompileResult::Unchanged;
    }
    if !nanorust_syntax::crate_table::body_only(&diff_changes) {
        return DeltaCompileResult::RebuildNeeded;
    }
    let mut entry_by_key: HashMap<&str, (u128, Option<&str>)> = HashMap::with_capacity(new_table.entries.len());
    for entry in &new_table.entries {
        let fpath = new_table
            .files
            .get(entry.file as usize)
            .filter(|f| f.present)
            .map(|f| f.path.as_str());
        entry_by_key.insert(entry.key.as_str(), (entry.body, fpath));
    }
    let mut only: HashSet<String> = HashSet::new();
    let mut body_hashes: BTreeMap<String, u128> = BTreeMap::new();
    for (key, change) in &diff_changes {
        if *change != nanorust_syntax::identity::Change::Body {
            continue;
        }
        let Some(fn_name) = jit_last_segment(key).strip_prefix("fn ") else {
            return DeltaCompileResult::RebuildNeeded;
        };
        let base_fn_name = fn_name.split_once('#').map_or(fn_name, |(n, _)| n);
        let Some(&(body_hash, fpath)) = entry_by_key.get(*key) else {
            return DeltaCompileResult::RebuildNeeded;
        };
        if let Some(path) = fpath
            && has_inline_always_for_fn(path, base_fn_name)
        {
            return DeltaCompileResult::RebuildNeeded;
        }
        only.insert((*key).to_string());
        body_hashes.insert((*key).to_string(), body_hash);
    }
    if only.is_empty() {
        return DeltaCompileResult::Unchanged;
    }
    let mut delta_hasher = Sha256::new();
    delta_hasher.field("export", export_stamp.as_bytes());
    for (key, body) in &body_hashes {
        delta_hasher.field("key", key.as_bytes());
        delta_hasher.field("body", &body.to_le_bytes());
    }
    let delta_dir = session_dir.join(JIT_DELTA_DIR);
    let delta_path = delta_dir.join(format!("{}.o", &delta_hasher.finish().hex()[..24]));
    if delta_path.is_file() {
        return DeltaCompileResult::Delta(delta_path);
    }
    let Some(local_static) = nanorust_front::import::map_file(&export_bin) else {
        return DeltaCompileResult::RebuildNeeded;
    };
    let deps_static = load_jit_dep_nrx(local_static, inc_dir, export_dir, &pkg.crate_name);
    let panic_symbols = load_jit_panic_symbols(inc_dir);
    let target = nanorust_front::splice::Target {
        record: local_static,
        deps: deps_static,
        panic_symbols,
        overflow_checks: true,
        cfg: Some(default_test_cfg()),
    };
    let splice = match nanorust_front::splice::compile_bodies(&new_table, &mut nanorust_front::splice::DiskSources, target, Some(&only)) {
        Ok(s) => s,
        Err(err) => {
            if std::env::var("NANORUST_DEBUG").is_ok_and(|v| v == "1") {
                eprintln!("nanorust: debug: jit delta compile_bodies err: {err:?}");
            }
            return DeltaCompileResult::RebuildNeeded;
        }
    };
    if !splice.refused.is_empty() || splice.bodies.is_empty() {
        if std::env::var("NANORUST_DEBUG").is_ok_and(|v| v == "1") {
            eprintln!(
                "nanorust: debug: jit delta refused={:?} bodies={}",
                splice.refused,
                splice.bodies.len()
            );
        }
        return DeltaCompileResult::RebuildNeeded;
    }
    let Ok(obj_bytes) = nanorust_front::patch::compile_object(&splice.module) else {
        return DeltaCompileResult::RebuildNeeded;
    };
    if fs::create_dir_all(&delta_dir).is_err() {
        return DeltaCompileResult::RebuildNeeded;
    }
    if crate::store::write_atomic(&delta_path, &obj_bytes, 0o644).is_err() {
        return DeltaCompileResult::RebuildNeeded;
    }
    DeltaCompileResult::Delta(delta_path)
}

enum JitExecOutcome {
    Exit(i32),
    Fallback(String),
}

fn invoke_jit_runner(jit_bin: &Path, session: &JitSession, session_dir: &Path, parsed: &ParsedJitArgs, pkg_dir: &Path) -> JitExecOutcome {
    let mut cmd = Command::new(jit_bin);
    cmd.arg("run-tests");
    for delta in &session.active_deltas {
        cmd.arg(delta);
    }
    for obj in &session.base_objs {
        cmd.arg(obj);
    }
    for rlib in &session.rlibs {
        cmd.arg(rlib);
    }
    for lib in &session.shared_libs {
        cmd.arg("--lib").arg(lib);
    }
    cmd.arg("--no-sysroot");
    if parsed.json {
        cmd.arg("--json");
    } else {
        cmd.arg("--format").arg("cargo");
    }
    let cache_path = session_dir.join(JIT_PASS_CACHE_FILE);
    let index_cache_path = session_dir.join(format!("{JIT_PASS_CACHE_FILE}.idx"));
    let is_unfiltered_pass_cache = parsed.filter.is_none() && !parsed.ignored_only && !parsed.list_only && !parsed.nocapture && !parsed.all;
    if is_unfiltered_pass_cache {
        cmd.arg("--cache").arg(&cache_path);
    } else {
        cmd.arg("--index-cache").arg(&index_cache_path);
        if !parsed.list_only {
            cmd.arg("--all");
        }
    }
    if let Some(pat) = &parsed.filter {
        cmd.arg("--filter").arg(pat);
    }
    if parsed.exact {
        cmd.arg("--exact");
    }
    if parsed.ignored_only {
        cmd.arg("--ignored");
    }
    if parsed.include_ignored {
        cmd.arg("--include-ignored");
    }
    if parsed.list_only {
        cmd.arg("--list");
    }
    if parsed.quiet {
        cmd.arg("--quiet");
    }
    if let Some(threads) = parsed.test_threads {
        cmd.arg("--test-threads").arg(threads.to_string());
    }
    cmd.args(&parsed.extra_jit_flags);
    cmd.current_dir(pkg_dir);
    let output = match cmd.output() {
        Ok(out) => out,
        Err(err) => return JitExecOutcome::Fallback(format!("failed to launch {}: {err}", jit_bin.display())),
    };
    if output.status.success() {
        let _ = std::io::stdout().write_all(&output.stdout);
        return JitExecOutcome::Exit(0);
    }
    let stdout_str = String::from_utf8_lossy(&output.stdout);
    if stdout_str.contains("test result: FAILED.") {
        let _ = std::io::stdout().write_all(&output.stdout);
        let _ = std::io::stderr().write_all(&output.stderr);
        return JitExecOutcome::Exit(101);
    }
    let stderr_str = String::from_utf8_lossy(&output.stderr).trim().to_string();
    JitExecOutcome::Fallback(stderr_str)
}

fn write_base_syntax(pkg: &JitPkgInfo, session_dir: &Path) {
    let root_str = nanorust_syntax::crate_table::normalize(&pkg.root_file.to_string_lossy());
    if let Ok(table) = nanorust_syntax::crate_table::build(&root_str, pkg.edition, "", &mut nanorust_front::splice::DiskSources) {
        let mut bytes = Vec::new();
        nanorust_syntax::crate_table::encode(&table, &mut bytes);
        let _ = crate::store::write_atomic(&session_dir.join(JIT_BASE_SYNTAX_FILE), &bytes, 0o644);
    }
}

enum ColdBuildOutcome {
    Ready(JitSession),
    CompileFailed(i32),
    Fallback(String),
}

fn build_zero_dep_jit_session(pkg: &JitPkgInfo, tc: &JitToolchain, session_dir: &Path, mstamp: String) -> ColdBuildOutcome {
    let objs_dir = session_dir.join(JIT_OBJS_DIR);
    let inc_root = session_dir.join(JIT_INC_DIR);
    let _ = fs::remove_dir_all(&objs_dir);
    if fs::create_dir_all(&objs_dir).is_err() || fs::create_dir_all(&inc_root).is_err() {
        return ColdBuildOutcome::Fallback("cannot create jit session dirs".to_string());
    }
    let export_dir = pkg.target_dir.join("nanorust-export");
    let nrx_cache_dir = crate::config::nanorust_home().join(JIT_NRX_CACHE_DIR).join(&tc.name);
    let backend = find_jit_backend();
    if backend.is_some() {
        let _ = fs::create_dir_all(&export_dir);
        seed_nrx_cache(&nrx_cache_dir, &export_dir);
    }
    let mut cmd = Command::new(&tc.rustc);
    cmd.args([
        "--crate-name",
        &pkg.crate_name,
        "--edition",
        &pkg.edition_str,
        "--test",
        "--emit=obj",
        "-C",
        "symbol-mangling-version=v0",
    ]);
    cmd.arg("--out-dir").arg(&objs_dir);
    cmd.arg("-C").arg(format!("incremental={}", inc_root.display()));
    if let Some(be) = &backend {
        cmd.arg(format!("-Zcodegen-backend={}", be.display()));
        cmd.env("NANORUST_EXPORT", &export_dir);
        cmd.env("NANORUST_EXPORT_EXTERN", "missing");
    }
    cmd.arg(&pkg.root_file);
    cmd.current_dir(&pkg.pkg_dir);
    cmd.env_remove("RUSTC_WRAPPER");
    let output = match cmd.output() {
        Ok(out) => out,
        Err(err) => return ColdBuildOutcome::Fallback(format!("failed to run rustc: {err}")),
    };
    if !output.status.success() {
        let stderr = String::from_utf8_lossy(&output.stderr);
        if stderr.contains("error[") || stderr.contains("error: aborting") {
            let _ = std::io::stderr().write_all(&output.stderr);
            return ColdBuildOutcome::CompileFailed(101);
        }
        return ColdBuildOutcome::Fallback(stderr.lines().take(4).collect::<Vec<_>>().join(" | "));
    }
    if backend.is_some() {
        save_sysroot_nrx_cache(&export_dir, &nrx_cache_dir);
    }
    let base_objs = collect_dir_objects(&objs_dir);
    if base_objs.is_empty() {
        return ColdBuildOutcome::Fallback("rustc --emit=obj produced no object files".to_string());
    }
    let inc_dir = newest_session_subdir(&inc_root, &pkg.crate_name);
    let session = JitSession {
        manifest_stamp: mstamp,
        inc_dir,
        export_dir: backend.map(|_| export_dir),
        base_objs,
        active_deltas: Vec::new(),
        rlibs: tc.sysroot_rlibs.clone(),
        shared_libs: vec![tc.std_so.clone()],
    };
    ColdBuildOutcome::Ready(session)
}

fn build_cargo_jit_session(
    pkg: &JitPkgInfo,
    tc: &JitToolchain,
    pre: &[String],
    subcommand: usize,
    no_store: bool,
    mstamp: String,
) -> ColdBuildOutcome {
    let mut build_args = pre.to_vec();
    build_args.insert(subcommand + 1, "--no-run".to_string());
    let mut driver_args: Vec<String> = Vec::new();
    if no_store {
        driver_args.push("--no-store".to_string());
    }
    driver_args.extend(build_args);
    let built = crate::driver::cargo(&driver_args);
    if built != 0 {
        return ColdBuildOutcome::CompileFailed(built);
    }
    let inc_root = pkg.target_dir.join("debug").join("incremental");
    let Some(inc_dir) = find_test_inc_session(&inc_root, &pkg.crate_name, &pkg.root_file) else {
        return ColdBuildOutcome::Fallback("no incremental test session found".to_string());
    };
    let base_objs = collect_dir_objects(&inc_dir);
    if base_objs.is_empty() {
        return ColdBuildOutcome::Fallback("incremental test session has no .o files".to_string());
    }
    let rlibs = collect_dep_rlibs(&pkg.target_dir, &pkg.crate_name, &tc.sysroot_rlibs);
    let export_dir = pkg.target_dir.join("nanorust-export");
    let session = JitSession {
        manifest_stamp: mstamp,
        inc_dir: Some(inc_dir),
        export_dir: export_dir.is_dir().then_some(export_dir),
        base_objs,
        active_deltas: Vec::new(),
        rlibs,
        shared_libs: vec![tc.std_so.clone()],
    };
    ColdBuildOutcome::Ready(session)
}

fn save_jit_session(pkg: &JitPkgInfo, session: &JitSession, session_dir: &Path, src_stamps: &BTreeMap<String, (u64, i128)>) {
    let _ = fs::create_dir_all(session_dir);
    let _ = crate::store::write_atomic(&session_dir.join(JIT_SESSION_FILE), session.encode().as_bytes(), 0o644);
    let _ = crate::store::write_atomic(
        &session_dir.join(JIT_SRC_STAMPS_FILE),
        encode_rs_stamps(src_stamps).as_bytes(),
        0o644,
    );
    if !session_dir.join(JIT_BASE_SYNTAX_FILE).is_file() {
        write_base_syntax(pkg, session_dir);
    }
}

fn try_run_jit_crate(args: &[String], subcommand: usize, no_store: bool, forced: bool) -> Result<Option<i32>, String> {
    if !cfg!(all(target_os = "linux", target_arch = "x86_64")) {
        return Ok(None);
    }
    let jit_bin = match find_jit_binary() {
        Ok(p) => p,
        Err(err) => {
            if forced {
                return Err(err);
            }
            return Ok(None);
        }
    };
    let split = args.iter().position(|arg| arg == "--").unwrap_or(args.len());
    let pre = &args[..split];
    let post = args.get(split + 1..).unwrap_or(&[]);
    let Some(parsed) = parse_jit_test_args(pre, post, subcommand, forced) else {
        return Ok(None);
    };
    let Ok(cwd) = std::env::current_dir() else {
        return Ok(None);
    };
    if !forced && project_runner(&cwd) {
        return Ok(None);
    }
    let Some(tc) = find_jit_toolchain() else {
        if forced {
            return Err("nanorust test --jit: could not locate sysroot libstd/libtest".to_string());
        }
        return Ok(None);
    };
    let Some(pkg) = resolve_jit_pkg(&cwd, &parsed) else {
        return Ok(None);
    };
    let Some(mstamp) = manifest_stamp(&pkg) else {
        return Ok(None);
    };
    let session_dir = jit_session_dir(&pkg, &tc);
    let cur_stamps = collect_rs_stamps(&pkg.pkg_dir.join("src"));
    let mut session: Option<JitSession> = None;
    let mut needs_base_syntax = false;
    if let Ok(sess_text) = fs::read_to_string(session_dir.join(JIT_SESSION_FILE))
        && let Some(mut loaded) = JitSession::decode(&sess_text)
        && loaded.manifest_stamp == mstamp
        && loaded.files_valid()
    {
        let saved_stamps = fs::read_to_string(session_dir.join(JIT_SRC_STAMPS_FILE))
            .ok()
            .and_then(|t| decode_rs_stamps(&t));
        if saved_stamps.as_ref() == Some(&cur_stamps) {
            session = Some(loaded);
        } else {
            match try_jit_delta_compile(&pkg, &loaded, &session_dir) {
                DeltaCompileResult::Unchanged => {
                    loaded.active_deltas.clear();
                    save_jit_session(&pkg, &loaded, &session_dir, &cur_stamps);
                    session = Some(loaded);
                }
                DeltaCompileResult::Delta(delta_path) => {
                    loaded.active_deltas = vec![delta_path];
                    save_jit_session(&pkg, &loaded, &session_dir, &cur_stamps);
                    session = Some(loaded);
                }
                DeltaCompileResult::RebuildNeeded => {}
            }
        }
    }
    if session.is_none() {
        let built = if pkg.no_deps {
            build_zero_dep_jit_session(&pkg, &tc, &session_dir, mstamp)
        } else {
            build_cargo_jit_session(&pkg, &tc, pre, subcommand, no_store, mstamp)
        };
        match built {
            ColdBuildOutcome::Ready(fresh) => {
                needs_base_syntax = true;
                session = Some(fresh);
            }
            ColdBuildOutcome::CompileFailed(code) => return Ok(Some(code)),
            ColdBuildOutcome::Fallback(reason) => {
                if forced {
                    return Err(format!("nanorust test --jit: {reason}"));
                }
                if std::env::var("NANORUST_DEBUG").is_ok_and(|v| v == "1") {
                    eprintln!("nanorust: debug: jit test fallback: {reason}");
                }
                return Ok(None);
            }
        }
    }
    let session = session.expect("jit session initialized");
    if needs_base_syntax {
        let _ = fs::create_dir_all(&session_dir);
        write_base_syntax(&pkg, &session_dir);
        save_jit_session(&pkg, &session, &session_dir, &cur_stamps);
    }
    match invoke_jit_runner(&jit_bin, &session, &session_dir, &parsed, &pkg.pkg_dir) {
        JitExecOutcome::Exit(code) => Ok(Some(code)),
        JitExecOutcome::Fallback(reason) => {
            let _ = fs::remove_file(session_dir.join(JIT_SESSION_FILE));
            if forced {
                return Err(format!("nanorust test --jit: {reason}"));
            }
            if std::env::var("NANORUST_DEBUG").is_ok_and(|v| v == "1") {
                eprintln!("nanorust: debug: jit test fallback: {reason}");
            }
            Ok(None)
        }
    }
}

fn try_run_jit_auto(args: &[String], subcommand: usize, no_store: bool) -> Option<i32> {
    try_run_jit_crate(args, subcommand, no_store, false).ok().flatten()
}

fn run_jit(args: &[String], subcommand: usize, _llvm: bool, no_store: bool) -> i32 {
    let jit_bin = match find_jit_binary() {
        Ok(path) => path,
        Err(error) => {
            eprintln!("{error}");
            return 1;
        }
    };
    let rest = &args[subcommand + 1..];
    let has_direct_inputs = rest.iter().any(|arg| is_jit_input_path(arg));
    if has_direct_inputs {
        let mut forwarded = Vec::with_capacity(rest.len() + 1);
        forwarded.push("test".to_string());
        for arg in rest {
            if arg != "--" {
                forwarded.push(arg.clone());
            }
        }
        return match Command::new(&jit_bin).args(&forwarded).status() {
            Ok(status) => status.code().unwrap_or(1),
            Err(error) => {
                eprintln!("nanorust test --jit: failed to launch {}: {error}", jit_bin.display());
                1
            }
        };
    }
    match try_run_jit_crate(args, subcommand, no_store, true) {
        Ok(Some(code)) => code,
        Ok(None) => {
            eprintln!("nanorust test --jit: unsupported test target or flags");
            1
        }
        Err(err) => {
            eprintln!("{err}");
            1
        }
    }
}
