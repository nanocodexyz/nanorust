use nanorust::json::{self, Value};
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::io::IsTerminal;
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

pub fn run(args: &[String], llvm: bool, no_store: bool, jit: bool) -> Option<i32> {
    let subcommand = args.iter().position(|arg| !arg.starts_with('-') && !arg.starts_with('+'))?;
    let mode = match args[subcommand].as_str() {
        "run" | "r" => Mode::Run,
        "test" | "t" => Mode::Test,
        _ => return None,
    };
    if jit && mode == Mode::Test {
        return Some(run_jit(args, subcommand));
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

fn jit_package_name(pkg_dir: &Path) -> Option<String> {
    let text = fs::read_to_string(pkg_dir.join("Cargo.toml")).ok()?;
    let mut in_pkg = false;
    for line in text.lines() {
        let trimmed = line.trim();
        if trimmed.starts_with('[') {
            in_pkg = trimmed == "[package]";
            continue;
        }
        if in_pkg
            && let Some((k, v)) = trimmed.split_once('=')
            && k.trim() == "name"
        {
            return Some(v.trim().trim_matches('"').replace('-', "_"));
        }
    }
    None
}

fn newest_rs_mtime(dir: &Path) -> std::time::SystemTime {
    let mut newest = std::time::UNIX_EPOCH;
    let mut stack = vec![dir.to_path_buf()];
    while let Some(current) = stack.pop() {
        let Ok(entries) = fs::read_dir(&current) else { continue };
        for entry in entries.flatten() {
            let path = entry.path();
            if path.is_dir() {
                stack.push(path);
            } else if path.extension().and_then(|ext| ext.to_str()) == Some("rs")
                && let Ok(meta) = entry.metadata()
                && let Ok(modified) = meta.modified()
                && modified > newest
            {
                newest = modified;
            }
        }
    }
    newest
}

fn collect_cached_jit_objects(dir: &Path, pkg_stem: Option<&str>, out: &mut Vec<PathBuf>) {
    let Ok(entries) = fs::read_dir(dir) else { return };
    let mut paths: Vec<PathBuf> = entries.flatten().map(|entry| entry.path()).collect();
    paths.sort();
    for path in paths {
        if path.is_dir() {
            collect_cached_jit_objects(&path, pkg_stem, out);
            continue;
        }
        let Some(name) = path.file_name().and_then(|n| n.to_str()) else {
            continue;
        };
        if !name.ends_with(".o") {
            continue;
        }
        if let Some(stem) = pkg_stem {
            let dashed = stem.replace('_', "-");
            let matches_stem = name.starts_with(stem)
                || name.starts_with(&format!("lib{stem}"))
                || name.starts_with(&dashed)
                || name.starts_with(&format!("lib{dashed}"));
            if !matches_stem {
                continue;
            }
        }
        out.push(path);
    }
}

fn find_sysroot_std_so() -> Option<PathBuf> {
    let host = nanorust::invocation::host_triple();
    let mut candidates = Vec::new();
    let rustup_home = std::env::var_os("RUSTUP_HOME")
        .filter(|v| !v.is_empty())
        .map(PathBuf::from)
        .or_else(|| std::env::var_os("HOME").map(|h| PathBuf::from(h).join(".rustup")));
    if let Some(rustup) = rustup_home {
        let toolchains = rustup.join("toolchains");
        if let Ok(entries) = fs::read_dir(&toolchains) {
            let mut dirs: Vec<PathBuf> = entries.flatten().map(|e| e.path()).filter(|p| p.is_dir()).collect();
            let preferred = std::env::var("RUSTUP_TOOLCHAIN").ok();
            let backend_hint = fs::read_to_string(crate::config::nanorust_home().join("backend").join("last-used")).ok();
            dirs.sort_by(|a, b| {
                let rank = |path: &Path| -> u8 {
                    let Some(name) = path.file_name().and_then(|n| n.to_str()) else {
                        return 4;
                    };
                    if preferred.as_deref().is_some_and(|pref| name.starts_with(pref)) {
                        0
                    } else if backend_hint
                        .as_deref()
                        .is_some_and(|hint| hint.contains(name) || name.starts_with("nightly-20"))
                    {
                        1
                    } else if name.starts_with("nightly-20") {
                        2
                    } else if name.starts_with("nightly-") {
                        3
                    } else {
                        4
                    }
                };
                rank(a).cmp(&rank(b)).then_with(|| b.cmp(a))
            });
            for dir in dirs {
                candidates.push(dir.join("lib").join("rustlib").join(host).join("lib"));
            }
        }
    }
    if let Ok(rustc_bin) = std::env::var("RUSTC")
        && let Ok(rustc_path) = fs::canonicalize(&rustc_bin)
        && let Some(sysroot) = rustc_path.parent().and_then(|p| p.parent())
    {
        candidates.push(sysroot.join("lib").join("rustlib").join(host).join("lib"));
    }
    for dir in candidates {
        let Ok(entries) = fs::read_dir(&dir) else { continue };
        let mut libs: Vec<PathBuf> = entries
            .flatten()
            .map(|e| e.path())
            .filter(|p| {
                p.file_name()
                    .and_then(|n| n.to_str())
                    .is_some_and(|n| n.starts_with("libstd-") && n.ends_with(std::env::consts::DLL_SUFFIX))
            })
            .collect();
        libs.sort();
        if let Some(found) = libs.pop() {
            return Some(found);
        }
    }
    None
}

fn build_jit_test_object(pkg_dir: &Path, crate_name: &str, out_obj: &Path) -> Result<(), String> {
    let src_lib = pkg_dir.join("src").join("lib.rs");
    let src_main = pkg_dir.join("src").join("main.rs");
    let root = if src_lib.is_file() {
        src_lib
    } else if src_main.is_file() {
        src_main
    } else {
        return Err(format!("no src/lib.rs or src/main.rs under {}", pkg_dir.display()));
    };
    if let Some(parent) = out_obj.parent() {
        fs::create_dir_all(parent).map_err(|e| format!("cannot create {}: {e}", parent.display()))?;
    }
    let config = crate::config::Config::from_env();
    let edition_str = fs::read_to_string(pkg_dir.join("Cargo.toml"))
        .ok()
        .and_then(|text| {
            text.lines().find_map(|line| {
                let trimmed = line.trim();
                let (k, v) = trimmed.split_once('=')?;
                (k.trim() == "edition").then(|| v.trim().trim_matches('"').to_string())
            })
        })
        .unwrap_or_else(|| "2021".to_string());
    let cold_args = vec![
        "--crate-name".to_string(),
        crate_name.to_string(),
        "--crate-type".to_string(),
        "lib".to_string(),
        "--edition".to_string(),
        edition_str.clone(),
        "--emit=link".to_string(),
        "-o".to_string(),
        out_obj.to_string_lossy().into_owned(),
        root.to_string_lossy().into_owned(),
    ];
    let rustc_bin = std::env::var("RUSTC").unwrap_or_else(|_| "rustc".to_string());
    if let Ok(invocation) = nanorust::invocation::parse(&cold_args) {
        let mut front_cfg = config.clone();
        front_cfg.cold_front = true;
        let cwd_str = pkg_dir.to_string_lossy();
        match crate::wrapper::try_cold_front(&front_cfg, &invocation, &cold_args, &cwd_str, &rustc_bin) {
            crate::wrapper::ColdFrontOutcome::Compiled { .. } => return Ok(()),
            crate::wrapper::ColdFrontOutcome::Skipped { source, reason, .. } => {
                crate::wrapper::enforce_rustc_policy(&config, crate_name, &source, &reason);
            }
        }
    }
    if config.no_rustc {
        panic!(
            "NANORUST_NO_RUSTC: refused to spawn rustc to build JIT test object for crate '{crate_name}' ({})",
            root.display()
        );
    }
    let rustc = std::env::var("RUSTC").unwrap_or_else(|_| "rustc".to_string());
    let output = Command::new(&rustc)
        .args([
            "--crate-name",
            crate_name,
            "--crate-type",
            "lib",
            "--edition",
            &edition_str,
            "--emit=obj",
            "-o",
        ])
        .arg(out_obj)
        .arg(&root)
        .env_remove("RUSTC_WRAPPER")
        .output()
        .map_err(|e| format!("failed to run {rustc}: {e}"))?;
    if !output.status.success() {
        let stderr = String::from_utf8_lossy(&output.stderr);
        let first = stderr.lines().take(6).collect::<Vec<_>>().join(" | ");
        return Err(format!("rustc --emit=obj failed for {crate_name}: {first}"));
    }
    Ok(())
}

fn run_jit(args: &[String], subcommand: usize) -> i32 {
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
    let split = args.iter().position(|arg| arg == "--").unwrap_or(args.len());
    let pre = &args[subcommand + 1..split];
    let post = args.get(split + 1..).unwrap_or(&[]);
    let mut manifest_path: Option<String> = None;
    let mut package: Option<String> = None;
    let mut release = false;
    let mut filter: Option<String> = None;
    let mut list = false;
    let mut all = false;
    let mut json = false;
    let mut quiet = false;
    let mut extra_jit_flags: Vec<String> = Vec::new();
    let mut index = 0usize;
    while index < pre.len() {
        let arg = &pre[index];
        if arg == "--manifest-path" {
            index += 1;
            manifest_path = pre.get(index).cloned();
        } else if let Some(rest) = arg.strip_prefix("--manifest-path=") {
            manifest_path = Some(rest.to_string());
        } else if arg == "-p" || arg == "--package" {
            index += 1;
            package = pre.get(index).cloned();
        } else if let Some(rest) = arg.strip_prefix("--package=") {
            package = Some(rest.to_string());
        } else if arg == "--release" || arg == "-r" {
            release = true;
        } else if arg == "--list" {
            list = true;
        } else if arg == "--all" {
            all = true;
        } else if arg == "--json" {
            json = true;
        } else if arg == "--quiet" || arg == "-q" {
            quiet = true;
        } else if arg == "--filter" {
            index += 1;
            filter = pre.get(index).cloned();
        } else if let Some(rest) = arg.strip_prefix("--filter=") {
            filter = Some(rest.to_string());
        } else if arg == "--changed" || arg == "--changed-symbol" || arg == "--entry" || arg == "--lib" {
            extra_jit_flags.push(arg.clone());
            index += 1;
            if let Some(val) = pre.get(index) {
                extra_jit_flags.push(val.clone());
            }
        } else if !arg.starts_with('-') && filter.is_none() {
            filter = Some(arg.clone());
        }
        index += 1;
    }
    let mut p_idx = 0usize;
    while p_idx < post.len() {
        let arg = &post[p_idx];
        match arg.as_str() {
            "--list" => list = true,
            "--all" => all = true,
            "--json" => json = true,
            "--quiet" | "-q" => quiet = true,
            "--nocapture" | "--exact" | "--show-output" => {}
            _ if arg == "--filter" => {
                p_idx += 1;
                filter = post.get(p_idx).cloned();
            }
            _ if arg.starts_with("--filter=") => {
                filter = arg.strip_prefix("--filter=").map(str::to_string);
            }
            _ if !arg.starts_with('-') && filter.is_none() => {
                filter = Some(arg.clone());
            }
            _ => {}
        }
        p_idx += 1;
    }
    let Ok(cwd) = std::env::current_dir() else {
        eprintln!("nanorust test --jit: cannot determine current directory");
        return 1;
    };
    let Some((ws_dir, pkg_dir)) = jit_workspace_dir(&cwd, manifest_path.as_deref()) else {
        eprintln!("nanorust test --jit: no Cargo.toml found from {}", cwd.display());
        return 1;
    };
    let target_dir = std::env::var_os("CARGO_TARGET_DIR")
        .filter(|v| !v.is_empty())
        .map(PathBuf::from)
        .unwrap_or_else(|| ws_dir.join("target"));
    let profile = if release { "release" } else { "debug" };
    let pkg_stem = package
        .as_deref()
        .map(|name| name.replace('-', "_"))
        .or_else(|| jit_package_name(&pkg_dir));
    let jit_cache_dir = target_dir.join(".nanorust").join("jit-tests");
    let mut objects: Vec<PathBuf> = Vec::new();
    collect_cached_jit_objects(&jit_cache_dir, pkg_stem.as_deref(), &mut objects);
    if !objects.is_empty() {
        let src_dir = pkg_dir.join("src");
        let newest_src = newest_rs_mtime(&src_dir);
        let stale = objects
            .iter()
            .any(|obj| fs::metadata(obj).and_then(|m| m.modified()).is_ok_and(|mtime| newest_src > mtime));
        if stale {
            objects.clear();
        }
    }
    if objects.is_empty() {
        let deps_dir = target_dir.join(profile).join("deps");
        collect_cached_jit_objects(&deps_dir, pkg_stem.as_deref(), &mut objects);
    }
    if objects.is_empty() {
        let inc_dir = target_dir.join(profile).join("incremental");
        collect_cached_jit_objects(&inc_dir, pkg_stem.as_deref(), &mut objects);
    }
    if objects.is_empty() {
        if let Some(stem) = &pkg_stem {
            let out_obj = jit_cache_dir.join(format!("{stem}.o"));
            if let Err(error) = build_jit_test_object(&pkg_dir, stem, &out_obj) {
                eprintln!("nanorust test --jit: no cached test objects found and object emit failed: {error}");
                return 1;
            }
            objects.push(out_obj);
        } else {
            eprintln!(
                "nanorust test --jit: no cached test objects found in {} (pass <file.o> explicitly or specify -p <crate>)",
                target_dir.display()
            );
            return 1;
        }
    }
    objects.sort();
    objects.dedup();
    let cache_file = target_dir.join(".nanorust").join("jit-test-cache.txt");
    if let Some(parent) = cache_file.parent() {
        let _ = fs::create_dir_all(parent);
    }
    let mut cmd = Command::new(&jit_bin);
    cmd.arg("test");
    for obj in &objects {
        cmd.arg(obj);
    }
    if !extra_jit_flags.iter().any(|flag| flag == "--lib")
        && let Some(std_so) = find_sysroot_std_so()
    {
        cmd.arg("--lib").arg(std_so);
    }
    cmd.arg("--cache").arg(&cache_file);
    if let Some(pat) = filter {
        cmd.arg("--filter").arg(pat);
    }
    if list {
        cmd.arg("--list");
    }
    if all {
        cmd.arg("--all");
    }
    if json {
        cmd.arg("--json");
    }
    if quiet {
        cmd.arg("--quiet");
    }
    cmd.args(&extra_jit_flags);
    match cmd.status() {
        Ok(status) => status.code().unwrap_or(1),
        Err(error) => {
            eprintln!("nanorust test --jit: failed to launch {}: {error}", jit_bin.display());
            1
        }
    }
}
