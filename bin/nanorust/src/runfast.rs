use nanorust::json::{self, Value};
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::io::IsTerminal;
use std::os::unix::process::CommandExt;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

pub const RUNNER: &str = "nanorust-runner";
pub const RECORD_VARIABLE: &str = "NANORUST_RUN_RECORD";
pub const MAGIC: &str = "NRR2";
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

fn invocations(captured: &[Captured], targets: &BTreeMap<String, Target>) -> Option<Vec<Invocation>> {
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
        out.push(Invocation {
            doc: invocation.doc,
            label,
            hint,
            program: invocation.program.clone(),
            cwd: invocation.cwd.clone(),
            args: invocation.args.clone(),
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
        let passed = command(invocation, &invocation.args).status().is_ok_and(|status| status.success());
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

pub fn run(args: &[String], llvm: bool, no_store: bool) -> Option<i32> {
    let subcommand = args.iter().position(|arg| !arg.starts_with('-') && !arg.starts_with('+'))?;
    let mode = match args[subcommand].as_str() {
        "run" | "r" => Mode::Run,
        "test" | "t" => Mode::Test,
        _ => return None,
    };
    if std::env::var("NANORUST_JOURNAL").is_ok_and(|value| value == "0") {
        return None;
    }
    let split = args.iter().position(|arg| arg == "--").unwrap_or(args.len());
    let (pre, post) = (&args[..split], args.get(split + 1..).unwrap_or(&[]));
    if pre.iter().any(|arg| {
        arg.starts_with("--message-format")
            || arg.starts_with("--target")
            || matches!(arg.as_str(), "-h" | "--help" | "--no-run" | "-v" | "-vv" | "--verbose")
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
        Mode::Run => record_path(&plan.path, mode, pre),
        Mode::Test => record_path(&plan.path, mode, args),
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
        .and_then(|targets| invocations(&captured, &targets))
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
