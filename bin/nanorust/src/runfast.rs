use std::fs;
use std::os::unix::process::CommandExt;
use std::path::{Path, PathBuf};

pub const RUNNER: &str = "nanorust-runner";
pub const RECORD_VARIABLE: &str = "NANORUST_RUN_RECORD";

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

fn record_path(journal: &Path, pre: &[String]) -> PathBuf {
    let mut hasher = nanorust::sha256::Sha256::new();
    for arg in pre {
        hasher.field("arg", arg.as_bytes());
    }
    journal.with_extension(format!("run-{}", &hasher.finish().hex()[..16]))
}

pub fn run(args: &[String], llvm: bool, no_store: bool) -> Option<i32> {
    let subcommand_index = args.iter().position(|arg| !arg.starts_with('-') && !arg.starts_with('+'))?;
    if !matches!(args[subcommand_index].as_str(), "run" | "r") || std::env::var("NANORUST_JOURNAL").is_ok_and(|value| value == "0") {
        return None;
    }
    let split = args.iter().position(|arg| arg == "--").unwrap_or(args.len());
    let (pre, post) = (&args[..split], args.get(split + 1..).unwrap_or(&[]));
    if pre
        .iter()
        .any(|arg| arg.starts_with("--message-format") || arg.starts_with("--target") || arg == "-h" || arg == "--help")
    {
        return None;
    }
    let cwd = std::env::current_dir().ok()?;
    if project_runner(&cwd) {
        return None;
    }
    let mut build_args = pre.to_vec();
    build_args[subcommand_index] = "build".to_string();
    let plan = crate::noop::plan(&build_args, llvm, no_store)?;
    let record = record_path(&plan.path, pre);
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
    if let Ok(text) = fs::read_to_string(&record) {
        let mut lines = text.lines();
        if let Some(binary) = lines.next().filter(|binary| Path::new(binary).is_file()) {
            let mut command = std::process::Command::new(binary);
            command.args(post);
            for line in lines {
                if let Some((name, value)) = line.split_once('=') {
                    command.env(name, value);
                }
            }
            let error = command.exec();
            eprintln!("nanorust: cannot run {binary}: {error}");
            return Some(1);
        }
    }
    let config = crate::config::Config::from_env();
    let runner = native_runner(&config.home)?;
    let raw = record.with_extension("raw");
    let _ = fs::remove_file(&raw);
    let mut cargo_args = pre.to_vec();
    cargo_args.push("--".to_string());
    cargo_args.extend(post.iter().cloned());
    let mut prepared = crate::driver::cargo_command_with(&cargo_args, llvm, no_store, None, true).ok()?;
    prepared.command.env(runner_variable(), &runner).env(RECORD_VARIABLE, &raw);
    let status = prepared.command.status().ok()?;
    let _ = fs::remove_file(&prepared.log);
    if let Ok(text) = fs::read_to_string(&raw) {
        let current: std::collections::BTreeMap<String, String> = std::env::vars().collect();
        let mut lines = text.lines();
        if let Some(binary) = lines.next() {
            let mut out = format!("{binary}\n");
            for line in lines {
                let Some((name, value)) = line.split_once('=') else { continue };
                if name == RECORD_VARIABLE || name == runner_variable() || current.get(name).is_some_and(|known| known == value) {
                    continue;
                }
                out.push_str(line);
                out.push('\n');
            }
            let _ = crate::store::write_atomic(&record, out.as_bytes(), 0o644);
        }
        let _ = fs::remove_file(&raw);
    }
    Some(status.code().unwrap_or(1))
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
    if let Some(path) = std::env::var_os(RECORD_VARIABLE) {
        let absolute = fs::canonicalize(binary).unwrap_or_else(|_| PathBuf::from(binary));
        let mut text = format!("{}\n", absolute.display());
        for (name, value) in std::env::vars() {
            if !name.contains('\n') && !value.contains('\n') && !name.contains('=') {
                text.push_str(&format!("{name}={value}\n"));
            }
        }
        let _ = fs::write(&path, text);
    }
    let error = std::process::Command::new(binary)
        .args(&args[1..])
        .env_remove(RECORD_VARIABLE)
        .exec();
    eprintln!("nanorust: cannot run {binary}: {error}");
    1
}
