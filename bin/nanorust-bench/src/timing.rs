use crate::Fallible;
use crate::Options;
use crate::bound::{self, Bounds};
use crate::checkout::{self, Edit};
use crate::compiler::{self, Compiler, Dirs, Profile, Verb};
use crate::corpus::{Access, Repo};
use crate::measure::{self, Sample};
use crate::report::{self, Cell, Key};
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub enum Scenario {
    Cold,
    Noop,
    Edit,
    Comment,
    Worktree,
}

impl Scenario {
    pub fn parse(name: &str) -> Fallible<Scenario> {
        match name {
            "cold" => Ok(Scenario::Cold),
            "noop" => Ok(Scenario::Noop),
            "edit" => Ok(Scenario::Edit),
            "comment" => Ok(Scenario::Comment),
            "worktree" => Ok(Scenario::Worktree),
            _ => Err(format!("scenario {name:?} is not cold, noop, edit, comment or worktree")),
        }
    }

    pub fn name(self) -> &'static str {
        match self {
            Scenario::Cold => "cold",
            Scenario::Noop => "noop",
            Scenario::Edit => "edit",
            Scenario::Comment => "comment",
            Scenario::Worktree => "worktree",
        }
    }
}

pub fn skip_reason(repo: &Repo) -> Option<String> {
    if repo.access == Access::Private {
        return Some(format!("private repo, cloned only where {} is reachable", repo.url));
    }
    None
}

pub struct Prepared {
    pub checkout: checkout::Checkout,
}

fn on_path(program: &str) -> bool {
    let Some(path) = std::env::var_os("PATH") else { return false };
    std::env::split_paths(&path).any(|dir| dir.join(program).is_file())
}

fn missing(options: &Options, need: &str) -> Fallible<()> {
    let Some((kind, name)) = need.split_once(':') else {
        return Err(format!("need {need:?} is not kind:name"));
    };
    let present = match kind {
        "target" => {
            let output = std::process::Command::new(&options.tools.rustc)
                .args(["--print", "sysroot"])
                .output()
                .map_err(|error| format!("rustc: {error}"))?;
            let sysroot = PathBuf::from(String::from_utf8_lossy(&output.stdout).trim());
            sysroot.join("lib/rustlib").join(name).is_dir()
        }
        "program" => on_path(name),
        "library" => {
            let output = std::process::Command::new("ldconfig")
                .arg("-p")
                .output()
                .map_err(|error| format!("ldconfig: {error}"))?;
            String::from_utf8_lossy(&output.stdout).lines().any(|line| {
                let library = line.trim_start();
                library.starts_with(&format!("{name}.")) || library.starts_with(&format!("{name}-"))
            })
        }
        _ => return Err(format!("need {need:?}: kind is not target, program or library")),
    };
    if present {
        return Ok(());
    }
    match kind {
        "target" => Err(format!(
            "needs target {name}: rustup target add --toolchain {} {name}",
            options.tools.toolchain
        )),
        _ => Err(format!("needs {kind} {name}")),
    }
}

pub fn prepare(options: &Options, repo: &Repo) -> Result<Prepared, String> {
    let checkout = match checkout::prepare(&options.work, repo, options.corpus_root.as_deref()) {
        Ok(checkout) => checkout,
        Err(error) => {
            let why = match skip_reason(repo) {
                Some(reason) => format!("{reason}: {error}"),
                None => error,
            };
            return Err(why);
        }
    };
    let scratch = options.work.join("scratch");
    let dirs = Dirs {
        source: &checkout.source,
        target: &scratch.join("fetch-target"),
        store: &scratch,
        cache: &scratch.join("cache"),
        env: &repo.env,
    };
    measure::quiet(&mut compiler::fetch(&options.tools, &dirs, &repo.build))?;
    for need in &repo.needs {
        missing(options, need)?;
    }
    Edit::check(&checkout.source, &repo.edit)?;
    Ok(Prepared { checkout })
}

pub fn artifact_bytes(target: &Path, profile: Profile) -> (u64, u64) {
    let dir = target.join(profile.name());
    let Ok(entries) = std::fs::read_dir(&dir) else {
        return (0, 0);
    };
    let mut files: Vec<(String, u64)> = Vec::new();
    for entry in entries.flatten() {
        let Ok(meta) = entry.metadata() else { continue };
        if !meta.is_file() {
            continue;
        }
        let name = entry.file_name().to_string_lossy().to_string();
        let executable = std::os::unix::fs::PermissionsExt::mode(&meta.permissions()) & 0o111 != 0;
        let library = name.ends_with(".so") || name.ends_with(".dylib") || name.ends_with(".a");
        if (executable && !name.contains('.')) || library {
            files.push((name, meta.len()));
        }
    }
    files.sort();
    (files.len() as u64, files.iter().map(|(_, bytes)| bytes).sum())
}

fn count_fallbacks(log: &Path, compiler: Compiler) -> u64 {
    let Some(marker) = compiler.fallback_marker() else { return 0 };
    let Ok(text) = std::fs::read_to_string(log) else { return 0 };
    text.lines().filter(|line| line.contains(marker)).count() as u64
}

fn last_error(log: &Path) -> String {
    let Ok(text) = std::fs::read_to_string(log) else {
        return String::new();
    };
    let line = text
        .lines()
        .find(|line| line.starts_with("error"))
        .or_else(|| text.lines().rev().find(|line| !line.trim().is_empty()));
    line.unwrap_or("").trim().chars().take(200).collect()
}

struct Config {
    compiler: Compiler,
    profile: Profile,
}

struct Paths {
    target: PathBuf,
    worktree_target: PathBuf,
    store: PathBuf,
    cache: PathBuf,
}

fn paths(work: &Path, repo: &Repo, config: &Config, job_tag: Option<u64>) -> Paths {
    let name = match job_tag {
        Some(jobs) => format!("{}-{}-j{jobs}", config.compiler.name(), config.profile.name()),
        None => format!("{}-{}", config.compiler.name(), config.profile.name()),
    };
    let root = work.join("runs").join(&repo.name).join(name);
    Paths {
        target: root.join("target"),
        worktree_target: root.join("wt-target"),
        store: root.join("store"),
        cache: root.join("cache"),
    }
}

fn reset(paths: &Paths) -> Fallible<()> {
    checkout::remove(&paths.target)?;
    checkout::remove(&paths.worktree_target)?;
    checkout::remove(&paths.store)?;
    checkout::remove(&paths.cache)?;
    Ok(())
}

pub fn backend_units(log: &Path) -> Option<(u64, u64)> {
    let text = std::fs::read_to_string(log).ok()?;
    let line = text
        .lines()
        .rev()
        .find(|line| line.starts_with("nanorust: ") && line.contains(" crates: "))?;
    let mut nanorust = 0;
    let mut llvm = 0;
    if let Some((_, rest)) = line.split_once("; compiled: ") {
        let list = rest.split(" (").next().unwrap_or("");
        for entry in list.split(", ") {
            let mut parts = entry.split_whitespace();
            let count = parts.next().and_then(|count| count.parse::<u64>().ok()).unwrap_or(0);
            match parts.next() {
                Some("nanorust") | Some("cold-front") => nanorust += count,
                Some("llvm") => llvm += count,
                _ => {}
            }
        }
    }
    Some((nanorust, llvm))
}

fn assert_backend(key: &Key, sample: &mut Sample, log: &Path, results: &mut BTreeMap<Key, Cell>) {
    if !matches!(key.compiler, Compiler::Nanorust | Compiler::ColdFront)
        || !sample.exit.ok()
        || !matches!(key.scenario, Scenario::Cold | Scenario::Edit)
    {
        return;
    }
    let units = backend_units(log);
    let built_by_nanorust = matches!(units, Some((nanorust, _)) if nanorust > 0);
    if key.scenario == Scenario::Cold {
        results.entry(key.clone()).or_default().backend_units = units;
    }
    if !built_by_nanorust {
        eprintln!(
            "failure repo={} compiler={} profile={} scenario={} no crate was compiled by the nanorust backend (summary {:?}); the sample does not count",
            key.repo,
            key.compiler.name(),
            key.profile.name(),
            key.scenario.name(),
            units
        );
        sample.exit = measure::Exit::LlvmOnly;
    }
}

fn record(results: &mut BTreeMap<Key, Cell>, key: Key, mut sample: Sample, round: u64, log: &Path, cache: &Path) {
    assert_backend(&key, &mut sample, log, results);
    let side = cache.join(compiler::LINK_COMPONENT_FILE);
    let mut components = bound::components(log);
    components.extend(bound::components(&side));
    components.sort();
    let _ = std::fs::remove_file(&side);
    eprintln!(
        "sample repo={} compiler={} profile={} scenario={} round={round} wall_ms={} cpu_ms={} exit={}",
        key.repo,
        key.compiler.name(),
        key.profile.name(),
        key.scenario.name(),
        sample.wall_us / 1000,
        sample.cpu_us / 1000,
        sample.exit.text()
    );
    if !sample.exit.ok() {
        eprintln!("failure log={} error={:?}", log.display(), last_error(log));
    }
    let cell = results.entry(key).or_default();
    cell.samples.push(sample);
    if !components.is_empty() {
        cell.components.push(components);
    }
}

struct RunSpec<'a> {
    options: &'a Options,
    tools: &'a compiler::Tools,
    job_tag: Option<u64>,
}

fn sequence(
    spec: &RunSpec<'_>,
    repo: &Repo,
    prepared: &Prepared,
    config: &Config,
    round: u64,
    results: &mut BTreeMap<Key, Cell>,
    bounds: &mut BTreeMap<(String, Profile), Bounds>,
) -> Fallible<()> {
    let options = spec.options;
    let tools = spec.tools;
    let paths = paths(&options.work, repo, config, spec.job_tag);
    reset(&paths)?;
    let logs = match spec.job_tag {
        Some(jobs) => options.work.join("logs").join(&repo.name).join(format!("j{jobs}")),
        None => options.work.join("logs").join(&repo.name),
    };
    let key = |scenario| Key {
        repo: repo.name.clone(),
        compiler: config.compiler,
        profile: config.profile,
        scenario,
    };
    let log = |scenario: Scenario| {
        logs.join(format!(
            "{}-{}-{}-{round}.log",
            config.compiler.name(),
            config.profile.name(),
            scenario.name()
        ))
    };
    let main = Dirs {
        source: &prepared.checkout.source,
        target: &paths.target,
        store: &paths.store,
        cache: &paths.cache,
        env: &repo.env,
    };
    let build = |dirs: &Dirs| compiler::command(tools, config.compiler, config.profile, Verb::Build, dirs, &repo.build);
    let wants = |scenario| match config.profile {
        Profile::Debug => options.scenarios.contains(&scenario),
        Profile::Release => options.release_scenarios.contains(&scenario),
    };
    let mut cold_args = repo.build.clone();
    if config.compiler == Compiler::Llvm {
        cold_args.push("--timings".to_string());
    }
    let cold_command = compiler::command(tools, config.compiler, config.profile, Verb::Build, &main, &cold_args);
    let cold_log = log(Scenario::Cold);
    let cold = measure::run(cold_command, &cold_log, options.timeout)?;
    if cold.exit.ok() && config.compiler == Compiler::Llvm {
        let jobs = tools.jobs.unwrap_or(compiler::cpus() as u64);
        let measured = bound::measure(&paths.target, config.profile, jobs)?;
        bounds.entry((repo.name.clone(), config.profile)).or_default().merge_min(&measured);
    }
    let (artifacts, bytes) = artifact_bytes(&paths.target, config.profile);
    let fallbacks = count_fallbacks(&cold_log, config.compiler);
    let cell = results.entry(key(Scenario::Cold)).or_default();
    cell.artifacts = artifacts;
    cell.bytes = bytes;
    cell.fallbacks = fallbacks;
    let cold_ok = cold.exit.ok();
    if wants(Scenario::Cold) {
        record(results, key(Scenario::Cold), cold, round, &cold_log, &paths.cache);
    }
    if cold_ok {
        if wants(Scenario::Noop) {
            let noop_log = log(Scenario::Noop);
            let sample = measure::run(build(&main), &noop_log, options.timeout)?;
            record(results, key(Scenario::Noop), sample, round, &noop_log, &paths.cache);
        }
        if wants(Scenario::Edit) {
            let edit_log = log(Scenario::Edit);
            let edit = Edit::apply(&prepared.checkout.source, &repo.edit)?;
            let sample = measure::run(build(&main), &edit_log, options.timeout);
            edit.revert()?;
            checkout::clean(&prepared.checkout.source)?;
            record(results, key(Scenario::Edit), sample?, round, &edit_log, &paths.cache);
        }
        if wants(Scenario::Comment) {
            if wants(Scenario::Edit) {
                let settle_log = logs.join(format!("{}-{}-settle-{round}.log", config.compiler.name(), config.profile.name()));
                measure::run(build(&main), &settle_log, options.timeout)?;
            }
            let comment_log = log(Scenario::Comment);
            let edit = Edit::comment(&prepared.checkout.source, &repo.edit)?;
            let sample = measure::run(build(&main), &comment_log, options.timeout);
            edit.revert()?;
            checkout::clean(&prepared.checkout.source)?;
            record(results, key(Scenario::Comment), sample?, round, &comment_log, &paths.cache);
        }
        if wants(Scenario::Worktree) {
            checkout::remove(&paths.target)?;
            let worktree_log = log(Scenario::Worktree);
            let dirs = Dirs {
                source: &prepared.checkout.worktree,
                target: &paths.worktree_target,
                store: &paths.store,
                cache: &paths.cache,
                env: &repo.env,
            };
            let sample = measure::run(build(&dirs), &worktree_log, options.timeout)?;
            record(results, key(Scenario::Worktree), sample, round, &worktree_log, &paths.cache);
        }
    } else {
        eprintln!(
            "failure repo={} compiler={} profile={} cold build failed, later scenarios skipped",
            repo.name,
            config.compiler.name(),
            config.profile.name()
        );
        if !wants(Scenario::Cold) {
            eprintln!("failure log={} error={:?}", cold_log.display(), last_error(&cold_log));
        }
        results.entry(key(Scenario::Cold)).or_default().cold_failures += 1;
    }
    reset(&paths)
}

pub fn run_scale(options: &Options, repos: &[Repo]) -> Fallible<()> {
    let mut scale_results: BTreeMap<(u64, Key), Cell> = BTreeMap::new();
    let mut skips: Vec<String> = Vec::new();
    let mut configs = Vec::new();
    for &compiler in &options.compilers {
        if let Err(reason) = options.tools.available(compiler) {
            skips.push(format!("skip compiler={} reason={reason:?}", compiler.name()));
            continue;
        }
        for &profile in &options.profiles {
            configs.push(Config { compiler, profile });
        }
    }
    for line in &skips {
        eprintln!("{line}");
    }
    let mut active_repos: Vec<String> = Vec::new();
    for repo in repos {
        let prepared = match prepare(options, repo) {
            Ok(prepared) => prepared,
            Err(reason) => {
                let line = format!("skip repo={} reason={reason:?}", repo.name);
                eprintln!("{line}");
                skips.push(line);
                continue;
            }
        };
        active_repos.push(repo.name.clone());
        for &jobs in &options.scale_jobs {
            let mut tools = options.tools.clone();
            tools.jobs = Some(jobs);
            let spec = RunSpec {
                options,
                tools: &tools,
                job_tag: Some(jobs),
            };
            let mut results: BTreeMap<Key, Cell> = BTreeMap::new();
            let mut bounds: BTreeMap<(String, Profile), Bounds> = BTreeMap::new();
            for round in 0..options.runs {
                let count = configs.len();
                for offset in 0..count {
                    let config = &configs[(offset + round as usize) % count];
                    if let Err(error) = sequence(&spec, repo, &prepared, config, round, &mut results, &mut bounds) {
                        eprintln!(
                            "failure repo={} compiler={} profile={} jobs={jobs} round={round} sequence stopped: {error}",
                            repo.name,
                            config.compiler.name(),
                            config.profile.name()
                        );
                        if let Err(error) = checkout::clean(&prepared.checkout.source) {
                            eprintln!("failure repo={} checkout still dirty after a failed sequence: {error}", repo.name);
                        }
                    }
                }
            }
            for (key, cell) in results {
                scale_results.insert((jobs, key), cell);
            }
        }
    }
    println!();
    report::scaling(
        &options.scale_jobs,
        &active_repos,
        &options.profiles,
        &options.scenarios,
        &options.release_scenarios,
        &options.compilers,
        &scale_results,
        options.markdown,
    );
    for line in skips {
        println!("{line}");
    }
    Ok(())
}

pub fn run(options: &Options, repos: &[Repo]) -> Fallible<()> {
    let mut results: BTreeMap<Key, Cell> = BTreeMap::new();
    let mut bounds: BTreeMap<(String, Profile), Bounds> = BTreeMap::new();
    let mut skips: Vec<String> = Vec::new();
    let mut configs = Vec::new();
    for &compiler in &options.compilers {
        if let Err(reason) = options.tools.available(compiler) {
            skips.push(format!("skip compiler={} reason={reason:?}", compiler.name()));
            continue;
        }
        for &profile in &options.profiles {
            configs.push(Config { compiler, profile });
        }
    }
    for line in &skips {
        eprintln!("{line}");
    }
    for repo in repos {
        let prepared = match prepare(options, repo) {
            Ok(prepared) => prepared,
            Err(reason) => {
                let line = format!("skip repo={} reason={reason:?}", repo.name);
                eprintln!("{line}");
                skips.push(line);
                continue;
            }
        };
        for round in 0..options.runs {
            let count = configs.len();
            for offset in 0..count {
                let config = &configs[(offset + round as usize) % count];
                let spec = RunSpec {
                    options,
                    tools: &options.tools,
                    job_tag: None,
                };
                if let Err(error) = sequence(&spec, repo, &prepared, config, round, &mut results, &mut bounds) {
                    eprintln!(
                        "failure repo={} compiler={} profile={} round={round} sequence stopped: {error}",
                        repo.name,
                        config.compiler.name(),
                        config.profile.name()
                    );
                    if let Err(error) = checkout::clean(&prepared.checkout.source) {
                        eprintln!("failure repo={} checkout still dirty after a failed sequence: {error}", repo.name);
                    }
                }
            }
        }
    }
    report::timing(options, &results, &bounds, &skips);
    Ok(())
}
