mod backend;
mod bound;
mod census;
mod checkout;
mod compare;
mod compiler;
mod corpus;
mod criterion;
mod measure;
mod report;
mod suite;
mod timing;

use compiler::{Compiler, Profile, Tools};
use std::path::PathBuf;
use std::time::Duration;
use timing::Scenario;

pub type Fallible<T> = Result<T, String>;

pub const TOOLCHAIN_DEFAULT: &str = "nightly-2026-11-13";
pub const RUNS_DEFAULT: u64 = 3;
pub const RUNS_MAX: u64 = 100;
pub const TIMEOUT_SECONDS_DEFAULT: u64 = 3600;
pub const CENSUS_DIR_ENV: &str = "NANORUST_BENCH_CENSUS_DIR";

const USAGE: &str = "usage: nanorust-bench backend --ir DIR[,DIR] [--opt none|speed] [--target x86_64,aarch64] [--rounds 3]
       nanorust-bench compare BASE NEW [--runtime-percent 1] [--compile-percent 2]
       nanorust-bench [build|test|census|runtime] [--corpus bench/corpus.txt] [--corpus-root DIR] [--work DIR] [--repos a,b]
  [--compilers llvm,nanorust,cold-front] [--profiles debug,release] [--scenarios cold,noop,edit,comment,worktree] [--release-scenarios cold] [--cold-front] [--runs 3]
  [--toolchain nightly-2026-11-13] [--nanorust PATH] [--nanorust-backend PATH] [--timeout-seconds 3600] [--jobs N] [--scale-jobs 4,16,48,96] [--env NAME=VALUE]... [--markdown]";

#[derive(Clone, Copy, PartialEq, Eq)]
enum Mode {
    Build,
    Test,
    Census,
    Runtime,
}

pub struct Options {
    mode: Mode,
    pub corpus: PathBuf,
    pub corpus_root: Option<PathBuf>,
    pub work: PathBuf,
    pub repos: Vec<String>,
    pub compilers: Vec<Compiler>,
    pub profiles: Vec<Profile>,
    pub scenarios: Vec<Scenario>,
    pub release_scenarios: Vec<Scenario>,
    pub runs: u64,
    pub scale_jobs: Vec<u64>,
    pub timeout: Duration,
    pub markdown: bool,
    pub tools: Tools,
}

fn list(text: &str) -> Vec<String> {
    text.split(',').filter(|part| !part.is_empty()).map(str::to_string).collect()
}

fn number(text: &str) -> Fallible<u64> {
    text.parse::<u64>().map_err(|_| format!("{text:?} is not a number"))
}

fn parse(args: &[String]) -> Fallible<Options> {
    let mut mode = Mode::Build;
    let mut corpus = PathBuf::from("bench/corpus.txt");
    let mut corpus_root = None;
    let mut work = std::env::temp_dir().join("nanorust-bench");
    let mut repos = Vec::new();
    let mut compilers = vec![Compiler::Llvm, Compiler::Nanorust];
    let mut compilers_explicit = false;
    let mut profiles = vec![Profile::Debug, Profile::Release];
    let mut profiles_explicit = false;
    let mut scenarios = vec![
        Scenario::Cold,
        Scenario::Noop,
        Scenario::Edit,
        Scenario::Comment,
        Scenario::Worktree,
    ];
    let mut scenarios_explicit = false;
    let mut release_scenarios = vec![Scenario::Cold];
    let mut cold_front = false;
    let mut runs = RUNS_DEFAULT;
    let mut timeout_seconds = TIMEOUT_SECONDS_DEFAULT;
    let mut markdown = false;
    let mut toolchain = TOOLCHAIN_DEFAULT.to_string();
    let mut nanorust = None;
    let mut jobs = None;
    let mut scale_jobs: Vec<u64> = Vec::new();
    let mut env = Vec::new();
    let mut nanorust_backend = None;
    let mut index = 0;
    while index < args.len() {
        let flag = args[index].as_str();
        let value = || args.get(index + 1).cloned().ok_or_else(|| format!("{flag} needs a value"));
        let mut consumed = 2;
        match flag {
            "build" => (mode, consumed) = (Mode::Build, 1),
            "test" => (mode, consumed) = (Mode::Test, 1),
            "census" => (mode, consumed) = (Mode::Census, 1),
            "runtime" => (mode, consumed) = (Mode::Runtime, 1),
            "--markdown" => (markdown, consumed) = (true, 1),
            "--corpus" => corpus = PathBuf::from(value()?),
            "--corpus-root" => corpus_root = Some(PathBuf::from(value()?)),
            "--work" => work = PathBuf::from(value()?),
            "--repos" => repos = list(&value()?),
            "--compilers" => {
                compilers = list(&value()?).iter().map(|name| Compiler::parse(name)).collect::<Fallible<_>>()?;
                compilers_explicit = true;
            }
            "--profiles" => {
                profiles = list(&value()?).iter().map(|name| Profile::parse(name)).collect::<Fallible<_>>()?;
                profiles_explicit = true;
            }
            "--scenarios" => {
                scenarios = list(&value()?).iter().map(|name| Scenario::parse(name)).collect::<Fallible<_>>()?;
                scenarios_explicit = true;
            }
            "--release-scenarios" => {
                release_scenarios = list(&value()?).iter().map(|name| Scenario::parse(name)).collect::<Fallible<_>>()?
            }
            "--cold-front" => (cold_front, consumed) = (true, 1),
            "--runs" => runs = number(&value()?)?,
            "--timeout-seconds" => timeout_seconds = number(&value()?)?,
            "--toolchain" => toolchain = value()?,
            "--nanorust" => nanorust = Some(PathBuf::from(value()?)),
            "--nanorust-backend" => nanorust_backend = Some(PathBuf::from(value()?)),
            "--jobs" => jobs = Some(number(&value()?)?),
            "--scale-jobs" => {
                let raw = list(&value()?);
                if raw.is_empty() {
                    return Err("--scale-jobs needs a comma-separated list of positive integers".to_string());
                }
                scale_jobs = raw
                    .iter()
                    .map(|item| {
                        let parsed = number(item.trim())?;
                        if parsed == 0 {
                            return Err("--scale-jobs values must be positive".to_string());
                        }
                        Ok(parsed)
                    })
                    .collect::<Fallible<Vec<u64>>>()?;
                scale_jobs.sort_unstable();
                scale_jobs.dedup();
            }
            "--env" => {
                let pair = value()?;
                let (name, setting) = pair.split_once('=').ok_or_else(|| format!("--env {pair:?} is not NAME=VALUE"))?;
                env.push((name.to_string(), setting.to_string()));
            }
            "-h" | "--help" => return Err(USAGE.to_string()),
            _ => return Err(format!("unknown argument {flag:?}\n{USAGE}")),
        }
        index += consumed;
    }
    if runs == 0 || runs > RUNS_MAX {
        return Err(format!("--runs must be in 1..={RUNS_MAX}"));
    }
    if jobs == Some(0) {
        return Err("--jobs must be positive".to_string());
    }
    if jobs.is_some() && !scale_jobs.is_empty() {
        return Err("--jobs and --scale-jobs cannot both be set".to_string());
    }
    if timeout_seconds == 0 {
        return Err("--timeout-seconds must be positive".to_string());
    }
    if cold_front {
        if !compilers_explicit {
            compilers = vec![Compiler::Llvm, Compiler::ColdFront];
        } else if !compilers.contains(&Compiler::ColdFront) {
            compilers.push(Compiler::ColdFront);
        }
        if !profiles_explicit {
            profiles = vec![Profile::Debug];
        }
        if !scenarios_explicit {
            scenarios = vec![Scenario::Cold];
        }
    }
    if mode == Mode::Runtime && !profiles_explicit {
        profiles = vec![Profile::Release];
    }
    compilers.sort();
    compilers.dedup();
    profiles.sort();
    profiles.dedup();
    scenarios.sort();
    scenarios.dedup();
    release_scenarios.sort();
    release_scenarios.dedup();
    let work = std::path::absolute(&work).map_err(|error| format!("work dir {}: {error}", work.display()))?;
    let mut tools = Tools::discover(toolchain, nanorust, jobs, env, nanorust_backend)?;
    if compilers.contains(&Compiler::Nanorust) || compilers.contains(&Compiler::ColdFront) {
        tools.check_nanorust_backend();
    }
    Ok(Options {
        mode,
        corpus,
        corpus_root,
        work,
        repos,
        compilers,
        profiles,
        scenarios,
        release_scenarios,
        runs,
        scale_jobs,
        timeout: Duration::from_secs(timeout_seconds),
        markdown,
        tools,
    })
}

fn bench(args: &[String]) -> Fallible<()> {
    let options = parse(args)?;
    let text = std::fs::read_to_string(&options.corpus).map_err(|error| format!("corpus {}: {error}", options.corpus.display()))?;
    let mut repos = corpus::parse(&text)?;
    if !options.repos.is_empty() {
        for name in &options.repos {
            if !repos.iter().any(|repo| &repo.name == name) {
                return Err(format!("repo {name:?} is not in the corpus"));
            }
        }
        repos.retain(|repo| options.repos.contains(&repo.name));
    }
    std::fs::create_dir_all(&options.work).map_err(|error| format!("work dir {}: {error}", options.work.display()))?;
    for line in options.tools.describe() {
        println!("{line}");
    }
    println!("env removed={}", compiler::removed_env_names().join(","));
    match options.mode {
        Mode::Build if !options.scale_jobs.is_empty() => timing::run_scale(&options, &repos),
        Mode::Build => timing::run(&options, &repos),
        Mode::Test => suite::run(&options, &repos),
        Mode::Census => census::run(&options, &repos),
        Mode::Runtime => suite::run_runtime(&options, &repos),
    }
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    if args.first().map(String::as_str) == Some("backend") {
        if let Err(error) = backend::run(&args[1..]) {
            eprintln!("nanorust-bench: {error}");
            std::process::exit(2);
        }
        return;
    }
    if args.first().map(String::as_str) == Some("compare") {
        match compare::run(&args[1..]) {
            Ok(true) => return,
            Ok(false) => std::process::exit(1),
            Err(error) => {
                eprintln!("nanorust-bench: {error}");
                std::process::exit(2);
            }
        }
    }
    if let Some(dir) = std::env::var_os(CENSUS_DIR_ENV) {
        std::process::exit(census::wrapper(&PathBuf::from(dir), &args));
    }
    if let Err(error) = bench(&args) {
        eprintln!("nanorust-bench: {error}");
        std::process::exit(2);
    }
}
