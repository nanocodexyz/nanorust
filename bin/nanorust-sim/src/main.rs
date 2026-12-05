mod ir;
mod machine;
mod programs;
mod rust;
mod toolchain;

use nanorust_sim_core::{Canary, Check, arm};
use std::collections::BTreeMap;
use std::path::PathBuf;
use std::process::{Command, ExitCode, Stdio};
use std::sync::Mutex;
use std::sync::atomic::{AtomicU64, Ordering};

pub const CANARY_SEEDS_MAX: u64 = 8;
pub const REDUCE_TESTS_DEFAULT: usize = 400;

pub struct Violation {
    pub check: Check,
    pub kind: String,
    pub seed: u64,
    pub detail: String,
    pub reproducer: Option<String>,
}

#[derive(Default)]
pub struct Stats {
    pub programs: u64,
    pub runs: u64,
    pub abnormal_exits: u64,
    pub reductions: u64,
    pub ir_modules: u64,
    pub ir_calls: u64,
    pub encoded: u64,
    pub object_bytes: u64,
    pub skipped: std::collections::BTreeSet<String>,
    pub unsupported: BTreeMap<String, u64>,
    pub notes: Vec<String>,
}

impl Stats {
    fn add(&mut self, other: Stats) {
        self.programs += other.programs;
        self.runs += other.runs;
        self.abnormal_exits += other.abnormal_exits;
        self.reductions += other.reductions;
        self.ir_modules += other.ir_modules;
        self.ir_calls += other.ir_calls;
        self.encoded += other.encoded;
        self.object_bytes += other.object_bytes;
        self.skipped.extend(other.skipped);
        for (construct, count) in other.unsupported {
            *self.unsupported.entry(construct).or_insert(0) += count;
        }
        self.notes.extend(other.notes);
    }
}

struct Options {
    seeds: (u64, u64),
    checks: Vec<Check>,
    jobs: usize,
    canary: Canary,
    canaries: bool,
    emit: Option<PathBuf>,
    keep: bool,
    reduce: bool,
    reduce_budget: usize,
    rustc: Option<PathBuf>,
    forge: Option<PathBuf>,
    backend: Option<PathBuf>,
    llvm_mc: Option<PathBuf>,
    no_forge: bool,
    forge_strict: bool,
}

thread_local! {
    static CURRENT: std::cell::Cell<u64> = const { std::cell::Cell::new(u64::MAX) };
}

static REPLAY: Mutex<String> = Mutex::new(String::new());

fn parse_number(text: &str) -> Result<u64, String> {
    text.parse::<u64>().map_err(|_| format!("not a number: {text}"))
}

fn parse(arguments: &[String]) -> Result<Options, String> {
    let jobs = std::thread::available_parallelism().map_or(1, |count| count.get());
    let mut options = Options {
        seeds: (0, 1),
        checks: vec![
            Check::RustPrograms,
            Check::Reducer,
            Check::IrModules,
            Check::Encodings,
            Check::Objects,
        ],
        jobs,
        canary: Canary::None,
        canaries: false,
        emit: None,
        keep: false,
        reduce: true,
        reduce_budget: REDUCE_TESTS_DEFAULT,
        rustc: None,
        forge: None,
        backend: None,
        llvm_mc: None,
        no_forge: false,
        forge_strict: false,
    };
    let mut index = 0;
    while index < arguments.len() {
        let value = arguments.get(index + 1).cloned().unwrap_or_default();
        let mut takes_value = true;
        match arguments[index].as_str() {
            "--seed" => {
                let seed = parse_number(&value)?;
                options.seeds = (seed, seed + 1);
            }
            "--seeds" => {
                let (low, high) = value.split_once("..").ok_or("--seeds takes A..B")?;
                options.seeds = (parse_number(low)?, parse_number(high)?);
            }
            "--check" => {
                options.checks = value
                    .split(',')
                    .map(|name| Check::from_name(name).ok_or_else(|| format!("unknown check {name}")))
                    .collect::<Result<Vec<_>, _>>()?;
            }
            "--jobs" => options.jobs = usize::try_from(parse_number(&value)?.max(1)).map_err(|_| "jobs too large")?,
            "--canary" => options.canary = Canary::from_name(&value).ok_or_else(|| format!("unknown canary {value}"))?,
            "--emit" => options.emit = Some(PathBuf::from(&value)),
            "--reduce-budget" => options.reduce_budget = usize::try_from(parse_number(&value)?).map_err(|_| "budget too large")?,
            "--rustc" => options.rustc = Some(PathBuf::from(&value)),
            "--forge" => options.forge = Some(PathBuf::from(&value)),
            "--backend" => options.backend = Some(PathBuf::from(&value)),
            "--llvm-mc" => options.llvm_mc = Some(PathBuf::from(&value)),
            other => {
                takes_value = false;
                match other {
                    "--canaries" => options.canaries = true,
                    "--keep" => options.keep = true,
                    "--no-reduce" => options.reduce = false,
                    "--no-forge" => options.no_forge = true,
                    "--forge-strict" => options.forge_strict = true,
                    _ => return Err(format!("unknown argument {other}")),
                }
            }
        }
        index += if takes_value { 2 } else { 1 };
    }
    if options.seeds.0 >= options.seeds.1 {
        return Err("--seeds A..B needs A < B".to_string());
    }
    Ok(options)
}

fn replay(seed: u64, check: Check, canary: Canary) -> String {
    let canary = if canary == Canary::None {
        String::new()
    } else {
        format!(" --canary {}", canary.name())
    };
    format!(
        "cargo run --release -p nanorust-sim -- --seed {seed} --check {}{canary}",
        check.name()
    )
}

fn run_seed(seed: u64, options: &Options, settings: &programs::Settings) -> Result<Stats, Violation> {
    CURRENT.with(|current| current.set(seed));
    let mut stats = Stats::default();
    for check in &options.checks {
        *REPLAY.lock().expect("replay lock") = replay(seed, *check, options.canary);
        match check {
            Check::RustPrograms => programs::check(seed, settings, &mut stats)?,
            Check::Reducer => programs::check_reducer(seed, &mut stats)?,
            Check::IrModules => ir::check::check(seed, &mut stats)?,
            Check::Encodings => machine::check_encodings(seed, &settings.tools, &mut stats)?,
            Check::Objects => machine::check_objects(seed, &settings.tools, &settings.work, &mut stats)?,
            Check::StoreKeys => {}
        }
    }
    Ok(stats)
}

fn emit(options: &Options, dir: &PathBuf) -> ExitCode {
    if let Err(error) = std::fs::create_dir_all(dir) {
        eprintln!("nanorust-sim: {}: {error}", dir.display());
        return ExitCode::FAILURE;
    }
    for seed in options.seeds.0..options.seeds.1 {
        let program = rust::stmt::generate(seed);
        let path = dir.join(format!("seed-{seed}.rs"));
        let header = format!("// overflow-checks={}\n", if program.overflow_checks { "on" } else { "off" });
        if let Err(error) = std::fs::write(&path, header + &program.source()) {
            eprintln!("nanorust-sim: {}: {error}", path.display());
            return ExitCode::FAILURE;
        }
    }
    println!("emitted seeds {}..{} to {}", options.seeds.0, options.seeds.1, dir.display());
    ExitCode::SUCCESS
}

fn run_seeds(options: &Options) -> ExitCode {
    let forge = if options.no_forge {
        Some(PathBuf::from("/nonexistent"))
    } else {
        options.forge.clone()
    };
    let mut toolchain = match toolchain::Toolchain::discover(options.rustc.clone(), forge, options.backend.clone()) {
        Ok(toolchain) => toolchain,
        Err(error) => {
            eprintln!("nanorust-sim: {error}");
            return ExitCode::FAILURE;
        }
    };
    if options.no_forge {
        toolchain.forge = None;
    }
    let work = std::env::temp_dir().join(format!("nanorust-sim-{}", std::process::id()));
    let tools = machine::Tools::discover(options.llvm_mc.clone(), &toolchain.rustc);
    let settings = programs::Settings {
        tools,
        toolchain,
        work: work.clone(),
        keep: options.keep,
        reduce: options.reduce,
        reduce_budget: options.reduce_budget,
        forge_strict: options.forge_strict,
    };
    let next = AtomicU64::new(options.seeds.0);
    let results: Mutex<BTreeMap<u64, Result<Stats, Violation>>> = Mutex::new(BTreeMap::new());
    std::thread::scope(|scope| {
        for _ in 0..options.jobs {
            scope.spawn(|| {
                loop {
                    let seed = next.fetch_add(1, Ordering::SeqCst);
                    if seed >= options.seeds.1 {
                        return;
                    }
                    let result = run_seed(seed, options, &settings);
                    results.lock().expect("results lock").insert(seed, result);
                }
            });
        }
    });
    if !options.keep {
        let _ = std::fs::remove_dir_all(&work);
    }
    let results = results.into_inner().expect("results");
    let mut total = Stats::default();
    let mut failures = 0;
    for (seed, result) in results {
        match result {
            Ok(stats) => total.add(stats),
            Err(violation) => {
                failures += 1;
                println!(
                    "violation check={:?} kind={} seed={seed} canary={}: {}",
                    violation.check,
                    violation.kind,
                    options.canary.name(),
                    violation.detail
                );
                println!("replay: {}", replay(seed, violation.check, options.canary));
                if let Some(reproducer) = violation.reproducer {
                    let path = std::env::temp_dir().join(format!("nanorust-sim-reproducer-{seed}.rs"));
                    let _ = std::fs::write(&path, &reproducer);
                    if reproducer.len() <= 16_000 {
                        println!("reproducer ({}):\n{reproducer}", path.display());
                    } else {
                        println!("reproducer: {}", path.display());
                    }
                }
            }
        }
    }
    let checks: Vec<&str> = options.checks.iter().map(|check| check.name()).collect();
    let configs: Vec<String> = settings.toolchain.configs().iter().map(|config| config.name()).collect();
    println!(
        "seeds {}..{} checks {} configs {}: {} programs, {} runs, {} abnormal exits, {} reductions, {} ir modules, {} ir calls, {} encoded instructions, {} object bytes, {failures} failures",
        options.seeds.0,
        options.seeds.1,
        checks.join(","),
        configs.join(","),
        total.programs,
        total.runs,
        total.abnormal_exits,
        total.reductions,
        total.ir_modules,
        total.ir_calls,
        total.encoded,
        total.object_bytes
    );
    for skipped in &total.skipped {
        println!("skipped {skipped}");
    }
    for (construct, count) in &total.unsupported {
        println!("unsupported {count}x: {construct}");
    }
    for note in &total.notes {
        println!("{note}");
    }
    if failures == 0 { ExitCode::SUCCESS } else { ExitCode::FAILURE }
}

fn run_canaries() -> ExitCode {
    let executable = std::env::current_exe().expect("current executable");
    let children: Vec<_> = Canary::PLANTED
        .iter()
        .map(|canary| {
            let seeds = if canary.check() == Check::RustPrograms {
                2
            } else {
                CANARY_SEEDS_MAX
            };
            Command::new(&executable)
                .args([
                    "--canary",
                    canary.name(),
                    "--check",
                    canary.check().name(),
                    "--no-reduce",
                    "--no-forge",
                ])
                .args(["--seeds", &format!("0..{seeds}")])
                .stdout(Stdio::piped())
                .stderr(Stdio::piped())
                .spawn()
                .expect("spawn canary run")
        })
        .collect();
    let mut survived = 0;
    for (canary, child) in Canary::PLANTED.iter().zip(children) {
        let output = child.wait_with_output().expect("canary run output");
        let stdout = String::from_utf8_lossy(&output.stdout);
        let wanted = format!("violation check={:?} ", canary.check());
        let caught = !output.status.success() && stdout.contains(&wanted);
        let line = stdout.lines().find(|line| line.starts_with("violation")).unwrap_or("no violation");
        if caught {
            println!("canary {} caught by {:?}: {line}", canary.name(), canary.check());
        } else {
            survived += 1;
            println!("canary {} SURVIVED (wanted {:?}): {line}", canary.name(), canary.check());
            print!("{}", String::from_utf8_lossy(&output.stderr));
        }
    }
    println!("canaries: {} caught, {survived} survived", Canary::PLANTED.len() - survived);
    if survived == 0 { ExitCode::SUCCESS } else { ExitCode::FAILURE }
}

fn main() -> ExitCode {
    let default_hook = std::panic::take_hook();
    std::panic::set_hook(Box::new(move |info| {
        let seed = CURRENT.with(|current| current.get());
        println!("violation check=Panic seed={seed}: {info}");
        if let Ok(replay) = REPLAY.lock() {
            println!("replay: {replay}");
        }
        default_hook(info);
    }));
    let arguments: Vec<String> = std::env::args().skip(1).collect();
    let options = match parse(&arguments) {
        Ok(options) => options,
        Err(error) => {
            eprintln!("nanorust-sim: {error}");
            eprintln!(
                "usage: nanorust-sim [--seed N | --seeds A..B] [--check rust,reducer,ir,encodings,objects,keys] [--jobs N] [--canary NAME | --canaries] [--emit DIR] [--keep] [--no-reduce] [--reduce-budget N] [--rustc PATH] [--forge PATH | --no-forge] [--forge-strict] [--backend PATH] [--llvm-mc PATH]"
            );
            return ExitCode::FAILURE;
        }
    };
    if options.canaries {
        return run_canaries();
    }
    arm(options.canary);
    if let Some(dir) = &options.emit {
        return emit(&options, dir);
    }
    run_seeds(&options)
}
