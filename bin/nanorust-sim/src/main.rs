mod blaze;
mod corpus_mode;
mod export;
mod flightsim;
mod front;
mod hostsim;
mod incr;
mod incr_corpus;
mod ir;
mod journalsim;
mod keys;
mod link_gc;
mod machine;
mod meetsim;
mod mirror;
mod nodesim;
mod programs;
mod relocsim;
mod rust;
mod smt;
mod swarm;
mod syntax;
mod toolchain;
mod verdicts;

use nanorust_sim_core::{Canary, Check, arm};
use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode, Stdio};
use std::sync::Mutex;
use std::time::Duration;

pub const CANARY_SEEDS_MAX: u64 = 8;
pub const CANARY_NATIVE_SEEDS_MAX: u64 = 64;
pub const CANARY_CHEAP_SEEDS_MAX: u64 = 128;
pub const REDUCE_TESTS_DEFAULT: usize = 400;
pub const SEED_TIMEOUT_SECONDS: u64 = 900;
pub const CHUNK_SEEDS_MAX: u64 = 256;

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
    pub native_calls: u64,
    pub encoded: u64,
    pub object_bytes: u64,
    pub keys: u64,
    pub incr_steps: u64,
    pub incr_rebuilt: u64,
    pub incr_over: u64,
    pub incr_neutral_rebuilt: u64,
    pub smt_proofs: u64,
    pub smt_queries: u64,
    pub blaze_built: u64,
    pub blaze_skipped: u64,
    pub skipped: BTreeSet<String>,
    pub unsupported: BTreeMap<String, u64>,
    pub edits: BTreeMap<String, (u64, u64, u64)>,
    pub smt_templates: BTreeMap<String, (u64, u64, u64)>,
    pub smt_rewrites: BTreeMap<(String, String), (u64, u64)>,
    pub notes: Vec<String>,
}

impl Stats {
    fn counters(&mut self) -> [(&'static str, &mut u64); 18] {
        [
            ("programs", &mut self.programs),
            ("runs", &mut self.runs),
            ("abnormal_exits", &mut self.abnormal_exits),
            ("reductions", &mut self.reductions),
            ("ir_modules", &mut self.ir_modules),
            ("ir_calls", &mut self.ir_calls),
            ("native_calls", &mut self.native_calls),
            ("encoded", &mut self.encoded),
            ("object_bytes", &mut self.object_bytes),
            ("keys", &mut self.keys),
            ("incr_steps", &mut self.incr_steps),
            ("incr_rebuilt", &mut self.incr_rebuilt),
            ("incr_over", &mut self.incr_over),
            ("incr_neutral_rebuilt", &mut self.incr_neutral_rebuilt),
            ("smt_proofs", &mut self.smt_proofs),
            ("smt_queries", &mut self.smt_queries),
            ("blaze_built", &mut self.blaze_built),
            ("blaze_skipped", &mut self.blaze_skipped),
        ]
    }

    fn add(&mut self, mut other: Stats) {
        for ((_, mine), (_, theirs)) in self.counters().into_iter().zip(other.counters()) {
            *mine += *theirs;
        }
        for (construct, count) in other.unsupported {
            *self.unsupported.entry(construct).or_insert(0) += count;
        }
        for (edit, (steps, rebuilt, functions)) in other.edits {
            let entry = self.edits.entry(edit).or_insert((0, 0, 0));
            entry.0 += steps;
            entry.1 += rebuilt;
            entry.2 += functions;
        }
        for (template, (bodies, steps, proven)) in other.smt_templates {
            let entry = self.smt_templates.entry(template).or_insert((0, 0, 0));
            entry.0 += bodies;
            entry.1 += steps;
            entry.2 += proven;
        }
        for (rewrite, (fired, proven)) in other.smt_rewrites {
            let entry = self.smt_rewrites.entry(rewrite).or_insert((0, 0));
            entry.0 += fired;
            entry.1 += proven;
        }
        self.notes.extend(other.notes);
        self.skipped.extend(other.skipped);
    }

    fn encode(&mut self) -> String {
        let counters: Vec<String> = self.counters().into_iter().map(|(name, value)| format!("{name}={value}")).collect();
        let mut out = format!("stats {}\n", counters.join(" "));
        for (construct, count) in &self.unsupported {
            out.push_str(&format!("unsupported {count} {construct}\n"));
        }
        for (edit, (steps, rebuilt, functions)) in &self.edits {
            out.push_str(&format!("edit {edit} {steps} {rebuilt} {functions}\n"));
        }
        for (template, (bodies, steps, proven)) in &self.smt_templates {
            out.push_str(&format!("smt_template {template} {bodies} {steps} {proven}\n"));
        }
        for ((rewrite, ty), (fired, proven)) in &self.smt_rewrites {
            out.push_str(&format!("smt_rewrite {fired} {proven} {ty} {rewrite}\n"));
        }
        for note in &self.notes {
            out.push_str(&format!("note {note}\n"));
        }
        for skipped in &self.skipped {
            out.push_str(&format!("skipped {skipped}\n"));
        }
        out
    }

    fn decode_line(&mut self, line: &str) {
        if let Some(rest) = line.strip_prefix("stats ") {
            for pair in rest.split_whitespace() {
                let Some((name, value)) = pair.split_once('=') else { continue };
                let value: u64 = value.parse().unwrap_or(0);
                for (counter, slot) in self.counters() {
                    if counter == name {
                        *slot += value;
                    }
                }
            }
        } else if let Some(rest) = line.strip_prefix("unsupported ") {
            if let Some((count, construct)) = rest.split_once(' ') {
                *self.unsupported.entry(construct.to_string()).or_insert(0) += count.parse::<u64>().unwrap_or(0);
            }
        } else if let Some(rest) = line.strip_prefix("edit ") {
            let fields: Vec<&str> = rest.split_whitespace().collect();
            if let [edit, steps, rebuilt, functions] = fields[..] {
                let entry = self.edits.entry(edit.to_string()).or_insert((0, 0, 0));
                entry.0 += steps.parse::<u64>().unwrap_or(0);
                entry.1 += rebuilt.parse::<u64>().unwrap_or(0);
                entry.2 += functions.parse::<u64>().unwrap_or(0);
            }
        } else if let Some(rest) = line.strip_prefix("smt_template ") {
            let fields: Vec<&str> = rest.split_whitespace().collect();
            if let [template, bodies, steps, proven] = fields[..] {
                let entry = self.smt_templates.entry(template.to_string()).or_insert((0, 0, 0));
                entry.0 += bodies.parse::<u64>().unwrap_or(0);
                entry.1 += steps.parse::<u64>().unwrap_or(0);
                entry.2 += proven.parse::<u64>().unwrap_or(0);
            }
        } else if let Some(rest) = line.strip_prefix("smt_rewrite ") {
            let fields: Vec<&str> = rest.splitn(4, ' ').collect();
            if let [fired, proven, ty, rewrite] = fields[..] {
                let entry = self.smt_rewrites.entry((rewrite.to_string(), ty.to_string())).or_insert((0, 0));
                entry.0 += fired.parse::<u64>().unwrap_or(0);
                entry.1 += proven.parse::<u64>().unwrap_or(0);
            }
        } else if let Some(rest) = line.strip_prefix("note ") {
            self.notes.push(rest.to_string());
        } else if let Some(rest) = line.strip_prefix("skipped ") {
            self.skipped.insert(rest.to_string());
        }
    }

    fn summary(&self, options: &Options, configs: &[String], failures: usize) -> String {
        let checks: Vec<&str> = options.checks.iter().map(|check| check.name()).collect();
        let mut out = format!(
            "seeds {}..{} checks {} configs {}: {} programs, {} runs, {} abnormal exits, {} reductions, {} ir modules, {} ir calls, {} native calls, {} encoded instructions, {} object bytes, {} keys, {} edit steps ({} crates rebuilt, {} over-invalidated, {} after neutral edits), {} rewrites proven ({} solver queries), {failures} failures\n",
            options.seeds.0,
            options.seeds.1,
            checks.join(","),
            configs.join(","),
            self.programs,
            self.runs,
            self.abnormal_exits,
            self.reductions,
            self.ir_modules,
            self.ir_calls,
            self.native_calls,
            self.encoded,
            self.object_bytes,
            self.keys,
            self.incr_steps,
            self.incr_rebuilt,
            self.incr_over,
            self.incr_neutral_rebuilt,
            self.smt_proofs,
            self.smt_queries
        );
        if self.blaze_built + self.blaze_skipped > 0 {
            out.push_str(&format!(
                "blaze: {} built, {} skipped (could not compile)\n",
                self.blaze_built, self.blaze_skipped
            ));
        }
        for (construct, count) in &self.unsupported {
            out.push_str(&format!("unsupported {count}x: {construct}\n"));
        }
        if !self.edits.is_empty() {
            let rows: Vec<String> = self
                .edits
                .iter()
                .map(|(edit, (steps, rebuilt, functions))| format!("{edit} {rebuilt}/{steps} ({functions} fn)"))
                .collect();
            out.push_str(&format!("crates rebuilt per edit (functions generated): {}\n", rows.join(", ")));
        }
        if !self.smt_templates.is_empty() {
            let rows: Vec<String> = self
                .smt_templates
                .iter()
                .map(|(template, (bodies, steps, proven))| format!("{template} {proven}/{steps} ({bodies} bodies)"))
                .collect();
            out.push_str(&format!("fold steps proven per template (bodies generated): {}\n", rows.join(", ")));
        }
        let mut rewrites: BTreeMap<&str, Vec<String>> = BTreeMap::new();
        for ((rewrite, ty), (fired, proven)) in &self.smt_rewrites {
            rewrites.entry(rewrite).or_default().push(format!("{ty} {proven}/{fired}"));
        }
        for (rewrite, types) in rewrites {
            out.push_str(&format!("rewrite {rewrite}, proven/fired: {}\n", types.join(", ")));
        }
        for note in &self.notes {
            out.push_str(&format!("{note}\n"));
        }
        for skipped in &self.skipped {
            out.push_str(&format!("skipped {skipped}\n"));
        }
        out
    }
}

struct Options {
    seeds: (u64, u64),
    checks: Vec<Check>,
    jobs: usize,
    canary: Canary,
    sim_canary: Option<&'static str>,
    canaries: bool,
    child: bool,
    emit: Option<PathBuf>,
    keep: bool,
    reduce: bool,
    reduce_budget: usize,
    rustc: Option<PathBuf>,
    forge: Option<PathBuf>,
    blaze: Option<PathBuf>,
    backend: Option<PathBuf>,
    llvm_mc: Option<PathBuf>,
    bitwuzla: Option<PathBuf>,
    nir: Option<(PathBuf, bool)>,
    corpus: Option<PathBuf>,
    incr_corpus: Option<PathBuf>,
    export_corpus: Option<PathBuf>,
    corpus_root: PathBuf,
    repos: Vec<String>,
    nanorust: PathBuf,
    scoreboard: Option<PathBuf>,
    no_forge: bool,
    forge_strict: bool,
    no_blaze: bool,
    blaze_strict: bool,
    crates_optimize: Option<bool>,
    passthrough: Vec<String>,
}

thread_local! {
    static CURRENT: std::cell::Cell<(u64, Check)> = const { std::cell::Cell::new((u64::MAX, Check::RustPrograms)) };
}

static CANARY_NAME: Mutex<&'static str> = Mutex::new("none");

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
            Check::Native,
            Check::Encodings,
            Check::Objects,
            Check::StoreKeys,
            Check::Opt,
            Check::FunctionCache,
        ],
        jobs,
        canary: Canary::None,
        sim_canary: None,
        canaries: false,
        child: false,
        emit: None,
        keep: false,
        reduce: true,
        reduce_budget: REDUCE_TESTS_DEFAULT,
        rustc: None,
        forge: None,
        blaze: None,
        backend: None,
        llvm_mc: None,
        bitwuzla: None,
        nir: None,
        corpus: None,
        incr_corpus: None,
        export_corpus: None,
        corpus_root: std::env::var_os("HOME").map(PathBuf::from).unwrap_or_default().join("corpus"),
        repos: Vec::new(),
        nanorust: PathBuf::from("target/release/nanorust"),
        scoreboard: None,
        no_forge: false,
        forge_strict: false,
        no_blaze: false,
        blaze_strict: false,
        crates_optimize: None,
        passthrough: Vec::new(),
    };
    let mut index = 0;
    while index < arguments.len() {
        let flag = arguments[index].as_str();
        let value = arguments.get(index + 1).cloned().unwrap_or_default();
        let mut takes_value = true;
        let mut forwarded = true;
        match flag {
            "--seed" => {
                let seed = parse_number(&value)?;
                options.seeds = (seed, seed + 1);
                forwarded = false;
            }
            "--seeds" => {
                let (low, high) = value.split_once("..").ok_or("--seeds takes A..B")?;
                options.seeds = (parse_number(low)?, parse_number(high)?);
                forwarded = false;
            }
            "--jobs" => {
                options.jobs = usize::try_from(parse_number(&value)?.max(1)).map_err(|_| "jobs too large")?;
                forwarded = false;
            }
            "--check" => {
                options.checks = value
                    .split(',')
                    .map(|name| Check::from_name(name).ok_or_else(|| format!("unknown check {name}")))
                    .collect::<Result<Vec<_>, _>>()?;
            }
            "--canary" => {
                if let Some(sim_name) = match value.as_str() {
                    ir::opt::INVOKE_NORMAL_SHARED_CANARY_NAME => Some(ir::opt::INVOKE_NORMAL_SHARED_CANARY_NAME),
                    ir::fncache::PREOPT_STRIP_DROPS_EXPORTED_CALLEE_CANARY => Some(ir::fncache::PREOPT_STRIP_DROPS_EXPORTED_CALLEE_CANARY),
                    ir::fncache::FNCACHE_LOCAL_DEDUP_STUBS_EXPORTED_CANARY => Some(ir::fncache::FNCACHE_LOCAL_DEDUP_STUBS_EXPORTED_CANARY),
                    ir::fncache::BACKEND_ARENA_REUSE_STATE_LEAK_CANARY => Some(ir::fncache::BACKEND_ARENA_REUSE_STATE_LEAK_CANARY),
                    ir::fncache::FNCACHE_PARALLEL_DUP_REMAP_DRIFT_CANARY => Some(ir::fncache::FNCACHE_PARALLEL_DUP_REMAP_DRIFT_CANARY),
                    front::FRONT_CLOSURE_DROP_ORDER_DRIFT_CANARY => Some(front::FRONT_CLOSURE_DROP_ORDER_DRIFT_CANARY),
                    link_gc::LINK_GC_DROPS_TRANSITIVE_DATA_CANARY => Some(link_gc::LINK_GC_DROPS_TRANSITIVE_DATA_CANARY),
                    link_gc::LINK_ICF_MERGES_DISTINCT_RELOCS_CANARY => Some(link_gc::LINK_ICF_MERGES_DISTINCT_RELOCS_CANARY),
                    machine::MACHO_REJECTS_FNID_SECTION_CANARY => Some(machine::MACHO_REJECTS_FNID_SECTION_CANARY),
                    machine::MACHO_FNID_NAME_MISMATCH_CANARY => Some(machine::MACHO_FNID_NAME_MISMATCH_CANARY),
                    machine::AARCH64_DARWIN_O0_COMPILE_CANARY => Some(machine::AARCH64_DARWIN_O0_COMPILE_CANARY),
                    export::EXPORT_NESTED_CONST_MISSING_CANARY => Some(export::EXPORT_NESTED_CONST_MISSING_CANARY),
                    _ => None,
                } {
                    options.sim_canary = Some(sim_name);
                } else {
                    options.canary = Canary::from_name(&value).ok_or_else(|| format!("unknown canary {value}"))?;
                }
            }
            "--emit" => options.emit = Some(PathBuf::from(&value)),
            "--reduce-budget" => options.reduce_budget = usize::try_from(parse_number(&value)?).map_err(|_| "budget too large")?,
            "--rustc" => options.rustc = Some(PathBuf::from(&value)),
            "--forge" => options.forge = Some(PathBuf::from(&value)),
            "--blaze" => options.blaze = Some(PathBuf::from(&value)),
            "--backend" => options.backend = Some(PathBuf::from(&value)),
            "--llvm-mc" => options.llvm_mc = Some(PathBuf::from(&value)),
            "--bitwuzla" => options.bitwuzla = Some(PathBuf::from(&value)),
            "--corpus" => options.corpus = Some(PathBuf::from(&value)),
            "--incr-corpus" => options.incr_corpus = Some(PathBuf::from(&value)),
            "--export-corpus" => options.export_corpus = Some(PathBuf::from(&value)),
            "--corpus-root" => options.corpus_root = PathBuf::from(&value),
            "--repos" => options.repos = value.split(',').filter(|name| !name.is_empty()).map(str::to_string).collect(),
            "--nanorust" => options.nanorust = PathBuf::from(&value),
            "--crates-opt" => {
                options.crates_optimize = match value.as_str() {
                    "O0" => Some(false),
                    "O3" => Some(true),
                    "seed" => None,
                    other => return Err(format!("--crates-opt takes O0, O3 or seed, not {other}")),
                }
            }
            "--scoreboard" => {
                options.scoreboard = Some(PathBuf::from(&value));
                forwarded = false;
            }
            "--nir" => options.nir = Some((PathBuf::from(&value), false)),
            "--nir-class" => options.nir = Some((PathBuf::from(&value), true)),
            _ => {
                takes_value = false;
                match flag {
                    "--canaries" => options.canaries = true,
                    "--child" => {
                        options.child = true;
                        forwarded = false;
                    }
                    "--keep" => options.keep = true,
                    "--no-reduce" => options.reduce = false,
                    "--no-forge" => options.no_forge = true,
                    "--forge-strict" => options.forge_strict = true,
                    "--no-blaze" => options.no_blaze = true,
                    "--blaze-strict" => options.blaze_strict = true,
                    other => return Err(format!("unknown argument {other}")),
                }
            }
        }
        if forwarded {
            options.passthrough.push(flag.to_string());
            if takes_value {
                options.passthrough.push(value);
            }
        }
        index += if takes_value { 2 } else { 1 };
    }
    if options.seeds.0 >= options.seeds.1 {
        return Err("--seeds A..B needs A < B".to_string());
    }
    Ok(options)
}

fn replay(seed: u64, check: Check, canary: &str) -> String {
    let canary = if canary == "none" {
        String::new()
    } else {
        format!(" --canary {canary}")
    };
    format!(
        "cargo run --release -p nanorust-sim -- --seed {seed} --check {}{canary}",
        check.name()
    )
}

fn driver_path(configured: &Path) -> PathBuf {
    if configured.exists() {
        return std::fs::canonicalize(configured).unwrap_or_else(|_| configured.to_path_buf());
    }
    std::env::current_exe()
        .ok()
        .and_then(|exe| exe.parent().map(|dir| dir.join("nanorust")))
        .unwrap_or_else(|| configured.to_path_buf())
}

fn blaze_path(options: &Options) -> Option<PathBuf> {
    if options.no_blaze || !options.checks.contains(&Check::RustPrograms) {
        return None;
    }
    blaze::discover(options.blaze.clone())
}

fn settings(options: &Options) -> Result<programs::Settings, String> {
    let mut toolchain = toolchain::Toolchain::discover(options.rustc.clone(), options.forge.clone(), options.backend.clone())?;
    if options.no_forge {
        toolchain.forge = None;
    }
    toolchain.blaze = blaze_path(options).map(|path| blaze::Blaze {
        path,
        strict: options.blaze_strict,
    });
    if toolchain.blaze.is_none() && !options.no_blaze && !options.child && options.checks.contains(&Check::RustPrograms) {
        println!("blaze: not found, the Blaze oracle is skipped");
    }
    let tools = machine::Tools::discover(options.llvm_mc.clone(), options.bitwuzla.clone(), &toolchain.rustc);
    Ok(programs::Settings {
        tools,
        toolchain,
        work: std::env::temp_dir().join(format!("nanorust-sim-{}", std::process::id())),
        keep: options.keep,
        reduce: options.reduce,
        reduce_budget: options.reduce_budget,
        forge_strict: options.forge_strict,
        crates_optimize: options.crates_optimize,
        driver: driver_path(&options.nanorust),
    })
}

fn run_seed(seed: u64, options: &Options, settings: &programs::Settings) -> Result<Stats, Violation> {
    let mut stats = Stats::default();
    for check in &options.checks {
        CURRENT.with(|current| current.set((seed, *check)));
        match check {
            Check::RustPrograms => programs::check(seed, settings, &mut stats)?,
            Check::RustCrates => programs::check_crates(seed, settings, &mut stats)?,
            Check::Reducer => programs::check_reducer(seed, &mut stats)?,
            Check::IrModules => ir::check::check(seed, &mut stats)?,
            Check::Native => ir::check::check_native(seed, settings, &mut stats)?,
            Check::Encodings => {
                machine::check_encodings(seed, &settings.tools, &mut stats)?;
                machine::check_pinned_stencils(seed, &settings.work, &mut stats)?;
            }
            Check::Objects => machine::check_objects(seed, &settings.tools, &settings.work, &mut stats)?,
            Check::StoreKeys => {
                keys::check(seed, &mut stats)?;
                verdicts::check(seed, &mut stats)?;
                mirror::check(seed, &mut stats)?;
                flightsim::check(seed, &mut stats)?;
                meetsim::check(seed, &mut stats)?;
                swarm::check(seed, &mut stats)?;
                hostsim::check(seed, &mut stats)?;
                journalsim::check(seed, &mut stats)?;
                relocsim::check(seed, &mut stats)?;
                nodesim::check(seed, &mut stats)?;
            }
            Check::Opt => ir::opt::check(seed, &mut stats)?,
            Check::Incremental => incr::check(seed, settings, &mut stats)?,
            Check::Syntax => syntax::check(seed, settings, &mut stats)?,
            Check::Export => export::check(seed, settings, &mut stats)?,
            Check::Front => front::check(seed, settings, &mut stats)?,
            Check::Smt => smt::check(seed, &settings.tools, &mut stats)?,
            Check::FunctionCache => {
                ir::fncache::check(seed, &mut stats)?;
                ir::lto::check(seed, &mut stats)?;
            }
        }
    }
    Ok(stats)
}

fn active_canary_name(options: &Options) -> &'static str {
    options.sim_canary.unwrap_or_else(|| options.canary.name())
}

fn violation_block(violation: Violation, canary_name: &str) -> String {
    let mut out = format!(
        "violation check={:?} kind={} seed={} canary={}: {}\nreplay: {}\n",
        violation.check,
        violation.kind,
        violation.seed,
        canary_name,
        violation.detail,
        replay(violation.seed, violation.check, canary_name)
    );
    if let Some(reproducer) = violation.reproducer {
        let path = std::env::temp_dir().join(format!("nanorust-sim-reproducer-{}-{}.txt", violation.check.name(), violation.seed));
        let _ = std::fs::write(&path, &reproducer);
        if reproducer.len() <= 16_000 {
            out.push_str(&format!("reproducer ({}):\n{reproducer}", path.display()));
            if !reproducer.ends_with('\n') {
                out.push('\n');
            }
        } else {
            out.push_str(&format!("reproducer: {}\n", path.display()));
        }
    }
    out
}

fn run_inline(options: &Options) -> ExitCode {
    let settings = match settings(options) {
        Ok(settings) => settings,
        Err(error) => {
            eprintln!("nanorust-sim: {error}");
            return ExitCode::FAILURE;
        }
    };
    let mut total = Stats::default();
    let mut failures = 0;
    for seed in options.seeds.0..options.seeds.1 {
        if options.child {
            println!("begin {seed}");
        }
        match run_seed(seed, options, &settings) {
            Ok(stats) => total.add(stats),
            Err(violation) => {
                failures += 1;
                print!("{}", violation_block(violation, active_canary_name(options)));
                println!("end-violation");
                if options.canary != Canary::None || options.sim_canary.is_some() {
                    break;
                }
            }
        }
    }
    if !options.keep {
        let _ = std::fs::remove_dir_all(&settings.work);
    }
    if options.child {
        print!("{}", total.encode());
    } else {
        let configs: Vec<String> = settings.toolchain.configs().iter().map(|config| config.name()).collect();
        print!("{}", total.summary(options, &configs, failures));
        score(options, &total, &configs, failures);
    }
    if failures == 0 { ExitCode::SUCCESS } else { ExitCode::FAILURE }
}

struct Collected {
    stats: Stats,
    violations: BTreeMap<u64, String>,
}

fn absorb(stdout: &str, collected: &mut Collected) -> Option<u64> {
    let mut last_begun = None;
    let mut block: Option<(u64, String)> = None;
    for line in stdout.lines() {
        if let Some((seed, text)) = &mut block {
            if line == "end-violation" {
                collected.violations.insert(*seed, std::mem::take(text));
                block = None;
            } else {
                text.push_str(line);
                text.push('\n');
            }
            continue;
        }
        if let Some(seed) = line.strip_prefix("begin ") {
            last_begun = seed.parse::<u64>().ok();
        } else if line.starts_with("violation ") {
            eprintln!("progress {}", line.chars().take(300).collect::<String>());
            block = Some((last_begun.unwrap_or(u64::MAX), format!("{line}\n")));
        } else {
            collected.stats.decode_line(line);
        }
    }
    if let Some((seed, text)) = block {
        collected.violations.insert(seed, text);
    }
    last_begun
}

fn orchestrate(options: &Options) -> ExitCode {
    let executable = std::env::current_exe().expect("current executable");
    let configs = match settings(options) {
        Ok(settings) => settings.toolchain.configs().iter().map(|config| config.name()).collect::<Vec<_>>(),
        Err(error) => {
            eprintln!("nanorust-sim: {error}");
            return ExitCode::FAILURE;
        }
    };
    let count = options.seeds.1 - options.seeds.0;
    let jobs = options.jobs as u64;
    let chunk = (count / (jobs * 4)).clamp(1, CHUNK_SEEDS_MAX);
    let mut ranges = VecDeque::new();
    let mut low = options.seeds.0;
    while low < options.seeds.1 {
        let high = (low + chunk).min(options.seeds.1);
        ranges.push_back((low, high));
        low = high;
    }
    let queue = Mutex::new(ranges);
    let collected = Mutex::new(Collected {
        stats: Stats::default(),
        violations: BTreeMap::new(),
    });
    std::thread::scope(|scope| {
        for _ in 0..options.jobs {
            scope.spawn(|| {
                loop {
                    let Some((low, high)) = queue.lock().expect("queue lock").pop_front() else { return };
                    let mut command = Command::new(&executable);
                    command.args(&options.passthrough).args(["--child", "--jobs", "1", "--seeds", &format!("{low}..{high}")]);
                    command.stderr(Stdio::null());
                    let timeout = Duration::from_secs(SEED_TIMEOUT_SECONDS * (high - low));
                    let outcome = toolchain::run_command(&mut command, timeout);
                    let mut collected = collected.lock().expect("collected lock");
                    let outcome = match outcome {
                        Ok(outcome) => outcome,
                        Err(error) => {
                            collected.violations.insert(low, format!("violation check=Harness kind=Spawn seed={low}: {error}\n"));
                            continue;
                        }
                    };
                    let last_begun = absorb(&outcome.stdout, &mut collected);
                    if outcome.status == "exit 0" || outcome.status == "exit 1" && outcome.stdout.lines().any(|line| line.starts_with("stats ")) {
                        continue;
                    }
                    let failed = last_begun.unwrap_or(low);
                    collected.violations.entry(failed).or_insert_with(|| {
                        format!(
                            "violation check=Harness kind=ChildDied seed={failed} canary={}: child ended with {}\nreplay: cargo run --release -p nanorust-sim -- --seed {failed} {}\n",
                            active_canary_name(options),
                            outcome.status,
                            options.passthrough.join(" ")
                        )
                    });
                    if failed + 1 < high {
                        queue.lock().expect("queue lock").push_back((failed + 1, high));
                    }
                }
            });
        }
    });
    let collected = collected.into_inner().expect("collected");
    for block in collected.violations.values() {
        print!("{block}");
    }
    print!("{}", collected.stats.summary(options, &configs, collected.violations.len()));
    score(options, &collected.stats, &configs, collected.violations.len());
    if collected.violations.is_empty() {
        ExitCode::SUCCESS
    } else {
        ExitCode::FAILURE
    }
}

fn score(options: &Options, stats: &Stats, configs: &[String], failures: usize) {
    let Some(path) = &options.scoreboard else { return };
    let checks: Vec<&str> = options.checks.iter().map(|check| check.name()).collect();
    let detail = format!(
        "{} programs, {} runs, {} ir modules, {} native calls, {} keys; configs {}",
        stats.programs,
        stats.runs,
        stats.ir_modules,
        stats.native_calls,
        stats.keys,
        configs.join(",")
    );
    let row = [
        "sim".to_string(),
        checks.join(","),
        format!("seeds {}..{}", options.seeds.0, options.seeds.1),
        format!("{failures} failures"),
        detail,
    ];
    if let Err(error) = corpus_mode::append_scoreboard(path, &[row]) {
        eprintln!("nanorust-sim: scoreboard: {error}");
    }
}

fn run_corpus(options: &Options, corpus: &std::path::Path) -> ExitCode {
    let verdicts = match corpus_mode::run(corpus, &options.corpus_root, &options.repos, &options.nanorust) {
        Ok(verdicts) => verdicts,
        Err(error) => {
            eprintln!("nanorust-sim: corpus: {error}");
            return ExitCode::FAILURE;
        }
    };
    let agree = verdicts.iter().filter(|verdict| verdict.result == "AGREE").count();
    let missing = verdicts.iter().filter(|verdict| verdict.result == "MISSING").count();
    let failing = verdicts.len() - agree - missing;
    println!("corpus: {agree} agree, {failing} disagree or failed, {missing} missing checkouts");
    if let Some(path) = &options.scoreboard {
        let rows: Vec<[String; 5]> = verdicts
            .iter()
            .map(|verdict| {
                [
                    "corpus".to_string(),
                    verdict.repo.clone(),
                    verdict.what.clone(),
                    verdict.result.clone(),
                    verdict.detail.clone(),
                ]
            })
            .collect();
        if let Err(error) = corpus_mode::append_scoreboard(path, &rows) {
            eprintln!("nanorust-sim: scoreboard: {error}");
        }
    }
    if failing == 0 { ExitCode::SUCCESS } else { ExitCode::FAILURE }
}

fn emit(options: &Options, dir: &PathBuf) -> ExitCode {
    if let Err(error) = std::fs::create_dir_all(dir) {
        eprintln!("nanorust-sim: {}: {error}", dir.display());
        return ExitCode::FAILURE;
    }
    for seed in options.seeds.0..options.seeds.1 {
        let program = rust::stmt::generate(seed);
        let header = format!("// overflow-checks={}\n", if program.overflow_checks { "on" } else { "off" });
        let module = ir::generate::generate(seed).module;
        let writes = [
            (dir.join(format!("seed-{seed}.rs")), header + &program.source()),
            (dir.join(format!("seed-{seed}.nir")), nanorust_ir::print_module(&module)),
        ];
        for (path, text) in writes {
            if let Err(error) = std::fs::write(&path, text) {
                eprintln!("nanorust-sim: {}: {error}", path.display());
                return ExitCode::FAILURE;
            }
        }
    }
    println!("emitted seeds {}..{} to {}", options.seeds.0, options.seeds.1, dir.display());
    ExitCode::SUCCESS
}

fn canary_weight(check: Check) -> u8 {
    match check {
        Check::Incremental => 0,
        Check::RustCrates => 1,
        Check::RustPrograms => 2,
        Check::Native => 3,
        Check::Objects | Check::Encodings => 4,
        Check::Syntax | Check::Export | Check::Front => 5,
        _ => 6,
    }
}

fn run_canaries(options: &Options) -> ExitCode {
    let jobs = options.jobs;
    let executable = std::env::current_exe().expect("current executable");
    let mut specs: Vec<(&'static str, Check)> = Canary::PLANTED.iter().map(|canary| (canary.name(), canary.check())).collect();
    specs.push((ir::opt::INVOKE_NORMAL_SHARED_CANARY_NAME, Check::Opt));
    specs.push((ir::fncache::PREOPT_STRIP_DROPS_EXPORTED_CALLEE_CANARY, Check::FunctionCache));
    specs.push((ir::fncache::FNCACHE_LOCAL_DEDUP_STUBS_EXPORTED_CANARY, Check::FunctionCache));
    specs.push((ir::fncache::BACKEND_ARENA_REUSE_STATE_LEAK_CANARY, Check::FunctionCache));
    specs.push((ir::fncache::FNCACHE_PARALLEL_DUP_REMAP_DRIFT_CANARY, Check::FunctionCache));
    specs.push((front::FRONT_CLOSURE_DROP_ORDER_DRIFT_CANARY, Check::Front));
    specs.push((link_gc::LINK_GC_DROPS_TRANSITIVE_DATA_CANARY, Check::Objects));
    specs.push((link_gc::LINK_ICF_MERGES_DISTINCT_RELOCS_CANARY, Check::Objects));
    specs.push((machine::MACHO_REJECTS_FNID_SECTION_CANARY, Check::Objects));
    specs.push((machine::MACHO_FNID_NAME_MISMATCH_CANARY, Check::Objects));
    specs.push((machine::AARCH64_DARWIN_O0_COMPILE_CANARY, Check::Objects));
    specs.push((export::EXPORT_NESTED_CONST_MISSING_CANARY, Check::Export));
    if machine::find_bitwuzla(options.bitwuzla.clone()).is_none() {
        specs.retain(|(_, check)| *check != Check::Smt);
        println!("skipped smt canaries: no bitwuzla found");
    }
    if blaze::discover(options.blaze.clone()).is_none() {
        println!("skipped blaze canary: no blaze found");
        specs.retain(|&(name, _)| name != Canary::SimMiscompilesBlaze.name());
    }
    let total = specs.len();
    let mut order: Vec<usize> = (0..total).collect();
    order.sort_by_key(|&idx| (canary_weight(specs[idx].1), idx));
    let concurrency = jobs.max(1).min(total.max(1));
    let next = std::sync::atomic::AtomicUsize::new(0);
    let results: Vec<Mutex<Option<(bool, String, String)>>> = (0..total).map(|_| Mutex::new(None)).collect();
    std::thread::scope(|scope| {
        for _ in 0..concurrency {
            scope.spawn(|| {
                loop {
                    let pos = next.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                    if pos >= total {
                        break;
                    }
                    let idx = order[pos];
                    let (name, check) = specs[idx];
                    let seeds = match check {
                        Check::RustPrograms | Check::RustCrates => 3,
                        Check::Incremental => 2,
                        Check::Native => CANARY_NATIVE_SEEDS_MAX,
                        Check::Encodings | Check::Objects | Check::Syntax | Check::Export | Check::Front => CANARY_SEEDS_MAX,
                        _ => CANARY_CHEAP_SEEDS_MAX,
                    };
                    let mut command = Command::new(&executable);
                    command
                        .args([
                            "--canary",
                            name,
                            "--check",
                            check.name(),
                            "--no-reduce",
                            "--no-forge",
                            "--jobs",
                            "1",
                        ])
                        .args(["--seeds", &format!("0..{seeds}")]);
                    if let Some(rustc) = &options.rustc {
                        command.arg("--rustc").arg(rustc);
                    }
                    if let Some(backend) = &options.backend {
                        command.arg("--backend").arg(backend);
                    }
                    if let Some(bitwuzla) = &options.bitwuzla {
                        command.arg("--bitwuzla").arg(bitwuzla);
                    }
                    if let Some(blaze) = &options.blaze {
                        command.arg("--blaze").arg(blaze);
                    }
                    let output = command.stdout(Stdio::piped()).stderr(Stdio::piped()).output().expect("run canary");
                    let stdout = String::from_utf8_lossy(&output.stdout);
                    let wanted = format!("violation check={check:?} ");
                    let caught = !output.status.success() && stdout.contains(&wanted);
                    let line = stdout
                        .lines()
                        .find(|line| line.starts_with("violation"))
                        .unwrap_or("no violation")
                        .to_string();
                    let stderr = if caught {
                        String::new()
                    } else {
                        String::from_utf8_lossy(&output.stderr).into_owned()
                    };
                    *results[idx].lock().expect("canary result") = Some((caught, line, stderr));
                }
            });
        }
    });
    let mut survived = 0;
    for (idx, &(name, check)) in specs.iter().enumerate() {
        let (caught, line, stderr) = results[idx].lock().expect("canary result").take().expect("canary completed");
        if caught {
            println!("canary {name} caught by {check:?}: {line}");
        } else {
            survived += 1;
            println!("canary {name} SURVIVED (wanted {check:?}): {line}");
            print!("{stderr}");
        }
    }
    println!("canaries: {} caught, {survived} survived", total - survived);
    if survived == 0 { ExitCode::SUCCESS } else { ExitCode::FAILURE }
}

fn main() -> ExitCode {
    let default_hook = std::panic::take_hook();
    std::panic::set_hook(Box::new(move |info| {
        let (seed, check) = CURRENT.with(|current| current.get());
        let canary = CANARY_NAME.lock().map(|name| *name).unwrap_or("none");
        let location = info
            .location()
            .map(|location| format!("{}:{}", location.file(), location.line()))
            .unwrap_or_default();
        let payload = info
            .payload()
            .downcast_ref::<&str>()
            .map(|text| text.to_string())
            .or_else(|| info.payload().downcast_ref::<String>().cloned())
            .unwrap_or_default();
        println!("violation check={check:?} kind=Panic seed={seed} canary={canary}: panicked at {location}: {payload}");
        println!("replay: {}", replay(seed, check, canary));
        println!("end-violation");
        default_hook(info);
    }));
    let arguments: Vec<String> = std::env::args().skip(1).collect();
    let options = match parse(&arguments) {
        Ok(options) => options,
        Err(error) => {
            eprintln!("nanorust-sim: {error}");
            eprintln!(
                "usage: nanorust-sim [--seed N | --seeds A..B] [--check rust,reducer,ir,opt,native,encodings,objects,keys,syntax,smt] [--jobs N] [--canary NAME | --canaries] [--emit DIR] [--keep] [--no-reduce] [--reduce-budget N] [--rustc PATH] [--forge PATH | --no-forge] [--forge-strict] [--blaze PATH | --no-blaze] [--blaze-strict] [--backend PATH] [--llvm-mc PATH] [--bitwuzla PATH] [--nir FILE] [--corpus bench/corpus.txt [--corpus-root DIR] [--repos a,b] [--nanorust PATH]] [--scoreboard FILE]"
            );
            return ExitCode::FAILURE;
        }
    };
    if options.canaries {
        return run_canaries(&options);
    }
    arm(options.canary);
    let canary_name = if let Some(name) = options.sim_canary {
        match name {
            ir::opt::INVOKE_NORMAL_SHARED_CANARY_NAME => ir::opt::arm_invoke_normal_shared(true),
            ir::fncache::PREOPT_STRIP_DROPS_EXPORTED_CALLEE_CANARY => ir::fncache::arm_preopt_strip_drops_callee(true),
            ir::fncache::FNCACHE_LOCAL_DEDUP_STUBS_EXPORTED_CANARY => {
                ir::fncache::arm_fncache_local_dedup_stubs_exported(true);
            }
            ir::fncache::BACKEND_ARENA_REUSE_STATE_LEAK_CANARY => {
                ir::fncache::arm_backend_arena_reuse_state_leak(true);
            }
            ir::fncache::FNCACHE_PARALLEL_DUP_REMAP_DRIFT_CANARY => {
                ir::fncache::arm_fncache_parallel_dup_remap_drift(true);
            }
            front::FRONT_CLOSURE_DROP_ORDER_DRIFT_CANARY => {
                front::arm_front_closure_drop_order_drift(true);
            }
            link_gc::LINK_GC_DROPS_TRANSITIVE_DATA_CANARY => link_gc::arm_gc_drops_live(true),
            link_gc::LINK_ICF_MERGES_DISTINCT_RELOCS_CANARY => link_gc::arm_icf_merges_distinct_relocs(true),
            machine::MACHO_REJECTS_FNID_SECTION_CANARY => nanorust_object::arm_macho_reject_fnid(true),
            machine::MACHO_FNID_NAME_MISMATCH_CANARY => nanorust_object::arm_macho_fnid_name_mismatch(true),
            machine::AARCH64_DARWIN_O0_COMPILE_CANARY => nanorust_backend::arm_darwin_o0_refuse(true),
            export::EXPORT_NESTED_CONST_MISSING_CANARY => export::arm_export_nested_const_missing(true),
            _ => {}
        }
        name
    } else {
        options.canary.name()
    };
    *CANARY_NAME.lock().expect("canary name") = canary_name;
    if let Some(dir) = &options.emit {
        return emit(&options, dir);
    }
    if let Some(corpus) = &options.export_corpus {
        let plugin = options
            .backend
            .clone()
            .unwrap_or_else(|| PathBuf::from("target/release/librustc_codegen_nanorust.so"));
        let rustc = options.rustc.clone().unwrap_or_else(|| PathBuf::from("rustc"));
        return export::corpus(corpus, &options.corpus_root, &options.repos, &plugin, &rustc);
    }
    if let Some(repo) = &options.incr_corpus {
        let settings = match settings(&options) {
            Ok(settings) => settings,
            Err(error) => {
                eprintln!("nanorust-sim: {error}");
                return ExitCode::FAILURE;
            }
        };
        let driver = incr_corpus::Driver {
            nanorust: settings.driver.clone(),
            backend: settings.toolchain.nanorust.clone(),
            toolchain: incr::toolchain_name(&settings.toolchain.rustc),
        };
        return incr_corpus::run(repo, options.seeds, &driver, options.keep);
    }
    if let Some(corpus) = &options.corpus {
        return run_corpus(&options, corpus);
    }
    if let Some((path, machine)) = &options.nir {
        CURRENT.with(|current| current.set((u64::MAX, Check::Native)));
        let work = std::env::temp_dir().join(format!("nanorust-sim-{}", std::process::id()));
        let passed = ir::check::run_nir_file(path, &work, *machine);
        let _ = std::fs::remove_dir_all(&work);
        return if passed || *machine { ExitCode::SUCCESS } else { ExitCode::FAILURE };
    }
    let code = if options.child || options.jobs == 1 || options.seeds.1 - options.seeds.0 == 1 {
        run_inline(&options)
    } else {
        orchestrate(&options)
    };
    if !options.child
        && let Some(path) = blaze_path(&options)
    {
        blaze::stop(&path);
    }
    code
}
