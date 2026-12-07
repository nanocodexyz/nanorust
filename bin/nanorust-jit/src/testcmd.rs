use nanorust_ir::{Module, decode_module, parse_module};
use nanorust_jit::archive::is_archive;
use nanorust_jit::testing::{ElfTestSuite, HashCache, IrTestSuite, TestCase, TestOutcome};
use nanorust_jit::{ElfModule, Engine};
use std::collections::BTreeMap;
use std::fs;
use std::path::PathBuf;
use std::time::Instant;

const ELF_MAGIC: &[u8; 4] = b"\x7fELF";
const CACHE_SUFFIX: &str = ".jit-test-cache";

#[derive(Clone, Debug, Default)]
pub struct TestOptions {
    pub all: bool,
    pub filter: Option<String>,
}

#[derive(Clone, Debug, Default)]
pub struct TestReport {
    pub total: usize,
    pub selected: usize,
    pub passed: usize,
    pub failed: usize,
    pub reached_sections: usize,
    pub units: usize,
    pub hash_us: f64,
    pub load_us: f64,
    pub run_us: f64,
    pub total_us: f64,
    pub outcomes: Vec<TestOutcome>,
}

impl TestReport {
    pub fn summary(&self) -> String {
        format!(
            "TEST_RESULT total={} selected={} skipped={} passed={} failed={} units={} reached_sections={} hash_us={:.1} load_us={:.1} run_us={:.1} total_us={:.1}",
            self.total,
            self.selected,
            self.total - self.selected,
            self.passed,
            self.failed,
            self.units,
            self.reached_sections,
            self.hash_us,
            self.load_us,
            self.run_us,
            self.total_us,
        )
    }

    pub fn outcome(&self, name: &str) -> Option<&TestOutcome> {
        self.outcomes.iter().find(|outcome| outcome.name == name)
    }
}

fn select(cases: &[TestCase], cache: &HashCache, options: &TestOptions) -> Vec<usize> {
    cases
        .iter()
        .enumerate()
        .filter(|(_, case)| options.filter.as_deref().is_none_or(|filter| case.name.contains(filter)))
        .filter(|(_, case)| options.all || cache.needs_run(case))
        .map(|(idx, _)| idx)
        .collect()
}

fn finish(report: &mut TestReport, cases: &[TestCase], selected: &[usize], outcomes: Vec<TestOutcome>, cache: &mut HashCache) {
    for (&idx, outcome) in selected.iter().zip(&outcomes) {
        cache.record(&cases[idx], outcome.passed);
        if outcome.passed {
            report.passed += 1;
        } else {
            report.failed += 1;
        }
    }
    cache.retain_tests(cases);
    report.total = cases.len();
    report.selected = selected.len();
    report.outcomes = outcomes;
}

pub fn decode_ir(bytes: &[u8]) -> Result<Module, String> {
    if let Ok(module) = decode_module(bytes) {
        return Ok(module);
    }
    let text = std::str::from_utf8(bytes).map_err(|e| format!("input is neither ELF, an archive, binary IR nor UTF-8 IR text: {e}"))?;
    parse_module(text).map_err(|e| format!("failed to parse IR: {e}"))
}

pub fn run_ir_tests(module: Module, cache: &mut HashCache, options: &TestOptions) -> Result<TestReport, String> {
    let started = Instant::now();
    let suite = IrTestSuite::discover(&module);
    let mut report = TestReport {
        hash_us: started.elapsed().as_secs_f64() * 1e6,
        units: 1,
        ..TestReport::default()
    };
    report.reached_sections = suite.tests().iter().map(|case| case.reached).max().unwrap_or(0);
    let selected = select(suite.tests(), cache, options);
    let mut outcomes = Vec::with_capacity(selected.len());
    if !selected.is_empty() {
        let load_started = Instant::now();
        let engine = Engine::new(module).map_err(|e| format!("jit engine: {e}"))?;
        report.load_us = load_started.elapsed().as_secs_f64() * 1e6;
        let run_started = Instant::now();
        for &idx in &selected {
            outcomes.push(suite.run(&engine, idx));
        }
        report.run_us = run_started.elapsed().as_secs_f64() * 1e6;
    }
    finish(&mut report, suite.tests(), &selected, outcomes, cache);
    report.total_us = started.elapsed().as_secs_f64() * 1e6;
    Ok(report)
}

pub fn run_elf_tests(objects: &[&[u8]], archives: &[&[u8]], cache: &mut HashCache, options: &TestOptions) -> Result<TestReport, String> {
    let started = Instant::now();
    let suite = ElfTestSuite::build(objects, archives).map_err(|e| format!("test discovery: {e}"))?;
    let stats = suite.stats();
    let mut report = TestReport {
        hash_us: started.elapsed().as_secs_f64() * 1e6,
        units: stats.units,
        reached_sections: stats.sections_keyed,
        ..TestReport::default()
    };
    let selected = select(suite.tests(), cache, options);
    let mut outcomes = Vec::with_capacity(selected.len());
    if !selected.is_empty() {
        let load_started = Instant::now();
        let module: ElfModule = suite.load(&selected, &BTreeMap::new()).map_err(|e| format!("jit load: {e}"))?;
        report.load_us = load_started.elapsed().as_secs_f64() * 1e6;
        let run_started = Instant::now();
        for &idx in &selected {
            outcomes.push(suite.run(&module, idx));
        }
        report.run_us = run_started.elapsed().as_secs_f64() * 1e6;
    }
    finish(&mut report, suite.tests(), &selected, outcomes, cache);
    report.total_us = started.elapsed().as_secs_f64() * 1e6;
    Ok(report)
}

pub fn run_inputs(inputs: &[Vec<u8>], cache: &mut HashCache, options: &TestOptions) -> Result<TestReport, String> {
    let mut objects: Vec<&[u8]> = Vec::new();
    let mut archives: Vec<&[u8]> = Vec::new();
    let mut ir: Vec<&[u8]> = Vec::new();
    for bytes in inputs {
        if bytes.starts_with(ELF_MAGIC) {
            objects.push(bytes);
        } else if is_archive(bytes) {
            archives.push(bytes);
        } else {
            ir.push(bytes);
        }
    }
    match (ir.as_slice(), objects.is_empty() && archives.is_empty()) {
        ([], false) => run_elf_tests(&objects, &archives, cache, options),
        ([one], true) => run_ir_tests(decode_ir(one)?, cache, options),
        ([], true) => Err("no test inputs given".to_string()),
        _ => Err("pass either one IR module or ELF objects and archives, not both".to_string()),
    }
}

pub fn cmd_test(args: &[String]) -> Result<(), String> {
    let usage =
        "usage: nanorust-jit test <file.o|lib.a|lib.rlib|file.nir|file.nirb>... [--cache <file>] [--all] [--filter <text>] [--quiet]";
    let mut paths: Vec<String> = Vec::new();
    let mut cache_path: Option<PathBuf> = None;
    let mut options = TestOptions::default();
    let mut quiet = false;
    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--cache" => {
                i += 1;
                cache_path = Some(PathBuf::from(args.get(i).ok_or("--cache requires a path")?));
            }
            "--all" => options.all = true,
            "--quiet" => quiet = true,
            "--filter" => {
                i += 1;
                options.filter = Some(args.get(i).ok_or("--filter requires text")?.clone());
            }
            other if other.starts_with("--") => return Err(format!("unknown option: {other}\n{usage}")),
            path => paths.push(path.to_string()),
        }
        i += 1;
    }
    let first = paths.first().ok_or(usage)?;
    let cache_path = cache_path.unwrap_or_else(|| PathBuf::from(format!("{first}{CACHE_SUFFIX}")));
    let started = Instant::now();
    let mut inputs = Vec::with_capacity(paths.len());
    for path in &paths {
        inputs.push(fs::read(path).map_err(|e| format!("failed to read {path}: {e}"))?);
    }
    let mut cache = HashCache::load(&cache_path);
    let mut report = run_inputs(&inputs, &mut cache, &options)?;
    cache
        .store(&cache_path)
        .map_err(|e| format!("failed to write {}: {e}", cache_path.display()))?;
    report.total_us = started.elapsed().as_secs_f64() * 1e6;
    for outcome in &report.outcomes {
        if outcome.passed {
            if !quiet {
                println!("PASS {} ({:.1}us)", outcome.name, outcome.micros);
            }
        } else {
            println!("FAIL {}: {} ({:.1}us)", outcome.name, outcome.detail, outcome.micros);
        }
    }
    println!("{}", report.summary());
    if report.failed > 0 {
        return Err(format!("{} of {} selected tests failed", report.failed, report.selected));
    }
    Ok(())
}
