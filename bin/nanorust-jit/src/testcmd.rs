use std::collections::{BTreeMap, BTreeSet};
use std::fs::File;
use std::io::Read;
use std::path::{Path, PathBuf};
use std::time::{Instant, UNIX_EPOCH};

use nanorust_ir::{Module, decode_module, parse_module};
use nanorust_jit::archive::is_archive;
use nanorust_jit::testing::{ElfTestSuite, HashCache, IrTestSuite, TestCase, TestOutcome};
use nanorust_jit::{ElfModule, Engine, MappedFile, is_relocatable_object, is_shared_object};

#[derive(Clone, Debug, Default)]
pub struct TestOptions {
    pub filter: Option<String>,
    pub run_all: bool,
    pub quiet: bool,
    pub list_only: bool,
    pub json: bool,
    pub changed_inputs: BTreeSet<String>,
    pub changed_symbols: BTreeSet<String>,
    pub shared_libs: Vec<PathBuf>,
    pub entry: Option<String>,
}

#[derive(Clone, Debug)]
pub struct TestReport {
    pub total: usize,
    pub selected: usize,
    pub skipped: usize,
    pub passed: usize,
    pub failed: usize,
    pub hash_us: f64,
    pub load_us: f64,
    pub run_us: f64,
    pub total_us: f64,
    pub outcomes: Vec<TestOutcome>,
}

impl TestReport {
    pub fn outcome(&self, name: &str) -> Option<&TestOutcome> {
        self.outcomes.iter().find(|outcome| outcome.name == name)
    }

    pub fn summary(&self) -> String {
        format!(
            "TEST_RESULT total={} selected={} skipped={} passed={} failed={} hash_us={:.1} load_us={:.1} run_us={:.1} total_us={:.1}",
            self.total, self.selected, self.skipped, self.passed, self.failed, self.hash_us, self.load_us, self.run_us, self.total_us
        )
    }

    pub fn summary_json(&self) -> String {
        format!(
            "{{\"total\":{},\"selected\":{},\"skipped\":{},\"passed\":{},\"failed\":{},\"hash_us\":{:.1},\"load_us\":{:.1},\"run_us\":{:.1},\"total_us\":{:.1}}}",
            self.total, self.selected, self.skipped, self.passed, self.failed, self.hash_us, self.load_us, self.run_us, self.total_us
        )
    }
}

fn select_tests(
    cases: &[TestCase],
    cache: &HashCache,
    options: &TestOptions,
    hint_affected: Option<&BTreeSet<String>>,
) -> (Vec<usize>, usize, usize) {
    let mut selected = Vec::new();
    let mut matching = 0usize;
    for (idx, case) in cases.iter().enumerate() {
        if let Some(filter) = options.filter.as_deref()
            && !case.name.contains(filter)
        {
            continue;
        }
        matching += 1;
        if options.run_all {
            selected.push(idx);
            continue;
        }
        if let Some(affected) = hint_affected
            && !affected.contains(&case.name)
            && !cache.needs_run(case)
        {
            continue;
        }
        if cache.needs_run(case) {
            selected.push(idx);
        }
    }
    let skipped = matching - selected.len();
    (selected, matching, skipped)
}

fn is_shared_lib_path(path: &Path) -> bool {
    if let Some(name) = path.file_name().and_then(|n| n.to_str())
        && (name.ends_with(".so") || name.contains(".so."))
    {
        return true;
    }
    let mut header = [0u8; 20];
    if let Ok(mut file) = File::open(path)
        && file.read_exact(&mut header).is_ok()
    {
        return is_shared_object(&header);
    }
    false
}

fn collect_input_stamps(paths: &[PathBuf]) -> BTreeMap<String, (u64, u64)> {
    let mut stamps = BTreeMap::new();
    for path in paths {
        if let Ok(meta) = std::fs::metadata(path) {
            let mtime = meta
                .modified()
                .ok()
                .and_then(|t| t.duration_since(UNIX_EPOCH).ok())
                .map_or(0, |d| d.as_nanos() as u64);
            stamps.insert(path.to_string_lossy().into_owned(), (meta.len(), mtime));
        }
    }
    stamps
}

pub fn run_inputs(inputs: &[Vec<u8>], cache: &mut HashCache, options: &TestOptions) -> Result<TestReport, String> {
    let labels: Vec<String> = (0..inputs.len()).map(|idx| format!("input_{idx}")).collect();
    let slices: Vec<(&str, &[u8])> = labels
        .iter()
        .zip(inputs.iter())
        .map(|(label, bytes)| (label.as_str(), bytes.as_slice()))
        .collect();
    run_labeled_slices(&slices, cache, options)
}

pub fn run_labeled_slices(inputs: &[(&str, &[u8])], cache: &mut HashCache, options: &TestOptions) -> Result<TestReport, String> {
    let started = Instant::now();
    if inputs.is_empty() {
        return Err("nanorust-jit test requires at least one input".to_string());
    }
    if inputs.len() == 1 && !is_relocatable_object(inputs[0].1) && !is_archive(inputs[0].1) {
        return run_ir_input(inputs[0].1, cache, options, started);
    }
    let mut objects: Vec<(&str, &[u8])> = Vec::new();
    let mut archives: Vec<(&str, &[u8])> = Vec::new();
    for &(label, bytes) in inputs {
        if is_archive(bytes) {
            archives.push((label, bytes));
        } else if is_relocatable_object(bytes) {
            objects.push((label, bytes));
        } else {
            return Err(format!("input {label} is neither an ELF object nor an archive"));
        }
    }
    let hint_affected = if !options.changed_inputs.is_empty() || !options.changed_symbols.is_empty() {
        cache.affected_tests(&options.changed_inputs, &options.changed_symbols)
    } else {
        None
    };
    let hash_started = Instant::now();
    let suite = ElfTestSuite::build_with_options(&objects, &archives, &options.shared_libs)
        .map_err(|err| format!("ELF test discovery failed: {err}"))?;
    let hash_us = hash_started.elapsed().as_secs_f64() * 1e6;
    if options.list_only {
        let mut outcomes = Vec::new();
        for case in suite.tests() {
            if let Some(filter) = options.filter.as_deref()
                && !case.name.contains(filter)
            {
                continue;
            }
            outcomes.push(TestOutcome {
                name: case.name.clone(),
                passed: true,
                detail: case.reach.hex(),
                micros: 0.0,
            });
        }
        return Ok(TestReport {
            total: outcomes.len(),
            selected: 0,
            skipped: outcomes.len(),
            passed: 0,
            failed: 0,
            hash_us,
            load_us: 0.0,
            run_us: 0.0,
            total_us: started.elapsed().as_secs_f64() * 1e6,
            outcomes,
        });
    }
    let (selected, matching, skipped) = select_tests(suite.tests(), cache, options, hint_affected.as_ref());
    if selected.is_empty() {
        for idx in 0..suite.tests().len() {
            let name = &suite.tests()[idx].name;
            if !cache.has_reach(name) {
                cache.record_reach(name, suite.reached_symbols_for(idx), suite.reached_inputs_for(idx));
            }
        }
        cache.retain_tests(suite.tests());
        return Ok(TestReport {
            total: matching,
            selected: 0,
            skipped,
            passed: 0,
            failed: 0,
            hash_us,
            load_us: 0.0,
            run_us: 0.0,
            total_us: started.elapsed().as_secs_f64() * 1e6,
            outcomes: Vec::new(),
        });
    }
    let load_started = Instant::now();
    let module = suite
        .load(&selected, &BTreeMap::new())
        .map_err(|err| format!("ELF test load failed: {err}"))?;
    let load_us = load_started.elapsed().as_secs_f64() * 1e6;
    let run_started = Instant::now();
    let mut outcomes = Vec::with_capacity(selected.len());
    for &idx in &selected {
        let outcome = suite.run(&module, idx);
        cache.record(&suite.tests()[idx], outcome.passed);
        outcomes.push(outcome);
    }
    let run_us = run_started.elapsed().as_secs_f64() * 1e6;
    let mut is_selected = vec![false; suite.tests().len()];
    for &idx in &selected {
        is_selected[idx] = true;
    }
    for (idx, &was_selected) in is_selected.iter().enumerate() {
        let name = &suite.tests()[idx].name;
        if was_selected || !cache.has_reach(name) {
            let syms = suite.reached_symbols_for(idx);
            let ins = suite.reached_inputs_for(idx);
            cache.record_reach_sorted(name, syms, ins);
        }
    }
    cache.retain_tests(suite.tests());
    let passed = outcomes.iter().filter(|outcome| outcome.passed).count();
    let failed = outcomes.len() - passed;
    Ok(TestReport {
        total: matching,
        selected: selected.len(),
        skipped,
        passed,
        failed,
        hash_us,
        load_us,
        run_us,
        total_us: started.elapsed().as_secs_f64() * 1e6,
        outcomes,
    })
}

fn decode_ir(bytes: &[u8]) -> Result<Module, String> {
    if let Ok(module) = decode_module(bytes) {
        return Ok(module);
    }
    let text = std::str::from_utf8(bytes).map_err(|e| format!("IR decode failed: {e}"))?;
    parse_module(text).map_err(|e| format!("IR parse failed: {e}"))
}

fn run_ir_input(bytes: &[u8], cache: &mut HashCache, options: &TestOptions, started: Instant) -> Result<TestReport, String> {
    let module = decode_ir(bytes)?;
    let hash_started = Instant::now();
    let suite = IrTestSuite::discover(&module);
    let hash_us = hash_started.elapsed().as_secs_f64() * 1e6;
    let (selected, matching, skipped) = select_tests(suite.tests(), cache, options, None);
    if selected.is_empty() {
        cache.retain_tests(suite.tests());
        return Ok(TestReport {
            total: matching,
            selected: 0,
            skipped,
            passed: 0,
            failed: 0,
            hash_us,
            load_us: 0.0,
            run_us: 0.0,
            total_us: started.elapsed().as_secs_f64() * 1e6,
            outcomes: Vec::new(),
        });
    }
    let load_started = Instant::now();
    let engine = Engine::new(module).map_err(|err| format!("JIT engine init failed: {err}"))?;
    let load_us = load_started.elapsed().as_secs_f64() * 1e6;
    let run_started = Instant::now();
    let mut outcomes = Vec::with_capacity(selected.len());
    for &idx in &selected {
        let outcome = suite.run(&engine, idx);
        cache.record(&suite.tests()[idx], outcome.passed);
        outcomes.push(outcome);
    }
    let run_us = run_started.elapsed().as_secs_f64() * 1e6;
    cache.retain_tests(suite.tests());
    let passed = outcomes.iter().filter(|outcome| outcome.passed).count();
    let failed = outcomes.len() - passed;
    Ok(TestReport {
        total: matching,
        selected: selected.len(),
        skipped,
        passed,
        failed,
        hash_us,
        load_us,
        run_us,
        total_us: started.elapsed().as_secs_f64() * 1e6,
        outcomes,
    })
}

fn run_entry_harness(inputs: &[(&str, &[u8])], shared_libs: &[PathBuf], entry: &str, filter: Option<&str>) -> Result<(), String> {
    let mut objects: Vec<&[u8]> = Vec::new();
    let mut archives: Vec<&[u8]> = Vec::new();
    for &(label, bytes) in inputs {
        if is_archive(bytes) {
            archives.push(bytes);
        } else if is_relocatable_object(bytes) {
            objects.push(bytes);
        } else {
            return Err(format!("input {label} is neither an ELF object nor an archive"));
        }
    }
    let lib_refs: Vec<&Path> = shared_libs.iter().map(PathBuf::as_path).collect();
    let module = ElfModule::load_with_libs(&objects, &archives, &lib_refs, &[entry], &BTreeMap::new())
        .map_err(|err| format!("ELF harness load failed: {err}"))?;
    let mut argv: Vec<&str> = vec!["nanorust-jit-test"];
    if let Some(f) = filter {
        argv.push(f);
    }
    let code = module
        .call_main(entry, &argv)
        .map_err(|err| format!("ELF harness entry {entry} failed: {err}"))?;
    if code != 0 {
        return Err(format!("test harness {entry} exited with code {code}"));
    }
    Ok(())
}

pub fn cmd_test(args: &[String]) -> Result<(), String> {
    let started = Instant::now();
    let mut input_paths: Vec<PathBuf> = Vec::new();
    let mut cache_path: Option<PathBuf> = None;
    let mut options = TestOptions::default();
    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--filter" => {
                i += 1;
                let value = args.get(i).ok_or("--filter requires a substring")?;
                options.filter = Some(value.clone());
            }
            "--cache" => {
                i += 1;
                let value = args.get(i).ok_or("--cache requires a path")?;
                cache_path = Some(PathBuf::from(value));
            }
            "--lib" => {
                i += 1;
                let value = args.get(i).ok_or("--lib requires a shared library path")?;
                options.shared_libs.push(PathBuf::from(value));
            }
            "--changed" => {
                i += 1;
                let value = args.get(i).ok_or("--changed requires an input path")?;
                options.changed_inputs.insert(value.clone());
            }
            "--changed-symbol" => {
                i += 1;
                let value = args.get(i).ok_or("--changed-symbol requires a symbol name")?;
                options.changed_symbols.insert(value.clone());
            }
            "--entry" => {
                i += 1;
                let value = args.get(i).ok_or("--entry requires a symbol name")?;
                options.entry = Some(value.clone());
            }
            "--all" => options.run_all = true,
            "--list" => options.list_only = true,
            "--json" => options.json = true,
            "--quiet" | "-q" => options.quiet = true,
            other if other.starts_with('-') => return Err(format!("unknown option: {other}")),
            path => {
                let p = PathBuf::from(path);
                if is_shared_lib_path(&p) {
                    options.shared_libs.push(p);
                } else {
                    input_paths.push(p);
                }
            }
        }
        i += 1;
    }
    if input_paths.is_empty() {
        return Err(
            "usage: nanorust-jit test <file.o|file.rlib|file.a|file.so|file.nr> [--lib <file.so>] [--filter <substr>] [--cache <file>] [--changed <file>] [--changed-symbol <sym>] [--entry <fn>] [--all] [--list] [--json] [--quiet]"
                .to_string(),
        );
    }
    let mut all_stamp_paths = input_paths.clone();
    all_stamp_paths.extend(options.shared_libs.iter().cloned());
    let stamps = collect_input_stamps(&all_stamp_paths);
    if !options.run_all
        && !options.list_only
        && options.entry.is_none()
        && options.changed_inputs.is_empty()
        && options.changed_symbols.is_empty()
        && let Some(path) = cache_path.as_deref()
        && let Some((matching, _)) = HashCache::check_unchanged_file(path, &stamps, options.filter.as_deref())
    {
        let report = TestReport {
            total: matching,
            selected: 0,
            skipped: matching,
            passed: 0,
            failed: 0,
            hash_us: 0.0,
            load_us: 0.0,
            run_us: 0.0,
            total_us: started.elapsed().as_secs_f64() * 1e6,
            outcomes: Vec::new(),
        };
        if options.json {
            println!("{}", report.summary_json());
        } else {
            println!("{}", report.summary());
        }
        return Ok(());
    }
    let mut cache = cache_path.as_deref().map(HashCache::load).unwrap_or_default();
    if !options.run_all
        && !options.list_only
        && options.entry.is_none()
        && options.changed_inputs.is_empty()
        && options.changed_symbols.is_empty()
        && cache_path.is_some()
        && cache.inputs_unchanged(&stamps)
        && let Some((matching, _)) = cache.all_matching_passed(options.filter.as_deref())
    {
        let report = TestReport {
            total: matching,
            selected: 0,
            skipped: matching,
            passed: 0,
            failed: 0,
            hash_us: 0.0,
            load_us: 0.0,
            run_us: 0.0,
            total_us: started.elapsed().as_secs_f64() * 1e6,
            outcomes: Vec::new(),
        };
        if options.json {
            println!("{}", report.summary_json());
        } else {
            println!("{}", report.summary());
        }
        return Ok(());
    }
    let mut mapped = Vec::with_capacity(input_paths.len());
    for path in &input_paths {
        let file = MappedFile::open(path).map_err(|err| format!("read {}: {err}", path.display()))?;
        mapped.push((path.to_string_lossy().into_owned(), file));
    }
    let inputs: Vec<(&str, &[u8])> = mapped.iter().map(|(label, file)| (label.as_str(), file.as_bytes())).collect();
    if let Some(entry) = options.entry.as_deref() {
        return run_entry_harness(&inputs, &options.shared_libs, entry, options.filter.as_deref());
    }
    let report = run_labeled_slices(&inputs, &mut cache, &options)?;
    if let Some(path) = cache_path.as_deref()
        && !options.list_only
    {
        cache.set_inputs(stamps);
        cache.store(path).map_err(|err| format!("write cache {}: {err}", path.display()))?;
    }
    if options.list_only {
        for outcome in &report.outcomes {
            println!("{} {}", outcome.detail, outcome.name);
        }
    } else if !options.quiet {
        for outcome in &report.outcomes {
            let status = if outcome.passed { "ok" } else { "FAILED" };
            println!(
                "test {} ... {} ({:.1} us): {}",
                outcome.name, status, outcome.micros, outcome.detail
            );
        }
    }
    if options.json {
        println!("{}", report.summary_json());
    } else {
        println!("{}", report.summary());
    }
    if report.failed > 0 {
        return Err(format!("{} of {} tests failed", report.failed, report.selected));
    }
    Ok(())
}
