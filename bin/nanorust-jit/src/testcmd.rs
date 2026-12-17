use std::collections::{BTreeMap, BTreeSet};
use std::fs::{self, File};
use std::io::Read;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::{Instant, UNIX_EPOCH};

use nanorust_ir::{Module, decode_module, parse_module};
use nanorust_jit::archive::is_archive;
use nanorust_jit::index_cache::{DepSource, PersistentDepIndex};
use nanorust_jit::testing::{ElfTestSuite, HashCache, IrTestSuite, TestCase, TestOutcome};
use nanorust_jit::{ElfModule, Engine, MappedFile, is_relocatable_object, is_shared_object};

#[derive(Clone, Debug, Default)]
pub struct TestOptions {
    pub filter: Option<String>,
    pub exact: bool,
    pub run_all: bool,
    pub ignored_only: bool,
    pub include_ignored: bool,
    pub cargo_format: bool,
    pub test_threads: Option<usize>,
    pub index_cache: Option<PathBuf>,
    pub auto_sysroot: bool,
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
    pub ignored: usize,
    pub filtered_out: usize,
    pub passed: usize,
    pub failed: usize,
    pub index_hit: bool,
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

    pub fn summary_cargo(&self) -> String {
        let verdict = if self.failed == 0 { "ok" } else { "FAILED" };
        let secs = self.total_us / 1e6;
        format!(
            "test result: {verdict}. {} passed; {} failed; {} ignored; 0 measured; {} filtered out; finished in {:.2}s",
            self.passed + self.skipped,
            self.failed,
            self.ignored,
            self.filtered_out,
            secs
        )
    }

    pub fn summary_json(&self) -> String {
        format!(
            r#"{{"total":{},"selected":{},"skipped":{},"ignored":{},"filtered_out":{},"passed":{},"failed":{},"index_hit":{},"hash_us":{:.1},"load_us":{:.1},"run_us":{:.1},"total_us":{:.1}}}"#,
            self.total,
            self.selected,
            self.skipped,
            self.ignored,
            self.filtered_out,
            self.passed,
            self.failed,
            self.index_hit,
            self.hash_us,
            self.load_us,
            self.run_us,
            self.total_us
        )
    }
}

fn matches_filter(name: &str, options: &TestOptions) -> bool {
    match options.filter.as_deref() {
        None => true,
        Some(f) if options.exact => name == f,
        Some(f) => name.contains(f),
    }
}

struct Selection {
    selected: Vec<usize>,
    ignored_indices: Vec<usize>,
    matching: usize,
    skipped: usize,
    filtered_out: usize,
}

fn select_tests(cases: &[TestCase], cache: &HashCache, options: &TestOptions, hint_affected: Option<&BTreeSet<String>>) -> Selection {
    let mut selected = Vec::new();
    let mut ignored_indices = Vec::new();
    let mut matching = 0usize;
    let mut filtered_out = 0usize;
    for (idx, case) in cases.iter().enumerate() {
        if !matches_filter(&case.name, options) {
            filtered_out += 1;
            continue;
        }
        if options.ignored_only {
            if !case.ignored {
                filtered_out += 1;
                continue;
            }
        } else if case.ignored && !options.include_ignored {
            matching += 1;
            ignored_indices.push(idx);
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
    let runnable = matching - ignored_indices.len();
    let skipped = runnable - selected.len();
    Selection {
        selected,
        ignored_indices,
        matching,
        skipped,
        filtered_out,
    }
}

fn is_shared_lib_path(path: &Path) -> bool {
    if path.is_dir() {
        return false;
    }
    if let Some(name) = path.file_name().and_then(|n| n.to_str()) {
        if name.ends_with(".so") || name.contains(".so.") {
            return true;
        }
        if name.ends_with(".o") || name.ends_with(".rlib") || name.ends_with(".a") || name.ends_with(".nir") || name.ends_with(".nirb") {
            return false;
        }
    }
    let mut header = [0u8; 20];
    if let Ok(mut file) = File::open(path)
        && file.read_exact(&mut header).is_ok()
    {
        return is_shared_object(&header);
    }
    false
}

pub fn expand_input_paths(raw: &[PathBuf]) -> Result<(Vec<PathBuf>, Vec<PathBuf>), String> {
    let mut inputs = Vec::new();
    let mut libs = Vec::new();
    for path in raw {
        if path.is_dir() {
            collect_dir_inputs(path, &mut inputs, &mut libs)?;
        } else if is_shared_lib_path(path) {
            libs.push(path.clone());
        } else {
            inputs.push(path.clone());
        }
    }
    inputs.sort();
    inputs.dedup();
    libs.sort();
    libs.dedup();
    Ok((inputs, libs))
}

fn collect_dir_inputs(dir: &Path, inputs: &mut Vec<PathBuf>, libs: &mut Vec<PathBuf>) -> Result<(), String> {
    let mut entries: Vec<PathBuf> = fs::read_dir(dir)
        .map_err(|e| format!("read dir {}: {e}", dir.display()))?
        .filter_map(|res| res.ok().map(|e| e.path()))
        .collect();
    entries.sort();
    for entry in entries {
        if entry.is_dir() {
            collect_dir_inputs(&entry, inputs, libs)?;
            continue;
        }
        let Some(name) = entry.file_name().and_then(|n| n.to_str()) else {
            continue;
        };
        if name.ends_with(".o") || name.ends_with(".rlib") || name.ends_with(".a") {
            inputs.push(entry);
        } else if (name.ends_with(".so") || name.contains(".so.")) && !name.ends_with(".d") {
            libs.push(entry);
        }
    }
    Ok(())
}

pub fn auto_discover_sysroot_libs() -> Vec<PathBuf> {
    let mut out = Vec::new();
    if std::env::var_os("PATH").as_deref() == Some(std::ffi::OsStr::new("/nonexistent")) {
        return out;
    }
    let libdir = Command::new("rustc")
        .args(["--print", "target-libdir"])
        .output()
        .ok()
        .filter(|o| o.status.success())
        .map(|o| PathBuf::from(String::from_utf8_lossy(&o.stdout).trim().to_string()));
    let Some(dir) = libdir else {
        return out;
    };
    let Ok(entries) = fs::read_dir(&dir) else {
        return out;
    };
    let mut candidates: Vec<PathBuf> = entries
        .filter_map(|r| r.ok().map(|e| e.path()))
        .filter(|p| {
            p.file_name()
                .and_then(|n| n.to_str())
                .is_some_and(|n| n.starts_with("libstd-") && n.ends_with(".so"))
        })
        .collect();
    candidates.sort();
    if let Some(first) = candidates.into_iter().next() {
        out.push(first);
    }
    out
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
    run_labeled_slices_with_index(inputs, None, cache, options)
}

fn run_labeled_slices_with_index(
    inputs: &[(&str, &[u8])],
    dep_index: Option<&PersistentDepIndex>,
    cache: &mut HashCache,
    options: &TestOptions,
) -> Result<TestReport, String> {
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
    let suite = ElfTestSuite::build_with_dep_index(&objects, &archives, dep_index, &options.shared_libs)
        .map_err(|err| format!("ELF test discovery failed: {err}"))?;
    let hash_us = hash_started.elapsed().as_secs_f64() * 1e6;
    let index_hit = dep_index.is_some_and(|idx| idx.stats().cache_hit);
    if options.list_only {
        let mut outcomes = Vec::new();
        for case in suite.tests() {
            if !matches_filter(&case.name, options) {
                continue;
            }
            outcomes.push(TestOutcome {
                name: case.name.clone(),
                passed: true,
                ignored: case.ignored,
                detail: case.reach.hex(),
                micros: 0.0,
            });
        }
        return Ok(TestReport {
            total: outcomes.len(),
            selected: 0,
            skipped: 0,
            ignored: outcomes.iter().filter(|o| o.ignored).count(),
            filtered_out: suite.tests().len().saturating_sub(outcomes.len()),
            passed: 0,
            failed: 0,
            index_hit,
            hash_us,
            load_us: 0.0,
            run_us: 0.0,
            total_us: started.elapsed().as_secs_f64() * 1e6,
            outcomes,
        });
    }
    let sel = select_tests(suite.tests(), cache, options, hint_affected.as_ref());
    let mut load_us = 0.0;
    let mut run_us = 0.0;
    let mut outcomes = Vec::with_capacity(sel.selected.len() + sel.ignored_indices.len());
    if !sel.selected.is_empty() {
        let load_started = Instant::now();
        let module = suite
            .load(&sel.selected, &BTreeMap::new())
            .map_err(|err| format!("ELF test load failed: {err}"))?;
        load_us = load_started.elapsed().as_secs_f64() * 1e6;
        let run_started = Instant::now();
        let threads = options
            .test_threads
            .unwrap_or_else(|| std::thread::available_parallelism().map(usize::from).unwrap_or(1).min(8));
        let ran = suite.run_parallel(&module, &sel.selected, threads);
        run_us = run_started.elapsed().as_secs_f64() * 1e6;
        for (&idx, outcome) in sel.selected.iter().zip(ran) {
            let case = &suite.tests()[idx];
            cache.record(case, outcome.passed);
            if !cache.has_reach(&case.name) {
                cache.record_reach_sorted(&case.name, suite.reached_symbols_for(idx), suite.reached_inputs_for(idx));
            }
            outcomes.push(outcome);
        }
    }
    for &idx in &sel.ignored_indices {
        let case = &suite.tests()[idx];
        let detail = case.ignore_message.clone().unwrap_or_else(|| "ignored".to_string());
        outcomes.push(TestOutcome {
            name: case.name.clone(),
            passed: true,
            ignored: true,
            detail,
            micros: 0.0,
        });
    }
    outcomes.sort_by(|a, b| a.name.cmp(&b.name));
    cache.retain_tests(suite.tests());
    let passed = outcomes.iter().filter(|o| o.passed && !o.ignored).count();
    let failed = outcomes.iter().filter(|o| !o.passed && !o.ignored).count();
    Ok(TestReport {
        total: sel.matching,
        selected: sel.selected.len(),
        skipped: sel.skipped,
        ignored: sel.ignored_indices.len(),
        filtered_out: sel.filtered_out,
        passed,
        failed,
        index_hit,
        hash_us,
        load_us,
        run_us,
        total_us: started.elapsed().as_secs_f64() * 1e6,
        outcomes,
    })
}

fn load_ir_bytes(bytes: &[u8]) -> Result<Module, String> {
    if bytes.starts_with(b"NRIRBIN1") {
        return decode_module(bytes).map_err(|err| format!("invalid binary IR: {err:?}"));
    }
    let text = std::str::from_utf8(bytes).map_err(|err| format!("IR input is not valid UTF-8: {err}"))?;
    parse_module(text).map_err(|err| format!("IR parse error: {err}"))
}

fn run_ir_input(bytes: &[u8], cache: &mut HashCache, options: &TestOptions, started: Instant) -> Result<TestReport, String> {
    let module = load_ir_bytes(bytes)?;
    let hash_started = Instant::now();
    let suite = IrTestSuite::discover(&module);
    let hash_us = hash_started.elapsed().as_secs_f64() * 1e6;
    if options.list_only {
        let mut outcomes = Vec::new();
        for case in suite.tests() {
            if !matches_filter(&case.name, options) {
                continue;
            }
            outcomes.push(TestOutcome {
                name: case.name.clone(),
                passed: true,
                ignored: case.ignored,
                detail: case.reach.hex(),
                micros: 0.0,
            });
        }
        return Ok(TestReport {
            total: outcomes.len(),
            selected: 0,
            skipped: 0,
            ignored: 0,
            filtered_out: suite.tests().len().saturating_sub(outcomes.len()),
            passed: 0,
            failed: 0,
            index_hit: false,
            hash_us,
            load_us: 0.0,
            run_us: 0.0,
            total_us: started.elapsed().as_secs_f64() * 1e6,
            outcomes,
        });
    }
    let sel = select_tests(suite.tests(), cache, options, None);
    if sel.selected.is_empty() {
        cache.retain_tests(suite.tests());
        return Ok(TestReport {
            total: sel.matching,
            selected: 0,
            skipped: sel.skipped,
            ignored: 0,
            filtered_out: sel.filtered_out,
            passed: 0,
            failed: 0,
            index_hit: false,
            hash_us,
            load_us: 0.0,
            run_us: 0.0,
            total_us: started.elapsed().as_secs_f64() * 1e6,
            outcomes: Vec::new(),
        });
    }
    let load_started = Instant::now();
    let engine = Engine::new(module).map_err(|err| format!("JIT engine failed: {err}"))?;
    let load_us = load_started.elapsed().as_secs_f64() * 1e6;
    let run_started = Instant::now();
    let mut outcomes = Vec::with_capacity(sel.selected.len());
    for &idx in &sel.selected {
        let outcome = suite.run(&engine, idx);
        cache.record(&suite.tests()[idx], outcome.passed);
        outcomes.push(outcome);
    }
    let run_us = run_started.elapsed().as_secs_f64() * 1e6;
    cache.retain_tests(suite.tests());
    let passed = outcomes.iter().filter(|outcome| outcome.passed).count();
    let failed = outcomes.len() - passed;
    Ok(TestReport {
        total: sel.matching,
        selected: sel.selected.len(),
        skipped: sel.skipped,
        ignored: 0,
        filtered_out: sel.filtered_out,
        passed,
        failed,
        index_hit: false,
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

pub fn cmd_run_tests(args: &[String]) -> Result<(), String> {
    cmd_test_inner(args, true)
}

pub fn cmd_test(args: &[String]) -> Result<(), String> {
    cmd_test_inner(args, false)
}

fn cmd_test_inner(args: &[String], cargo_mode: bool) -> Result<(), String> {
    let started = Instant::now();
    let mut raw_paths: Vec<PathBuf> = Vec::new();
    let mut cache_path: Option<PathBuf> = None;
    let mut options = TestOptions {
        cargo_format: cargo_mode,
        auto_sysroot: cargo_mode,
        ..TestOptions::default()
    };
    let mut strict = false;
    let mut positional_after_sep = false;
    let mut i = 0;
    while i < args.len() {
        let arg = args[i].as_str();
        if positional_after_sep {
            if options.filter.is_none() {
                options.filter = Some(arg.to_string());
            }
            i += 1;
            continue;
        }
        match arg {
            "--" => {
                positional_after_sep = true;
            }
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
            "--index-cache" => {
                i += 1;
                let value = args.get(i).ok_or("--index-cache requires a path")?;
                options.index_cache = Some(PathBuf::from(value));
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
            "--test-threads" | "-j" => {
                i += 1;
                let value = args.get(i).ok_or("--test-threads requires a number")?;
                let n = value
                    .parse::<usize>()
                    .map_err(|_| format!("invalid --test-threads value: {value}"))?;
                options.test_threads = Some(n.max(1));
            }
            "--format" => {
                i += 1;
                let value = args.get(i).ok_or("--format requires cargo or compact")?;
                match value.as_str() {
                    "cargo" | "pretty" => options.cargo_format = true,
                    "compact" | "terse" => options.cargo_format = false,
                    other => return Err(format!("unknown --format value: {other}")),
                }
            }
            "--sysroot" => options.auto_sysroot = true,
            "--no-sysroot" => options.auto_sysroot = false,
            "--strict" => strict = true,
            "--all" => options.run_all = true,
            "--exact" => options.exact = true,
            "--ignored" => options.ignored_only = true,
            "--include-ignored" => options.include_ignored = true,
            "--nocapture" | "--show-output" => {}
            "--list" => options.list_only = true,
            "--json" => options.json = true,
            "--quiet" | "-q" => options.quiet = true,
            other if other.starts_with("--test-threads=") => {
                let v = &other["--test-threads=".len()..];
                let n = v.parse::<usize>().map_err(|_| format!("invalid --test-threads value: {v}"))?;
                options.test_threads = Some(n.max(1));
            }
            other if other.starts_with('-') => return Err(format!("unknown option: {other}")),
            item => {
                let p = PathBuf::from(item);
                if p.exists() {
                    raw_paths.push(p);
                } else if cargo_mode && !raw_paths.is_empty() && options.filter.is_none() {
                    options.filter = Some(item.to_string());
                } else {
                    raw_paths.push(p);
                }
            }
        }
        i += 1;
    }
    if strict {
        nanorust_jit::set_strict_mode(true);
    }
    if raw_paths.is_empty() {
        return Err(
            "usage: nanorust-jit run-tests <path|dir>... [filter] [--lib <file.so>] [--cache <file>] [--index-cache <file>] [--test-threads <n>] [--all] [--ignored] [--include-ignored] [--exact] [--strict] [--list] [--json] [--quiet]"
                .to_string(),
        );
    }
    let (input_paths, dir_libs) = expand_input_paths(&raw_paths)?;
    for lib in dir_libs {
        if !options.shared_libs.contains(&lib) {
            options.shared_libs.push(lib);
        }
    }
    if options.auto_sysroot && !options.shared_libs.iter().any(|p| p.to_string_lossy().contains("libstd")) {
        for lib in auto_discover_sysroot_libs() {
            if !options.shared_libs.contains(&lib) {
                options.shared_libs.push(lib);
            }
        }
    }
    if input_paths.is_empty() {
        return Err("no ELF objects or archives found in input paths".to_string());
    }
    let mut all_stamp_paths = input_paths.clone();
    all_stamp_paths.extend(options.shared_libs.iter().cloned());
    let stamps = collect_input_stamps(&all_stamp_paths);
    if !options.run_all
        && !options.list_only
        && !options.ignored_only
        && !options.include_ignored
        && !options.exact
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
            ignored: 0,
            filtered_out: 0,
            passed: 0,
            failed: 0,
            index_hit: true,
            hash_us: 0.0,
            load_us: 0.0,
            run_us: 0.0,
            total_us: started.elapsed().as_secs_f64() * 1e6,
            outcomes: Vec::new(),
        };
        emit_report(&report, &options);
        return Ok(());
    }
    let need_reach = !options.changed_inputs.is_empty() || !options.changed_symbols.is_empty();
    let mut cache = cache_path
        .as_deref()
        .map(|p| HashCache::load_for_run(p, need_reach))
        .unwrap_or_default();
    if !options.run_all
        && !options.list_only
        && !options.ignored_only
        && !options.include_ignored
        && !options.exact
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
            ignored: 0,
            filtered_out: 0,
            passed: 0,
            failed: 0,
            index_hit: true,
            hash_us: 0.0,
            load_us: 0.0,
            run_us: 0.0,
            total_us: started.elapsed().as_secs_f64() * 1e6,
            outcomes: Vec::new(),
        };
        emit_report(&report, &options);
        return Ok(());
    }
    let mut mapped = Vec::with_capacity(input_paths.len());
    for path in &input_paths {
        let file = MappedFile::open(path).map_err(|err| format!("read {}: {err}", path.display()))?;
        mapped.push((path.clone(), path.to_string_lossy().into_owned(), file));
    }
    let inputs: Vec<(&str, &[u8])> = mapped.iter().map(|(_, label, file)| (label.as_str(), file.as_bytes())).collect();
    if let Some(entry) = options.entry.as_deref() {
        return run_entry_harness(&inputs, &options.shared_libs, entry, options.filter.as_deref());
    }
    let effective_index_path = options.index_cache.clone().or_else(|| {
        cache_path.as_ref().map(|p| {
            let mut s = p.as_os_str().to_os_string();
            s.push(".idx");
            PathBuf::from(s)
        })
    });
    let dep_index = if let Some(idx_path) = effective_index_path.as_deref() {
        let dep_sources: Vec<DepSource<'_>> = mapped
            .iter()
            .filter(|(_, _, file)| is_archive(file.as_bytes()))
            .map(|(path, _, file)| DepSource {
                path: path.as_path(),
                bytes: file.as_bytes(),
            })
            .collect();
        if !dep_sources.is_empty() {
            Some(PersistentDepIndex::open_or_build(idx_path, &dep_sources).map_err(|err| format!("dep index failed: {err}"))?)
        } else {
            None
        }
    } else {
        None
    };
    let report = run_labeled_slices_with_index(&inputs, dep_index.as_ref(), &mut cache, &options)?;
    if let Some(path) = cache_path.as_deref()
        && !options.list_only
        && !options.ignored_only
    {
        cache.set_inputs(stamps);
        cache.store(path).map_err(|err| format!("write cache {}: {err}", path.display()))?;
    }
    emit_report(&report, &options);
    if report.failed > 0 {
        return Err(format!("{} of {} tests failed", report.failed, report.selected));
    }
    Ok(())
}

fn emit_report(report: &TestReport, options: &TestOptions) {
    if options.list_only {
        if options.cargo_format {
            for outcome in &report.outcomes {
                println!("{}: test", outcome.name);
            }
            println!(
                "
{} tests, 0 benchmarks",
                report.outcomes.len()
            );
        } else {
            for outcome in &report.outcomes {
                println!("{} {}", outcome.detail, outcome.name);
            }
        }
        return;
    }
    if options.json {
        println!("{}", report.summary_json());
        return;
    }
    if options.cargo_format {
        let noun = if report.total == 1 { "test" } else { "tests" };
        println!(
            "
running {} {noun}",
            report.total
        );
        if !options.quiet {
            for outcome in &report.outcomes {
                if outcome.ignored {
                    println!("test {} ... ignored", outcome.name);
                } else if outcome.passed {
                    println!("test {} ... ok", outcome.name);
                } else {
                    println!("test {} ... FAILED", outcome.name);
                }
            }
            if report.skipped > 0 {
                println!("({} unchanged tests skipped via content-addressed pass cache)", report.skipped);
            }
        }
        if report.failed > 0 {
            println!(
                "
failures:
"
            );
            for outcome in &report.outcomes {
                if !outcome.passed && !outcome.ignored {
                    println!(
                        "---- {} ----
{}
",
                        outcome.name, outcome.detail
                    );
                }
            }
            println!("failures:");
            for outcome in &report.outcomes {
                if !outcome.passed && !outcome.ignored {
                    println!("    {}", outcome.name);
                }
            }
        }
        println!(
            "
{}
",
            report.summary_cargo()
        );
    } else {
        if !options.quiet {
            for outcome in &report.outcomes {
                let status = if outcome.ignored {
                    "ignored"
                } else if outcome.passed {
                    "ok"
                } else {
                    "FAILED"
                };
                println!(
                    "test {} ... {} ({:.1} us): {}",
                    outcome.name, status, outcome.micros, outcome.detail
                );
            }
        }
        println!("{}", report.summary());
    }
}
