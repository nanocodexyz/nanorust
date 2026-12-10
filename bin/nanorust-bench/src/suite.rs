use crate::Fallible;
use crate::Options;
use crate::checkout;
use crate::compiler::{self, Compiler, Dirs, Profile, Verb};
use crate::corpus::Repo;
use crate::criterion;
use crate::measure;
use crate::report::{self, RUNTIME_TARGET_DENOMINATOR, RUNTIME_TARGET_NUMERATOR, RuntimeRow};
use crate::timing;
use std::collections::{BTreeMap, BTreeSet};
use std::path::Path;

pub const REGRESSIONS_LISTED_MAX: usize = 40;
pub const FALLBACK_LINE_CHARS_MAX: usize = 240;

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub enum Outcome {
    Ok,
    Failed,
    Ignored,
}

#[derive(Default)]
pub struct Report {
    pub tests: BTreeMap<String, Outcome>,
    pub binaries: u64,
    pub compile_errors: u64,
    pub fallbacks: BTreeSet<String>,
    pub crashed_binaries: BTreeSet<String>,
}

fn strip_hash(text: &str) -> &str {
    match text.rsplit_once('-') {
        Some((stem, hash)) if hash.len() == 16 && hash.bytes().all(|byte| byte.is_ascii_hexdigit()) => stem,
        _ => text,
    }
}

fn binary_name(line: &str) -> Option<String> {
    let trimmed = line.trim();
    if let Some(rest) = trimmed.strip_prefix("Running ") {
        let inside = rest.rsplit_once('(').map(|(_, path)| path.trim_end_matches(')')).unwrap_or(rest);
        let file = inside.rsplit('/').next().unwrap_or(inside);
        let source = rest.split_once(" (").map(|(source, _)| source).unwrap_or("");
        return Some(format!("{}:{}", strip_hash(file), source));
    }
    trimmed.strip_prefix("Doc-tests ").map(|name| format!("doctest:{name}"))
}

pub fn parse(text: &str, marker: Option<&str>) -> Report {
    let mut report = Report::default();
    let mut binary = String::from("unknown");
    let mut seen_result = true;
    for line in text.lines() {
        if let Some(name) = binary_name(line) {
            if !seen_result {
                report.crashed_binaries.insert(binary.clone());
            }
            binary = name;
            report.binaries += 1;
            seen_result = false;
            continue;
        }
        if line.starts_with("test result: ") {
            seen_result = true;
            continue;
        }
        if line.starts_with("error: could not compile") {
            report.compile_errors += 1;
        }
        if let Some(marker) = marker
            && let Some(at) = line.find(marker)
        {
            report.fallbacks.insert(line[at..].chars().take(FALLBACK_LINE_CHARS_MAX).collect());
        }
        let Some(rest) = line.strip_prefix("test ") else { continue };
        let Some((name, status)) = rest.rsplit_once(" ... ") else {
            continue;
        };
        let outcome = match status.trim() {
            "ok" => Outcome::Ok,
            "FAILED" => Outcome::Failed,
            status if status.starts_with("ignored") => Outcome::Ignored,
            _ => continue,
        };
        report.tests.insert(format!("{binary}::{name}"), outcome);
    }
    if !seen_result {
        report.crashed_binaries.insert(binary);
    }
    report
}

fn count(report: &Report, outcome: Outcome) -> usize {
    report.tests.values().filter(|&&value| value == outcome).count()
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub struct Ran {
    pub exit: measure::Exit,
    pub bytes: u64,
    pub hash: u64,
}

pub const FNV_OFFSET: u64 = 0xcbf2_9ce4_8422_2325;
pub const FNV_PRIME: u64 = 0x0000_0100_0000_01b3;
pub const LLVM_RUN_ATTEMPTS: u64 = 2;

pub const DURATION_UNITS: [&str; 6] = ["ns", "us", "µs", "ms", "s", "m"];
pub const DURATION_MASK: &str = "<duration>";

fn duration_end(text: &str, start: usize) -> Option<usize> {
    let bytes = text.as_bytes();
    let mut end = start;
    while end < bytes.len() && (bytes[end].is_ascii_digit() || bytes[end] == b'.') {
        end += 1;
    }
    if end == start || !bytes[start].is_ascii_digit() {
        return None;
    }
    let rest = &text[end..];
    let unit = DURATION_UNITS
        .iter()
        .filter(|unit| rest.starts_with(**unit))
        .max_by_key(|unit| unit.len())?;
    let after = end + unit.len();
    let boundary = text[after..]
        .chars()
        .next()
        .is_none_or(|next| !next.is_alphanumeric() && next != '_');
    boundary.then_some(after)
}

pub fn mask_durations(text: &str) -> String {
    let bytes = text.as_bytes();
    let mut masked = String::with_capacity(text.len());
    let mut index = 0;
    while index < text.len() {
        let starts_number =
            bytes[index].is_ascii_digit() && (index == 0 || !(bytes[index - 1].is_ascii_alphanumeric() || bytes[index - 1] == b'_'));
        if starts_number && let Some(end) = duration_end(text, index) {
            masked.push_str(DURATION_MASK);
            index = end;
            continue;
        }
        let next = text[index..].chars().next().expect("index is on a char boundary");
        masked.push(next);
        index += next.len_utf8();
    }
    masked
}

fn fnv(bytes: &[u8]) -> u64 {
    bytes
        .iter()
        .fold(FNV_OFFSET, |hash, &byte| (hash ^ u64::from(byte)).wrapping_mul(FNV_PRIME))
}

struct Finished {
    sample: measure::Sample,
    report: Report,
    ran: Vec<Vec<Ran>>,
}

fn run_one(options: &Options, repo: &Repo, source: &Path, compiler: Compiler) -> Fallible<Finished> {
    let root = options.work.join("tests").join(&repo.name).join(compiler.name());
    crate::checkout::remove(&root)?;
    let target = root.join("target");
    let store = root.join("store");
    let cache = root.join("cache");
    let dirs = Dirs {
        source,
        target: &target,
        store: &store,
        cache: &cache,
        env: &repo.env,
    };
    let logs = options.work.join("logs").join(&repo.name);
    let command = compiler::command(&options.tools, compiler, Profile::Debug, Verb::Test, &dirs, &repo.test);
    let log = logs.join(format!("{}-test.log", compiler.name()));
    let sample = measure::run(command, &log, options.timeout)?;
    let text = std::fs::read(&log).map_err(|error| format!("log {}: {error}", log.display()))?;
    let report = parse(&String::from_utf8_lossy(&text), compiler.fallback_marker());
    let attempts = if compiler == Compiler::Llvm { LLVM_RUN_ATTEMPTS } else { 1 };
    let mut ran = Vec::new();
    for (index, spec) in repo.runs.iter().enumerate() {
        let mut tries = Vec::new();
        for attempt in 0..attempts {
            let command = compiler::command(&options.tools, compiler, Profile::Debug, Verb::Run, &dirs, spec);
            let log = logs.join(format!("{}-run{index}-{attempt}.log", compiler.name()));
            let out = logs.join(format!("{}-run{index}-{attempt}.out", compiler.name()));
            let sample = measure::run_split(command, &log, Some(&out), options.timeout)?;
            let bytes = std::fs::read(&out).map_err(|error| format!("stdout {}: {error}", out.display()))?;
            tries.push(Ran {
                exit: sample.exit,
                bytes: bytes.len() as u64,
                hash: fnv(mask_durations(&String::from_utf8_lossy(&bytes)).as_bytes()),
            });
        }
        ran.push(tries);
    }
    crate::checkout::remove(&root)?;
    Ok(Finished { sample, report, ran })
}

fn same(left: &Ran, right: &Ran) -> bool {
    left.exit == right.exit && left.hash == right.hash
}

fn yes(value: bool) -> &'static str {
    if value { "yes" } else { "no" }
}

pub fn run(options: &Options, repos: &[Repo]) -> Fallible<()> {
    let mut compilers = vec![Compiler::Llvm];
    for &compiler in &options.compilers {
        if compiler == Compiler::Llvm {
            continue;
        }
        match options.tools.available(compiler) {
            Ok(()) => compilers.push(compiler),
            Err(reason) => println!("skip compiler={} reason={reason:?}", compiler.name()),
        }
    }
    let mut lines = Vec::new();
    for repo in repos {
        let prepared = match timing::prepare(options, repo) {
            Ok(prepared) => prepared,
            Err(reason) => {
                lines.push(format!("skip repo={} reason={reason:?}", repo.name));
                continue;
            }
        };
        let mut baseline: Option<Report> = None;
        let mut llvm_ran: Vec<Vec<Ran>> = Vec::new();
        for &compiler in &compilers {
            let Finished { sample, report, ran } = run_one(options, repo, &prepared.checkout.source, compiler)?;
            for (index, tries) in ran.iter().enumerate() {
                let first = tries[0];
                let mut line = format!(
                    "run repo={} compiler={} spec={index} exit={} stdout_bytes={} stdout_fnv={:016x}",
                    repo.name,
                    compiler.name(),
                    first.exit.text(),
                    first.bytes,
                    first.hash
                );
                if compiler == Compiler::Llvm {
                    line.push_str(&format!(" llvm_repeatable={}", yes(tries.iter().all(|other| same(other, &first)))));
                } else if let Some(llvm) = llvm_ran.get(index) {
                    line.push_str(&format!(" same_as_llvm={}", yes(same(&llvm[0], &first))));
                }
                lines.push(line);
            }
            if compiler == Compiler::Llvm {
                llvm_ran = ran;
            }
            let mut regressions = Vec::new();
            let mut fixed = 0;
            if let Some(baseline) = &baseline {
                for (name, &outcome) in &baseline.tests {
                    let now = report.tests.get(name).copied();
                    if outcome == Outcome::Ok && now != Some(Outcome::Ok) {
                        let shown = match now {
                            Some(Outcome::Failed) => "failed",
                            Some(Outcome::Ignored) => "ignored",
                            Some(Outcome::Ok) => unreachable!("filtered above"),
                            None => "missing",
                        };
                        regressions.push(format!(
                            "regression repo={} compiler={} test={name} llvm=ok now={shown}",
                            repo.name,
                            compiler.name()
                        ));
                    }
                    if outcome == Outcome::Failed && now == Some(Outcome::Ok) {
                        fixed += 1;
                    }
                }
            }
            let line = format!(
                "test repo={} compiler={} exit={} wall_ms={} cpu_ms={} binaries={} crashed_binaries={} passed={} failed={} ignored={} compile_errors={} fallbacks={} regressions={} only_passing_here={fixed}",
                repo.name,
                compiler.name(),
                sample.exit.text(),
                sample.wall_us / 1000,
                sample.cpu_us / 1000,
                report.binaries,
                report.crashed_binaries.len(),
                count(&report, Outcome::Ok),
                count(&report, Outcome::Failed),
                count(&report, Outcome::Ignored),
                report.compile_errors,
                report.fallbacks.len(),
                regressions.len()
            );
            eprintln!("{line}");
            lines.push(line);
            for binary in &report.crashed_binaries {
                lines.push(format!("crashed repo={} compiler={} binary={binary}", repo.name, compiler.name()));
            }
            let total = regressions.len();
            lines.extend(regressions.into_iter().take(REGRESSIONS_LISTED_MAX));
            if total > REGRESSIONS_LISTED_MAX {
                lines.push(format!(
                    "regression repo={} compiler={} more={}",
                    repo.name,
                    compiler.name(),
                    total - REGRESSIONS_LISTED_MAX
                ));
            }
            for fallback in &report.fallbacks {
                lines.push(format!(
                    "fallback repo={} compiler={} line={fallback:?}",
                    repo.name,
                    compiler.name()
                ));
            }
            if compiler == Compiler::Llvm {
                baseline = Some(report);
            }
        }
    }
    for line in &lines {
        println!("{line}");
    }
    Ok(())
}

fn split_run_spec(spec: &[String]) -> (Vec<String>, Vec<String>, Option<String>) {
    let split = spec.iter().position(|arg| arg == "--").unwrap_or(spec.len());
    let cargo_args = spec[..split].to_vec();
    let bin_args = if split < spec.len() {
        spec[split + 1..].to_vec()
    } else {
        Vec::new()
    };
    let mut bin_name = None;
    let mut index = 0;
    while index < cargo_args.len() {
        if cargo_args[index] == "--bin" {
            bin_name = cargo_args.get(index + 1).cloned();
            break;
        }
        if let Some(name) = cargo_args[index].strip_prefix("--bin=") {
            bin_name = Some(name.to_string());
            break;
        }
        index += 1;
    }
    (cargo_args, bin_args, bin_name)
}

fn median_us(samples: &[u128]) -> u128 {
    assert!(!samples.is_empty());
    let mut sorted = samples.to_vec();
    sorted.sort_unstable();
    sorted[sorted.len() / 2]
}

fn run_binary_timed(
    binary: &Path,
    args: &[String],
    cwd: &Path,
    env: &[(String, String)],
    log_dir: &Path,
    runs: u64,
    timeout: std::time::Duration,
) -> Fallible<(u128, u128, u64)> {
    assert!(runs > 0);
    let stderr_log = log_dir.join("run.stderr");
    let stdout_log = log_dir.join("run.stdout");
    if runs > 1 {
        let mut warmup = std::process::Command::new(binary);
        warmup
            .args(args)
            .current_dir(cwd)
            .envs(env.iter().map(|(name, value)| (name, value)));
        let out = measure::run_split(warmup, &stderr_log, Some(&stdout_log), timeout)?;
        if out.exit != measure::Exit::Code(0) {
            return Err(format!("{} warmup exited {:?}", binary.display(), out.exit));
        }
    }
    let mut samples = Vec::with_capacity(runs as usize);
    let mut expected_hash: Option<u64> = None;
    for _ in 0..runs {
        let mut cmd = std::process::Command::new(binary);
        cmd.args(args).current_dir(cwd).envs(env.iter().map(|(name, value)| (name, value)));
        let out = measure::run_split(cmd, &stderr_log, Some(&stdout_log), timeout)?;
        if out.exit != measure::Exit::Code(0) {
            return Err(format!("{} exited {:?}", binary.display(), out.exit));
        }
        let stdout_bytes = std::fs::read(&stdout_log).map_err(|error| format!("{}: {error}", stdout_log.display()))?;
        let stdout_text = String::from_utf8_lossy(&stdout_bytes);
        let masked = mask_durations(&stdout_text);
        let hash = fnv(masked.as_bytes());
        if let Some(previous) = expected_hash {
            if hash != previous {
                return Err(format!(
                    "{} stdout hash drifted across runs ({previous:016x} vs {hash:016x})",
                    binary.display()
                ));
            }
        } else {
            expected_hash = Some(hash);
        }
        samples.push(u128::from(out.wall_us));
    }
    let median = median_us(&samples);
    let min = *samples.iter().min().expect("non-empty samples");
    Ok((median, min, expected_hash.expect("non-empty runs")))
}

pub fn run_runtime(options: &Options, repos: &[Repo]) -> Fallible<()> {
    let mut ordered_compilers = options.compilers.clone();
    if let Some(pos) = ordered_compilers.iter().position(|&c| c == Compiler::Llvm) {
        ordered_compilers.remove(pos);
        ordered_compilers.insert(0, Compiler::Llvm);
    }
    let mut rows = Vec::new();
    let mut bench_rows = Vec::new();
    let mut failures = 0usize;
    for repo in repos {
        if repo.runs.is_empty() && repo.benches.is_empty() {
            continue;
        }
        let checkout = match checkout::prepare(&options.work, repo, options.corpus_root.as_deref()) {
            Ok(checkout) => checkout,
            Err(error) => {
                println!("skip repo={} reason={error:?}", repo.name);
                continue;
            }
        };
        let locked = repo.build.iter().any(|arg| arg == "--locked");
        for &profile in &options.profiles {
            type BuiltBinary = Result<(std::path::PathBuf, std::path::PathBuf, u128), String>;
            let mut built: BTreeMap<(Compiler, String), BuiltBinary> = BTreeMap::new();
            for spec in &repo.runs {
                let (cargo_args, bin_args, parsed_bin) = split_run_spec(spec);
                let bin_name = parsed_bin.unwrap_or_else(|| repo.name.clone());
                let spec_label = if bin_args.is_empty() {
                    bin_name.clone()
                } else {
                    format!("{bin_name} {}", bin_args.join(" "))
                };
                let mut row = RuntimeRow {
                    repo: repo.name.clone(),
                    profile,
                    spec: spec_label.clone(),
                    llvm_us: None,
                    forge_us: None,
                    nanorust_us: None,
                    llvm_hash: None,
                    forge_hash: None,
                    nanorust_hash: None,
                };
                for &compiler in &ordered_compilers {
                    if let Err(reason) = options.tools.available(compiler) {
                        println!("skip repo={} compiler={} reason={reason:?}", repo.name, compiler.name());
                        continue;
                    }
                    let key = (compiler, bin_name.clone());
                    let build_result = built.entry(key).or_insert_with(|| {
                        let base = options
                            .work
                            .join("runtime")
                            .join(&repo.name)
                            .join(format!("{}-{}", compiler.name(), profile.name()));
                        let target = base.join("target");
                        let store = base.join("store");
                        let cache = base.join("cache");
                        for dir in [&target, &store, &cache] {
                            std::fs::create_dir_all(dir).map_err(|error| format!("{}: {error}", dir.display()))?;
                        }
                        let dirs = Dirs {
                            source: &checkout.source,
                            target: &target,
                            store: &store,
                            cache: &cache,
                            env: &repo.env,
                        };
                        let mut build_args = cargo_args.clone();
                        if locked && !build_args.iter().any(|arg| arg == "--locked") {
                            build_args.push("--locked".to_string());
                        }
                        let log = base.join("build.log");
                        let cmd = compiler::command(&options.tools, compiler, profile, Verb::Build, &dirs, &build_args);
                        let out = measure::run_split(cmd, &log, None, options.timeout)?;
                        if out.exit != measure::Exit::Code(0) {
                            let stderr = std::fs::read_to_string(&log).unwrap_or_default();
                            let tail: Vec<&str> = stderr.lines().rev().take(6).collect::<Vec<_>>().into_iter().rev().collect();
                            return Err(format!("build {:?}: {}", out.exit, tail.join(" | ")));
                        }
                        let profile_dir = match profile {
                            Profile::Debug => "debug",
                            Profile::Release => "release",
                        };
                        let binary = target.join(profile_dir).join(&bin_name);
                        if !binary.is_file() {
                            return Err(format!("binary missing at {}", binary.display()));
                        }
                        Ok((binary, base, u128::from(out.wall_us)))
                    });
                    let (binary, log_dir, build_us) = match build_result {
                        Ok((binary, log_dir, build_us)) => (binary.clone(), log_dir.clone(), *build_us),
                        Err(reason) => {
                            println!(
                                "runtime repo={} profile={} spec={:?} compiler={} status=build_failed reason={reason:?}",
                                repo.name,
                                profile.name(),
                                spec_label,
                                compiler.name(),
                            );
                            failures += 1;
                            continue;
                        }
                    };
                    let (med_us, min_us, hash) = match run_binary_timed(
                        &binary,
                        &bin_args,
                        &checkout.source,
                        &repo.env,
                        &log_dir,
                        options.runs,
                        options.timeout,
                    ) {
                        Ok(values) => values,
                        Err(reason) => {
                            println!(
                                "runtime repo={} profile={} spec={:?} compiler={} status=run_failed reason={reason:?}",
                                repo.name,
                                profile.name(),
                                spec_label,
                                compiler.name(),
                            );
                            failures += 1;
                            continue;
                        }
                    };
                    match compiler {
                        Compiler::Llvm => {
                            row.llvm_us = Some(med_us);
                            row.llvm_hash = Some(hash);
                        }
                        Compiler::Forge => {
                            row.forge_us = Some(med_us);
                            row.forge_hash = Some(hash);
                        }
                        Compiler::Nanorust => {
                            row.nanorust_us = Some(med_us);
                            row.nanorust_hash = Some(hash);
                        }
                    }
                    let hash_match = match row.llvm_hash {
                        Some(expected) => {
                            if hash == expected {
                                "yes"
                            } else {
                                failures += 1;
                                "NO"
                            }
                        }
                        None => "base",
                    };
                    let (vs_llvm, target_status) = match (compiler, row.llvm_us) {
                        (Compiler::Llvm, _) => ("1.00x".to_string(), "base"),
                        (_, Some(lv)) if lv > 0 => {
                            let ratio = format!("{:.2}x", med_us as f64 / lv as f64);
                            let hit = if med_us * RUNTIME_TARGET_DENOMINATOR <= lv * RUNTIME_TARGET_NUMERATOR {
                                "pass"
                            } else {
                                "fail"
                            };
                            (ratio, hit)
                        }
                        _ => ("-".to_string(), "-"),
                    };
                    println!(
                        "runtime repo={} profile={} spec={:?} compiler={} build_ms={:.1} median_ms={:.1} min_ms={:.1} hash={hash:016x} hash_match={hash_match} vs_llvm={vs_llvm} target_1_10x={target_status} text_bytes={}",
                        repo.name,
                        profile.name(),
                        spec_label,
                        compiler.name(),
                        build_us as f64 / 1000.0,
                        med_us as f64 / 1000.0,
                        min_us as f64 / 1000.0,
                        measure::text_field(&binary),
                    );
                }
                rows.push(row);
            }
            failures += criterion::run(options, repo, &checkout.source, profile, &ordered_compilers, &mut bench_rows);
        }
    }
    if !rows.is_empty() {
        println!("\n{}", report::runtime_markdown(&rows));
    }
    if !bench_rows.is_empty() {
        println!("\n{}", criterion::markdown(&bench_rows));
    }
    if failures > 0 {
        return Err(format!("{failures} runtime check(s) failed"));
    }
    Ok(())
}
