use crate::Fallible;
use crate::Options;
use crate::compiler::{self, Compiler, Dirs, Profile, Verb};
use crate::corpus::Repo;
use crate::measure;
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

fn run_one(options: &Options, repo: &Repo, source: &Path, compiler: Compiler) -> Fallible<(measure::Sample, Report)> {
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
    };
    let command = compiler::command(&options.tools, compiler, Profile::Debug, Verb::Test, &dirs, &repo.test);
    let log = options
        .work
        .join("logs")
        .join(&repo.name)
        .join(format!("{}-test.log", compiler.name()));
    let sample = measure::run(command, &log, options.timeout)?;
    let text = std::fs::read(&log).map_err(|error| format!("log {}: {error}", log.display()))?;
    let report = parse(&String::from_utf8_lossy(&text), compiler.fallback_marker());
    crate::checkout::remove(&root)?;
    Ok((sample, report))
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
        for &compiler in &compilers {
            let (sample, report) = run_one(options, repo, &prepared.checkout.source, compiler)?;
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
