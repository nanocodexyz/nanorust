use crate::rust::ast::Program;
use crate::rust::reduce::{Reducer, count_exprs, expr_at, statements};
use crate::rust::stmt::generate;
use crate::toolchain::{Backend, CompileError, Config, Outcome, Toolchain};
use crate::{Stats, Violation};
use nanorust_sim_core::{Check, Prng};
use std::path::{Path, PathBuf};
use std::time::Duration;

pub const RUN_TIMEOUT_SECONDS: u64 = 10;
pub const REDUCE_RUN_TIMEOUT_SECONDS: u64 = 3;
pub const REDUCER_PROPERTY_TESTS_MAX: usize = 4000;
pub const REDUCED_STATEMENTS_MAX: usize = 12;

pub struct Settings {
    pub tools: crate::machine::Tools,
    pub toolchain: Toolchain,
    pub work: PathBuf,
    pub keep: bool,
    pub reduce: bool,
    pub reduce_budget: usize,
    pub forge_strict: bool,
}

fn violation(kind: &str, seed: u64, detail: String) -> Violation {
    Violation {
        check: Check::RustPrograms,
        kind: kind.to_string(),
        seed,
        detail,
        reproducer: None,
    }
}

fn first_lines(text: &str, count: usize) -> String {
    text.lines().take(count).collect::<Vec<_>>().join("\n")
}

fn first_line_with_error(text: &str) -> String {
    text.lines()
        .find(|line| line.contains("error"))
        .unwrap_or_else(|| text.lines().next().unwrap_or(""))
        .to_string()
}

fn describe(outcome: &Outcome) -> String {
    format!(
        "{} stdout={}B stderr={:?}",
        outcome.status,
        outcome.stdout.len(),
        first_lines(&outcome.stderr, 3)
    )
}

fn difference(expected: &Outcome, actual: &Outcome) -> String {
    if expected.status != actual.status {
        return format!("status {} vs {}", expected.status, actual.status);
    }
    if expected.stderr != actual.stderr {
        return format!(
            "stderr {:?} vs {:?}",
            first_lines(&expected.stderr, 3),
            first_lines(&actual.stderr, 3)
        );
    }
    let expected_lines: Vec<&str> = expected.stdout.lines().collect();
    let actual_lines: Vec<&str> = actual.stdout.lines().collect();
    for index in 0..expected_lines.len().max(actual_lines.len()) {
        let left = expected_lines.get(index).copied().unwrap_or("<end>");
        let right = actual_lines.get(index).copied().unwrap_or("<end>");
        if left != right {
            return format!("stdout line {} {:?} vs {:?}", index + 1, left, right);
        }
    }
    "stdout differs".to_string()
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Wanted {
    Mismatch(Config),
    CompileFailure(Config),
}

fn interesting(settings: &Settings, dir: &Path, program: &Program, wanted: Wanted) -> bool {
    let source = program.source();
    let timeout = Duration::from_secs(REDUCE_RUN_TIMEOUT_SECONDS);
    let Ok(reference) = settings.toolchain.compile(Config::REFERENCE, dir, &source, program.overflow_checks) else {
        return false;
    };
    let Ok(expected) = settings.toolchain.run(&reference, timeout) else {
        return false;
    };
    if expected.status == "timeout" || expected.status.starts_with("signal") {
        return false;
    }
    match wanted {
        Wanted::Mismatch(config) => {
            let Ok(binary) = settings.toolchain.compile(config, dir, &source, program.overflow_checks) else {
                return false;
            };
            let Ok(actual) = settings.toolchain.run(&binary, timeout) else {
                return false;
            };
            actual.status != "timeout" && actual != expected
        }
        Wanted::CompileFailure(config) => {
            matches!(
                settings.toolchain.compile(config, dir, &source, program.overflow_checks),
                Err(CompileError::Failed(_))
            )
        }
    }
}

fn minimize(settings: &Settings, dir: &Path, program: &Program, wanted: Wanted) -> (Program, usize) {
    let reduce_dir = dir.join("reduce");
    let mut test = |candidate: &Program| interesting(settings, &reduce_dir, candidate, wanted);
    let mut reducer = Reducer::new(settings.reduce_budget, &mut test);
    let reduced = reducer.reduce(program);
    (reduced, reducer.tests)
}

pub fn check(seed: u64, settings: &Settings, stats: &mut Stats) -> Result<(), Violation> {
    let program = generate(seed);
    let again = generate(seed);
    if program != again {
        return Err(violation(
            "GeneratorNondeterministic",
            seed,
            "two generations of the seed differ".to_string(),
        ));
    }
    let dir = settings.work.join(format!("rust-{seed}"));
    let source = program.source();
    let result = check_program(seed, settings, &dir, &program, &source, stats);
    if result.is_ok() && !settings.keep {
        let _ = std::fs::remove_dir_all(&dir);
    }
    result
}

fn check_program(seed: u64, settings: &Settings, dir: &Path, program: &Program, source: &str, stats: &mut Stats) -> Result<(), Violation> {
    let timeout = Duration::from_secs(RUN_TIMEOUT_SECONDS);
    let reference = match settings.toolchain.compile(Config::REFERENCE, dir, source, program.overflow_checks) {
        Ok(binary) => binary,
        Err(error) => {
            let mut found = violation(
                "GeneratorInvalid",
                seed,
                format!("rustc rejected the program: {}", first_lines(&format!("{error:?}"), 12)),
            );
            found.reproducer = Some(source.to_string());
            return Err(found);
        }
    };
    let expected = settings
        .toolchain
        .run(&reference, timeout)
        .map_err(|error| violation("Harness", seed, error))?;
    if expected.status == "timeout" || expected.status.starts_with("signal") {
        let mut found = violation(
            "GeneratorUnbounded",
            seed,
            format!("reference run ended with {}", describe(&expected)),
        );
        found.reproducer = Some(source.to_string());
        return Err(found);
    }
    stats.programs += 1;
    if expected.status != "exit 0" {
        stats.abnormal_exits += 1;
    }
    for config in settings.toolchain.configs().into_iter().skip(1) {
        let binary = match settings.toolchain.compile(config, dir, source, program.overflow_checks) {
            Ok(binary) => binary,
            Err(CompileError::Unsupported(construct)) => {
                *stats.unsupported.entry(construct).or_insert(0) += 1;
                continue;
            }
            Err(CompileError::Timeout) => {
                return Err(violation(
                    "CompilerTimeout",
                    seed,
                    format!("{} did not finish compiling", config.name()),
                ));
            }
            Err(CompileError::Failed(detail)) if config.backend == Backend::Forge && !settings.forge_strict => {
                stats.notes.push(format!(
                    "forge note seed={seed} {} failed to compile: {}",
                    config.name(),
                    first_line_with_error(&detail)
                ));
                continue;
            }
            Err(CompileError::Failed(detail)) => {
                let mut found = violation("CompilerFailed", seed, format!("{}: {}", config.name(), first_lines(&detail, 12)));
                found.reproducer = Some(reduced_or_original(
                    settings,
                    dir,
                    program,
                    Wanted::CompileFailure(config),
                    &mut found,
                ));
                return Err(found);
            }
        };
        stats.runs += 1;
        let actual = settings
            .toolchain
            .run(&binary, timeout)
            .map_err(|error| violation("Harness", seed, error))?;
        if actual != expected && config.backend == Backend::Forge && !settings.forge_strict {
            stats.notes.push(format!(
                "forge note seed={seed} {} disagrees with {}: {}",
                config.name(),
                Config::REFERENCE.name(),
                difference(&expected, &actual)
            ));
            continue;
        }
        if actual != expected {
            let mut found = violation(
                "Mismatch",
                seed,
                format!(
                    "{} vs {}: {}",
                    Config::REFERENCE.name(),
                    config.name(),
                    difference(&expected, &actual)
                ),
            );
            if config.backend == Backend::Forge {
                found.kind = "ForgeMismatch".to_string();
            }
            found.reproducer = Some(reduced_or_original(settings, dir, program, Wanted::Mismatch(config), &mut found));
            return Err(found);
        }
    }
    Ok(())
}

fn reduced_or_original(settings: &Settings, dir: &Path, program: &Program, wanted: Wanted, found: &mut Violation) -> String {
    if !settings.reduce {
        return program.source();
    }
    let (reduced, tests) = minimize(settings, dir, program, wanted);
    found.detail.push_str(&format!(
        " (reduced from {} to {} statements in {tests} tests, overflow-checks={})",
        statements(program),
        statements(&reduced),
        if program.overflow_checks { "on" } else { "off" }
    ));
    reduced.source()
}

pub fn check_reducer(seed: u64, stats: &mut Stats) -> Result<(), Violation> {
    let program = generate(seed);
    let nodes = count_exprs(&program);
    if nodes == 0 {
        return Ok(());
    }
    let mut prng = Prng::new(seed ^ 0x7265_6475_6365);
    let mut marker = String::new();
    for _ in 0..16 {
        let candidate = expr_at(&program, prng.index(nodes)).expect("node exists").text();
        if candidate.len() >= 4 && candidate.len() <= 64 {
            marker = candidate;
            break;
        }
    }
    if marker.is_empty() {
        return Ok(());
    }
    let mut test = |candidate: &Program| candidate.source().contains(&marker);
    let mut reducer = Reducer::new(REDUCER_PROPERTY_TESTS_MAX, &mut test);
    let reduced = reducer.reduce(&program);
    stats.reductions += 1;
    let fail = |detail: String| Violation {
        check: Check::Reducer,
        kind: "ReducerIneffective".to_string(),
        seed,
        detail,
        reproducer: None,
    };
    if !reduced.source().contains(&marker) {
        return Err(fail(format!("reduced program lost the marker {marker:?}")));
    }
    let kept = statements(&reduced);
    if kept > REDUCED_STATEMENTS_MAX {
        return Err(fail(format!(
            "reducer kept {kept} of {} statements (bound {REDUCED_STATEMENTS_MAX}) for marker {marker:?} in {} tests",
            statements(&program),
            reducer.tests
        )));
    }
    Ok(())
}
