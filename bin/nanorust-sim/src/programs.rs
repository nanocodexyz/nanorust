use crate::rust::ast::Program;
use crate::rust::reduce::{Reducer, count_exprs, expr_at, statements};
use crate::rust::stmt::generate;
use crate::toolchain::{Backend, Build, CompileError, Config, Outcome, Split, Toolchain};
use crate::{Stats, Violation};
use nanorust_sim_core::{Check, Prng};
use std::path::{Path, PathBuf};
use std::time::Duration;

pub const RUN_TIMEOUT_SECONDS: u64 = 10;
pub const REDUCE_RUN_TIMEOUT_SECONDS: u64 = 3;
pub const RETRY_TIMEOUT_FACTOR: u32 = 6;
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
    pub crates_optimize: Option<bool>,
    pub driver: PathBuf,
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

pub fn first_lines(text: &str, count: usize) -> String {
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

pub fn difference(expected: &Outcome, actual: &Outcome) -> String {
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
    SplitMismatch(Split),
    SplitCompileFailure(Split),
}

pub fn build(program: &Program) -> Build {
    Build {
        overflow_checks: program.overflow_checks,
        codegen_units: program.codegen_units,
        debuginfo: program.debuginfo,
    }
}

fn split_reference(split: Split) -> Split {
    Split {
        library: Backend::Llvm,
        binary: Backend::Llvm,
        optimize: split.optimize,
    }
}

fn interesting_split(settings: &Settings, dir: &Path, program: &Program, wanted: Wanted) -> bool {
    let (library, binary) = program.split_sources();
    let timeout = Duration::from_secs(REDUCE_RUN_TIMEOUT_SECONDS);
    let split = match wanted {
        Wanted::SplitMismatch(split) | Wanted::SplitCompileFailure(split) => split,
        _ => unreachable!("split wanted"),
    };
    let Ok(reference) = settings
        .toolchain
        .compile_split(split_reference(split), dir, &library, &binary, &build(program))
    else {
        return false;
    };
    let Ok(expected) = settings.toolchain.run(&reference, timeout) else {
        return false;
    };
    if expected.status == "timeout" || expected.status.starts_with("signal") {
        return false;
    }
    match settings.toolchain.compile_split(split, dir, &library, &binary, &build(program)) {
        Ok(path) => {
            matches!(wanted, Wanted::SplitMismatch(_))
                && settings
                    .toolchain
                    .run(&path, timeout)
                    .is_ok_and(|actual| actual.status != "timeout" && actual != expected)
        }
        Err(CompileError::Failed(_)) => matches!(wanted, Wanted::SplitCompileFailure(_)),
        Err(_) => false,
    }
}

fn interesting(settings: &Settings, dir: &Path, program: &Program, wanted: Wanted) -> bool {
    if matches!(wanted, Wanted::SplitMismatch(_) | Wanted::SplitCompileFailure(_)) {
        return interesting_split(settings, dir, program, wanted);
    }
    let source = program.source();
    let timeout = Duration::from_secs(REDUCE_RUN_TIMEOUT_SECONDS);
    let Ok(reference) = settings.toolchain.compile(Config::REFERENCE, dir, &source, &build(program)) else {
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
            let Ok(binary) = settings.toolchain.compile(config, dir, &source, &build(program)) else {
                return false;
            };
            let Ok(actual) = settings.toolchain.run(&binary, timeout) else {
                return false;
            };
            actual.status != "timeout" && actual != expected
        }
        Wanted::SplitMismatch(_) | Wanted::SplitCompileFailure(_) => unreachable!("handled above"),
        Wanted::CompileFailure(config) => {
            matches!(
                settings.toolchain.compile(config, dir, &source, &build(program)),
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
    let reference = match settings.toolchain.compile(Config::REFERENCE, dir, source, &build(program)) {
        Ok(binary) => binary,
        Err(CompileError::Failed(detail)) if detail.contains("LLVM ERROR") => {
            stats.notes.push(format!(
                "llvm note seed={seed} the LLVM reference crashed: {}",
                detail.lines().find(|line| line.contains("LLVM ERROR")).unwrap_or("")
            ));
            return Ok(());
        }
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
    let mut expected = settings
        .toolchain
        .run(&reference, timeout)
        .map_err(|error| violation("Harness", seed, error))?;
    if expected.status == "timeout" {
        expected = settings
            .toolchain
            .run(&reference, timeout * RETRY_TIMEOUT_FACTOR)
            .map_err(|error| violation("Harness", seed, error))?;
    }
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
        let binary = match settings.toolchain.compile(config, dir, source, &build(program)) {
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
        let mut actual = settings
            .toolchain
            .run(&binary, timeout)
            .map_err(|error| violation("Harness", seed, error))?;
        if actual.status == "timeout" {
            actual = settings
                .toolchain
                .run(&binary, timeout * RETRY_TIMEOUT_FACTOR)
                .map_err(|error| violation("Harness", seed, error))?;
        }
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

pub fn check_crates(seed: u64, settings: &Settings, stats: &mut Stats) -> Result<(), Violation> {
    if settings.toolchain.nanorust.is_none() {
        stats.skipped.insert("crates: no nanorust plugin".to_string());
        return Ok(());
    }
    let program = generate(seed);
    let (library, binary) = program.split_sources();
    let optimize = settings.crates_optimize.unwrap_or(seed % 2 == 1);
    let dir = settings.work.join(format!("crates-{seed}"));
    let result = check_split_program(seed, settings, &dir, &program, &library, &binary, optimize, stats);
    if result.is_ok() && !settings.keep {
        let _ = std::fs::remove_dir_all(&dir);
    }
    result
}

#[allow(clippy::too_many_arguments)]
fn check_split_program(
    seed: u64,
    settings: &Settings,
    dir: &Path,
    program: &Program,
    library: &str,
    binary: &str,
    optimize: bool,
    stats: &mut Stats,
) -> Result<(), Violation> {
    let timeout = Duration::from_secs(RUN_TIMEOUT_SECONDS);
    let crates = |kind: &str, detail: String| Violation {
        check: nanorust_sim_core::Check::RustCrates,
        kind: kind.to_string(),
        seed,
        detail,
        reproducer: None,
    };
    let reference_split = Split {
        library: Backend::Llvm,
        binary: Backend::Llvm,
        optimize,
    };
    let reference = match settings
        .toolchain
        .compile_split(reference_split, dir, library, binary, &build(program))
    {
        Ok(path) => path,
        Err(error) => {
            let mut found = crates(
                "GeneratorInvalid",
                format!("rustc rejected the split program: {}", first_lines(&format!("{error:?}"), 12)),
            );
            found.reproducer = Some(format!("// gen.rs\n{library}\n// main.rs\n{binary}"));
            return Err(found);
        }
    };
    let expected = settings
        .toolchain
        .run(&reference, timeout)
        .map_err(|error| crates("Harness", error))?;
    if expected.status == "timeout" || expected.status.starts_with("signal") {
        return Err(crates(
            "GeneratorUnbounded",
            format!("reference run ended with {}", describe(&expected)),
        ));
    }
    stats.programs += 1;
    match settings.toolchain.fallback_hashes(dir, library, optimize, &build(program)) {
        Ok(hashes) => {
            if let Some((backend, nanorust, llvm)) = hashes.into_iter().find(|(_, nanorust, llvm)| nanorust != llvm) {
                return Err(crates(
                    "FallbackCrateHash",
                    format!(
                        "{}: the library's crate hash is {nanorust} under nanorust and {llvm} under its LLVM fallback, so crates built against one cannot load the other (E0463)",
                        backend.short()
                    ),
                ));
            }
        }
        Err(CompileError::Unsupported(construct)) => *stats.unsupported.entry(construct).or_insert(0) += 1,
        Err(CompileError::Timeout) => return Err(crates("CompilerTimeout", "fallback-hash did not finish compiling".to_string())),
        Err(CompileError::Failed(detail)) => {
            return Err(crates("CompilerFailed", format!("fallback-hash: {}", first_lines(&detail, 12))));
        }
    }
    let splits = [
        Split {
            library: Backend::Nanorust,
            binary: Backend::Llvm,
            optimize,
        },
        Split {
            library: Backend::Llvm,
            binary: Backend::Nanorust,
            optimize,
        },
        Split {
            library: Backend::Nanorust,
            binary: Backend::Nanorust,
            optimize,
        },
    ];
    for split in splits {
        let path = match settings.toolchain.compile_split(split, dir, library, binary, &build(program)) {
            Ok(path) => path,
            Err(CompileError::Unsupported(construct)) => {
                *stats.unsupported.entry(construct).or_insert(0) += 1;
                continue;
            }
            Err(CompileError::Timeout) => return Err(crates("CompilerTimeout", format!("{} did not finish compiling", split.name()))),
            Err(CompileError::Failed(detail)) => {
                let mut found = crates("CompilerFailed", format!("{}: {}", split.name(), first_lines(&detail, 12)));
                found.reproducer = Some(reduced_split(
                    settings,
                    dir,
                    program,
                    Wanted::SplitCompileFailure(split),
                    &mut found,
                ));
                return Err(found);
            }
        };
        stats.runs += 1;
        let mut actual = settings.toolchain.run(&path, timeout).map_err(|error| crates("Harness", error))?;
        if actual.status == "timeout" {
            actual = settings
                .toolchain
                .run(&path, timeout * RETRY_TIMEOUT_FACTOR)
                .map_err(|error| crates("Harness", error))?;
        }
        if actual != expected {
            let mut found = crates(
                "Mismatch",
                format!("{} vs {}: {}", reference_split.name(), split.name(), difference(&expected, &actual)),
            );
            found.reproducer = Some(reduced_split(settings, dir, program, Wanted::SplitMismatch(split), &mut found));
            return Err(found);
        }
    }
    Ok(())
}

fn reduced_split(settings: &Settings, dir: &Path, program: &Program, wanted: Wanted, found: &mut Violation) -> String {
    let reduced = if settings.reduce {
        let (reduced, tests) = minimize(settings, dir, program, wanted);
        found.detail.push_str(&format!(
            " (reduced from {} to {} statements in {tests} tests)",
            statements(program),
            statements(&reduced)
        ));
        reduced
    } else {
        program.clone()
    };
    let (library, binary) = reduced.split_sources();
    format!(
        "// overflow-checks={} codegen-units={}\n// gen.rs (rustc --crate-type lib --crate-name genlib)\n{library}\n// main.rs (rustc --extern genlib=libgenlib.rlib)\n{binary}",
        if reduced.overflow_checks { "on" } else { "off" },
        reduced.codegen_units
    )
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
