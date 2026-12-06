use crate::driver::{cargo_command_with, summarize};
use nanorust::compare::{self, Outcome};
use std::collections::BTreeSet;
use std::fs;
use std::io::Read;
use std::os::unix::process::{CommandExt, ExitStatusExt};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::time::{Duration, Instant};

pub const TIMEOUT_DEFAULT_SECONDS: u64 = 900;
pub const POLL: Duration = Duration::from_millis(50);

struct Side {
    llvm: bool,
    outcome: Option<Outcome>,
    build_failed: Option<String>,
    nanorust_crates: BTreeSet<String>,
    llvm_crates: BTreeSet<String>,
    fallbacks: BTreeSet<String>,
    reasons: std::collections::BTreeMap<String, String>,
    summary: String,
    build_seconds: f64,
    run_seconds: f64,
}

fn collect(mut pipe: impl Read + Send + 'static) -> std::thread::JoinHandle<Vec<u8>> {
    std::thread::spawn(move || {
        let mut all = Vec::new();
        let _ = pipe.read_to_end(&mut all);
        all
    })
}

fn run_captured(mut command: Command, timeout: Duration) -> Result<Outcome, String> {
    command
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .process_group(0);
    let mut child = command.spawn().map_err(|error| error.to_string())?;
    let stdout = collect(child.stdout.take().expect("piped stdout"));
    let stderr = collect(child.stderr.take().expect("piped stderr"));
    let clock = Instant::now();
    let mut timed_out = false;
    let status = loop {
        if let Some(status) = child.try_wait().map_err(|error| error.to_string())? {
            break status;
        }
        if clock.elapsed() >= timeout {
            timed_out = true;
            let _ = Command::new("kill").args(["-KILL", &format!("-{}", child.id())]).status();
            break child.wait().map_err(|error| error.to_string())?;
        }
        std::thread::sleep(POLL);
    };
    let exit = status.code().unwrap_or_else(|| 128 + status.signal().unwrap_or(0));
    let stdout = String::from_utf8_lossy(&stdout.join().unwrap_or_default()).into_owned();
    let stderr = String::from_utf8_lossy(&stderr.join().unwrap_or_default()).into_owned();
    Ok(Outcome {
        exit,
        timed_out,
        stdout,
        stderr,
    })
}

fn keep_log(log: &Path, directory: &Path) -> PathBuf {
    let kept = directory.join("nanorust-events.log");
    if let Ok(text) = fs::read_to_string(log) {
        let _ = fs::create_dir_all(directory);
        if let Ok(mut file) = fs::File::options().create(true).append(true).open(&kept) {
            use std::io::Write as _;
            let _ = file.write_all(text.as_bytes());
        }
    }
    let _ = fs::remove_file(log);
    kept
}

fn read_log(log: &Path, side: &mut Side) {
    let Ok(text) = fs::read_to_string(log) else { return };
    side.nanorust_crates.clear();
    side.llvm_crates.clear();
    side.fallbacks.clear();
    for line in text.lines() {
        let parts: Vec<&str> = line.splitn(5, ' ').collect();
        if parts.len() < 4 || parts[1].starts_with("build_script_run:") {
            continue;
        }
        let name = parts[1].to_string();
        side.nanorust_crates.remove(&name);
        side.llvm_crates.remove(&name);
        side.fallbacks.remove(&name);
        if parts[2] == "nanorust" {
            side.nanorust_crates.insert(name.clone());
        } else {
            side.llvm_crates.insert(name.clone());
        }
        if let Some(reason) = parts
            .get(4)
            .and_then(|detail| detail.split_once("fallback: "))
            .map(|(_, reason)| reason.trim())
        {
            side.fallbacks.insert(name.clone());
            side.reasons.insert(name, reason.to_string());
        }
    }
}

fn build_args(args: &[String]) -> Option<Vec<String>> {
    let (subcommand, rest) = args.split_first()?;
    let split = rest.iter().position(|arg| arg == "--").unwrap_or(rest.len());
    let mut out = Vec::new();
    match subcommand.as_str() {
        "test" | "t" | "bench" => {
            out.push(subcommand.clone());
            out.extend(rest[..split].iter().cloned());
            out.push("--no-run".to_string());
        }
        "run" | "r" => {
            out.push("build".to_string());
            out.extend(rest[..split].iter().cloned());
        }
        _ => return None,
    }
    Some(out)
}

fn side(args: &[String], llvm: bool, llvm_crates: Option<&[String]>, gate: Option<&str>, target: &Path, timeout: Duration) -> Side {
    let mut side = Side {
        llvm,
        outcome: None,
        build_failed: None,
        nanorust_crates: BTreeSet::new(),
        llvm_crates: BTreeSet::new(),
        fallbacks: BTreeSet::new(),
        reasons: std::collections::BTreeMap::new(),
        summary: String::new(),
        build_seconds: 0.0,
        run_seconds: 0.0,
    };
    let directory = target.join(if llvm { "llvm" } else { "nanorust" });
    if !directory.join("nanorust-events.log").is_file() {
        let _ = fs::remove_dir_all(&directory);
    }
    if let Some(build) = build_args(args) {
        let mut prepared = match cargo_command_with(&build, llvm, false, llvm_crates, true) {
            Ok(prepared) => prepared,
            Err(error) => {
                side.build_failed = Some(error);
                return side;
            }
        };
        prepared.command.env("CARGO_TARGET_DIR", &directory).env("NANORUST_QUIET", "1");
        if let Some(gate) = gate {
            prepared.command.env("NANORUST_OPT_GATE", gate);
        }
        let clock = Instant::now();
        let built = run_captured(prepared.command, timeout);
        side.build_seconds = clock.elapsed().as_secs_f64();
        side.summary = summarize(&prepared.log).unwrap_or_default();
        let kept = keep_log(&prepared.log, &directory);
        read_log(&kept, &mut side);
        match built {
            Ok(outcome) if outcome.exit == 0 => {}
            Ok(outcome) => {
                let last = outcome
                    .stderr
                    .lines()
                    .filter(|line| line.starts_with("error"))
                    .take(3)
                    .collect::<Vec<_>>()
                    .join(" / ");
                side.build_failed = Some(format!("build exited {}: {last}", outcome.exit));
                return side;
            }
            Err(error) => {
                side.build_failed = Some(error);
                return side;
            }
        }
    }
    let mut prepared = match cargo_command_with(args, llvm, false, llvm_crates, true) {
        Ok(prepared) => prepared,
        Err(error) => {
            side.build_failed = Some(error);
            return side;
        }
    };
    prepared.command.env("CARGO_TARGET_DIR", &directory).env("NANORUST_QUIET", "1");
    if let Some(gate) = gate {
        prepared.command.env("NANORUST_OPT_GATE", gate);
    }
    let clock = Instant::now();
    match run_captured(prepared.command, timeout) {
        Ok(outcome) => side.outcome = Some(outcome),
        Err(error) => side.build_failed = Some(error),
    }
    side.run_seconds = clock.elapsed().as_secs_f64();
    let kept = keep_log(&prepared.log, &directory);
    read_log(&kept, &mut side);
    side
}

fn names(set: &BTreeSet<String>) -> String {
    if set.is_empty() {
        "-".to_string()
    } else {
        set.iter().cloned().collect::<Vec<_>>().join(",")
    }
}

pub const BISECT_STEPS_MAX: usize = 32;

fn bisect(rest: &[String], kind: compare::Kind, reference: &Outcome, suspects: &BTreeSet<String>, target: &Path, timeout: Duration) -> i32 {
    let user: Vec<String> = crate::config::Config::from_env().llvm_crates;
    let all: Vec<String> = suspects.iter().cloned().collect();
    let mut candidates = all.clone();
    let mut steps = 0usize;
    let differs = |only: &[String], steps: &mut usize| -> Option<bool> {
        *steps += 1;
        let mut llvm_crates: Vec<String> = all.iter().filter(|name| !only.contains(name)).cloned().collect();
        llvm_crates.extend(user.iter().cloned());
        let trial = side(rest, false, Some(&llvm_crates), None, target, timeout);
        let outcome = trial.outcome.as_ref()?;
        let differences = compare::compare(kind, reference, outcome);
        println!(
            "nanorust verify: bisect step {}: nanorust for {} ({}): {}",
            steps,
            only.len(),
            only.join(","),
            if differences.is_empty() {
                "agree".to_string()
            } else {
                format!("DISAGREE ({})", differences[0])
            }
        );
        Some(!differences.is_empty())
    };
    while candidates.len() > 1 && steps < BISECT_STEPS_MAX {
        let (left, right) = candidates.split_at(candidates.len() / 2);
        let (left, right) = (left.to_vec(), right.to_vec());
        match differs(&left, &mut steps) {
            None => {
                println!("nanorust verify: bisect stopped: a trial build failed");
                return 2;
            }
            Some(true) => {
                candidates = left;
                continue;
            }
            Some(false) => {}
        }
        match differs(&right, &mut steps) {
            None => {
                println!("nanorust verify: bisect stopped: a trial build failed");
                return 2;
            }
            Some(true) => candidates = right,
            Some(false) => {
                println!(
                    "nanorust verify: bisect: neither half disagrees alone; the difference needs crates from both: {}",
                    candidates.join(",")
                );
                return 1;
            }
        }
    }
    if candidates.len() == 1 {
        println!(
            "nanorust verify: bisect: {} alone on nanorust disagrees with LLVM ({steps} trials)",
            candidates[0]
        );
        let mut llvm_crates: Vec<String> = all.iter().filter(|name| **name != candidates[0]).cloned().collect();
        llvm_crates.extend(user.iter().cloned());
        return bisect_functions(rest, kind, reference, &candidates[0], &llvm_crates, target, timeout);
    } else {
        println!("nanorust verify: bisect: narrowed to {} in {steps} trials", candidates.join(","));
    }
    1
}

fn gate_differs(
    rest: &[String],
    kind: compare::Kind,
    reference: &Outcome,
    llvm_crates: &[String],
    gate: &str,
    target: &Path,
    timeout: Duration,
) -> Option<bool> {
    let trial = side(rest, false, Some(llvm_crates), Some(gate), target, timeout);
    let outcome = trial.outcome.as_ref()?;
    let differences = compare::compare(kind, reference, outcome);
    println!(
        "nanorust verify: bisect gate {gate}: {}",
        if differences.is_empty() {
            "agree".to_string()
        } else {
            format!("DISAGREE ({})", differences[0])
        }
    );
    Some(!differences.is_empty())
}

fn bisect_functions(
    rest: &[String],
    kind: compare::Kind,
    reference: &Outcome,
    crate_name: &str,
    llvm_crates: &[String],
    target: &Path,
    timeout: Duration,
) -> i32 {
    let report = std::env::current_dir().unwrap_or_default().join(target).join("gate-report");
    let _ = fs::remove_dir_all(&report);
    let report_text = report.display().to_string();
    let differs = |gate: String| {
        gate_differs(
            rest,
            kind,
            reference,
            llvm_crates,
            &format!("{gate},report={report_text}"),
            target,
            timeout,
        )
    };
    if differs("below=0".to_string()) != Some(true) {
        println!("nanorust verify: bisect: {crate_name} does not disagree under the optimizer gate; stopping at the crate");
        return 1;
    }
    let mut functions: Vec<(u64, String)> = fs::read_to_string(report.join(format!("{crate_name}.names")))
        .unwrap_or_default()
        .lines()
        .filter_map(|line| {
            let (hash, name) = line.split_once(' ')?;
            Some((u64::from_str_radix(hash, 16).ok()?, name.to_string()))
        })
        .collect();
    functions.sort();
    functions.dedup();
    if functions.is_empty() {
        println!("nanorust verify: bisect: the plugin reported no functions for {crate_name}");
        return 1;
    }
    if differs(format!("below={}", u64::MAX)) != Some(false) {
        println!("nanorust verify: bisect: {crate_name} disagrees with every function unoptimized; not an optimizer difference");
        return 1;
    }
    let below = |index: usize| functions.get(index).map_or(u64::MAX, |(hash, _)| *hash);
    let (mut low, mut high) = (0usize, functions.len());
    while high - low > 1 {
        let middle = low + (high - low) / 2;
        match differs(format!("below={}", below(middle))) {
            Some(true) => low = middle,
            Some(false) => high = middle,
            None => {
                println!("nanorust verify: bisect stopped: a trial build failed");
                return 2;
            }
        }
    }
    let culprit = functions[low].1.clone();
    println!("nanorust verify: bisect: optimizing {culprit} alone makes {crate_name} disagree");
    let _ = differs(format!("only={culprit}"));
    let total = fs::read_dir(&report)
        .map(|entries| {
            entries
                .filter_map(Result::ok)
                .filter(|entry| entry.file_name().to_string_lossy().ends_with(".steps"))
                .filter_map(|entry| fs::read_to_string(entry.path()).ok())
                .map(|text| text.lines().filter(|line| !line.is_empty()).count())
                .max()
                .unwrap_or(0)
        })
        .unwrap_or(0);
    let (mut good, mut bad) = (0usize, total);
    while bad - good > 1 {
        let middle = good + (bad - good) / 2;
        match differs(format!("only={culprit},steps={middle}")) {
            Some(true) => bad = middle,
            Some(false) => good = middle,
            None => {
                println!("nanorust verify: bisect stopped: a trial build failed");
                return 2;
            }
        }
    }
    let _ = differs(format!("only={culprit},steps={bad}"));
    let pass = fs::read_dir(&report)
        .ok()
        .and_then(|entries| {
            entries
                .filter_map(Result::ok)
                .filter(|entry| entry.file_name().to_string_lossy().ends_with(".steps"))
                .filter_map(|entry| fs::read_to_string(entry.path()).ok())
                .find_map(|text| {
                    text.lines()
                        .filter(|line| !line.is_empty())
                        .nth(bad.saturating_sub(1))
                        .map(str::to_string)
                })
        })
        .unwrap_or_else(|| "?".to_string());
    println!(
        "nanorust verify: bisect: pass application {bad} of {total} in {culprit} ({pass}) is the first that makes {crate_name} disagree"
    );
    1
}

pub fn run(args: &[String]) -> i32 {
    let mut timeout = Duration::from_secs(TIMEOUT_DEFAULT_SECONDS);
    let mut bisecting = false;
    let mut rest = args;
    loop {
        match rest.first().map(String::as_str) {
            Some("--timeout") => {
                match rest.get(1).and_then(|text| text.parse::<u64>().ok()) {
                    Some(seconds) => timeout = Duration::from_secs(seconds),
                    None => {
                        eprintln!("nanorust verify: --timeout needs seconds");
                        return 2;
                    }
                }
                rest = &rest[2..];
            }
            Some("--bisect") => {
                bisecting = true;
                rest = &rest[1..];
            }
            _ => break,
        }
    }
    let Some(subcommand) = rest.first() else {
        eprintln!("usage: nanorust verify [--timeout SECONDS] [--bisect] <test|run|cargo subcommand> [args...]");
        return 2;
    };
    let kind = compare::kind_of(subcommand);
    let target = PathBuf::from("target").join("nanorust-verify");
    let llvm = side(rest, true, None, None, &target, timeout);
    let nanorust = side(rest, false, None, None, &target, timeout);
    for side in [&llvm, &nanorust] {
        let name = if side.llvm { "llvm" } else { "nanorust" };
        if let Some(error) = &side.build_failed {
            println!("nanorust verify: {name} build failed: {error}");
        }
    }
    let (Some(left), Some(right)) = (&llvm.outcome, &nanorust.outcome) else {
        println!("nanorust verify: BUILD-FAILED");
        return 2;
    };
    let differences = compare::compare(kind, left, right);
    let tests = compare::test_results(&left.stdout).len();
    let verdict = if differences.is_empty() { "AGREE" } else { "DISAGREE" };
    println!(
        "nanorust verify: {verdict}; exit llvm {} nanorust {}; {} tests compared; nanorust crates {} ({}); LLVM fallback {} ({}); build llvm {:.1}s nanorust {:.1}s; run llvm {:.1}s nanorust {:.1}s",
        left.exit,
        right.exit,
        tests,
        nanorust.nanorust_crates.len(),
        names(&nanorust.nanorust_crates),
        nanorust.fallbacks.len(),
        names(&nanorust.fallbacks),
        llvm.build_seconds,
        nanorust.build_seconds,
        llvm.run_seconds,
        nanorust.run_seconds
    );
    for difference in &differences {
        println!("  {difference}");
    }
    for name in &nanorust.fallbacks {
        if let Some(reason) = nanorust.reasons.get(name) {
            println!("  fallback {name}: {reason}");
        }
    }
    if differences.is_empty() {
        return 0;
    }
    if bisecting {
        return bisect(rest, kind, left, &nanorust.nanorust_crates, &target, timeout);
    }
    1
}
