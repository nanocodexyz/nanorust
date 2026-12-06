use crate::toolchain::run_command;
use nanorust_sim_core::Prng;
use std::fmt::Write as _;
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode};
use std::time::Duration;

pub const STEPS_MIN: u64 = 4;
pub const STEPS_MAX: u64 = 8;
pub const BUILD_TIMEOUT_SECONDS: u64 = 1800;
pub const PROBE_START: &str = "\n#[cfg(test)]\nmod sim_probe {\n";
pub const FILES_MAX: usize = 4096;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Edit {
    Probe,
    TrailingComment,
    Blank,
    Touch,
    Worktree,
}

impl Edit {
    const RANDOM: [Edit; 5] = [Edit::Probe, Edit::TrailingComment, Edit::Blank, Edit::Touch, Edit::Worktree];

    fn neutral(self) -> bool {
        self != Edit::Probe
    }
}

struct Package {
    name: String,
    directory: PathBuf,
}

fn packages(root: &Path) -> Vec<Package> {
    let mut found = Vec::new();
    let mut stack = vec![root.to_path_buf()];
    while let Some(directory) = stack.pop() {
        let Ok(entries) = std::fs::read_dir(&directory) else { continue };
        let mut entries: Vec<PathBuf> = entries.filter_map(|entry| entry.ok().map(|entry| entry.path())).collect();
        entries.sort();
        for path in entries {
            let name = path.file_name().map(|name| name.to_string_lossy().into_owned()).unwrap_or_default();
            if path.is_dir() && !name.starts_with('.') && name != "target" && name != "vendor" {
                stack.push(path);
            } else if name == "Cargo.toml"
                && directory.join("src/lib.rs").is_file()
                && let Ok(text) = std::fs::read_to_string(&path)
                && let Some(package) = package_name(&text)
            {
                found.push(Package {
                    name: package,
                    directory: directory.clone(),
                });
            }
        }
    }
    found.sort_by(|a, b| a.name.cmp(&b.name));
    found
}

fn package_name(manifest: &str) -> Option<String> {
    let mut in_package = false;
    for line in manifest.lines() {
        let line = line.trim();
        if line.starts_with('[') {
            in_package = line == "[package]";
            continue;
        }
        if in_package
            && let Some(rest) = line.strip_prefix("name")
            && let Some(value) = rest.trim_start().strip_prefix('=')
        {
            return Some(value.trim().trim_matches('"').to_string());
        }
    }
    None
}

fn rust_files(directory: &Path) -> Vec<PathBuf> {
    let mut files = Vec::new();
    let mut stack = vec![directory.join("src")];
    while let Some(directory) = stack.pop() {
        let Ok(entries) = std::fs::read_dir(&directory) else { continue };
        for entry in entries.filter_map(Result::ok) {
            let path = entry.path();
            if path.is_dir() {
                stack.push(path);
            } else if path.extension().is_some_and(|extension| extension == "rs") && files.len() < FILES_MAX {
                files.push(path);
            }
        }
    }
    files.sort();
    files
}

fn safe_line(line: &str) -> bool {
    let trimmed = line.trim_end();
    trimmed.ends_with(';') && !trimmed.contains('"') && !trimmed.contains("//") && !trimmed.contains("r#") && !trimmed.contains('\'')
}

fn probe_source(value: u64) -> String {
    format!(
        "{PROBE_START}    #[test]\n    fn probe() {{\n        let value: u64 = {value};\n        assert!(value % 2 == 0, \"sim probe {{value}}\");\n    }}\n}}\n"
    )
}

fn set_probe(lib: &Path, value: u64) -> Result<(), String> {
    let text = std::fs::read_to_string(lib).map_err(|error| format!("read {}: {error}", lib.display()))?;
    let base = match text.find(PROBE_START) {
        Some(at) => text[..at].to_string(),
        None => text,
    };
    std::fs::write(lib, format!("{base}{}", probe_source(value))).map_err(|error| format!("write: {error}"))
}

fn copy_tree(from: &Path, to: &Path) -> Result<(), String> {
    let status = Command::new("rsync")
        .args(["-a", "--exclude=/target", "--exclude=/.git"])
        .arg(format!("{}/", from.display()))
        .arg(to)
        .status()
        .map_err(|error| format!("cp: {error}"))?;
    if !status.success() {
        return Err(format!("cp {} failed", from.display()));
    }
    let _ = std::fs::remove_dir_all(to.join("target"));
    Ok(())
}

struct Probe {
    passed: bool,
    compiled: u64,
    detail: String,
}

fn probe_build(nanorust: &Path, ws: &Path, package: &str, home: &Path, target: &Path) -> Result<Probe, String> {
    let mut command = Command::new(nanorust);
    command
        .current_dir(ws)
        .args(["test", "--offline", "-p", package, "--lib", "--", "sim_probe::probe", "--exact"])
        .env("NANORUST_HOME", home)
        .env("NANORUST_REMOTE", "off")
        .env("CARGO_TARGET_DIR", target)
        .env_remove("RUSTC_WRAPPER")
        .env_remove("CARGO_BUILD_RUSTC_WRAPPER");
    let outcome = run_command(&mut command, Duration::from_secs(BUILD_TIMEOUT_SECONDS))?;
    if outcome.status == "timeout" {
        return Err("nanorust test timed out".to_string());
    }
    let passed = outcome.stdout.contains("test sim_probe::probe ... ok");
    let failed = outcome.stdout.contains("test sim_probe::probe ... FAILED");
    if !passed && !failed {
        let tail: Vec<&str> = outcome.stderr.lines().rev().take(12).collect();
        return Err(format!(
            "probe test did not run ({}): {}",
            outcome.status,
            tail.into_iter().rev().collect::<Vec<_>>().join(" | ")
        ));
    }
    Ok(Probe {
        passed,
        compiled: crate::incr::compiled_crates(&outcome.stderr),
        detail: outcome.status,
    })
}

pub fn run(repo: &Path, seeds: (u64, u64), nanorust: &Path, keep: bool) -> ExitCode {
    let nanorust = std::fs::canonicalize(nanorust).unwrap_or_else(|_| nanorust.to_path_buf());
    let all = packages(repo);
    if all.is_empty() {
        eprintln!("nanorust-sim: no library packages under {}", repo.display());
        return ExitCode::FAILURE;
    }
    let mut failures = 0;
    let mut summary = String::new();
    let mut per_edit: std::collections::BTreeMap<&'static str, (u64, u64)> = std::collections::BTreeMap::new();
    for seed in seeds.0..seeds.1 {
        let mut prng = Prng::new(seed ^ 0x51ce_c0a5_0000_0001);
        let package = &all[prng.index(all.len())];
        let relative = package.directory.strip_prefix(repo).unwrap_or(Path::new("")).to_path_buf();
        let work = std::env::temp_dir().join(format!("nanorust-sim-incr-corpus-{}-{seed}", std::process::id()));
        let _ = std::fs::remove_dir_all(&work);
        let _ = std::fs::create_dir_all(&work);
        let home = work.join("home");
        let mut checkout = 0;
        let mut ws = work.join("ws0");
        let mut target = work.join("target0");
        let mut history = vec!["initial".to_string()];
        let result = (|| -> Result<(), String> {
            copy_tree(repo, &ws)?;
            let mut value = 0u64;
            set_probe(&ws.join(&relative).join("src/lib.rs"), value)?;
            let first = probe_build(&nanorust, &ws, &package.name, &home, &target)?;
            if !first.passed {
                return Err(format!("initial probe failed ({})", first.detail));
            }
            let steps = prng.between(STEPS_MIN, STEPS_MAX);
            for step in 1..=steps {
                let edit = *prng.pick(&Edit::RANDOM);
                let lib = ws.join(&relative).join("src/lib.rs");
                match edit {
                    Edit::Probe => {
                        value += 1 + prng.below(3);
                        set_probe(&lib, value)?;
                    }
                    Edit::TrailingComment | Edit::Blank | Edit::Touch => {
                        let files = rust_files(&ws.join(&relative));
                        let file = files[prng.index(files.len())].clone();
                        let text = std::fs::read_to_string(&file).map_err(|error| format!("read: {error}"))?;
                        let new = match edit {
                            Edit::TrailingComment => {
                                let lines: Vec<&str> = text.split_inclusive('\n').collect();
                                let safe: Vec<usize> = (0..lines.len()).filter(|index| safe_line(lines[*index])).collect();
                                if safe.is_empty() {
                                    format!("{text}\n")
                                } else {
                                    let chosen = safe[prng.index(safe.len())];
                                    let mut out = String::with_capacity(text.len() + 16);
                                    for (index, line) in lines.iter().enumerate() {
                                        if index == chosen {
                                            let _ = writeln!(out, "{} // sim {step}", line.trim_end_matches('\n'));
                                        } else {
                                            out.push_str(line);
                                        }
                                    }
                                    out
                                }
                            }
                            Edit::Blank => format!("{text}\n\n"),
                            _ => text,
                        };
                        std::thread::sleep(Duration::from_millis(20));
                        std::fs::write(&file, new).map_err(|error| format!("write: {error}"))?;
                    }
                    Edit::Worktree => {
                        checkout += 1;
                        let next = work.join(format!("ws{checkout}"));
                        copy_tree(&ws, &next)?;
                        ws = next;
                        target = work.join(format!("target{checkout}"));
                    }
                }
                history.push(format!("{edit:?}"));
                let probe = probe_build(&nanorust, &ws, &package.name, &home, &target)?;
                let entry = per_edit.entry(match edit {
                    Edit::Probe => "Probe",
                    Edit::TrailingComment => "TrailingComment",
                    Edit::Blank => "Blank",
                    Edit::Touch => "Touch",
                    Edit::Worktree => "Worktree",
                });
                let counts = entry.or_insert((0, 0));
                counts.0 += 1;
                counts.1 += probe.compiled;
                if edit.neutral() && probe.compiled > 0 {
                    let _ = writeln!(
                        summary,
                        "note seed={seed} {} {edit:?} rebuilt {} crates",
                        package.name, probe.compiled
                    );
                }
                if probe.passed != (value % 2 == 0) {
                    return Err(format!(
                        "after {}: probe value {value} expects {}, the incremental nanorust build {} (stale test binary)",
                        history.join(" > "),
                        if value % 2 == 0 { "pass" } else { "fail" },
                        if probe.passed { "passed" } else { "failed" }
                    ));
                }
            }
            Ok(())
        })();
        match result {
            Ok(()) => {
                if !keep {
                    let _ = std::fs::remove_dir_all(&work);
                }
            }
            Err(detail) => {
                failures += 1;
                println!(
                    "violation check=Incremental kind=CorpusIncremental seed={seed} canary=none: {} package {}: {detail}\nkept: {}",
                    repo.display(),
                    package.name,
                    work.display()
                );
            }
        }
    }
    print!("{summary}");
    let rows: Vec<String> = per_edit
        .iter()
        .map(|(edit, (steps, rebuilt))| format!("{edit} {rebuilt}/{steps}"))
        .collect();
    println!(
        "incr-corpus {} seeds {}..{}: crates rebuilt per edit: {}; {failures} failures",
        repo.display(),
        seeds.0,
        seeds.1,
        rows.join(", ")
    );
    if failures == 0 { ExitCode::SUCCESS } else { ExitCode::FAILURE }
}
