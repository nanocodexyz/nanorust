use crate::toolchain::run_command;
use nanorust_index::DenseBitSet;
use nanorust_sim_core::Prng;
use std::collections::BTreeMap;
use std::fmt::Write as _;
use std::path::{Path, PathBuf};
use std::process::{Command, ExitCode};
use std::time::Duration;

pub const STEPS_MIN: u64 = 4;
pub const STEPS_MAX: u64 = 8;
pub const BUILD_TIMEOUT_SECONDS: u64 = 1800;
pub const PROBE_TEST_START: &str = "\n#[cfg(test)]\nmod sim_probe {\n";
pub const PROBE_VALUE_START: &str = "\n#[doc(hidden)]\n";
pub const FILES_MAX: usize = 4096;

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Edit {
    Probe,
    Body,
    TrailingComment,
    Blank,
    Touch,
    Worktree,
}

impl Edit {
    const RANDOM: [Edit; 7] = [
        Edit::Probe,
        Edit::Probe,
        Edit::Body,
        Edit::TrailingComment,
        Edit::Blank,
        Edit::Touch,
        Edit::Worktree,
    ];

    fn neutral(self) -> bool {
        !matches!(self, Edit::Probe | Edit::Body)
    }
}

struct Package {
    name: String,
    directory: PathBuf,
    manifest: String,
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
                    manifest: text,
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

fn depends_on(manifest: &str, dependency: &str) -> bool {
    let mut in_dependencies = false;
    for line in manifest.lines() {
        let line = line.trim();
        if line.starts_with('[') {
            in_dependencies = line == "[dependencies]";
            continue;
        }
        if in_dependencies
            && let Some(rest) = line.strip_prefix(dependency)
            && (rest.trim_start().starts_with('=') || rest.starts_with(".workspace"))
            && !line.contains("package =")
            && !line.contains("optional = true")
        {
            return true;
        }
    }
    false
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

fn body_line(line: &str) -> bool {
    let trimmed = line.trim();
    (trimmed.starts_with("fn ") || trimmed.starts_with("pub fn ") || trimmed.starts_with("pub(crate) fn "))
        && trimmed.ends_with('{')
        && !trimmed.contains("const ")
        && !trimmed.contains('"')
        && !trimmed.contains('$')
}

fn strip_from(text: &str, marker: &str) -> String {
    match text.find(marker) {
        Some(at) => text[..at].to_string(),
        None => text.to_string(),
    }
}

fn set_value(lib: &Path, value: u64, inline: bool) -> Result<(), String> {
    let text = std::fs::read_to_string(lib).map_err(|error| format!("read {}: {error}", lib.display()))?;
    let tests = text.find(PROBE_TEST_START).map(|at| text[at..].to_string()).unwrap_or_default();
    let base = strip_from(&strip_from(&text, PROBE_TEST_START), PROBE_VALUE_START);
    let attribute = if inline { "#[inline]\n" } else { "#[inline(never)]\n" };
    let value_fn = format!("{PROBE_VALUE_START}{attribute}pub fn sim_probe_value() -> u64 {{\n    {value}\n}}\n");
    std::fs::write(lib, format!("{base}{value_fn}{tests}")).map_err(|error| format!("write: {error}"))
}

fn set_test(lib: &Path, path: &str) -> Result<(), String> {
    let text = std::fs::read_to_string(lib).map_err(|error| format!("read {}: {error}", lib.display()))?;
    let base = strip_from(&text, PROBE_TEST_START);
    let test = format!(
        "{PROBE_TEST_START}    #[test]\n    fn probe() {{\n        let value: u64 = {path}::sim_probe_value();\n        assert!(value % 2 == 0, \"sim probe {{value}}\");\n    }}\n}}\n"
    );
    std::fs::write(lib, format!("{base}{test}")).map_err(|error| format!("write: {error}"))
}

fn copy_tree(from: &Path, to: &Path) -> Result<(), String> {
    let status = Command::new("rsync")
        .args(["-a", "--exclude=/target", "--exclude=/.git"])
        .arg(format!("{}/", from.display()))
        .arg(to)
        .status()
        .map_err(|error| format!("rsync: {error}"))?;
    if !status.success() {
        return Err(format!("rsync {} failed", from.display()));
    }
    Ok(())
}

enum Outcome {
    Ran { passed: bool, compiled: u64 },
    OfflineCacheMissing(String),
    NetworkUnavailable(String),
    NotBuilt(String),
}

pub struct Driver {
    pub nanorust: PathBuf,
    pub backend: Option<PathBuf>,
    pub toolchain: String,
}

fn has_compiler_or_test_error(stderr: &str) -> bool {
    stderr.contains("error[E")
        || stderr.contains("could not compile")
        || stderr.contains("aborting due to")
        || stderr.contains("panicked at")
        || stderr.contains("linking with")
        || stderr.contains("internal compiler error")
}

fn is_offline_cache_error(stderr: &str) -> bool {
    if has_compiler_or_test_error(stderr) {
        return false;
    }
    stderr.contains("perhaps you meant to omit --offline")
        || stderr.contains("cannot access the network")
        || stderr.contains("not found in the offline cache")
        || (stderr.contains("--offline")
            && (stderr.contains("no matching package named")
                || stderr.contains("failed to get")
                || stderr.contains("failed to select a version")))
}

fn is_network_fetch_error(stderr: &str) -> bool {
    if has_compiler_or_test_error(stderr) {
        return false;
    }
    stderr.contains("failed to download")
        || stderr.contains("Could not resolve host")
        || stderr.contains("spurious network error")
        || stderr.contains("failed to fetch")
        || stderr.contains("failed to query replaced source")
        || stderr.contains("Unable to update registry")
        || (stderr.contains("failed to get") && stderr.contains("as a dependency of package"))
}

fn probe_build(driver: &Driver, ws: &Path, package: &str, home: &Path, target: &Path, offline: bool) -> Result<Outcome, String> {
    let mut command = Command::new(&driver.nanorust);
    if let Some(backend) = &driver.backend {
        command.env("NANORUST_BACKEND", backend).env("NANORUST_BACKEND_BY_PATH", "1");
    }
    let mut args = vec!["test"];
    if offline {
        args.push("--offline");
    } else if ws.join("Cargo.lock").is_file() {
        args.push("--locked");
    }
    args.extend(["-p", package, "--lib", "--", "sim_probe::probe", "--exact"]);
    command
        .env("NANORUST_TOOLCHAIN", &driver.toolchain)
        .current_dir(ws)
        .args(&args)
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
        let detail = format!("{}: {}", outcome.status, tail.into_iter().rev().collect::<Vec<_>>().join(" | "));
        if offline && is_offline_cache_error(&outcome.stderr) {
            return Ok(Outcome::OfflineCacheMissing(detail));
        }
        if !offline && is_network_fetch_error(&outcome.stderr) {
            return Ok(Outcome::NetworkUnavailable(detail));
        }
        return Ok(Outcome::NotBuilt(detail));
    }
    Ok(Outcome::Ran {
        passed,
        compiled: crate::incr::compiled_crates(&outcome.stderr),
    })
}

fn candidate_order(all: &[Package], pairs: &[(usize, usize)], prng: &mut Prng) -> Vec<(usize, usize)> {
    let mut order = Vec::with_capacity(pairs.len() + all.len());
    if !pairs.is_empty() && prng.chance(700) {
        let start = prng.index(pairs.len());
        for offset in 0..pairs.len() {
            order.push(pairs[(start + offset) % pairs.len()]);
        }
        let solo_start = prng.index(all.len());
        for offset in 0..all.len() {
            let only = (solo_start + offset) % all.len();
            order.push((only, only));
        }
    } else {
        let solo_start = prng.index(all.len());
        for offset in 0..all.len() {
            let only = (solo_start + offset) % all.len();
            order.push((only, only));
        }
        if !pairs.is_empty() {
            let start = prng.index(pairs.len());
            for offset in 0..pairs.len() {
                order.push(pairs[(start + offset) % pairs.len()]);
            }
        }
    }
    order
}

fn neutral_edit(edit: Edit, file: &Path, prng: &mut Prng, step: u64) -> Result<(), String> {
    let text = std::fs::read_to_string(file).map_err(|error| format!("read: {error}"))?;
    let lines: Vec<&str> = text.split_inclusive('\n').collect();
    let new = match edit {
        Edit::TrailingComment | Edit::Body => {
            let wanted: Vec<usize> = (0..lines.len())
                .filter(|index| {
                    if edit == Edit::Body {
                        body_line(lines[*index])
                    } else {
                        safe_line(lines[*index])
                    }
                })
                .collect();
            if wanted.is_empty() {
                format!("{text}\n")
            } else {
                let chosen = wanted[prng.index(wanted.len())];
                let mut out = String::with_capacity(text.len() + 64);
                for (index, line) in lines.iter().enumerate() {
                    if index != chosen {
                        out.push_str(line);
                    } else if edit == Edit::Body {
                        out.push_str(line);
                        let _ = writeln!(out, "    let _ = ::core::hint::black_box({step}u64);");
                    } else {
                        let _ = writeln!(out, "{} // sim {step}", line.trim_end_matches('\n'));
                    }
                }
                out
            }
        }
        Edit::Blank => format!("{text}\n\n"),
        _ => text,
    };
    std::thread::sleep(Duration::from_millis(20));
    std::fs::write(file, new).map_err(|error| format!("write: {error}"))
}

pub fn run(repo: &Path, seeds: (u64, u64), driver: &Driver, keep: bool) -> ExitCode {
    let all = packages(repo);
    if all.is_empty() {
        eprintln!("nanorust-sim: no library packages under {}", repo.display());
        return ExitCode::FAILURE;
    }
    let mut pairs: Vec<(usize, usize)> = Vec::new();
    for (dependent, package) in all.iter().enumerate() {
        for (dependency, other) in all.iter().enumerate() {
            if dependent != dependency && depends_on(&package.manifest, &other.name) {
                pairs.push((dependency, dependent));
            }
        }
    }
    let mut failures = 0;
    let mut summary = String::new();
    let mut per_edit: BTreeMap<Edit, (u64, u64)> = BTreeMap::new();
    let mut uncached_packages = DenseBitSet::new_empty(all.len());
    for seed in seeds.0..seeds.1 {
        let mut prng = Prng::new(seed ^ 0x51ce_c0a5_0000_0001);
        let candidates = candidate_order(&all, &pairs, &mut prng);
        let inline = prng.chance(500);
        let work = crate::temp_dir().join(format!("nanorust-sim-incr-corpus-{}-{seed}", std::process::id()));
        let mut chosen_pair: Option<(usize, usize)> = None;
        let mut last_offline_detail = String::new();
        let mut seed_error: Option<(String, String, String)> = None;
        let mut checkout = 0usize;
        let mut ws = work.join("ws0");
        let mut target = work.join("target0");
        let home = work.join("home");
        for &(dependency, dependent) in &candidates {
            if uncached_packages.contains(dependent) {
                continue;
            }
            let (source, tested) = (&all[dependency], &all[dependent]);
            let source_dir = source.directory.strip_prefix(repo).unwrap_or(Path::new("")).to_path_buf();
            let tested_dir = tested.directory.strip_prefix(repo).unwrap_or(Path::new("")).to_path_buf();
            let path = if dependency == dependent {
                "super".to_string()
            } else {
                source.name.replace('-', "_")
            };
            let _ = std::fs::remove_dir_all(&work);
            let _ = std::fs::create_dir_all(&work);
            checkout = 0;
            ws = work.join("ws0");
            target = work.join("target0");
            let setup = (|| -> Result<Outcome, String> {
                copy_tree(repo, &ws)?;
                set_value(&ws.join(&source_dir).join("src/lib.rs"), 0, inline)?;
                set_test(&ws.join(&tested_dir).join("src/lib.rs"), &path)?;
                let first = probe_build(driver, &ws, &tested.name, &home, &target, true)?;
                if let Outcome::OfflineCacheMissing(detail) = first {
                    let _ = writeln!(
                        summary,
                        "note seed={seed} {} missing from offline cache, retrying with online fetch: {detail}",
                        tested.name
                    );
                    probe_build(driver, &ws, &tested.name, &home, &target, false)
                } else {
                    Ok(first)
                }
            })();
            match setup {
                Ok(Outcome::Ran { passed: true, .. }) => {
                    chosen_pair = Some((dependency, dependent));
                    break;
                }
                Ok(Outcome::Ran { passed: false, .. }) => {
                    seed_error = Some((source.name.clone(), tested.name.clone(), "initial probe failed".to_string()));
                    break;
                }
                Ok(Outcome::OfflineCacheMissing(detail)) | Ok(Outcome::NetworkUnavailable(detail)) => {
                    uncached_packages.insert(dependent);
                    last_offline_detail = detail;
                    let _ = writeln!(
                        summary,
                        "note seed={seed} skipping {} (offline cache incomplete and network unavailable)",
                        tested.name
                    );
                }
                Ok(Outcome::NotBuilt(detail)) => {
                    seed_error = Some((source.name.clone(), tested.name.clone(), format!("initial build: {detail}")));
                    break;
                }
                Err(detail) => {
                    seed_error = Some((source.name.clone(), tested.name.clone(), detail));
                    break;
                }
            }
        }
        if let Some((source_name, tested_name, detail)) = seed_error {
            failures += 1;
            println!(
                "violation check=Incremental kind=CorpusIncremental seed={seed} canary=none: {} {} -> {}: {detail}\nkept: {}",
                repo.display(),
                source_name,
                tested_name,
                work.display()
            );
            continue;
        }
        let Some((dependency, dependent)) = chosen_pair else {
            let _ = writeln!(
                summary,
                "note seed={seed} skipped {}: no package has offline-cached dependencies ({last_offline_detail})",
                repo.display()
            );
            if !keep {
                let _ = std::fs::remove_dir_all(&work);
            }
            continue;
        };
        let (source, tested) = (&all[dependency], &all[dependent]);
        let source_dir = source.directory.strip_prefix(repo).unwrap_or(Path::new("")).to_path_buf();
        let tested_dir = tested.directory.strip_prefix(repo).unwrap_or(Path::new("")).to_path_buf();
        let mut history = vec![format!("initial ({} -> {}, inline {inline})", source.name, tested.name)];
        let result = (|| -> Result<(), String> {
            let mut value = 0u64;
            let steps = prng.between(STEPS_MIN, STEPS_MAX);
            for step in 1..=steps {
                let edit = *prng.pick(&Edit::RANDOM);
                let lib = ws.join(&source_dir).join("src/lib.rs");
                let mut undo: Option<(PathBuf, Vec<u8>)> = None;
                match edit {
                    Edit::Probe => {
                        value += 1 + prng.below(3);
                        set_value(&lib, value, inline)?;
                    }
                    Edit::Body | Edit::TrailingComment | Edit::Blank | Edit::Touch => {
                        let directory = if prng.chance(500) { &source_dir } else { &tested_dir };
                        let files = rust_files(&ws.join(directory));
                        let file = files[prng.index(files.len())].clone();
                        undo = Some((file.clone(), std::fs::read(&file).map_err(|error| format!("read: {error}"))?));
                        neutral_edit(edit, &file, &mut prng, step)?;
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
                let (passed, compiled) = match probe_build(driver, &ws, &tested.name, &home, &target, true)? {
                    Outcome::Ran { passed, compiled } => (passed, compiled),
                    Outcome::NotBuilt(detail) | Outcome::OfflineCacheMissing(detail) | Outcome::NetworkUnavailable(detail) => {
                        let Some((file, bytes)) = undo.filter(|_| edit == Edit::Body) else {
                            return Err(format!("after {}: the build failed: {detail}", history.join(" > ")));
                        };
                        let _ = writeln!(summary, "note seed={seed} body edit in {} did not compile; undone", file.display());
                        std::fs::write(&file, bytes).map_err(|error| format!("write: {error}"))?;
                        history.pop();
                        continue;
                    }
                };
                let counts = per_edit.entry(edit).or_insert((0, 0));
                counts.0 += 1;
                counts.1 += compiled;
                if edit.neutral() && compiled > 0 {
                    let _ = writeln!(summary, "note seed={seed} {} {edit:?} rebuilt {compiled} crates", tested.name);
                }
                if passed != (value % 2 == 0) {
                    return Err(format!(
                        "after {}: probe value {value} expects {}, the incremental nanorust build {} (stale)",
                        history.join(" > "),
                        if value % 2 == 0 { "pass" } else { "fail" },
                        if passed { "passed" } else { "failed" }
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
                    "violation check=Incremental kind=CorpusIncremental seed={seed} canary=none: {} {} -> {}: {detail}\nkept: {}",
                    repo.display(),
                    source.name,
                    tested.name,
                    work.display()
                );
            }
        }
    }
    print!("{summary}");
    let rows: Vec<String> = per_edit
        .iter()
        .map(|(edit, (steps, rebuilt))| format!("{edit:?} {rebuilt}/{steps}"))
        .collect();
    println!(
        "incr-corpus {} seeds {}..{} ({} dependency pairs): crates rebuilt per edit: {}; {failures} failures",
        repo.display(),
        seeds.0,
        seeds.1,
        pairs.len(),
        rows.join(", ")
    );
    if failures == 0 { ExitCode::SUCCESS } else { ExitCode::FAILURE }
}
