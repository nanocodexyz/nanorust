use crate::Fallible;
use crate::Options;
use crate::checkout;
use crate::compiler::{self, Compiler, Dirs, Profile, Verb};
use crate::corpus::Repo;
use crate::measure;
use crate::report::{RUNTIME_TARGET_DENOMINATOR, RUNTIME_TARGET_NUMERATOR};
use std::collections::{BTreeMap, BTreeSet};
use std::os::unix::fs::PermissionsExt;
use std::path::{Path, PathBuf};
use std::process::Command;

pub const FALLBACKS_LISTED_MAX: usize = 20;
pub const EXECUTABLE_SEARCH_DEPTH_MAX: usize = 4;

#[derive(Clone, Copy)]
struct Site<'a> {
    options: &'a Options,
    repo: &'a Repo,
    source: &'a Path,
    profile: Profile,
}

pub struct BenchRow {
    pub repo: String,
    pub spec: String,
    pub case: String,
    pub ns: BTreeMap<Compiler, f64>,
}

fn bench_name(cargo_args: &[String]) -> Option<String> {
    let mut index = 0;
    while index < cargo_args.len() {
        if cargo_args[index] == "--bench" {
            return cargo_args.get(index + 1).cloned();
        }
        if let Some(name) = cargo_args[index].strip_prefix("--bench=") {
            return Some(name.to_string());
        }
        index += 1;
    }
    None
}

fn cell_dir(options: &Options, repo: &Repo, compiler: Compiler, profile: Profile) -> PathBuf {
    options
        .work
        .join("bench")
        .join(&repo.name)
        .join(format!("{}-{}", compiler.name(), profile.name()))
}

fn find_executable(profile_dir: &Path, name: &str) -> Fallible<PathBuf> {
    let prefix = format!("{}-", name.replace('-', "_"));
    let mut newest: Option<(std::time::SystemTime, PathBuf)> = None;
    let mut stack = vec![(profile_dir.to_path_buf(), 0usize)];
    while let Some((dir, depth)) = stack.pop() {
        let Ok(entries) = std::fs::read_dir(&dir) else { continue };
        for entry in entries.flatten() {
            let file_name = entry.file_name().to_string_lossy().to_string();
            let Ok(metadata) = entry.metadata() else { continue };
            if metadata.is_dir() {
                if depth < EXECUTABLE_SEARCH_DEPTH_MAX && file_name != "incremental" && !file_name.ends_with(".dSYM") {
                    stack.push((entry.path(), depth + 1));
                }
                continue;
            }
            let Some(hash) = file_name.strip_prefix(&prefix) else { continue };
            if hash.contains('.') || metadata.permissions().mode() & 0o111 == 0 {
                continue;
            }
            let Ok(modified) = metadata.modified() else { continue };
            if newest.as_ref().is_none_or(|(time, _)| modified > *time) {
                newest = Some((modified, entry.path()));
            }
        }
    }
    newest
        .map(|(_, path)| path)
        .ok_or_else(|| format!("no bench executable {prefix}* under {}", profile_dir.display()))
}

fn fallback_lines(log: &Path, compiler: Compiler) -> Vec<String> {
    let Some(marker) = compiler.fallback_marker() else {
        return Vec::new();
    };
    let Ok(text) = std::fs::read_to_string(log) else {
        return Vec::new();
    };
    text.lines()
        .filter(|line| line.contains(marker))
        .map(|line| line.trim().to_string())
        .collect()
}

fn last_lines(log: &Path, count: usize) -> String {
    let text = std::fs::read_to_string(log).unwrap_or_default();
    let tail: Vec<&str> = text.lines().rev().take(count).collect();
    tail.into_iter().rev().collect::<Vec<_>>().join(" | ")
}

fn build(site: Site, compiler: Compiler, cargo_args: &[String], name: &str) -> Fallible<PathBuf> {
    let Site {
        options,
        repo,
        source,
        profile,
    } = site;
    let base = cell_dir(options, repo, compiler, profile);
    let target = base.join("target");
    let store = base.join("store");
    let cache = base.join("cache");
    for dir in [&target, &store, &cache] {
        std::fs::create_dir_all(dir).map_err(|error| format!("{}: {error}", dir.display()))?;
    }
    let dirs = Dirs {
        source,
        target: &target,
        store: &store,
        cache: &cache,
        env: &repo.env,
    };
    let mut args = cargo_args.to_vec();
    if repo.build.iter().any(|arg| arg == "--locked") && !args.iter().any(|arg| arg == "--locked") {
        args.push("--locked".to_string());
    }
    let log = base.join("build.log");
    let command = compiler::command(&options.tools, compiler, profile, Verb::Build, &dirs, &args);
    let sample = measure::run(command, &log, options.timeout)?;
    let fallbacks = fallback_lines(&log, compiler);
    let exe = if sample.exit.ok() {
        find_executable(&target.join(profile.name()), name).ok()
    } else {
        None
    };
    println!(
        "bench_build repo={} profile={} compiler={} wall_ms={:.1} cpu_ms={:.1} fallbacks={} text_bytes={} exit={}",
        repo.name,
        profile.name(),
        compiler.name(),
        sample.wall_us as f64 / 1000.0,
        sample.cpu_us as f64 / 1000.0,
        fallbacks.len(),
        exe.as_deref().map_or("-".to_string(), measure::text_field),
        sample.exit.text(),
    );
    let distinct: BTreeSet<&String> = fallbacks.iter().collect();
    for line in distinct.into_iter().take(FALLBACKS_LISTED_MAX) {
        println!("fallback repo={} compiler={} line={line:?}", repo.name, compiler.name());
    }
    if !sample.exit.ok() {
        return Err(format!("build {}: {}", sample.exit.text(), last_lines(&log, 6)));
    }
    exe.ok_or_else(|| format!("no bench executable for {name} under {}", target.display()))
}

fn json_after<'a>(text: &'a str, key: &str) -> Option<&'a str> {
    let start = text.find(&format!("\"{key}\":"))? + key.len() + 3;
    Some(text[start..].trim_start())
}

fn json_string(text: &str, key: &str) -> Option<String> {
    let rest = json_after(text, key)?.strip_prefix('"')?;
    let mut out = String::new();
    let mut chars = rest.chars();
    while let Some(c) = chars.next() {
        match c {
            '"' => return Some(out),
            '\\' => out.push(chars.next()?),
            _ => out.push(c),
        }
    }
    None
}

fn median_ns(estimates: &str) -> Option<f64> {
    let median = json_after(estimates, "median")?;
    let value = json_after(median, "point_estimate")?;
    let end = value.find([',', '}']).unwrap_or(value.len());
    value[..end].trim().parse::<f64>().ok()
}

fn read_estimates(home: &Path) -> Fallible<BTreeMap<String, f64>> {
    let mut cases = BTreeMap::new();
    let mut stack = vec![home.to_path_buf()];
    while let Some(dir) = stack.pop() {
        let entries = std::fs::read_dir(&dir).map_err(|error| format!("{}: {error}", dir.display()))?;
        let mut children: Vec<PathBuf> = entries.flatten().map(|entry| entry.path()).filter(|path| path.is_dir()).collect();
        children.sort();
        if dir.file_name().is_some_and(|name| name == "new") {
            let benchmark = std::fs::read_to_string(dir.join("benchmark.json")).unwrap_or_default();
            let estimates = std::fs::read_to_string(dir.join("estimates.json")).unwrap_or_default();
            if let (Some(id), Some(ns)) = (json_string(&benchmark, "full_id"), median_ns(&estimates)) {
                cases.insert(id, ns);
            }
            continue;
        }
        stack.extend(children);
    }
    Ok(cases)
}

fn run_once(site: Site, compiler: Compiler, exe: &Path, filter: &[String], round: u64) -> Fallible<BTreeMap<String, f64>> {
    let Site {
        options,
        repo,
        source,
        profile,
    } = site;
    let base = cell_dir(options, repo, compiler, profile);
    let home = base.join(format!("criterion-{round}"));
    if home.exists() {
        checkout::remove(&home)?;
    }
    let mut command = Command::new(exe);
    command
        .current_dir(source)
        .env("CRITERION_HOME", &home)
        .envs(repo.env.iter().map(|(name, value)| (name.as_str(), value.as_str())))
        .arg("--bench")
        .arg("--noplot")
        .args(filter);
    let log = base.join(format!("run-{round}.log"));
    let sample = measure::run(command, &log, options.timeout)?;
    if !sample.exit.ok() {
        return Err(format!("{} {}: {}", exe.display(), sample.exit.text(), last_lines(&log, 4)));
    }
    let cases = read_estimates(&home)?;
    if cases.is_empty() {
        return Err(format!("no criterion estimates under {}", home.display()));
    }
    Ok(cases)
}

fn ratio(ns: &BTreeMap<Compiler, f64>, compiler: Compiler) -> Option<f64> {
    let base = *ns.get(&Compiler::Llvm)?;
    let value = *ns.get(&compiler)?;
    (base > 0.0).then_some(value / base)
}

fn within_target(ratio: f64) -> bool {
    ratio * RUNTIME_TARGET_DENOMINATOR as f64 <= RUNTIME_TARGET_NUMERATOR as f64
}

pub fn run(options: &Options, repo: &Repo, source: &Path, profile: Profile, compilers: &[Compiler], rows: &mut Vec<BenchRow>) -> usize {
    let site = Site {
        options,
        repo,
        source,
        profile,
    };
    let mut failures = 0;
    for spec in &repo.benches {
        let split = spec.iter().position(|arg| arg == "--").unwrap_or(spec.len());
        let cargo_args = &spec[..split];
        let filter = spec.get(split + 1..).unwrap_or(&[]);
        let label = spec.join(" ");
        let Some(name) = bench_name(cargo_args) else {
            println!("bench repo={} spec={label:?} status=no_bench_target", repo.name);
            failures += 1;
            continue;
        };
        let mut built: BTreeMap<Compiler, PathBuf> = BTreeMap::new();
        for &compiler in compilers {
            if let Err(reason) = options.tools.available(compiler) {
                println!("skip repo={} compiler={} reason={reason:?}", repo.name, compiler.name());
                continue;
            }
            match build(site, compiler, cargo_args, &name) {
                Ok(exe) => {
                    built.insert(compiler, exe);
                }
                Err(reason) => {
                    println!(
                        "bench repo={} profile={} spec={label:?} compiler={} status=build_failed reason={reason:?}",
                        repo.name,
                        profile.name(),
                        compiler.name(),
                    );
                    failures += 1;
                }
            }
        }
        let order: Vec<Compiler> = built.keys().copied().collect();
        let mut best: BTreeMap<String, BTreeMap<Compiler, f64>> = BTreeMap::new();
        for round in 0..options.runs {
            let mut ordered = order.clone();
            let count = ordered.len();
            if count > 0 {
                ordered.rotate_left(round as usize % count);
            }
            for compiler in ordered {
                match run_once(site, compiler, &built[&compiler], filter, round) {
                    Ok(cases) => {
                        for (case, ns) in cases {
                            let slot = best.entry(case).or_default().entry(compiler).or_insert(f64::INFINITY);
                            *slot = slot.min(ns);
                        }
                    }
                    Err(reason) => {
                        println!(
                            "bench repo={} profile={} spec={label:?} compiler={} round={round} status=run_failed reason={reason:?}",
                            repo.name,
                            profile.name(),
                            compiler.name(),
                        );
                        failures += 1;
                    }
                }
            }
        }
        for (case, ns) in &best {
            for (&compiler, &value) in ns {
                let vs_llvm = ratio(ns, compiler).map_or("-".to_string(), |r| format!("{r:.3}x"));
                println!(
                    "bench repo={} profile={} spec={label:?} case={case:?} compiler={} ns={value:.1} vs_llvm={vs_llvm}",
                    repo.name,
                    profile.name(),
                    compiler.name(),
                );
            }
        }
        for &compiler in order.iter().filter(|&&compiler| compiler != Compiler::Llvm) {
            let ratios: Vec<f64> = best.values().filter_map(|ns| ratio(ns, compiler)).collect();
            if ratios.is_empty() {
                continue;
            }
            let geomean = (ratios.iter().map(|r| r.ln()).sum::<f64>() / ratios.len() as f64).exp();
            let worst = ratios.iter().copied().fold(0.0, f64::max);
            println!(
                "bench_geomean repo={} profile={} spec={label:?} compiler={} cases={} vs_llvm={geomean:.3}x worst={worst:.3}x target_1_10x={}",
                repo.name,
                profile.name(),
                compiler.name(),
                ratios.len(),
                if within_target(geomean) { "pass" } else { "fail" },
            );
        }
        rows.extend(best.into_iter().map(|(case, ns)| BenchRow {
            repo: repo.name.clone(),
            spec: label.clone(),
            case,
            ns,
        }));
    }
    failures
}

pub fn markdown(rows: &[BenchRow]) -> String {
    let ns = |row: &BenchRow, compiler: Compiler| row.ns.get(&compiler).map_or("-".to_string(), |value| format!("{value:.1}"));
    let mut out = String::new();
    out.push_str("| repo | case | llvm_ns | forge_ns | nanorust_ns | nanorust / llvm | <=1.10x |\n");
    out.push_str("| --- | --- | ---: | ---: | ---: | ---: | --- |\n");
    let mut geomeans: BTreeMap<(&str, &str), Vec<f64>> = BTreeMap::new();
    for row in rows {
        let nanorust = ratio(&row.ns, Compiler::Nanorust);
        if let Some(value) = nanorust {
            geomeans.entry((&row.repo, &row.spec)).or_default().push(value);
        }
        out.push_str(&format!(
            "| {} | {} | {} | {} | {} | {} | {} |\n",
            row.repo,
            row.case,
            ns(row, Compiler::Llvm),
            ns(row, Compiler::Forge),
            ns(row, Compiler::Nanorust),
            nanorust.map_or("-".to_string(), |value| format!("{value:.2}x")),
            nanorust.map_or("-", |value| if within_target(value) { "PASS" } else { "FAIL" }),
        ));
    }
    for ((repo, _), ratios) in &geomeans {
        let geomean = (ratios.iter().map(|r| r.ln()).sum::<f64>() / ratios.len() as f64).exp();
        out.push_str(&format!(
            "| {repo} | geomean of {} | | | | {geomean:.2}x | {} |\n",
            ratios.len(),
            if within_target(geomean) { "PASS" } else { "FAIL" }
        ));
    }
    out
}
