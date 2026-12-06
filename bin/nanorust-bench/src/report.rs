use crate::Options;
use crate::bound::Bounds;
use crate::compiler::{Compiler, Profile};
use crate::measure::Sample;
use crate::timing::Scenario;
use std::collections::BTreeMap;

#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Debug)]
pub struct Key {
    pub repo: String,
    pub profile: Profile,
    pub scenario: Scenario,
    pub compiler: Compiler,
}

#[derive(Default, Debug)]
pub struct Cell {
    pub samples: Vec<Sample>,
    pub artifacts: u64,
    pub bytes: u64,
    pub fallbacks: u64,
    pub cold_failures: u64,
    pub components: Vec<Vec<(String, u64, u64)>>,
    pub backend_units: Option<(u64, u64)>,
}

#[derive(Clone, Copy, Debug)]
pub struct Spread {
    pub median: u64,
    pub min: u64,
    pub max: u64,
}

pub fn spread(values: &[u64]) -> Option<Spread> {
    if values.is_empty() {
        return None;
    }
    let mut sorted = values.to_vec();
    sorted.sort_unstable();
    let spread = Spread {
        median: sorted[(sorted.len() - 1) / 2],
        min: sorted[0],
        max: sorted[sorted.len() - 1],
    };
    assert!(spread.min <= spread.median && spread.median <= spread.max);
    Some(spread)
}

fn ok_samples(cell: &Cell) -> Vec<Sample> {
    cell.samples.iter().copied().filter(|sample| sample.exit.ok()).collect()
}

fn milliseconds(microseconds: u64) -> u64 {
    microseconds / 1000
}

fn seconds(microseconds: u64) -> String {
    if microseconds < 1000 {
        return format!("{microseconds} µs");
    }
    let milliseconds = microseconds / 1000;
    if milliseconds < 1000 {
        format!("{milliseconds} ms")
    } else {
        format!("{}.{:02} s", milliseconds / 1000, (milliseconds % 1000) / 10)
    }
}

fn mebibytes(bytes: u64) -> String {
    let tenths = bytes * 10 / (1024 * 1024);
    format!("{}.{} MiB", tenths / 10, tenths % 10)
}

pub fn line(key: &Key, cell: &Cell) -> String {
    let samples = ok_samples(cell);
    let wall = spread(&samples.iter().map(|sample| milliseconds(sample.wall_us)).collect::<Vec<_>>());
    let cpu = spread(&samples.iter().map(|sample| milliseconds(sample.cpu_us)).collect::<Vec<_>>());
    let mut text = format!(
        "result repo={} compiler={} profile={} scenario={} runs={} ok={}",
        key.repo,
        key.compiler.name(),
        key.profile.name(),
        key.scenario.name(),
        cell.samples.len(),
        samples.len()
    );
    if let (Some(wall), Some(cpu)) = (wall, cpu) {
        text.push_str(&format!(
            " wall_ms={} wall_ms_min={} wall_ms_max={} cpu_ms={} cpu_ms_min={} cpu_ms_max={}",
            wall.median, wall.min, wall.max, cpu.median, cpu.min, cpu.max
        ));
    }
    if key.scenario == Scenario::Cold {
        text.push_str(&format!(
            " artifacts={} artifact_bytes={} fallbacks={}",
            cell.artifacts, cell.bytes, cell.fallbacks
        ));
        if let Some((nanorust, llvm)) = cell.backend_units {
            text.push_str(&format!(" nanorust_units={nanorust} llvm_units={llvm}"));
        }
    }
    text
}

fn time_cell(cell: Option<&Cell>, pick: fn(&Sample) -> u64) -> String {
    let Some(cell) = cell.filter(|cell| !cell.samples.is_empty()) else {
        return "-".to_string();
    };
    let samples = ok_samples(cell);
    let Some(spread) = spread(&samples.iter().map(pick).collect::<Vec<_>>()) else {
        return format!("failed {}/{}", cell.samples.len() - samples.len(), cell.samples.len());
    };
    if spread.min == spread.max {
        return seconds(spread.median);
    }
    format!("{} ({}–{})", seconds(spread.median), seconds(spread.min), seconds(spread.max))
}

fn median_us(cell: Option<&Cell>) -> Option<u64> {
    let samples = ok_samples(cell?);
    spread(&samples.iter().map(|sample| sample.wall_us).collect::<Vec<_>>()).map(|spread| spread.median)
}

fn ratio(numerator: u64, denominator: u64) -> String {
    if denominator == 0 {
        return "-".to_string();
    }
    let tenths = numerator * 10 / denominator;
    format!("{}.{}x", tenths / 10, tenths % 10)
}

pub const TARGET_SPEEDUP: u64 = 10;

fn shown(value: Option<u64>, ran: bool) -> String {
    match (value, ran) {
        (Some(value), _) => seconds(value),
        (None, true) => "fail".to_string(),
        (None, false) => "-".to_string(),
    }
}

fn scenario_rows(results: &BTreeMap<Key, Cell>, bounds: &BTreeMap<(String, Profile), Bounds>) -> Vec<(String, Profile, Scenario)> {
    let mut rows: Vec<(String, Profile, Scenario)> = results.keys().map(|key| (key.repo.clone(), key.profile, key.scenario)).collect();
    rows.dedup();
    rows.retain(|(repo, profile, scenario)| {
        bounds.contains_key(&(repo.clone(), *profile))
            && results
                .iter()
                .any(|(key, cell)| &key.repo == repo && key.profile == *profile && key.scenario == *scenario && !cell.samples.is_empty())
    });
    rows
}

pub fn scenarios(results: &BTreeMap<Key, Cell>, bounds: &BTreeMap<(String, Profile), Bounds>, markdown: bool) {
    let rows = scenario_rows(results, bounds);
    let wall = |repo: &str, profile: Profile, scenario: Scenario, compiler: Compiler| {
        median_us(results.get(&Key {
            repo: repo.to_string(),
            profile,
            scenario,
            compiler,
        }))
    };
    let ran = |repo: &str, profile: Profile, scenario: Scenario, compiler: Compiler| {
        results
            .get(&Key {
                repo: repo.to_string(),
                profile,
                scenario,
                compiler,
            })
            .is_some_and(|cell| !cell.samples.is_empty())
    };
    if markdown {
        println!();
        println!("| repo | scenario | llvm | forge | nanorust | bound | nanorust / bound | llvm / nanorust | 10x |");
        println!("|---|---|---:|---:|---:|---:|---:|---:|---|");
        for (repo, profile, scenario) in &rows {
            let bound = bounds[&(repo.clone(), *profile)].scenario_us(*scenario);
            let llvm = wall(repo, *profile, *scenario, Compiler::Llvm);
            let forge = wall(repo, *profile, *scenario, Compiler::Forge);
            let nanorust = wall(repo, *profile, *scenario, Compiler::Nanorust);
            let over = nanorust.map(|value| ratio(value, bound.max(1))).unwrap_or_else(|| "-".to_string());
            let speedup = match (llvm, nanorust) {
                (Some(llvm), Some(nanorust)) => ratio(llvm, nanorust.max(1)),
                _ => "-".to_string(),
            };
            let met = match (llvm, nanorust) {
                (Some(llvm), Some(nanorust)) if nanorust * TARGET_SPEEDUP <= llvm => "yes",
                (Some(_), Some(_)) => "no",
                _ => "-",
            };
            println!(
                "| {repo} | {} {} | {} | {} | {} | {} | {over} | {speedup} | {met} |",
                scenario.name(),
                profile.name(),
                shown(llvm, ran(repo, *profile, *scenario, Compiler::Llvm)),
                shown(forge, ran(repo, *profile, *scenario, Compiler::Forge)),
                shown(nanorust, ran(repo, *profile, *scenario, Compiler::Nanorust)),
                seconds(bound)
            );
        }
        println!();
    }
    for ((repo, profile), bound) in bounds {
        for scenario in [
            Scenario::Noop,
            Scenario::Worktree,
            Scenario::Edit,
            Scenario::Comment,
            Scenario::Cold,
        ] {
            println!(
                "bound repo={repo} profile={} scenario={} bound_us={} basis={:?}",
                profile.name(),
                scenario.name(),
                bound.scenario_us(scenario),
                bound.basis(scenario)
            );
        }
    }
}

pub fn components(results: &BTreeMap<Key, Cell>, markdown: bool) {
    let mut lines = Vec::new();
    for (key, cell) in results {
        let mut names: Vec<&String> = cell.components.iter().flatten().map(|(name, _, _)| name).collect();
        names.sort();
        names.dedup();
        for name in names {
            let walls: Vec<u64> = cell
                .components
                .iter()
                .filter_map(|run| run.iter().find(|(n, _, _)| n == name).map(|(_, wall, _)| *wall))
                .collect();
            let bounds: Vec<u64> = cell
                .components
                .iter()
                .filter_map(|run| run.iter().find(|(n, _, _)| n == name).map(|(_, _, bound)| *bound))
                .collect();
            let (Some(wall), Some(bound)) = (spread(&walls), spread(&bounds)) else {
                continue;
            };
            lines.push((key.clone(), name.clone(), wall.median, bound.median));
        }
    }
    if markdown && !lines.is_empty() {
        println!("| repo | scenario | compiler | component | wall | bound | wall / bound |");
        println!("|---|---|---|---|---:|---:|---:|");
        for (key, name, wall, bound) in &lines {
            println!(
                "| {} | {} {} | {} | {name} | {} | {} | {} |",
                key.repo,
                key.scenario.name(),
                key.profile.name(),
                key.compiler.name(),
                seconds(*wall),
                seconds(*bound),
                ratio(*wall, (*bound).max(1))
            );
        }
        println!();
    }
    for (key, name, wall, bound) in &lines {
        println!(
            "component repo={} profile={} scenario={} compiler={} name={name} wall_us={wall} bound_us={bound}",
            key.repo,
            key.profile.name(),
            key.scenario.name(),
            key.compiler.name()
        );
    }
}

pub fn timing(options: &Options, results: &BTreeMap<Key, Cell>, bounds: &BTreeMap<(String, Profile), Bounds>, skips: &[String]) {
    let compilers: Vec<Compiler> = options
        .compilers
        .iter()
        .copied()
        .filter(|&compiler| options.tools.available(compiler).is_ok())
        .collect();
    if options.markdown {
        println!();
        let mut header = String::from("| repo | profile | scenario |");
        let mut rule = String::from("|---|---|---|");
        for compiler in &compilers {
            header.push_str(&format!(" {0} wall | {0} cpu |", compiler.name()));
            rule.push_str("---:|---:|");
        }
        println!("{header}");
        println!("{rule}");
        let mut rows: Vec<(String, Profile, Scenario)> = results.keys().map(|key| (key.repo.clone(), key.profile, key.scenario)).collect();
        rows.dedup();
        for (repo, profile, scenario) in &rows {
            let mut row = format!("| {repo} | {} | {} |", profile.name(), scenario.name());
            for &compiler in &compilers {
                let key = Key {
                    repo: repo.clone(),
                    profile: *profile,
                    scenario: *scenario,
                    compiler,
                };
                let cell = results.get(&key);
                row.push_str(&format!(
                    " {} | {} |",
                    time_cell(cell, |sample| sample.wall_us),
                    time_cell(cell, |sample| sample.cpu_us)
                ));
            }
            println!("{row}");
        }
        println!();
        let mut header = String::from("| repo | profile |");
        let mut rule = String::from("|---|---|");
        for compiler in &compilers {
            header.push_str(&format!(" {} size |", compiler.name()));
            rule.push_str("---:|");
        }
        println!("{header}");
        println!("{rule}");
        let mut sized: Vec<(String, Profile)> = rows.iter().map(|(repo, profile, _)| (repo.clone(), *profile)).collect();
        sized.dedup();
        for (repo, profile) in &sized {
            let mut row = format!("| {repo} | {} |", profile.name());
            for &compiler in &compilers {
                let key = Key {
                    repo: repo.clone(),
                    profile: *profile,
                    scenario: Scenario::Cold,
                    compiler,
                };
                match results.get(&key) {
                    Some(cell) if cell.artifacts > 0 => row.push_str(&format!(" {} ({} files) |", mebibytes(cell.bytes), cell.artifacts)),
                    _ => row.push_str(" - |"),
                }
            }
            println!("{row}");
        }
        println!();
    }
    scenarios(results, bounds, options.markdown);
    components(results, options.markdown);
    for line in skips {
        println!("{line}");
    }
    for (key, cell) in results {
        println!("{}", line(key, cell));
    }
}

pub const RUNTIME_TARGET_NUMERATOR: u128 = 110;
pub const RUNTIME_TARGET_DENOMINATOR: u128 = 100;

pub struct RuntimeRow {
    pub repo: String,
    pub profile: Profile,
    pub spec: String,
    pub llvm_us: Option<u128>,
    pub forge_us: Option<u128>,
    pub nanorust_us: Option<u128>,
    pub llvm_hash: Option<u64>,
    pub forge_hash: Option<u64>,
    pub nanorust_hash: Option<u64>,
}

fn runtime_ms(us: Option<u128>) -> String {
    match us {
        Some(us) => format!("{:.1} ms", us as f64 / 1000.0),
        None => "-".to_string(),
    }
}

pub fn runtime_markdown(rows: &[RuntimeRow]) -> String {
    let mut out = String::new();
    let multi_profile = rows.iter().map(|row| row.profile).collect::<std::collections::BTreeSet<_>>().len() > 1;
    if multi_profile {
        out.push_str("| repo | profile | spec | llvm_ms | forge_ms | nanorust_ms | nanorust / llvm | <=1.10x | hash_match |\n");
        out.push_str("| --- | --- | --- | ---: | ---: | ---: | ---: | --- | --- |\n");
    } else {
        out.push_str("| repo | spec | llvm_ms | forge_ms | nanorust_ms | nanorust / llvm | <=1.10x | hash_match |\n");
        out.push_str("| --- | --- | ---: | ---: | ---: | ---: | --- | --- |\n");
    }
    for row in rows {
        let ratio = match (row.nanorust_us, row.llvm_us) {
            (Some(nr), Some(lv)) if lv > 0 => format!("{:.2}x", nr as f64 / lv as f64),
            _ => "-".to_string(),
        };
        let target = match (row.nanorust_us, row.llvm_us) {
            (Some(nr), Some(lv)) if lv > 0 => {
                if nr * RUNTIME_TARGET_DENOMINATOR <= lv * RUNTIME_TARGET_NUMERATOR {
                    "PASS"
                } else {
                    "FAIL"
                }
            }
            _ => "-",
        };
        let hash_match = match (row.llvm_hash, row.nanorust_hash, row.forge_hash) {
            (Some(lv), Some(nr), Some(fg)) => {
                if nr == lv && fg == lv {
                    "yes"
                } else if nr == lv {
                    "nr=yes,forge=NO"
                } else {
                    "NO"
                }
            }
            (Some(lv), Some(nr), None) => {
                if nr == lv {
                    "yes"
                } else {
                    "NO"
                }
            }
            (Some(lv), None, Some(fg)) => {
                if fg == lv {
                    "forge=yes"
                } else {
                    "forge=NO"
                }
            }
            _ => "-",
        };
        if multi_profile {
            out.push_str(&format!(
                "| {} | {} | `{}` | {} | {} | {} | {} | {} | {} |\n",
                row.repo,
                row.profile.name(),
                row.spec,
                runtime_ms(row.llvm_us),
                runtime_ms(row.forge_us),
                runtime_ms(row.nanorust_us),
                ratio,
                target,
                hash_match,
            ));
        } else {
            out.push_str(&format!(
                "| {} | `{}` | {} | {} | {} | {} | {} | {} |\n",
                row.repo,
                row.spec,
                runtime_ms(row.llvm_us),
                runtime_ms(row.forge_us),
                runtime_ms(row.nanorust_us),
                ratio,
                target,
                hash_match,
            ));
        }
    }
    out
}
