use crate::Options;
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

pub fn timing(options: &Options, results: &BTreeMap<Key, Cell>, skips: &[String]) {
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
    for line in skips {
        println!("{line}");
    }
    for (key, cell) in results {
        println!("{}", line(key, cell));
    }
}
