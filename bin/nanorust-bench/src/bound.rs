use crate::Fallible;
use crate::compiler::Profile;
use crate::timing::Scenario;
use std::collections::BTreeSet;
use std::path::{Path, PathBuf};
use std::time::Instant;

pub const EDIT_BOUND_US: u64 = 50_000;
pub const BOUND_REPEATS: u64 = 3;
pub const COMPONENT_PREFIX: &str = "nanorust-component ";

#[derive(Clone, Debug, Default)]
pub struct Bounds {
    pub inputs: u64,
    pub outputs: u64,
    pub noop_us: u64,
    pub worktree_us: u64,
    pub units: u64,
    pub frontend_sum_us: u64,
    pub frontend_max_us: u64,
    pub frontend_max_unit: String,
    pub jobs: u64,
}

impl Bounds {
    pub fn cold_us(&self) -> u64 {
        (self.frontend_sum_us / self.jobs.max(1)).max(self.frontend_max_us)
    }

    pub fn scenario_us(&self, scenario: Scenario) -> u64 {
        match scenario {
            Scenario::Noop => self.noop_us,
            Scenario::Worktree => self.worktree_us,
            Scenario::Edit => EDIT_BOUND_US,
            Scenario::Comment => self.noop_us,
            Scenario::Cold => self.cold_us(),
        }
    }

    pub fn basis(&self, scenario: Scenario) -> String {
        match scenario {
            Scenario::Noop => format!("stat of {} inputs", self.inputs),
            Scenario::Worktree => format!("hardlink of {} outputs", self.outputs),
            Scenario::Edit => "plan floor: check, lower, generate and patch one body".to_string(),
            Scenario::Comment => format!("as no-op, only a comment changed: stat of {} inputs", self.inputs),
            Scenario::Cold => format!(
                "max(front end {} ms over {} units / {} jobs, largest front end {} {} ms)",
                self.frontend_sum_us / 1000,
                self.units,
                self.jobs,
                self.frontend_max_unit,
                self.frontend_max_us / 1000
            ),
        }
    }

    pub fn merge_min(&mut self, other: &Bounds) {
        if self.jobs == 0 {
            *self = other.clone();
            return;
        }
        self.noop_us = self.noop_us.min(other.noop_us);
        self.worktree_us = self.worktree_us.min(other.worktree_us);
        if other.cold_us() < self.cold_us() {
            self.frontend_sum_us = other.frontend_sum_us;
            self.frontend_max_us = other.frontend_max_us;
            self.frontend_max_unit = other.frontend_max_unit.clone();
        }
    }
}

fn dep_paths(text: &str, inputs: &mut BTreeSet<PathBuf>) {
    for line in text.lines() {
        let Some((_, deps)) = line.split_once(": ") else { continue };
        let mut current = String::new();
        let mut escaped = false;
        for character in deps.chars() {
            if escaped {
                current.push(character);
                escaped = false;
            } else if character == '\\' {
                escaped = true;
            } else if character.is_whitespace() {
                if !current.is_empty() {
                    inputs.insert(PathBuf::from(std::mem::take(&mut current)));
                }
            } else {
                current.push(character);
            }
        }
        if !current.is_empty() {
            inputs.insert(PathBuf::from(current));
        }
    }
}

fn inputs(profile_dir: &Path) -> Vec<PathBuf> {
    let mut found = BTreeSet::new();
    for dir in [profile_dir.join("deps"), profile_dir.to_path_buf()] {
        let Ok(entries) = std::fs::read_dir(&dir) else { continue };
        let mut names: Vec<PathBuf> = entries.flatten().map(|entry| entry.path()).collect();
        names.sort();
        for path in names {
            if path.extension().is_some_and(|extension| extension == "d")
                && let Ok(text) = std::fs::read_to_string(&path)
            {
                dep_paths(&text, &mut found);
            }
        }
    }
    found.into_iter().filter(|path| path.is_absolute()).collect()
}

fn outputs(profile_dir: &Path) -> Vec<PathBuf> {
    let Ok(entries) = std::fs::read_dir(profile_dir) else {
        return Vec::new();
    };
    let mut files: Vec<PathBuf> = Vec::new();
    for entry in entries.flatten() {
        let Ok(meta) = entry.metadata() else { continue };
        if !meta.is_file() {
            continue;
        }
        let name = entry.file_name().to_string_lossy().to_string();
        let executable = std::os::unix::fs::PermissionsExt::mode(&meta.permissions()) & 0o111 != 0;
        let library = name.ends_with(".so") || name.ends_with(".dylib") || name.ends_with(".a") || name.ends_with(".rlib");
        if (executable && !name.contains('.')) || library {
            files.push(entry.path());
        }
    }
    files.sort();
    files
}

fn stat_sweep_us(paths: &[PathBuf]) -> u64 {
    let mut best = u64::MAX;
    for _ in 0..BOUND_REPEATS {
        let start = Instant::now();
        for path in paths {
            let _ = std::fs::symlink_metadata(path);
        }
        best = best.min(start.elapsed().as_micros() as u64);
    }
    best
}

fn link_sweep_us(paths: &[PathBuf], scratch: &Path) -> Fallible<u64> {
    let mut best = u64::MAX;
    for _ in 0..BOUND_REPEATS {
        crate::checkout::remove(scratch)?;
        std::fs::create_dir_all(scratch).map_err(|error| format!("{}: {error}", scratch.display()))?;
        let start = Instant::now();
        for (index, path) in paths.iter().enumerate() {
            std::fs::hard_link(path, scratch.join(index.to_string())).map_err(|error| format!("link {}: {error}", path.display()))?;
        }
        best = best.min(start.elapsed().as_micros() as u64);
    }
    crate::checkout::remove(scratch)?;
    Ok(best)
}

fn seconds_us(text: &str) -> Option<u64> {
    let value = text.trim().trim_end_matches(',').parse::<f64>().ok()?;
    (value >= 0.0).then_some((value * 1_000_000.0) as u64)
}

pub fn frontends(html: &str) -> Vec<(String, u64)> {
    let mut units = Vec::new();
    let mut name = String::new();
    let mut in_frontend = false;
    let mut start = None;
    for line in html.lines() {
        let line = line.trim();
        if let Some(rest) = line.strip_prefix("\"name\": ") {
            name = rest.trim_end_matches(',').trim_matches('"').to_string();
            in_frontend = false;
        } else if line.starts_with("\"frontend\"") {
            in_frontend = true;
            start = None;
        } else if in_frontend && let Some(rest) = line.strip_prefix("\"start\": ") {
            start = seconds_us(rest);
        } else if in_frontend && let Some(rest) = line.strip_prefix("\"end\": ") {
            if let (Some(begin), Some(end)) = (start, seconds_us(rest)) {
                units.push((name.clone(), end.saturating_sub(begin)));
            }
            in_frontend = false;
        }
    }
    units
}

pub fn measure(target: &Path, profile: Profile, jobs: u64) -> Fallible<Bounds> {
    assert!(jobs > 0);
    let profile_dir = target.join(profile.name());
    let inputs = inputs(&profile_dir);
    let outputs = outputs(&profile_dir);
    let html = std::fs::read_to_string(target.join("cargo-timings/cargo-timing.html")).unwrap_or_default();
    let units = frontends(&html);
    let (frontend_max_unit, frontend_max_us) = units
        .iter()
        .max_by_key(|(name, us)| (*us, name.clone()))
        .cloned()
        .unwrap_or_default();
    Ok(Bounds {
        inputs: inputs.len() as u64,
        outputs: outputs.len() as u64,
        noop_us: stat_sweep_us(&inputs),
        worktree_us: link_sweep_us(&outputs, &target.join("bound-links"))?,
        units: units.len() as u64,
        frontend_sum_us: units.iter().map(|(_, us)| us).sum(),
        frontend_max_us,
        frontend_max_unit,
        jobs,
    })
}

pub fn components(log: &Path) -> Vec<(String, u64, u64)> {
    let Ok(text) = std::fs::read_to_string(log) else {
        return Vec::new();
    };
    let mut found: std::collections::BTreeMap<String, (u64, u64)> = std::collections::BTreeMap::new();
    for line in text.lines() {
        let Some(at) = line.find(COMPONENT_PREFIX) else { continue };
        let mut name = None;
        let mut wall = 0;
        let mut bound = 0;
        for field in line[at + COMPONENT_PREFIX.len()..].split_whitespace() {
            match field.split_once('=') {
                Some(("name", value)) => name = Some(value.to_string()),
                Some(("wall_us", value)) => wall = value.parse().unwrap_or(0),
                Some(("bound_us", value)) => bound = value.parse().unwrap_or(0),
                _ => {}
            }
        }
        if let Some(name) = name {
            let entry = found.entry(name).or_default();
            entry.0 += wall;
            entry.1 += bound;
        }
    }
    found.into_iter().map(|(name, (wall, bound))| (name, wall, bound)).collect()
}
