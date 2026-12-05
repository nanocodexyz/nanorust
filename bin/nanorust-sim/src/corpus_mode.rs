use crate::toolchain::run_command;
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::Duration;

pub const VERIFY_TIMEOUT_SECONDS: u64 = 7200;
pub const DIFFERENCES_SHOWN_MAX: usize = 5;

#[derive(Clone, Debug)]
pub struct Repo {
    pub name: String,
    pub commit: String,
    pub test: Vec<String>,
    pub runs: Vec<Vec<String>>,
}

#[derive(Clone, Debug)]
pub struct Verdict {
    pub repo: String,
    pub what: String,
    pub result: String,
    pub detail: String,
}

pub fn parse(text: &str) -> Result<Vec<Repo>, String> {
    let mut repos = Vec::new();
    for line in text.lines().map(str::trim).filter(|line| line.starts_with("repo ")) {
        let mut repo = Repo {
            name: String::new(),
            commit: String::new(),
            test: Vec::new(),
            runs: Vec::new(),
        };
        for field in line.split_whitespace().skip(1) {
            let Some((key, value)) = field.split_once('=') else {
                return Err(format!("field without '=': {field}"));
            };
            let args: Vec<String> = value.split(',').filter(|arg| !arg.is_empty()).map(str::to_string).collect();
            match key {
                "name" => repo.name = value.to_string(),
                "commit" => repo.commit = value.to_string(),
                "test" => repo.test = args,
                "run" => repo.runs.push(args),
                _ => {}
            }
        }
        if repo.name.is_empty() {
            return Err(format!("repo without a name: {line}"));
        }
        repos.push(repo);
    }
    Ok(repos)
}

fn head(dir: &Path) -> String {
    Command::new("git")
        .current_dir(dir)
        .args(["rev-parse", "--short=12", "HEAD"])
        .output()
        .ok()
        .filter(|output| output.status.success())
        .map(|output| String::from_utf8_lossy(&output.stdout).trim().to_string())
        .unwrap_or_else(|| "unknown".to_string())
}

fn verify(nanorust: &Path, dir: &Path, arguments: &[String]) -> (String, String) {
    let mut command = Command::new(nanorust);
    command.current_dir(dir).arg("verify").args(arguments);
    let outcome = match run_command(&mut command, Duration::from_secs(VERIFY_TIMEOUT_SECONDS)) {
        Ok(outcome) => outcome,
        Err(error) => return ("HARNESS".to_string(), error),
    };
    if outcome.status == "timeout" {
        return ("TIMEOUT".to_string(), format!("verify ran past {VERIFY_TIMEOUT_SECONDS} s"));
    }
    let lines: Vec<&str> = outcome.stdout.lines().collect();
    let Some(position) = lines.iter().position(|line| {
        line.starts_with("nanorust verify: AGREE") || line.starts_with("nanorust verify: DISAGREE") || line.contains("BUILD-FAILED")
    }) else {
        let tail: Vec<&str> = outcome.stderr.lines().rev().take(3).collect();
        return (
            "HARNESS".to_string(),
            format!("{}: no verdict; {}", outcome.status, tail.join(" | ")),
        );
    };
    let line = lines[position].trim_start_matches("nanorust verify: ");
    let (verdict, rest) = line.split_once(';').unwrap_or((line, ""));
    let mut detail = rest.trim().to_string();
    let mut differences: Vec<&str> = lines[position + 1..]
        .iter()
        .map(|line| line.trim())
        .filter(|line| !line.is_empty())
        .collect();
    if verdict.contains("BUILD-FAILED") {
        differences = lines[..position]
            .iter()
            .filter(|line| line.contains("build failed"))
            .map(|line| line.trim())
            .collect();
    }
    for difference in differences.iter().take(DIFFERENCES_SHOWN_MAX) {
        detail.push_str("; ");
        detail.push_str(difference);
    }
    (verdict.trim().to_string(), detail)
}

pub fn run(corpus: &Path, root: &Path, only: &[String], nanorust: &Path) -> Result<Vec<Verdict>, String> {
    let text = std::fs::read_to_string(corpus).map_err(|error| format!("{}: {error}", corpus.display()))?;
    let mut verdicts = Vec::new();
    for repo in parse(&text)? {
        if !only.is_empty() && !only.contains(&repo.name) {
            continue;
        }
        let dir = root.join(&repo.name);
        if !dir.is_dir() {
            verdicts.push(Verdict {
                repo: repo.name.clone(),
                what: "checkout".to_string(),
                result: "MISSING".to_string(),
                detail: dir.display().to_string(),
            });
            continue;
        }
        let at = head(&dir);
        let pinned = if repo.commit.starts_with(&at) {
            "pinned commit".to_string()
        } else {
            format!("checkout {at}, corpus pins {}", &repo.commit[..repo.commit.len().min(12)])
        };
        let mut jobs: Vec<(String, Vec<String>)> = vec![(
            "test".to_string(),
            std::iter::once("test".to_string()).chain(repo.test.clone()).collect(),
        )];
        for spec in &repo.runs {
            jobs.push((
                format!("run {}", spec.join(" ")),
                std::iter::once("run".to_string()).chain(spec.clone()).collect(),
            ));
        }
        for (what, arguments) in jobs {
            eprintln!("corpus {}: nanorust verify {}", repo.name, arguments.join(" "));
            let (result, detail) = verify(nanorust, &dir, &arguments);
            println!("corpus {} {what}: {result}; {detail}; {pinned}", repo.name);
            verdicts.push(Verdict {
                repo: repo.name.clone(),
                what,
                result,
                detail: format!("{detail}; {pinned}"),
            });
        }
    }
    Ok(verdicts)
}

pub fn workspace_head() -> String {
    head(Path::new("."))
}

pub fn append_scoreboard(path: &PathBuf, rows: &[[String; 5]]) -> Result<(), String> {
    let fresh = !path.exists();
    if let Some(parent) = path.parent() {
        std::fs::create_dir_all(parent).map_err(|error| format!("{}: {error}", parent.display()))?;
    }
    let mut file = std::fs::OpenOptions::new()
        .create(true)
        .append(true)
        .open(path)
        .map_err(|error| format!("{}: {error}", path.display()))?;
    let mut text = String::new();
    if fresh {
        text.push_str("| nanorust | kind | what | scope | result | detail |\n|---|---|---|---|---|---|\n");
    }
    let head = workspace_head();
    for row in rows {
        let cells: Vec<String> = row.iter().map(|cell| cell.replace('|', "/").replace('\n', " ")).collect();
        text.push_str(&format!("| {head} | {} |\n", cells.join(" | ")));
    }
    file.write_all(text.as_bytes())
        .map_err(|error| format!("{}: {error}", path.display()))
}
