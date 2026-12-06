use std::collections::BTreeMap;

pub const DIFFERENCES_MAX: usize = 20;
pub const LINE_BYTES_MAX: usize = 200;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Kind {
    Tests,
    Exact,
}

#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Outcome {
    pub exit: i32,
    pub timed_out: bool,
    pub stdout: String,
    pub stderr: String,
}

const CARGO_STATUS: [&str; 16] = [
    "Compiling",
    "Finished",
    "Running",
    "Doc-tests",
    "Fresh",
    "Blocking",
    "Waiting",
    "Checking",
    "Downloading",
    "Downloaded",
    "Updating",
    "Locking",
    "Adding",
    "Executable",
    "Packaging",
    "Building",
];

pub fn kind_of(subcommand: &str) -> Kind {
    match subcommand {
        "test" | "t" | "nextest" => Kind::Tests,
        _ => Kind::Exact,
    }
}

fn cargo_status(line: &str) -> bool {
    let trimmed = line.trim_start();
    line.len() > trimmed.len() && CARGO_STATUS.iter().any(|word| trimmed.starts_with(word))
}

fn without_thread_id(line: &str) -> String {
    let Some(start) = line.find("thread '") else {
        return line.to_string();
    };
    let after = &line[start + "thread '".len()..];
    let Some(close) = after.find("' (") else { return line.to_string() };
    let rest = &after[close + 3..];
    let digits = rest.bytes().take_while(u8::is_ascii_digit).count();
    if digits == 0 || !rest[digits..].starts_with(')') {
        return line.to_string();
    }
    format!("{}thread '{}'{}", &line[..start], &after[..close], &rest[digits + 1..])
}

fn cargo_running(line: &str) -> bool {
    let trimmed = line.trim_start();
    line.len() > trimmed.len() && trimmed.starts_with("Running ")
}

pub fn normalize_stderr(text: &str) -> String {
    let lines: Vec<&str> = text.lines().collect();
    let program = lines.iter().rposition(|line| cargo_running(line)).map_or(0, |index| index + 1);
    let mut out = String::new();
    for line in &lines[program..] {
        if cargo_status(line) || line.starts_with("nanorust:") {
            continue;
        }
        out.push_str(&without_thread_id(line));
        out.push('\n');
    }
    out
}

pub fn test_results(stdout: &str) -> BTreeMap<String, String> {
    let mut results = BTreeMap::new();
    for line in stdout.lines() {
        let Some(rest) = line.strip_prefix("test ") else { continue };
        let Some((name, result)) = rest.rsplit_once(" ... ") else {
            continue;
        };
        results.insert(name.to_string(), result.trim().to_string());
    }
    results
}

const DURATION_UNITS: [&str; 6] = ["ns", "µs", "us", "ms", "s", "m"];

pub fn without_durations(text: &str) -> String {
    if nanorust_sim_core::armed(nanorust_sim_core::Canary::VerifyKeepsDurations) {
        return text.to_string();
    }
    let bytes = text.as_bytes();
    let mut out = String::with_capacity(text.len());
    let mut index = 0usize;
    let mut copied = 0usize;
    while index < bytes.len() {
        let starts =
            bytes[index].is_ascii_digit() && (index == 0 || !(bytes[index - 1].is_ascii_alphanumeric() || bytes[index - 1] == b'.'));
        if !starts {
            index += 1;
            continue;
        }
        let mut end = index;
        while end < bytes.len() && bytes[end].is_ascii_digit() {
            end += 1;
        }
        let mut fraction = false;
        if end + 1 < bytes.len() && bytes[end] == b'.' && bytes[end + 1].is_ascii_digit() {
            fraction = true;
            end += 1;
            while end < bytes.len() && bytes[end].is_ascii_digit() {
                end += 1;
            }
        }
        let unit = DURATION_UNITS
            .iter()
            .find(|unit| text[end..].starts_with(**unit) && !text[end + unit.len()..].chars().next().is_some_and(char::is_alphanumeric));
        match unit {
            Some(unit) if fraction || (*unit != "s" && *unit != "m") => {
                out.push_str(&text[copied..index]);
                out.push_str("<duration>");
                index = end + unit.len();
                copied = index;
            }
            _ => index = end.max(index + 1),
        }
    }
    out.push_str(&text[copied..]);
    out
}

fn clip(line: &str) -> String {
    if line.len() <= LINE_BYTES_MAX {
        return line.to_string();
    }
    let mut end = LINE_BYTES_MAX;
    while !line.is_char_boundary(end) {
        end -= 1;
    }
    format!("{}...", &line[..end])
}

fn first_difference(what: &str, left: &str, right: &str) -> Option<String> {
    if left == right {
        return None;
    }
    let left_lines: Vec<&str> = left.lines().collect();
    let right_lines: Vec<&str> = right.lines().collect();
    let index = left_lines
        .iter()
        .zip(&right_lines)
        .position(|(a, b)| a != b)
        .unwrap_or(left_lines.len().min(right_lines.len()));
    Some(format!(
        "{what} differs at line {}: llvm {:?} | nanorust {:?} ({} vs {} lines)",
        index + 1,
        clip(left_lines.get(index).copied().unwrap_or("<end>")),
        clip(right_lines.get(index).copied().unwrap_or("<end>")),
        left_lines.len(),
        right_lines.len()
    ))
}

pub fn compare(kind: Kind, llvm: &Outcome, nanorust: &Outcome) -> Vec<String> {
    let mut differences = Vec::new();
    if llvm.timed_out != nanorust.timed_out {
        differences.push(format!("timed out: llvm {} | nanorust {}", llvm.timed_out, nanorust.timed_out));
    }
    if llvm.exit != nanorust.exit {
        differences.push(format!("exit status: llvm {} | nanorust {}", llvm.exit, nanorust.exit));
    }
    match kind {
        Kind::Tests => {
            let left = test_results(&llvm.stdout);
            let right = test_results(&nanorust.stdout);
            for (name, result) in &left {
                match right.get(name) {
                    Some(other) if other == result => {}
                    Some(other) => differences.push(format!("test {name}: llvm {result} | nanorust {other}")),
                    None => differences.push(format!("test {name}: llvm {result} | nanorust did not run it")),
                }
            }
            for (name, result) in &right {
                if !left.contains_key(name) {
                    differences.push(format!("test {name}: llvm did not run it | nanorust {result}"));
                }
            }
        }
        Kind::Exact => {
            let stdout_ignored = nanorust_sim_core::armed(nanorust_sim_core::Canary::VerifyIgnoresStdout);
            differences.extend(
                first_difference("stdout", &without_durations(&llvm.stdout), &without_durations(&nanorust.stdout))
                    .filter(|_| !stdout_ignored),
            );
            differences.extend(first_difference(
                "stderr",
                &without_durations(&normalize_stderr(&llvm.stderr)),
                &without_durations(&normalize_stderr(&nanorust.stderr)),
            ));
        }
    }
    differences.truncate(DIFFERENCES_MAX);
    differences
}
