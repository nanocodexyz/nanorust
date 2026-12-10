use crate::toolchain::run_command;
use nanorust_index::DenseBitSet;
use nanorust_ir::{Block, Module, Type, Value, parse_module, print_module};
use std::path::Path;
use std::process::Command;
use std::time::Duration;

pub const CLASSIFY_TIMEOUT_SECONDS: u64 = 120;

pub fn classify_output(stdout: &str, status: &str) -> (String, String) {
    let mut class = None;
    let mut detail = String::new();
    for line in stdout.lines() {
        if let Some(rest) = line.strip_prefix("class ") {
            class = Some(rest.to_string());
        } else if let Some(rest) = line.strip_prefix("detail ") {
            detail = rest.to_string();
        } else if line.starts_with("violation ") && line.contains("kind=Panic") {
            let location = line
                .split("panicked at ")
                .nth(1)
                .and_then(|rest| rest.split(':').take(2).collect::<Vec<_>>().join(":").into())
                .unwrap_or_default();
            class = Some(format!("panic {location}"));
            detail = line.split("panicked at ").nth(1).unwrap_or("").to_string();
        }
    }
    match class {
        Some(class) => (class, detail),
        None => (format!("died {status}"), stdout.lines().last().unwrap_or("").to_string()),
    }
}

pub fn classify(text: &str, work: &Path, tag: &str) -> (String, String) {
    if std::fs::create_dir_all(work).is_err() {
        return ("harness".to_string(), "mkdir failed".to_string());
    }
    let path = work.join(format!("{tag}.nir"));
    if std::fs::write(&path, text).is_err() {
        return ("harness".to_string(), "write failed".to_string());
    }
    let executable = std::env::current_exe().expect("current executable");
    let mut command = Command::new(executable);
    command.arg("--nir-class").arg(&path);
    let canary = nanorust_sim_core::armed_canary();
    if canary != nanorust_sim_core::Canary::None {
        command.arg("--canary").arg(canary.name());
    }
    let result = match run_command(&mut command, Duration::from_secs(CLASSIFY_TIMEOUT_SECONDS)) {
        Ok(outcome) => classify_output(&outcome.stdout, &outcome.status),
        Err(error) => ("harness".to_string(), error),
    };
    let _ = std::fs::remove_file(&path);
    result
}

fn header_and_module(text: &str) -> (String, Option<Module>) {
    let header: String = text
        .lines()
        .filter(|line| line.starts_with(';'))
        .map(|line| format!("{line}\n"))
        .collect();
    (header, parse_module(text).ok())
}

fn normalized(text: &str) -> Option<String> {
    let (header, module) = header_and_module(text);
    Some(header + &print_module(&module?))
}

fn is_instruction(line: &str) -> bool {
    line.starts_with("    ") && !line.trim_start().starts_with(';')
}

fn deletable(line: &str) -> bool {
    let trimmed = line.trim_start();
    let writes_memory = ["store ", "memset ", "memcpy ", "memmove "]
        .iter()
        .any(|prefix| trimmed.starts_with(prefix));
    is_instruction(line) && !is_terminator(line) && !writes_memory
}

fn is_terminator(line: &str) -> bool {
    let trimmed = line.trim_start();
    ["jump ", "brif ", "switch ", "return", "trap", "unreachable", "invoke "]
        .iter()
        .any(|prefix| trimmed.starts_with(prefix))
}

struct Reducer<'a> {
    class: String,
    work: &'a Path,
    tests: usize,
    budget: usize,
}

impl Reducer<'_> {
    fn accept(&mut self, current: &mut String, candidate: String) -> bool {
        if self.tests >= self.budget || candidate == *current {
            return false;
        }
        let Some(candidate) = normalized(&candidate) else { return false };
        if candidate == *current {
            return false;
        }
        self.tests += 1;
        let (class, _) = classify(&candidate, self.work, &format!("reduce-{}", self.tests));
        if class == self.class {
            *current = candidate;
            return true;
        }
        false
    }

    fn calls(&mut self, current: &mut String) -> bool {
        let owned = current.clone();
        let lines: Vec<&str> = owned.lines().collect();
        let calls: Vec<usize> = (0..lines.len()).filter(|index| lines[*index].starts_with("; call ")).collect();
        if calls.len() <= 1 {
            return false;
        }
        for keep in &calls {
            let candidate: String = lines
                .iter()
                .enumerate()
                .filter(|(index, _)| !calls.contains(index) || index == keep)
                .map(|(_, line)| format!("{line}\n"))
                .collect();
            if self.accept(current, candidate) {
                return true;
            }
        }
        false
    }

    fn functions(&mut self, current: &mut String) -> bool {
        let mut progress = false;
        let mut index = 0;
        loop {
            let lines: Vec<String> = current.lines().map(str::to_string).collect();
            let starts: Vec<usize> = (0..lines.len()).filter(|line| lines[*line].starts_with("func ")).collect();
            if index >= starts.len() {
                return progress;
            }
            let start = starts[index];
            let end = (start..lines.len()).find(|line| lines[*line] == "}").unwrap_or(lines.len() - 1);
            let candidate: String = lines
                .iter()
                .enumerate()
                .filter(|(line, _)| *line < start || *line > end)
                .map(|(_, line)| format!("{line}\n"))
                .collect();
            if self.accept(current, candidate) {
                progress = true;
            } else {
                index += 1;
            }
        }
    }

    fn constants(&mut self, current: &mut String) -> bool {
        let mut progress = false;
        let mut position = 0;
        loop {
            let (_, module) = header_and_module(current);
            let Some(module) = module else { return progress };
            let lines: Vec<String> = current.lines().map(str::to_string).collect();
            let mut function: Option<usize> = None;
            let mut candidate = None;
            for (index, line) in lines.iter().enumerate() {
                if line.starts_with("func ") {
                    let name = line.split_whitespace().nth(1).unwrap_or("");
                    function = module.func_by_name(name).map(|func| func.index());
                }
                if index < position || !is_instruction(line) || is_terminator(line) {
                    continue;
                }
                let trimmed = line.trim_start();
                let Some((name, rest)) = trimmed.split_once(" = ") else { continue };
                if name.contains(',')
                    || rest.starts_with("iconst")
                    || rest.starts_with("fconst")
                    || rest.starts_with("slot")
                    || rest.ends_with("_addr")
                    || rest.contains("_addr ")
                {
                    continue;
                }
                let Some(number) = name.strip_prefix('v').and_then(|digits| digits.parse::<usize>().ok()) else {
                    continue;
                };
                let Some(body) = function.and_then(|func| module.funcs[func].body.as_ref()) else {
                    continue;
                };
                if number >= body.values.len() {
                    continue;
                }
                let ty = body.value_type(Value::new(number));
                let constant = match ty {
                    Type::F32 | Type::F64 => format!("    {name} = fconst.{ty} 0x0"),
                    _ => format!("    {name} = iconst.{ty} 0"),
                };
                candidate = Some((index, constant));
                break;
            }
            let Some((index, constant)) = candidate else { return progress };
            let mut changed = lines.clone();
            changed[index] = constant;
            let text: String = changed.iter().map(|line| format!("{line}\n")).collect();
            if self.accept(current, text) {
                progress = true;
            }
            position = index + 1;
        }
    }

    fn deletions(&mut self, current: &mut String) -> bool {
        let mut progress = false;
        let count = current.lines().filter(|line| deletable(line)).count();
        let mut size = count.max(1);
        while size >= 1 && self.tests < self.budget {
            let mut start = 0;
            loop {
                let lines: Vec<String> = current.lines().map(str::to_string).collect();
                let deletable: Vec<usize> = (0..lines.len()).filter(|index| deletable(&lines[*index])).collect();
                if start >= deletable.len() || self.tests >= self.budget {
                    break;
                }
                let removed: Vec<usize> = deletable[start..(start + size).min(deletable.len())].to_vec();
                let candidate: String = lines
                    .iter()
                    .enumerate()
                    .filter(|(index, _)| !removed.contains(index))
                    .map(|(_, line)| format!("{line}\n"))
                    .collect();
                if self.accept(current, candidate) {
                    progress = true;
                } else {
                    start += size;
                }
            }
            size /= 2;
        }
        progress
    }

    fn terminators(&mut self, current: &mut String) -> bool {
        let mut progress = false;
        let mut position = 0;
        loop {
            let lines: Vec<String> = current.lines().map(str::to_string).collect();
            let Some(index) = (position..lines.len()).find(|index| {
                let trimmed = lines[*index].trim_start();
                trimmed.starts_with("brif ") || trimmed.starts_with("switch ")
            }) else {
                return progress;
            };
            let trimmed = lines[index].trim_start().to_string();
            let targets: Vec<String> = if let Some(rest) = trimmed.strip_prefix("brif ") {
                split_targets(rest.split_once(", ").map_or("", |(_, targets)| targets))
            } else {
                let default = trimmed.rsplit("], ").next().unwrap_or("").to_string();
                let mut targets = vec![default];
                if let Some(cases) = trimmed.split_once('[').and_then(|(_, rest)| rest.split_once(']')) {
                    targets.extend(
                        cases
                            .0
                            .split(", ")
                            .filter_map(|case| case.split_once(": ").map(|(_, block)| block.to_string())),
                    );
                }
                targets
            };
            for target in targets {
                let mut changed = lines.clone();
                changed[index] = format!("    jump {target}");
                let text: String = changed.iter().map(|line| format!("{line}\n")).collect();
                if self.accept(current, text) {
                    progress = true;
                    break;
                }
            }
            position = index + 1;
        }
    }

    fn unreachable(&mut self, current: &mut String) -> bool {
        let (_, module) = header_and_module(current);
        let Some(module) = module else { return false };
        let lines: Vec<String> = current.lines().map(str::to_string).collect();
        let mut dead: Vec<usize> = Vec::new();
        let mut reachable = DenseBitSet::default();
        let mut inside_dead = false;
        for (index, line) in lines.iter().enumerate() {
            if line.starts_with("func ") {
                let name = line.split_whitespace().nth(1).unwrap_or("");
                let function = module.func_by_name(name).map(|func| func.index());
                reachable = function
                    .and_then(|func| module.funcs[func].body.as_ref())
                    .map(reachable_blocks)
                    .unwrap_or_default();
                inside_dead = false;
                continue;
            }
            if line == "}" {
                inside_dead = false;
                continue;
            }
            if line.starts_with("block") {
                let number: Option<usize> = line
                    .trim_start_matches("block")
                    .split(['(', ':'])
                    .next()
                    .and_then(|digits| digits.parse().ok());
                inside_dead = number.is_some_and(|number| number < reachable.domain_size() && !reachable.contains(Block::new(number)));
            }
            if inside_dead {
                dead.push(index);
            }
        }
        if dead.is_empty() {
            return false;
        }
        let candidate: String = lines
            .iter()
            .enumerate()
            .filter(|(index, _)| !dead.contains(index))
            .map(|(_, line)| {
                format!(
                    "{line}
"
                )
            })
            .collect();
        self.accept(current, candidate)
    }

    fn params(&mut self, current: &mut String) -> bool {
        let mut progress = false;
        let mut cursor = 0;
        loop {
            let lines: Vec<String> = current.lines().map(str::to_string).collect();
            let Some(header) = (cursor..lines.len())
                .find(|index| lines[*index].starts_with("block") && lines[*index].contains('(') && !lines[*index].starts_with("block0"))
            else {
                return progress;
            };
            let line = &lines[header];
            let block = line[..line.find('(').expect("params")].to_string();
            let inner = &line[line.find('(').expect("params") + 1..line.rfind(')').unwrap_or(line.len())];
            let params: Vec<&str> = inner.split(", ").filter(|param| !param.is_empty()).collect();
            let start_of_function = (0..header).rev().find(|index| lines[*index].starts_with("func ")).unwrap_or(0);
            let end_of_function = (header..lines.len()).find(|index| lines[*index] == "}").unwrap_or(lines.len());
            let mut removed = false;
            for position in (0..params.len()).rev() {
                let Some((name, ty)) = params[position].split_once(": ") else {
                    continue;
                };
                let constant = if ty.starts_with('f') {
                    format!("    {name} = fconst.{ty} 0x0")
                } else {
                    format!("    {name} = iconst.{ty} 0")
                };
                let mut changed: Vec<String> = Vec::with_capacity(lines.len() + 1);
                for (index, text) in lines.iter().enumerate() {
                    if index == header {
                        let kept: Vec<&str> = params
                            .iter()
                            .enumerate()
                            .filter(|(index, _)| *index != position)
                            .map(|(_, param)| *param)
                            .collect();
                        changed.push(if kept.is_empty() {
                            format!("{block}:")
                        } else {
                            format!("{block}({}):", kept.join(", "))
                        });
                        changed.push(constant.clone());
                    } else if index > start_of_function && index < end_of_function && is_instruction(text) {
                        changed.push(without_argument(text, &block, position));
                    } else {
                        changed.push(text.clone());
                    }
                }
                let candidate: String = changed
                    .iter()
                    .map(|text| {
                        format!(
                            "{text}
"
                        )
                    })
                    .collect();
                if self.accept(current, candidate) {
                    progress = true;
                    removed = true;
                    break;
                }
            }
            if !removed {
                cursor = header + 1;
            }
        }
    }

    fn blocks(&mut self, current: &mut String) -> bool {
        let mut progress = false;
        let mut position = 0;
        loop {
            let lines: Vec<String> = current.lines().map(str::to_string).collect();
            let Some(start) = (position..lines.len())
                .find(|index| lines[*index].starts_with("block") && *index > 0 && !lines[*index].starts_with("block0"))
            else {
                return progress;
            };
            let end = (start + 1..lines.len())
                .find(|index| lines[*index].starts_with("block") || lines[*index] == "}")
                .unwrap_or(lines.len());
            let candidate: String = lines
                .iter()
                .enumerate()
                .filter(|(index, _)| *index < start || *index >= end)
                .map(|(_, line)| format!("{line}\n"))
                .collect();
            if !self.accept(current, candidate) {
                position = start + 1;
            } else {
                progress = true;
            }
        }
    }
}

fn without_argument(line: &str, block: &str, position: usize) -> String {
    let needle = format!("{block}(");
    let mut out = String::new();
    let mut rest = line;
    while let Some(found) = rest.find(&needle) {
        let boundary = found == 0 || !rest.as_bytes()[found - 1].is_ascii_alphanumeric();
        let start = found + needle.len();
        out.push_str(&rest[..start]);
        rest = &rest[start..];
        if !boundary {
            continue;
        }
        let Some(end) = rest.find(')') else { break };
        let arguments: Vec<&str> = rest[..end].split(", ").collect();
        let kept: Vec<&str> = arguments
            .iter()
            .enumerate()
            .filter(|(index, _)| *index != position)
            .map(|(_, argument)| *argument)
            .collect();
        out.push_str(&kept.join(", "));
        rest = &rest[end..];
    }
    out.push_str(rest);
    out.replace(&format!("{block}()"), block)
}

fn reachable_blocks(body: &nanorust_ir::Body) -> DenseBitSet<Block> {
    let mut reachable = DenseBitSet::new_empty(body.blocks.len());
    let mut stack = vec![body.entry()];
    while let Some(block) = stack.pop() {
        if !reachable.insert(block) {
            continue;
        }
        stack.extend(body.successor_blocks(block));
    }
    reachable
}

fn split_targets(text: &str) -> Vec<String> {
    let mut targets = Vec::new();
    let mut depth = 0;
    let mut start = 0;
    for (index, byte) in text.bytes().enumerate() {
        match byte {
            b'(' => depth += 1,
            b')' => depth -= 1,
            b',' if depth == 0 => {
                targets.push(text[start..index].trim().to_string());
                start = index + 1;
            }
            _ => {}
        }
    }
    targets.push(text[start..].trim().to_string());
    targets
}

pub fn reduce_nir(text: &str, work: &Path, budget: usize) -> (String, usize) {
    let Some(mut current) = normalized(text) else {
        return (text.to_string(), 0);
    };
    let (class, _) = classify(&current, work, "reduce-start");
    if class == "ok" || class.starts_with("unsupported") || class == "harness" {
        return (current, 1);
    }
    let mut reducer = Reducer {
        class,
        work,
        tests: 1,
        budget,
    };
    loop {
        let mut progress = false;
        progress |= reducer.calls(&mut current);
        progress |= reducer.functions(&mut current);
        progress |= reducer.terminators(&mut current);
        progress |= reducer.unreachable(&mut current);
        progress |= reducer.params(&mut current);
        progress |= reducer.blocks(&mut current);
        progress |= reducer.deletions(&mut current);
        progress |= reducer.constants(&mut current);
        if !progress || reducer.tests >= reducer.budget {
            return (current, reducer.tests);
        }
    }
}
