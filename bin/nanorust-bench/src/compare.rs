use crate::Fallible;
use std::collections::BTreeMap;
use std::path::Path;

pub const RUNTIME_PERCENT_DEFAULT: f64 = 1.0;
pub const COMPILE_PERCENT_DEFAULT: f64 = 2.0;
pub const CASES_LISTED_MAX: usize = 20;

const USAGE: &str = "usage: nanorust-bench compare BASE NEW [--runtime-percent 1] [--compile-percent 2]";

type Fields = BTreeMap<String, String>;

fn parse_line(line: &str) -> Option<(String, Fields)> {
    let mut chars = line.trim().chars().peekable();
    let mut kind = String::new();
    while let Some(&c) = chars.peek() {
        if c == ' ' {
            break;
        }
        kind.push(c);
        chars.next();
    }
    let mut fields = Fields::new();
    loop {
        while chars.peek() == Some(&' ') {
            chars.next();
        }
        let mut key = String::new();
        while let Some(&c) = chars.peek() {
            if c == '=' || c == ' ' {
                break;
            }
            key.push(c);
            chars.next();
        }
        if key.is_empty() {
            break;
        }
        if chars.next() != Some('=') {
            return None;
        }
        let mut value = String::new();
        if chars.peek() == Some(&'"') {
            chars.next();
            loop {
                match chars.next()? {
                    '"' => break,
                    '\\' => value.push(chars.next()?),
                    c => value.push(c),
                }
            }
        } else {
            while let Some(&c) = chars.peek() {
                if c == ' ' {
                    break;
                }
                value.push(c);
                chars.next();
            }
        }
        fields.insert(key, value);
    }
    Some((kind, fields))
}

fn load(path: &Path) -> Fallible<Vec<(String, Fields)>> {
    let text = std::fs::read_to_string(path).map_err(|error| format!("{}: {error}", path.display()))?;
    Ok(text.lines().filter_map(parse_line).collect())
}

fn get<'a>(fields: &'a Fields, key: &str) -> &'a str {
    fields.get(key).map_or("", String::as_str)
}

fn number(text: &str) -> Option<f64> {
    text.trim_end_matches('x').parse::<f64>().ok()
}

#[derive(Default)]
struct Metrics {
    runtime_geomean: BTreeMap<String, f64>,
    runtime_case: BTreeMap<String, f64>,
    fallbacks: BTreeMap<String, f64>,
    compile_cpu_ratio: BTreeMap<String, f64>,
    text_bytes: BTreeMap<String, f64>,
    failed: Vec<String>,
}

fn metrics(lines: &[(String, Fields)]) -> Metrics {
    let mut out = Metrics::default();
    let mut cpu: BTreeMap<(String, String), f64> = BTreeMap::new();
    for (kind, fields) in lines {
        let compiler = get(fields, "compiler");
        if let Some(failure) = failure(kind, fields) {
            out.failed.push(failure);
        }
        match kind.as_str() {
            "bench_geomean" => {
                if let Some(ratio) = number(get(fields, "vs_llvm")) {
                    let key = format!(
                        "{} {} {} {compiler}",
                        get(fields, "repo"),
                        get(fields, "profile"),
                        get(fields, "spec")
                    );
                    out.runtime_geomean.insert(key, ratio);
                }
            }
            "bench" if compiler != "llvm" => {
                if let Some(ratio) = number(get(fields, "vs_llvm")) {
                    let key = format!(
                        "{} {} {} {compiler}",
                        get(fields, "repo"),
                        get(fields, "profile"),
                        get(fields, "case")
                    );
                    out.runtime_case.insert(key, ratio);
                }
            }
            "bench_build" if get(fields, "exit") == "0" => {
                let cell = format!("{} {} bench", get(fields, "repo"), get(fields, "profile"));
                if let Some(value) = number(get(fields, "fallbacks")) {
                    out.fallbacks.insert(format!("{cell} {compiler}"), value);
                }
                if let Some(value) = number(get(fields, "text_bytes")) {
                    out.text_bytes.insert(format!("{cell} {compiler}"), value);
                }
                if let Some(value) = number(get(fields, "cpu_ms")) {
                    cpu.insert((cell, compiler.to_string()), value);
                }
            }
            "runtime" => {
                if let Some(value) = number(get(fields, "text_bytes")) {
                    let key = format!(
                        "{} {} {} {compiler}",
                        get(fields, "repo"),
                        get(fields, "profile"),
                        get(fields, "spec")
                    );
                    out.text_bytes.insert(key, value);
                }
            }
            "result" if get(fields, "ok") != "0" => {
                let cell = format!("{} {} {}", get(fields, "repo"), get(fields, "profile"), get(fields, "scenario"));
                if let Some(value) = number(get(fields, "fallbacks")) {
                    out.fallbacks.insert(format!("{cell} {compiler}"), value);
                }
                if let Some(value) = number(get(fields, "cpu_ms")) {
                    cpu.insert((cell, compiler.to_string()), value);
                }
            }
            _ => {}
        }
    }
    for ((cell, compiler), value) in &cpu {
        if compiler == "llvm" {
            continue;
        }
        if let Some(&base) = cpu.get(&(cell.clone(), "llvm".to_string()))
            && base > 0.0
        {
            out.compile_cpu_ratio.insert(format!("{cell} {compiler}"), value / base);
        }
    }
    out
}

fn failure(kind: &str, fields: &Fields) -> Option<String> {
    let failed = match kind {
        "bench" => matches!(get(fields, "status"), "build_failed" | "run_failed"),
        "bench_build" => get(fields, "exit") != "0",
        "result" => get(fields, "ok") != get(fields, "runs"),
        _ => false,
    };
    failed.then(|| {
        let at = ["repo", "profile", "spec", "scenario", "compiler", "status"]
            .into_iter()
            .filter(|key| fields.contains_key(*key))
            .map(|key| format!("{key}={}", get(fields, key)))
            .collect::<Vec<_>>()
            .join(" ");
        format!("{kind} {at}")
    })
}

fn coverage(metric: &str, base: &BTreeMap<String, f64>, new: &BTreeMap<String, f64>) -> usize {
    let mut failures = 0;
    for key in base.keys().filter(|key| !new.contains_key(*key)) {
        println!("gate metric={metric} key={key:?} base=present new=missing status=fail");
        failures += 1;
    }
    for key in new.keys().filter(|key| !base.contains_key(*key)) {
        println!("gate metric={metric} key={key:?} base=missing new=present status=fail");
        failures += 1;
    }
    failures
}

fn check(
    metric: &str,
    base: &BTreeMap<String, f64>,
    new: &BTreeMap<String, f64>,
    allowed_percent: f64,
    gate: bool,
    listed_max: usize,
) -> usize {
    let mut failures = 0;
    let mut listed = 0;
    for (key, &before) in base {
        let Some(&after) = new.get(key) else {
            if gate {
                println!("gate metric={metric} key={key:?} base={before:.3} new=missing status=fail");
                failures += 1;
            }
            continue;
        };
        let change = if before > 0.0 {
            (after / before - 1.0) * 100.0
        } else if after > 0.0 {
            f64::INFINITY
        } else {
            0.0
        };
        let worse = change > allowed_percent;
        if !gate && !worse {
            continue;
        }
        if !gate && listed >= listed_max {
            continue;
        }
        let status = match (gate, worse) {
            (true, true) => "fail",
            (true, false) => "pass",
            (false, _) => "worse",
        };
        println!("gate metric={metric} key={key:?} base={before:.3} new={after:.3} change={change:+.1}% status={status}");
        if gate && worse {
            failures += 1;
        }
        if !gate {
            listed += 1;
        }
    }
    for key in new.keys().filter(|key| !base.contains_key(*key)) {
        println!("gate metric={metric} key={key:?} base=missing new={:.3} status=new", new[key]);
    }
    failures
}

pub fn run(args: &[String]) -> Fallible<bool> {
    let mut paths = Vec::new();
    let mut runtime_percent = RUNTIME_PERCENT_DEFAULT;
    let mut compile_percent = COMPILE_PERCENT_DEFAULT;
    let mut index = 0;
    while index < args.len() {
        let flag = args[index].as_str();
        let value = || {
            args.get(index + 1)
                .and_then(|text| text.parse::<f64>().ok())
                .ok_or_else(|| format!("{flag} needs a number\n{USAGE}"))
        };
        match flag {
            "--runtime-percent" => {
                runtime_percent = value()?;
                index += 2;
            }
            "--compile-percent" => {
                compile_percent = value()?;
                index += 2;
            }
            "-h" | "--help" => return Err(USAGE.to_string()),
            _ => {
                paths.push(args[index].clone());
                index += 1;
            }
        }
    }
    let [base_path, new_path] = paths.as_slice() else {
        return Err(USAGE.to_string());
    };
    let base = metrics(&load(Path::new(base_path))?);
    let new = metrics(&load(Path::new(new_path))?);
    let mut failures = 0;
    for (report, metrics) in [("base", &base), ("new", &new)] {
        for failure in &metrics.failed {
            println!("gate metric=measurement report={report} key={failure:?} status=fail");
        }
        failures += metrics.failed.len();
    }
    failures += coverage("runtime_cases", &base.runtime_case, &new.runtime_case);
    failures += check("fallbacks", &base.fallbacks, &new.fallbacks, 0.0, true, 0);
    failures += check(
        "runtime_geomean",
        &base.runtime_geomean,
        &new.runtime_geomean,
        runtime_percent,
        true,
        0,
    );
    failures += check(
        "compile_cpu_vs_llvm",
        &base.compile_cpu_ratio,
        &new.compile_cpu_ratio,
        compile_percent,
        true,
        0,
    );
    check(
        "runtime_case",
        &base.runtime_case,
        &new.runtime_case,
        runtime_percent,
        false,
        CASES_LISTED_MAX,
    );
    check(
        "text_bytes",
        &base.text_bytes,
        &new.text_bytes,
        runtime_percent,
        false,
        CASES_LISTED_MAX,
    );
    let passed = failures == 0;
    println!("gate result={} failures={failures}", if passed { "pass" } else { "fail" });
    Ok(passed)
}
