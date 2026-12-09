use crate::compiler::{self, Compiler, Dirs, Profile, Verb};
use crate::corpus::Repo;
use crate::{CENSUS_DIR_ENV, Fallible, Options, measure, timing};
use std::collections::{BTreeMap, BTreeSet};
use std::io::{BufRead, BufReader};
use std::path::Path;
use std::process::{Command, Stdio};

pub const CRATES_LISTED_MAX: usize = 12;
pub const CORPUS_CRATES_LISTED_MAX: usize = 40;

#[derive(Clone, Copy, PartialEq, Eq)]
enum Match {
    Substring,
    Word,
    Call,
    PointerCall,
}

struct Feature {
    name: &'static str,
    needles: &'static [&'static str],
    rule: Match,
}

const FEATURES: [Feature; 26] = [
    Feature {
        name: "i128",
        needles: &["i128", "u128"],
        rule: Match::Word,
    },
    Feature {
        name: "f16_f128",
        needles: &["f16", "f128"],
        rule: Match::Word,
    },
    Feature {
        name: "float",
        needles: &["f32", "f64"],
        rule: Match::Word,
    },
    Feature {
        name: "checked_arith",
        needles: &["WithOverflow("],
        rule: Match::Substring,
    },
    Feature {
        name: "float_int_cast",
        needles: &["(FloatToInt)", "(IntToFloat)"],
        rule: Match::Substring,
    },
    Feature {
        name: "transmute",
        needles: &["(Transmute)", "transmute::<"],
        rule: Match::Substring,
    },
    Feature {
        name: "atomics",
        needles: &["Atomic::<", "AtomicBool::", "AtomicU", "AtomicI", "AtomicPtr", "fence(", "atomic_"],
        rule: Match::Call,
    },
    Feature {
        name: "simd",
        needles: &[
            "core_arch",
            "arch::x86",
            "arch::aarch64",
            "_mm_",
            "_mm256_",
            "__m128",
            "__m256",
            "__m512",
            "simd_",
            "Simd<",
        ],
        rule: Match::Substring,
    },
    Feature {
        name: "inline_asm",
        needles: &["asm!("],
        rule: Match::Substring,
    },
    Feature {
        name: "tls",
        needles: &["/*tls*/", "LocalKey"],
        rule: Match::Substring,
    },
    Feature {
        name: "dyn",
        needles: &["dyn "],
        rule: Match::Substring,
    },
    Feature {
        name: "dyn_call",
        needles: &["<dyn "],
        rule: Match::Call,
    },
    Feature {
        name: "fn_pointer_call",
        needles: &[],
        rule: Match::PointerCall,
    },
    Feature {
        name: "closure",
        needles: &["{closure@"],
        rule: Match::Substring,
    },
    Feature {
        name: "async",
        needles: &["{async fn body", "{async block", "{async closure", "{coroutine"],
        rule: Match::Substring,
    },
    Feature {
        name: "catch_unwind",
        needles: &["catch_unwind"],
        rule: Match::Call,
    },
    Feature {
        name: "resume_unwind",
        needles: &["resume_unwind", "panic_any"],
        rule: Match::Call,
    },
    Feature {
        name: "cleanup_block",
        needles: &["(cleanup): {"],
        rule: Match::Substring,
    },
    Feature {
        name: "should_panic",
        needles: &["ShouldPanic::Yes"],
        rule: Match::Substring,
    },
    Feature {
        name: "bit_intrinsics",
        needles: &[
            "ctpop",
            "ctlz",
            "cttz",
            "bswap",
            "bitreverse",
            "rotate_left",
            "rotate_right",
            "count_ones",
            "leading_zeros",
            "trailing_zeros",
            "swap_bytes",
        ],
        rule: Match::Call,
    },
    Feature {
        name: "mem_intrinsics",
        needles: &["copy_nonoverlapping", "write_bytes", "compare_bytes", "volatile_"],
        rule: Match::Call,
    },
    Feature {
        name: "extern_c",
        needles: &["extern \"C\"", "extern \"system\""],
        rule: Match::Substring,
    },
    Feature {
        name: "static",
        needles: &["static "],
        rule: Match::Substring,
    },
    Feature {
        name: "discriminant",
        needles: &["discriminant("],
        rule: Match::Substring,
    },
    Feature {
        name: "switch_int",
        needles: &["switchInt("],
        rule: Match::Substring,
    },
    Feature {
        name: "drop",
        needles: &["drop(_"],
        rule: Match::Substring,
    },
];

fn word_char(byte: u8) -> bool {
    byte.is_ascii_alphanumeric() || byte == b'_'
}

fn count_words(line: &str, word: &str) -> u64 {
    let bytes = line.as_bytes();
    let mut total = 0;
    let mut from = 0;
    while let Some(at) = line[from..].find(word) {
        let start = from + at;
        let end = start + word.len();
        let literal_suffix =
            start >= 1 && bytes[start - 1].is_ascii_digit() || start >= 2 && bytes[start - 1] == b'_' && bytes[start - 2].is_ascii_digit();
        let before = start == 0 || !word_char(bytes[start - 1]) || literal_suffix;
        let after = end == bytes.len() || !word_char(bytes[end]);
        if before && after {
            total += 1;
        }
        from = end;
    }
    total
}

fn is_call(line: &str) -> bool {
    line.contains(") -> [return:") || line.contains(") -> bb") || line.contains(") -> unwind")
}

fn is_pointer_call(line: &str) -> bool {
    if !is_call(line) {
        return false;
    }
    let Some((_, callee)) = line.split_once(" = ") else { return false };
    let callee = callee
        .strip_prefix("move ")
        .or_else(|| callee.strip_prefix("copy "))
        .unwrap_or(callee);
    let Some(rest) = callee.strip_prefix('_') else { return false };
    let digits = rest.bytes().take_while(u8::is_ascii_digit).count();
    digits > 0 && rest.as_bytes().get(digits) == Some(&b'(')
}

fn feature_hits(feature: &Feature, line: &str) -> u64 {
    match feature.rule {
        Match::Substring => feature.needles.iter().map(|needle| line.matches(needle).count() as u64).sum(),
        Match::Word => feature.needles.iter().map(|needle| count_words(line, needle)).sum(),
        Match::Call => u64::from(is_call(line) && feature.needles.iter().any(|needle| line.contains(needle))),
        Match::PointerCall => u64::from(is_pointer_call(line)),
    }
}

fn arg_value<'a>(args: &'a [String], flag: &str) -> Option<&'a str> {
    let joined = format!("{flag}=");
    for (index, arg) in args.iter().enumerate() {
        if arg == flag {
            return args.get(index + 1).map(String::as_str);
        }
        if let Some(value) = arg.strip_prefix(&joined) {
            return Some(value);
        }
    }
    None
}

fn codegen_value<'a>(args: &'a [String], key: &str) -> Option<&'a str> {
    let prefix = format!("{key}=");
    for (index, arg) in args.iter().enumerate() {
        let option = if arg == "-C" {
            args.get(index + 1).map(String::as_str)
        } else {
            arg.strip_prefix("-C")
        };
        if let Some(value) = option.and_then(|option| option.strip_prefix(&prefix)) {
            return Some(value);
        }
    }
    None
}

fn unit_kind(args: &[String], crate_name: &str) -> &'static str {
    if crate_name.starts_with("build_script_") {
        return "build_script";
    }
    if args.iter().any(|arg| arg == "--test") {
        return "test";
    }
    match arg_value(args, "--crate-type") {
        Some("proc-macro") => "proc_macro",
        Some("bin") => "bin",
        Some("cdylib") | Some("staticlib") | Some("dylib") => "c_library",
        _ => "lib",
    }
}

fn origin(args: &[String]) -> &'static str {
    let source = args.iter().find(|arg| arg.ends_with(".rs") && !arg.starts_with('-'));
    match source {
        Some(path) if path.contains("/registry/src/") || path.contains("/git/checkouts/") || path.contains("/vendor/") => "registry",
        _ => "path",
    }
}

fn census_args(args: &[String]) -> Vec<String> {
    let mut kept = Vec::new();
    let mut index = 0;
    while index < args.len() {
        let arg = &args[index];
        if arg == "--emit" || arg == "--error-format" || arg == "--json" {
            index += 2;
            continue;
        }
        if arg.starts_with("--emit=")
            || arg.starts_with("--error-format=")
            || arg.starts_with("--json=")
            || arg.starts_with("-Cincremental=")
        {
            index += 1;
            continue;
        }
        if arg == "-C" && args.get(index + 1).is_some_and(|value| value.starts_with("incremental=")) {
            index += 2;
            continue;
        }
        kept.push(arg.clone());
        index += 1;
    }
    kept.push("-Zunpretty=mir".to_string());
    kept.push("-Awarnings".to_string());
    kept
}

fn probe(args: &[String]) -> bool {
    args.iter()
        .any(|arg| arg == "-vV" || arg == "-V" || arg == "--version" || arg.starts_with("--print") || arg == "-")
        || arg_value(args, "--crate-name").is_none_or(|name| name == "___")
}

fn count_unit(rustc: &str, args: &[String]) -> Result<(u64, u64, Vec<u64>), String> {
    let mut child = Command::new(rustc)
        .args(census_args(args))
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::null())
        .spawn()
        .map_err(|error| format!("spawn: {error}"))?;
    let stdout = child.stdout.take().expect("stdout is piped");
    let mut counts = vec![0u64; FEATURES.len()];
    let mut fns = 0u64;
    let mut lines = 0u64;
    for line in BufReader::new(stdout).split(b'\n') {
        let line = line.map_err(|error| format!("read: {error}"))?;
        let line = String::from_utf8_lossy(&line);
        lines += 1;
        if line.starts_with("fn ") {
            fns += 1;
        }
        for (count, feature) in counts.iter_mut().zip(FEATURES.iter()) {
            *count += feature_hits(feature, &line);
        }
    }
    let status = child.wait().map_err(|error| format!("wait: {error}"))?;
    if !status.success() {
        return Err(format!("unpretty exit {:?}", status.code()));
    }
    Ok((fns, lines, counts))
}

pub fn wrapper(dir: &Path, args: &[String]) -> i32 {
    let Some((rustc, rest)) = args.split_first() else {
        eprintln!("nanorust-bench census wrapper: no rustc given");
        return 2;
    };
    let status = match Command::new(rustc).args(rest).status() {
        Ok(status) => status,
        Err(error) => {
            eprintln!("nanorust-bench census wrapper: {rustc}: {error}");
            return 2;
        }
    };
    let code = status.code().unwrap_or(101);
    if code != 0 || probe(rest) {
        return code;
    }
    let crate_name = arg_value(rest, "--crate-name").unwrap_or("unknown");
    let kind = unit_kind(rest, crate_name);
    let tag = codegen_value(rest, "extra-filename")
        .or_else(|| codegen_value(rest, "metadata"))
        .unwrap_or("");
    let mut line = format!("unit crate={crate_name} kind={kind} origin={}", origin(rest));
    match count_unit(rustc, rest) {
        Ok((fns, lines, counts)) => {
            line.push_str(&format!(" status=ok mir_fns={fns} mir_lines={lines}"));
            for (feature, count) in FEATURES.iter().zip(counts) {
                line.push_str(&format!(" {}={count}", feature.name));
            }
        }
        Err(error) => line.push_str(&format!(" status=error error={error:?}")),
    }
    line.push('\n');
    let file = dir.join(format!("{crate_name}{tag}-{kind}.unit"));
    if let Err(error) = std::fs::write(&file, line) {
        eprintln!("nanorust-bench census wrapper: {}: {error}", file.display());
    }
    code
}

#[derive(Default, Clone)]
struct Unit {
    crate_name: String,
    kind: String,
    origin: String,
    ok: bool,
    fns: u64,
    lines: u64,
    counts: BTreeMap<String, u64>,
}

fn parse_unit(text: &str) -> Option<Unit> {
    let mut unit = Unit::default();
    let mut fields = text.split_whitespace();
    if fields.next() != Some("unit") {
        return None;
    }
    for field in fields {
        let (key, value) = field.split_once('=')?;
        match key {
            "crate" => unit.crate_name = value.to_string(),
            "kind" => unit.kind = value.to_string(),
            "origin" => unit.origin = value.to_string(),
            "status" => unit.ok = value == "ok",
            "mir_fns" => unit.fns = value.parse().ok()?,
            "mir_lines" => unit.lines = value.parse().ok()?,
            "error" => {}
            _ => {
                if let Ok(count) = value.parse::<u64>() {
                    unit.counts.insert(key.to_string(), count);
                }
            }
        }
    }
    Some(unit)
}

fn read_units(dir: &Path) -> Fallible<Vec<Unit>> {
    let mut names: Vec<_> = std::fs::read_dir(dir)
        .map_err(|error| format!("census dir {}: {error}", dir.display()))?
        .flatten()
        .map(|entry| entry.path())
        .filter(|path| path.extension().is_some_and(|extension| extension == "unit"))
        .collect();
    names.sort();
    let mut units = Vec::new();
    for path in names {
        let text = std::fs::read_to_string(&path).map_err(|error| format!("{}: {error}", path.display()))?;
        if let Some(unit) = parse_unit(&text) {
            units.push(unit);
        }
    }
    Ok(units)
}

fn kind_count(units: &[Unit], kind: &str) -> usize {
    units.iter().filter(|unit| unit.kind == kind).count()
}

fn listed(names: &BTreeMap<String, u64>, limit: usize) -> String {
    let mut ranked: Vec<(&String, &u64)> = names.iter().collect();
    ranked.sort_by(|left, right| right.1.cmp(left.1).then(left.0.cmp(right.0)));
    let mut text: Vec<String> = ranked.iter().take(limit).map(|(name, count)| format!("{name}:{count}")).collect();
    if ranked.len() > limit {
        text.push(format!("+{}", ranked.len() - limit));
    }
    text.join(",")
}

pub fn run(options: &Options, repos: &[Repo]) -> Fallible<()> {
    let exe = std::env::current_exe().map_err(|error| format!("current exe: {error}"))?;
    let mut lines = Vec::new();
    let mut matrix: BTreeMap<String, BTreeMap<String, usize>> = BTreeMap::new();
    let mut corpus: BTreeMap<String, BTreeMap<String, u64>> = BTreeMap::new();
    let mut repo_names = Vec::new();
    for repo in repos {
        let prepared = match timing::prepare(options, repo) {
            Ok(prepared) => prepared,
            Err(reason) => {
                lines.push(format!("skip repo={} reason={reason:?}", repo.name));
                continue;
            }
        };
        let root = options.work.join("census").join(&repo.name);
        crate::checkout::remove(&root)?;
        let units_dir = root.join("units");
        std::fs::create_dir_all(&units_dir).map_err(|error| format!("{}: {error}", units_dir.display()))?;
        let target = root.join("target");
        let cache = root.join("cache");
        let dirs = Dirs {
            source: &prepared.checkout.source,
            target: &target,
            store: &root,
            cache: &cache,
            env: &repo.env,
        };
        let mut args = repo.build.clone();
        args.push("--all-targets".to_string());
        let mut command = compiler::command(&options.tools, Compiler::Llvm, Profile::Debug, Verb::Build, &dirs, &args);
        command
            .env("RUSTC_WRAPPER", &exe)
            .env(CENSUS_DIR_ENV, &units_dir)
            .env("CARGO_INCREMENTAL", "0");
        let log = options.work.join("logs").join(&repo.name).join("census.log");
        let sample = measure::run(command, &log, options.timeout)?;
        let units = read_units(&units_dir)?;
        crate::checkout::remove(&target)?;
        repo_names.push(repo.name.clone());
        let registry = units.iter().filter(|unit| unit.origin == "registry").count();
        let mut distinct: BTreeSet<&str> = BTreeSet::new();
        for unit in &units {
            distinct.insert(&unit.crate_name);
        }
        lines.push(format!(
            "census repo={} exit={} units={} crates={} registry_units={} path_units={} libs={} bins={} tests={} c_libraries={} proc_macros={} build_scripts={} census_errors={} mir_fns={} mir_lines={}",
            repo.name,
            sample.exit.text(),
            units.len(),
            distinct.len(),
            registry,
            units.len() - registry,
            kind_count(&units, "lib"),
            kind_count(&units, "bin"),
            kind_count(&units, "test"),
            kind_count(&units, "c_library"),
            kind_count(&units, "proc_macro"),
            kind_count(&units, "build_script"),
            units.iter().filter(|unit| !unit.ok).count(),
            units.iter().map(|unit| unit.fns).sum::<u64>(),
            units.iter().map(|unit| unit.lines).sum::<u64>()
        ));
        for feature in &FEATURES {
            let mut crates: BTreeMap<String, u64> = BTreeMap::new();
            let mut unit_count = 0;
            let mut path_units = 0;
            let mut total = 0u64;
            for unit in &units {
                let count = unit.counts.get(feature.name).copied().unwrap_or(0);
                if count == 0 {
                    continue;
                }
                unit_count += 1;
                if unit.origin == "path" {
                    path_units += 1;
                }
                total += count;
                *crates.entry(unit.crate_name.clone()).or_default() += count;
                *corpus
                    .entry(feature.name.to_string())
                    .or_default()
                    .entry(unit.crate_name.clone())
                    .or_default() += count;
            }
            matrix
                .entry(feature.name.to_string())
                .or_default()
                .insert(repo.name.clone(), unit_count);
            lines.push(format!(
                "census_feature repo={} feature={} units={unit_count} path_units={path_units} occurrences={total} crates={}",
                repo.name,
                feature.name,
                listed(&crates, CRATES_LISTED_MAX)
            ));
        }
    }
    for feature in &FEATURES {
        let crates = corpus.get(feature.name).cloned().unwrap_or_default();
        lines.push(format!(
            "census_corpus feature={} crates={} top={}",
            feature.name,
            crates.len(),
            listed(&crates, CORPUS_CRATES_LISTED_MAX)
        ));
    }
    if options.markdown {
        println!();
        println!("Units (crate compilations, all targets, debug) whose MIR contains each feature:");
        println!();
        println!("| feature | {} |", repo_names.join(" | "));
        println!("|---|{}", "---:|".repeat(repo_names.len()));
        for feature in &FEATURES {
            let row = matrix.get(feature.name);
            let cells: Vec<String> = repo_names
                .iter()
                .map(|repo| row.and_then(|row| row.get(repo)).copied().unwrap_or(0).to_string())
                .collect();
            println!("| {} | {} |", feature.name, cells.join(" | "));
        }
        println!();
    }
    for line in &lines {
        println!("{line}");
    }
    Ok(())
}
