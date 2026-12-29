use crate::programs::Settings;
use crate::toolchain::run_command;
use crate::{Stats, Violation};
use nanorust_sim_core::{Canary, Check};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::time::Duration;

const EXTERN_EVERY_SEEDS: u64 = 8;
pub const EXPORT_NESTED_CONST_MISSING_CANARY: &str = "export-nested-const-missing";

static ARM_EXPORT_NESTED_CONST_MISSING: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);

pub fn arm_export_nested_const_missing(armed: bool) {
    ARM_EXPORT_NESTED_CONST_MISSING.store(armed, std::sync::atomic::Ordering::Relaxed);
}

const DETERMINISM_EVERY_SEEDS: u64 = 4;
const SPLIT_EVERY_SEEDS: u64 = 2;
const DETERMINISM_THREADS: u32 = 8;
const STORE_EVERY_SEEDS: u64 = 4;
const COMPILE_TIMEOUT_SECONDS: u64 = 300;
const FIXTURE: &str = r#"
#[allow(dead_code)]
mod export_fixture {
    pub struct Hash(pub [u8; 4]);
    impl Hash {
        pub const ZERO: Hash = Hash([0; 4]);
        pub const LEN: usize = 4;
        pub fn get(&self, at: usize) -> u8 {
            self.0[at]
        }
    }
    pub trait Shape: Clone {
        type Unit: Copy + Default;
        const SIDES: u32 = 0;
        fn area(&self) -> Self::Unit;
        fn sides(&self) -> u32 {
            Self::SIDES
        }
    }
    #[derive(Clone, Copy, Debug, Default, PartialEq)]
    pub struct Square<T = u32>(pub T);
    impl<T: Copy + Default + core::ops::Mul<Output = T>> Shape for Square<T> {
        type Unit = T;
        const SIDES: u32 = 4;
        fn area(&self) -> T {
            self.0 * self.0
        }
    }
    pub enum Tree<'a, K: Ord, const N: usize = 2> {
        Leaf,
        Node { key: K, kids: [Option<&'a Tree<'a, K, N>>; N] },
    }
    pub fn evens(limit: u32) -> impl Iterator<Item = u32> {
        (0..limit).filter(|value| value % 2 == 0)
    }
    #[inline]
    pub fn total<S: Shape<Unit = u32>>(shapes: &[S]) -> u32 {
        shapes.iter().map(|shape| shape.area()).sum::<u32>() + shapes.len() as u32
    }
    pub fn boxed(value: u64) -> Box<dyn Fn(u64) -> u64 + Send> {
        Box::new(move |other| value.wrapping_mul(other))
    }
    pub static GREETING: &str = "hello";
    pub const T_NESTED: &[u8] = &{
        const INNER: [u8; 4] = [1, 2, 3, 4];
        INNER
    };
    pub const T_PROMOTED: &[&[u8]] = &[
        &[10, 20, 30],
        &{
            const INNER_SLICE: [u8; 3] = [40, 50, 60];
            INNER_SLICE
        },
    ];
    pub fn inline_const_sum() -> u64 {
        const {
            let mut sum = 0u64;
            let mut i = 0usize;
            while i < T_NESTED.len() {
                sum += T_NESTED[i] as u64;
                i += 1;
            }
            sum
        }
    }
    pub fn touch() -> u64 {
        let squares = [Square(3u32), Square(4)];
        let tree: Tree<'_, u8> = Tree::Leaf;
        let leaves = matches!(tree, Tree::Leaf) as u64;
        total(&squares) as u64
            + evens(10).count() as u64
            + boxed(3)(5)
            + Hash::ZERO.get(0) as u64
            + leaves
            + GREETING.len() as u64
            + T_NESTED[2] as u64
            + T_PROMOTED[1][1] as u64
            + inline_const_sum()
    }
}
"#;

fn violation(kind: &str, seed: u64, detail: String, source: &str) -> Violation {
    Violation {
        check: Check::Export,
        kind: kind.to_string(),
        seed,
        detail,
        reproducer: Some(source.to_string()),
    }
}

fn export(plugin: &Path, rustc: &Path, dir: &Path, out: &Path, externs: bool, threads: u32) -> Result<String, String> {
    let _ = std::fs::remove_dir_all(out);
    let threads = format!("-Zthreads={threads}");
    let arguments = ["--crate-type", "bin", "main.rs", "-o", "main", threads.as_str()];
    compile(plugin, rustc, dir, out, &arguments, if externs { "1" } else { "" })
}

fn compile(plugin: &Path, rustc: &Path, dir: &Path, out: &Path, arguments: &[&str], externs: &str) -> Result<String, String> {
    compile_with(plugin, rustc, dir, out, arguments, externs, true)
}

fn compile_with(
    plugin: &Path,
    rustc: &Path,
    dir: &Path,
    out: &Path,
    arguments: &[&str],
    externs: &str,
    check: bool,
) -> Result<String, String> {
    compile_env(plugin, rustc, dir, out, arguments, externs, check, &[])
}

#[allow(clippy::too_many_arguments)]
fn compile_env(
    plugin: &Path,
    rustc: &Path,
    dir: &Path,
    out: &Path,
    arguments: &[&str],
    externs: &str,
    check: bool,
    env: &[(&str, &str)],
) -> Result<String, String> {
    let mut command = Command::new(rustc);
    command
        .envs(env.iter().copied())
        .current_dir(dir)
        .args(["--edition", "2024", "--cap-lints", "allow"])
        .args(arguments)
        .arg(format!("-Zcodegen-backend={}", plugin.display()))
        .env("NANORUST_EXPORT", out);
    if check {
        command.env("NANORUST_EXPORT_CHECK", "1");
    }
    if !externs.is_empty() {
        command.env("NANORUST_EXPORT_EXTERN", externs);
    }
    let canary = nanorust_sim_core::armed_canary();
    if canary != Canary::None {
        command.env("NANORUST_CANARY", canary.name());
    }
    let output = run_command(&mut command, Duration::from_secs(COMPILE_TIMEOUT_SECONDS))?;
    if output.status != "exit 0" {
        let lines: Vec<&str> = output
            .stderr
            .lines()
            .filter(|line| line.starts_with("nanorust-export: mismatch") || line.starts_with("error"))
            .take(8)
            .collect();
        return Err(format!("{}: {}", output.status, lines.join(" | ")));
    }
    Ok(output.stderr)
}

fn records(out: &Path) -> Result<Vec<(String, Vec<u8>)>, String> {
    let mut files: Vec<(String, Vec<u8>)> = Vec::new();
    let entries = std::fs::read_dir(out).map_err(|error| format!("read {}: {error}", out.display()))?;
    for entry in entries {
        let path = entry.map_err(|error| error.to_string())?.path();
        let name = path.file_name().map(|name| name.to_string_lossy().into_owned()).unwrap_or_default();
        let bytes = std::fs::read(&path).map_err(|error| format!("read {}: {error}", path.display()))?;
        files.push((name, bytes));
    }
    files.sort();
    Ok(files)
}

pub fn check(seed: u64, settings: &Settings, stats: &mut Stats) -> Result<(), Violation> {
    let Some(plugin) = settings.toolchain.nanorust.clone() else {
        stats.skipped.insert("export: no nanorust plugin".to_string());
        return Ok(());
    };
    let program = crate::rust::stmt::generate(seed);
    let mut source = program.source();
    source.push_str(FIXTURE);
    source.push_str("\n#[used]\nstatic EXPORT_FIXTURE: fn() -> u64 = export_fixture::touch;\n");
    let dir = settings.work.join(format!("export-{seed}"));
    let _ = std::fs::create_dir_all(&dir);
    let mut result = check_in(seed, &plugin, &settings.toolchain.rustc, &dir, &source, stats);
    if result.is_ok() && seed.is_multiple_of(STORE_EVERY_SEEDS) && settings.driver.exists() {
        result = check_store(seed, settings, &plugin, &dir);
    }
    if !settings.keep {
        let _ = std::fs::remove_dir_all(&dir);
    }
    result
}

fn check_in(seed: u64, plugin: &Path, rustc: &Path, dir: &Path, source: &str, stats: &mut Stats) -> Result<(), Violation> {
    std::fs::write(dir.join("main.rs"), source)
        .map_err(|error| violation("ExportSetup", seed, format!("write main.rs: {error}"), source))?;
    let externs = seed.is_multiple_of(EXTERN_EVERY_SEEDS);
    let first = dir.join("first");
    let log = export(plugin, rustc, dir, &first, externs, 1).map_err(|error| violation("ExportMismatch", seed, error, source))?;
    if !log.contains("nanorust-export: check") {
        return Err(violation(
            "ExportUnchecked",
            seed,
            "the plugin wrote no export check line".to_string(),
            source,
        ));
    }
    let first_records = records(&first).map_err(|error| violation("ExportSetup", seed, error, source))?;
    let mut saw_nested_const = false;
    let mut saw_promoted_const = false;
    for (name, bytes) in &first_records {
        let record = nanorust_export::Record::parse(bytes)
            .map_err(|error| violation("ExportRecordInvalid", seed, format!("{name}: {error}"), source))?;
        for def in 0..record.defs() {
            let segment = record.def_segment(def as u32);
            if segment == "T_NESTED" {
                saw_nested_const = true;
            }
            if segment == "T_PROMOTED" {
                saw_promoted_const = true;
            }
        }
    }
    if ARM_EXPORT_NESTED_CONST_MISSING.load(std::sync::atomic::Ordering::Relaxed) {
        saw_nested_const = false;
    }
    if !saw_nested_const || !saw_promoted_const {
        return Err(violation(
            "ExportNestedConstMissing",
            seed,
            format!("missing nested const export: T_NESTED={saw_nested_const} T_PROMOTED={saw_promoted_const}"),
            source,
        ));
    }
    if seed.is_multiple_of(DETERMINISM_EVERY_SEEDS) {
        let second = dir.join("second");
        export(plugin, rustc, dir, &second, externs, DETERMINISM_THREADS)
            .map_err(|error| violation("ExportMismatch", seed, error, source))?;
        let second_records = records(&second).map_err(|error| violation("ExportSetup", seed, error, source))?;
        if first_records != second_records {
            let names: Vec<&str> = first_records.iter().map(|(name, _)| name.as_str()).collect();
            return Err(violation(
                "ExportNondeterministic",
                seed,
                format!(
                    "exports with -Zthreads=1 and -Zthreads={DETERMINISM_THREADS} differ: {}",
                    names.join(", ")
                ),
                source,
            ));
        }
    }
    if seed.is_multiple_of(SPLIT_EVERY_SEEDS) {
        check_split(seed, plugin, rustc, dir, source)?;
    }
    if seed.is_multiple_of(DETERMINISM_EVERY_SEEDS) {
        check_reuse(seed, plugin, rustc, dir, source)?;
    }
    stats.programs += 1;
    Ok(())
}

fn check_split(seed: u64, plugin: &Path, rustc: &Path, dir: &Path, source: &str) -> Result<(), Violation> {
    let program = crate::rust::stmt::generate(seed);
    let (mut library, binary) = program.split_sources();
    library.push_str(&FIXTURE.replace("mod export_fixture", "pub mod export_fixture"));
    let setup = |error: std::io::Error| violation("ExportSetup", seed, format!("write split crates: {error}"), source);
    std::fs::write(dir.join("gen.rs"), &library).map_err(setup)?;
    std::fs::write(dir.join("split.rs"), &binary).map_err(setup)?;
    let out = dir.join("split-records");
    let _ = std::fs::remove_dir_all(&out);
    let library_arguments = ["--crate-type", "lib", "--crate-name", "genlib", "gen.rs", "-o", "libgenlib.rlib"];
    compile(plugin, rustc, dir, &out, &library_arguments, "").map_err(|error| violation("ExportSplitLibrary", seed, error, &library))?;
    let binary_arguments = [
        "--crate-type",
        "bin",
        "split.rs",
        "--extern",
        "genlib=libgenlib.rlib",
        "-o",
        "split-main",
    ];
    let log = compile(plugin, rustc, dir, &out, &binary_arguments, "genlib")
        .map_err(|error| violation("ExportSplitExtern", seed, error, &binary))?;
    if log.matches("nanorust-export: check").count() < 2 {
        return Err(violation(
            "ExportUnchecked",
            seed,
            "the extern library was not exported".to_string(),
            &binary,
        ));
    }
    Ok(())
}

const CORPUS_TIMEOUT_SECONDS: u64 = 3600;

pub fn corpus(corpus: &Path, root: &Path, only: &[String], plugin: &Path, rustc: &Path) -> std::process::ExitCode {
    let text = match std::fs::read_to_string(corpus) {
        Ok(text) => text,
        Err(error) => {
            eprintln!("nanorust-sim: export corpus {}: {error}", corpus.display());
            return std::process::ExitCode::FAILURE;
        }
    };
    let mut failing = 0;
    for line in text.lines().map(str::trim).filter(|line| line.starts_with("repo ")) {
        let mut name = "";
        let mut build: Vec<&str> = Vec::new();
        for field in line.split_whitespace().skip(1) {
            match field.split_once('=') {
                Some(("name", value)) => name = value,
                Some(("build", value)) => build = value.split(',').filter(|arg| !arg.is_empty()).collect(),
                _ => {}
            }
        }
        if name.is_empty() || (!only.is_empty() && !only.iter().any(|repo| repo == name)) {
            continue;
        }
        let dir = root.join(name);
        if !dir.join("Cargo.toml").exists() {
            println!("export corpus {name}: MISSING {}", dir.display());
            continue;
        }
        let target = std::env::temp_dir().join(format!("nanorust-export-corpus-{name}-{}", std::process::id()));
        let records = target.join("records");
        let _ = std::fs::create_dir_all(&records);
        let mut command = Command::new("cargo");
        command
            .current_dir(&dir)
            .arg("build")
            .args(&build)
            .env("RUSTC", rustc)
            .env("RUSTC_WRAPPER", "")
            .env("CARGO_TARGET_DIR", &target)
            .env(
                "RUSTFLAGS",
                format!("-Zcodegen-backend={} -Zthreads={DETERMINISM_THREADS}", plugin.display()),
            )
            .env("NANORUST_EXPORT", &records)
            .env("NANORUST_EXPORT_CHECK", "1");
        let verdict = match run_command(&mut command, Duration::from_secs(CORPUS_TIMEOUT_SECONDS)) {
            Err(error) => format!("FAILED {error}"),
            Ok(output) => {
                let checks: Vec<&str> = output
                    .stderr
                    .lines()
                    .filter(|line| line.starts_with("nanorust-export: check "))
                    .collect();
                let compared: u64 = checks
                    .iter()
                    .filter_map(|line| line.split("compared=").nth(1)?.split_whitespace().next()?.parse::<u64>().ok())
                    .sum();
                let mismatches: Vec<&str> = output
                    .stderr
                    .lines()
                    .filter(|line| line.starts_with("nanorust-export: mismatch"))
                    .take(4)
                    .collect();
                if output.status == "exit 0" && mismatches.is_empty() && !checks.is_empty() {
                    format!("AGREE {} crates, {compared} comparisons", checks.len())
                } else {
                    format!(
                        "DISAGREE {} after {} crates: {}",
                        output.status,
                        checks.len(),
                        mismatches.join(" | ")
                    )
                }
            }
        };
        if !verdict.starts_with("AGREE") {
            failing += 1;
        }
        println!("export corpus {name}: {verdict}");
        let _ = std::fs::remove_dir_all(&target);
    }
    if failing == 0 {
        std::process::ExitCode::SUCCESS
    } else {
        std::process::ExitCode::FAILURE
    }
}

fn main_record(out: &Path) -> Result<Vec<u8>, String> {
    let records = records(out)?;
    records
        .into_iter()
        .find(|(name, _)| name.starts_with("main-"))
        .map(|(_, bytes)| bytes)
        .ok_or_else(|| format!("no main record in {}", out.display()))
}

fn shard_files(incremental: &Path) -> Vec<(String, Vec<u8>)> {
    let mut sessions: Vec<PathBuf> = Vec::new();
    for crate_dir in std::fs::read_dir(incremental).into_iter().flatten().flatten() {
        let newest = std::fs::read_dir(crate_dir.path())
            .into_iter()
            .flatten()
            .flatten()
            .filter(|session| session.path().is_dir() && session.path().join("nanorust-export.bin").exists())
            .max_by_key(|session| session.metadata().and_then(|metadata| metadata.modified()).ok());
        if let Some(session) = newest {
            sessions.push(session.path());
        }
    }
    let mut files = Vec::new();
    for session in sessions {
        for entry in std::fs::read_dir(&session).into_iter().flatten().flatten() {
            let name = entry.file_name().to_string_lossy().into_owned();
            if name.ends_with(".nrm")
                && let Ok(bytes) = std::fs::read(entry.path())
            {
                files.push((name, bytes));
            }
        }
    }
    files.sort();
    files
}

fn check_reuse(seed: u64, plugin: &Path, rustc: &Path, dir: &Path, source: &str) -> Result<(), Violation> {
    let kept_incremental = dir.join("incremental");
    let fresh_incremental = dir.join("incremental-fresh");
    let kept_flag = format!("incremental={}", kept_incremental.display());
    let fresh_flag = format!("incremental={}", fresh_incremental.display());
    let kept_arguments = [
        "--crate-type",
        "bin",
        "main.rs",
        "-o",
        "main",
        "-C",
        kept_flag.as_str(),
        "-Zthreads=8",
    ];
    let fresh_arguments = ["--crate-type", "bin", "main.rs", "-o", "main", "-C", fresh_flag.as_str()];
    let shards = [("NANORUST_EXPORT_SHARDS", "1"), ("NANORUST_EXPORT_SESSION", "1")];
    let kept = dir.join("kept");
    let _ = std::fs::remove_dir_all(&kept);
    let _ = std::fs::remove_dir_all(&kept_incremental);
    let _ = std::fs::remove_dir_all(&fresh_incremental);
    let fail = |kind: &str, detail: String| violation(kind, seed, detail, source);
    let build = |out: &Path, arguments: &[&str], check: bool| {
        compile_env(plugin, rustc, dir, out, arguments, "", check, &shards).map_err(|error| fail("ExportReuse", error))
    };
    build(&kept, &kept_arguments, false)?;
    let again = build(&kept, &kept_arguments, false)?;
    if !again.contains("nanorust-export: main unchanged") {
        return Err(fail("ExportReuseMissed", "an unchanged crate was exported again".to_string()));
    }
    let edited = format!(
        "{source}\npub fn export_edit_marker(value: u32) -> u32 {{\n    value.wrapping_mul(7)\n}}\n#[used]\nstatic EXPORT_EDIT: fn(u32) -> u32 = export_edit_marker;\n"
    );
    std::fs::write(dir.join("main.rs"), &edited).map_err(|error| fail("ExportSetup", error.to_string()))?;
    build(&kept, &kept_arguments, false)?;
    let fresh = dir.join("fresh");
    let _ = std::fs::remove_dir_all(&fresh);
    build(&fresh, &fresh_arguments, true)?;
    let reused = main_record(&kept).map_err(|error| fail("ExportSetup", error))?;
    let rebuilt = main_record(&fresh).map_err(|error| fail("ExportSetup", error))?;
    std::fs::write(dir.join("main.rs"), source).map_err(|error| fail("ExportSetup", error.to_string()))?;
    if reused != rebuilt {
        return Err(fail(
            "ExportStale",
            "after an edit, the kept record differs from a fresh export of the edited crate".to_string(),
        ));
    }
    let kept_shards = shard_files(&kept_incremental);
    let fresh_shards = shard_files(&fresh_incremental);
    if kept_shards.is_empty() {
        return Err(fail(
            "ExportShardMissing",
            "an incremental build in shard mode wrote no mono shards".to_string(),
        ));
    }
    if kept_shards != fresh_shards {
        let only_kept: Vec<&str> = kept_shards
            .iter()
            .filter(|(name, _)| !fresh_shards.iter().any(|(other, _)| other == name))
            .map(|(name, _)| name.as_str())
            .collect();
        let only_fresh: Vec<&str> = fresh_shards
            .iter()
            .filter(|(name, _)| !kept_shards.iter().any(|(other, _)| other == name))
            .map(|(name, _)| name.as_str())
            .collect();
        let differing: Vec<&str> = kept_shards
            .iter()
            .filter(|(name, bytes)| {
                fresh_shards
                    .iter()
                    .any(|(other, other_bytes)| other == name && other_bytes != bytes)
            })
            .map(|(name, _)| name.as_str())
            .collect();
        return Err(fail(
            "ExportStaleShard",
            format!(
                "after an edit, kept mono shards differ from a fresh build's: only kept {only_kept:?}, only fresh {only_fresh:?}, differing {differing:?}"
            ),
        ));
    }
    Ok(())
}

fn find_record(dir: &Path, prefix: &str) -> Option<PathBuf> {
    let entries = std::fs::read_dir(dir).ok()?;
    let mut found = None;
    for entry in entries.flatten() {
        let path = entry.path();
        let name = entry.file_name().to_string_lossy().into_owned();
        if path.is_dir() {
            if let Some(record) = find_record(&path, prefix) {
                found = Some(record);
            }
        } else if name.starts_with(prefix) && name.ends_with(".nrx") {
            found = Some(path);
        }
    }
    found
}

fn check_store(seed: u64, settings: &Settings, plugin: &Path, dir: &Path) -> Result<(), Violation> {
    let program = crate::rust::stmt::generate(seed);
    let (mut library, _) = program.split_sources();
    library.push_str(&FIXTURE.replace("mod export_fixture", "pub mod export_fixture"));
    let fail = |kind: &str, detail: String| violation(kind, seed, detail, &library);
    let ws = dir.join("store-ws");
    let _ = std::fs::create_dir_all(ws.join("src"));
    let manifest = "[package]\nname = \"genlib\"\nversion = \"0.1.0\"\nedition = \"2024\"\n\n[lib]\npath = \"src/lib.rs\"\n";
    std::fs::write(ws.join("Cargo.toml"), manifest).map_err(|error| fail("ExportSetup", error.to_string()))?;
    std::fs::write(ws.join("src/lib.rs"), &library).map_err(|error| fail("ExportSetup", error.to_string()))?;
    let toolchain = settings
        .toolchain
        .rustc
        .parent()
        .and_then(Path::parent)
        .and_then(Path::file_name)
        .map(|name| name.to_string_lossy().into_owned())
        .unwrap_or_default();
    let build = |target: &Path| -> Result<String, String> {
        let mut command = Command::new(&settings.driver);
        command
            .current_dir(&ws)
            .args(["build", "--offline"])
            .env("NANORUST_HOME", dir.join("home"))
            .env("NANORUST_TOOLCHAIN", &toolchain)
            .env("NANORUST_BACKEND_BY_PATH", "1")
            .env("NANORUST_BACKEND", plugin)
            .env("NANORUST_REMOTE", "off")
            .env("NANORUST_RECORDS", "1")
            .env("NANORUST_JOURNAL", "0")
            .env("NANORUST_DETACHED_RECORD", "0")
            .env("CARGO_PROFILE_DEV_SPLIT_DEBUGINFO", "off")
            .env("CARGO_TARGET_DIR", target)
            .env_remove("RUSTFLAGS");
        let canary = nanorust_sim_core::armed_canary();
        if canary != Canary::None {
            command.env("NANORUST_CANARY", canary.name());
        }
        let output = run_command(&mut command, Duration::from_secs(COMPILE_TIMEOUT_SECONDS))?;
        if output.status != "exit 0" {
            return Err(format!(
                "{}: {}",
                output.status,
                output.stderr.lines().rev().take(4).collect::<Vec<_>>().join(" | ")
            ));
        }
        Ok(output.stderr)
    };
    let first_target = dir.join("store-first");
    let _ = std::fs::remove_dir_all(&first_target);
    build(&first_target).map_err(|error| fail("ExportStoreBuild", error))?;
    let first = find_record(&first_target, "genlib").ok_or_else(|| {
        fail(
            "ExportRecordMissing",
            "a nanorust build with NANORUST_RECORDS=1 wrote no genlib record".to_string(),
        )
    })?;
    let first_bytes = std::fs::read(&first).map_err(|error| fail("ExportSetup", error.to_string()))?;
    nanorust_export::Record::parse(&first_bytes).map_err(|error| fail("ExportRecordInvalid", error.to_string()))?;
    let second_target = dir.join("store-second");
    let _ = std::fs::remove_dir_all(&second_target);
    let log = build(&second_target).map_err(|error| fail("ExportStoreBuild", error))?;
    if !log.contains(" restored") || log.contains(" 0 restored") {
        return Err(fail(
            "ExportStoreMissed",
            "the second build restored nothing from the store".to_string(),
        ));
    }
    let second = find_record(&second_target, "genlib").ok_or_else(|| {
        fail(
            "ExportRecordNotRestored",
            "a crate restored from the store came back without its record".to_string(),
        )
    })?;
    let second_bytes = std::fs::read(&second).map_err(|error| fail("ExportSetup", error.to_string()))?;
    if first_bytes != second_bytes {
        return Err(fail(
            "ExportRecordNotRestored",
            "the restored record differs from the recorded one".to_string(),
        ));
    }
    Ok(())
}
