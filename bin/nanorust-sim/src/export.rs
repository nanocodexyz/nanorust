use crate::programs::Settings;
use crate::toolchain::run_command;
use crate::{Stats, Violation};
use nanorust_sim_core::{Canary, Check};
use std::path::Path;
use std::process::Command;
use std::time::Duration;

const EXTERN_EVERY_SEEDS: u64 = 8;
const DETERMINISM_EVERY_SEEDS: u64 = 4;
const COMPILE_TIMEOUT_SECONDS: u64 = 300;

fn violation(kind: &str, seed: u64, detail: String, source: &str) -> Violation {
    Violation {
        check: Check::Export,
        kind: kind.to_string(),
        seed,
        detail,
        reproducer: Some(source.to_string()),
    }
}

fn export(plugin: &Path, rustc: &Path, dir: &Path, out: &Path, externs: bool) -> Result<String, String> {
    let _ = std::fs::remove_dir_all(out);
    let mut command = Command::new(rustc);
    command
        .current_dir(dir)
        .args(["--edition", "2024", "--cap-lints", "allow", "--crate-type", "bin", "main.rs", "-o"])
        .arg(dir.join("main"))
        .arg(format!("-Zcodegen-backend={}", plugin.display()))
        .env("NANORUST_EXPORT", out)
        .env("NANORUST_EXPORT_CHECK", "1");
    if externs {
        command.env("NANORUST_EXPORT_EXTERN", "1");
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
    let source = program.source();
    let dir = settings.work.join(format!("export-{seed}"));
    let _ = std::fs::create_dir_all(&dir);
    let result = check_in(seed, &plugin, &settings.toolchain.rustc, &dir, &source, stats);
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
    let log = export(plugin, rustc, dir, &first, externs).map_err(|error| violation("ExportMismatch", seed, error, source))?;
    if !log.contains("nanorust-export: check") {
        return Err(violation(
            "ExportUnchecked",
            seed,
            "the plugin wrote no export check line".to_string(),
            source,
        ));
    }
    let first_records = records(&first).map_err(|error| violation("ExportSetup", seed, error, source))?;
    for (name, bytes) in &first_records {
        nanorust_export::Record::parse(bytes)
            .map_err(|error| violation("ExportRecordInvalid", seed, format!("{name}: {error}"), source))?;
    }
    if seed.is_multiple_of(DETERMINISM_EVERY_SEEDS) {
        let second = dir.join("second");
        export(plugin, rustc, dir, &second, externs).map_err(|error| violation("ExportMismatch", seed, error, source))?;
        let second_records = records(&second).map_err(|error| violation("ExportSetup", seed, error, source))?;
        if first_records != second_records {
            let names: Vec<&str> = first_records.iter().map(|(name, _)| name.as_str()).collect();
            return Err(violation(
                "ExportNondeterministic",
                seed,
                format!("two exports of the same program differ: {}", names.join(", ")),
                source,
            ));
        }
    }
    stats.programs += 1;
    Ok(())
}
