use crate::toolchain::run_command;
use crate::{Stats, Violation};
use nanorust_object::Target;
use nanorust_sim_core::Check;
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::time::Duration;

pub const ENCODED_INSTRUCTIONS: u32 = 50;
pub const TOOL_TIMEOUT_SECONDS: u64 = 60;
pub const LLVM_MC_NAMES: [&str; 8] = [
    "llvm-mc-22",
    "llvm-mc-23",
    "llvm-mc-21",
    "llvm-mc-20",
    "llvm-mc-19",
    "llvm-mc-18",
    "llvm-mc",
    "/usr/lib/llvm-22/bin/llvm-mc",
];

#[derive(Clone, Debug, Default)]
pub struct Tools {
    pub llvm_mc: Option<PathBuf>,
    pub readelf: Option<PathBuf>,
    pub llvm_readobj: Option<PathBuf>,
}

fn runs(program: &Path, argument: &str) -> bool {
    Command::new(program)
        .arg(argument)
        .stdout(Stdio::null())
        .stderr(Stdio::null())
        .status()
        .is_ok_and(|status| status.success())
}

impl Tools {
    pub fn discover(llvm_mc: Option<PathBuf>, rustc: &Path) -> Tools {
        let llvm_mc = llvm_mc.or_else(|| {
            LLVM_MC_NAMES
                .iter()
                .map(PathBuf::from)
                .find(|candidate| runs(candidate, "--version"))
        });
        let readelf = Some(PathBuf::from("readelf")).filter(|candidate| runs(candidate, "--version"));
        let sysroot = rustc.parent().and_then(Path::parent).map(Path::to_path_buf).unwrap_or_default();
        let readobj = sysroot.join("lib/rustlib/x86_64-unknown-linux-gnu/bin/llvm-readobj");
        let llvm_readobj = Some(readobj).filter(|candidate| runs(candidate, "--version"));
        Tools {
            llvm_mc,
            readelf,
            llvm_readobj,
        }
    }
}

fn violation(check: Check, kind: &str, seed: u64, detail: String) -> Violation {
    Violation {
        check,
        kind: kind.to_string(),
        seed,
        detail,
        reproducer: None,
    }
}

fn with_input(program: &Path, arguments: &[&str], input: &str) -> Result<(String, String, bool), String> {
    let mut child = Command::new(program)
        .args(arguments)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .map_err(|error| format!("spawn {}: {error}", program.display()))?;
    child
        .stdin
        .take()
        .expect("stdin piped")
        .write_all(input.as_bytes())
        .map_err(|error| format!("stdin: {error}"))?;
    let output = child.wait_with_output().map_err(|error| format!("wait: {error}"))?;
    Ok((
        String::from_utf8_lossy(&output.stdout).into_owned(),
        String::from_utf8_lossy(&output.stderr).into_owned(),
        output.status.success(),
    ))
}

pub fn check_encodings(seed: u64, tools: &Tools, stats: &mut Stats) -> Result<(), Violation> {
    let Some(llvm_mc) = &tools.llvm_mc else {
        stats.skipped.insert("encodings: no llvm-mc found".to_string());
        return Ok(());
    };
    let sample = nanorust_x86_64::encode_sample(seed, ENCODED_INSTRUCTIONS);
    let input = nanorust_x86_64::llvm_mc_input(&sample.bytes);
    let (stdout, stderr, success) = with_input(llvm_mc, &["--disassemble", "-triple=x86_64", "-output-asm-variant=1"], &input)
        .map_err(|error| violation(Check::Encodings, "Harness", seed, error))?;
    if !success || stderr.contains("invalid instruction") || stderr.contains("warning") {
        return Err(violation(
            Check::Encodings,
            "LlvmMcRejects",
            seed,
            format!("llvm-mc: {}", stderr.lines().take(6).collect::<Vec<_>>().join(" | ")),
        ));
    }
    let actual = nanorust_x86_64::normalize_disassembly(&stdout);
    for (index, expected) in sample.expected.iter().enumerate() {
        let got = actual.get(index).map_or("<missing>", String::as_str);
        if got != expected {
            return Err(violation(
                Check::Encodings,
                "EncodingMismatch",
                seed,
                format!(
                    "instruction {index}: {:?} encoded as {:02x?}, llvm-mc reads {got:?}, expected {expected:?}",
                    sample.instructions[index], sample.bytes
                ),
            ));
        }
    }
    if actual.len() != sample.expected.len() {
        return Err(violation(
            Check::Encodings,
            "EncodingMismatch",
            seed,
            format!("{} instructions, llvm-mc read {}", sample.expected.len(), actual.len()),
        ));
    }
    stats.encoded += sample.expected.len() as u64;
    check_asm(seed, llvm_mc, stats)?;
    check_aarch64(seed, llvm_mc, stats)
}

pub const ASM_LINES: u32 = 100;

fn check_asm(seed: u64, llvm_mc: &Path, stats: &mut Stats) -> Result<(), Violation> {
    let lines = nanorust_asm::sample::sample_lines(seed, ASM_LINES);
    let ours = nanorust_asm::sample::encode_lines(&lines).map_err(|error| violation(Check::Encodings, "AsmRejects", seed, error))?;
    let input = format!(".intel_syntax noprefix\n{}\n", lines.join("\n"));
    let (stdout, stderr, success) = with_input(llvm_mc, &["-triple=x86_64", "-show-encoding", "-x86-asm-syntax=intel"], &input)
        .map_err(|error| violation(Check::Encodings, "Harness", seed, error))?;
    if !success || stderr.contains("error") {
        return Err(violation(
            Check::Encodings,
            "AsmLlvmMcRejects",
            seed,
            format!("llvm-mc: {}", stderr.lines().take(6).collect::<Vec<_>>().join(" | ")),
        ));
    }
    let expected: Vec<Vec<u8>> = stdout
        .lines()
        .filter_map(|line| line.split_once("encoding: [").map(|(_, rest)| rest.trim_end_matches(']')))
        .map(|bytes| {
            bytes
                .split(',')
                .filter_map(|byte| u8::from_str_radix(byte.trim().trim_start_matches("0x"), 16).ok())
                .collect()
        })
        .collect();
    if expected.len() != lines.len() {
        return Err(violation(
            Check::Encodings,
            "AsmEncodingMismatch",
            seed,
            format!("{} lines, llvm-mc encoded {}", lines.len(), expected.len()),
        ));
    }
    for (index, line) in lines.iter().enumerate() {
        if ours[index] != expected[index] {
            return Err(violation(
                Check::Encodings,
                "AsmEncodingMismatch",
                seed,
                format!("'{line}': ours {:02x?}, llvm-mc {:02x?}", ours[index], expected[index]),
            ));
        }
    }
    stats.encoded += lines.len() as u64;
    check_asm_a64(seed, llvm_mc, stats)
}

fn check_asm_a64(seed: u64, llvm_mc: &Path, stats: &mut Stats) -> Result<(), Violation> {
    let lines = nanorust_asm::sample::sample_a64_lines(seed, ASM_LINES);
    let mut ours = Vec::with_capacity(lines.len());
    for line in &lines {
        let (bytes, _) = nanorust_asm::aarch64::assemble(line, &[])
            .map_err(|error| violation(Check::Encodings, "AsmA64Rejects", seed, format!("'{line}': {error}")))?;
        ours.push(bytes);
    }
    let input = format!(
        "{}
",
        lines.join(
            "
"
        )
    );
    let (stdout, stderr, success) = with_input(llvm_mc, &["-triple=aarch64", "-mattr=+neon,+sha3,+aes", "-show-encoding"], &input)
        .map_err(|error| violation(Check::Encodings, "Harness", seed, error))?;
    if !success || stderr.contains("error") {
        return Err(violation(
            Check::Encodings,
            "AsmA64LlvmMcRejects",
            seed,
            format!("llvm-mc: {}", stderr.lines().take(6).collect::<Vec<_>>().join(" | ")),
        ));
    }
    let expected: Vec<Vec<u8>> = stdout
        .lines()
        .filter_map(|line| line.split_once("encoding: [").map(|(_, rest)| rest.trim_end_matches(']')))
        .map(|bytes| {
            bytes
                .split(',')
                .filter_map(|byte| u8::from_str_radix(byte.trim().trim_start_matches("0x"), 16).ok())
                .collect()
        })
        .collect();
    if expected.len() != lines.len() {
        return Err(violation(
            Check::Encodings,
            "AsmA64EncodingMismatch",
            seed,
            format!("{} lines, llvm-mc encoded {}", lines.len(), expected.len()),
        ));
    }
    for (index, line) in lines.iter().enumerate() {
        if ours[index] != expected[index] {
            return Err(violation(
                Check::Encodings,
                "AsmA64EncodingMismatch",
                seed,
                format!("'{line}': ours {:02x?}, llvm-mc {:02x?}", ours[index], expected[index]),
            ));
        }
    }
    stats.encoded += lines.len() as u64;
    Ok(())
}

fn check_aarch64(seed: u64, llvm_mc: &Path, stats: &mut Stats) -> Result<(), Violation> {
    let sample = nanorust_aarch64::sample::encode_sample(seed, ENCODED_INSTRUCTIONS)
        .map_err(|error| violation(Check::Encodings, "Aarch64EncoderRejects", seed, error))?;
    let input = nanorust_aarch64::sample::llvm_mc_input(&sample);
    let (stdout, stderr, success) = with_input(llvm_mc, &nanorust_aarch64::sample::LLVM_MC_ARGS, &input)
        .map_err(|error| violation(Check::Encodings, "Harness", seed, error))?;
    if !success || stderr.contains("error") {
        return Err(violation(
            Check::Encodings,
            "Aarch64LlvmMcRejects",
            seed,
            format!("llvm-mc: {}", stderr.lines().take(6).collect::<Vec<_>>().join(" | ")),
        ));
    }
    nanorust_aarch64::sample::check_llvm_mc(&sample, &stdout)
        .map_err(|error| violation(Check::Encodings, "Aarch64EncodingMismatch", seed, error))?;
    stats.encoded += sample.words.len() as u64;
    Ok(())
}

pub fn check_objects(seed: u64, tools: &Tools, work: &Path, stats: &mut Stats) -> Result<(), Violation> {
    let bytes = nanorust_object::sim::check_seed(seed).map_err(|error| violation(Check::Objects, "RoundTrip", seed, error))?;
    stats.object_bytes += bytes as u64;
    let dir = work.join(format!("objects-{seed}"));
    std::fs::create_dir_all(&dir).map_err(|error| violation(Check::Objects, "Harness", seed, format!("mkdir: {error}")))?;
    let result = check_with_readers(seed, tools, &dir);
    let _ = std::fs::remove_dir_all(&dir);
    result
}

fn check_with_readers(seed: u64, tools: &Tools, dir: &Path) -> Result<(), Violation> {
    for target in Target::ALL {
        let object = nanorust_object::sim::random_object(seed, target);
        let bytes = object
            .write()
            .map_err(|error| violation(Check::Objects, "Write", seed, format!("{}: {error:?}", target.name())))?;
        let path = dir.join(format!("{}.o", target.name()));
        std::fs::write(&path, &bytes).map_err(|error| violation(Check::Objects, "Harness", seed, format!("write: {error}")))?;
        let mut readers: Vec<(PathBuf, Vec<&str>)> = Vec::new();
        if let Some(readelf) = &tools.readelf
            && target != Target::Aarch64Darwin
        {
            readers.push((readelf.clone(), vec!["-a", "-W"]));
        }
        if let Some(readobj) = &tools.llvm_readobj {
            readers.push((readobj.clone(), vec!["--all"]));
        }
        for (reader, arguments) in readers {
            let mut command = Command::new(&reader);
            command.args(&arguments).arg(&path);
            let outcome = run_command(&mut command, Duration::from_secs(TOOL_TIMEOUT_SECONDS))
                .map_err(|error| violation(Check::Objects, "Harness", seed, error))?;
            let complaint = outcome.stderr.lines().find(|line| {
                let lower = line.to_ascii_lowercase();
                lower.contains("warning") || lower.contains("error")
            });
            if outcome.status != "exit 0" || complaint.is_some() {
                return Err(violation(
                    Check::Objects,
                    "ReaderRejects",
                    seed,
                    format!(
                        "{} {}: {} {}",
                        reader.display(),
                        target.name(),
                        outcome.status,
                        complaint.unwrap_or("")
                    ),
                ));
            }
        }
    }
    Ok(())
}
