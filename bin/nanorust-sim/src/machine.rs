use crate::toolchain::run_command;
use crate::{Stats, Violation};
use nanorust_object::Target;
use nanorust_sim_core::Check;
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::time::Duration;

pub const MACHO_REJECTS_FNID_SECTION_CANARY: &str = "macho-rejects-fnid-section";
pub const MACHO_FNID_NAME_MISMATCH_CANARY: &str = "macho-fnid-name-mismatch";
pub const AARCH64_DARWIN_O0_COMPILE_CANARY: &str = "aarch64-darwin-o0-compile";

pub const ENCODED_INSTRUCTIONS: u32 = 50;
pub const TOOL_TIMEOUT_SECONDS: u64 = 60;
pub const LLVM_MC_NAMES: [&str; 9] = [
    "llvm-mc-23",
    "llvm-mc-22",
    "llvm-mc-21",
    "llvm-mc-20",
    "llvm-mc-19",
    "llvm-mc-18",
    "llvm-mc",
    "/usr/lib/llvm-23/bin/llvm-mc",
    "/usr/lib/llvm-22/bin/llvm-mc",
];

#[derive(Clone, Debug, Default)]
pub struct Tools {
    pub llvm_mc: Option<PathBuf>,
    pub readelf: Option<PathBuf>,
    pub llvm_readobj: Option<PathBuf>,
    pub bitwuzla: Option<PathBuf>,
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
    pub fn discover(llvm_mc: Option<PathBuf>, bitwuzla: Option<PathBuf>, rustc: &Path) -> Tools {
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
        let bitwuzla = find_bitwuzla(bitwuzla);
        Tools {
            llvm_mc,
            readelf,
            llvm_readobj,
            bitwuzla,
        }
    }
}

pub fn find_bitwuzla(configured: Option<PathBuf>) -> Option<PathBuf> {
    configured.or_else(|| Some(PathBuf::from(crate::smt::BITWUZLA_NAME)).filter(|candidate| runs(candidate, "--version")))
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

pub fn with_input(program: &Path, arguments: &[&str], input: &str) -> Result<(String, String, bool), String> {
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
    check_stencils(seed, stats)?;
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
    let mut lines = nanorust_asm::sample::sample_a64_lines(seed, ASM_LINES);
    let pair_offset = ((seed % 15) as i32 + 1) * 16;
    let q0 = (seed % 30) as u32;
    let q1 = q0 + 1;
    let base = (seed % 28) as u32;
    lines.push(format!("ldp q{q0}, q{q1}, [x{base}, #{pair_offset}]"));
    lines.push(format!("stp q{q0}, q{q1}, [x{base}, #-{pair_offset}]"));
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
    let (stdout, stderr, success) = with_input(
        llvm_mc,
        &["-triple=aarch64", "-mattr=+neon,+sha3,+aes,+fullfp16", "-show-encoding"],
        &input,
    )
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
    let result = check_with_readers(seed, tools, &dir)
        .and_then(|()| check_aarch64_codegen_invariants(seed, tools, &dir))
        .and_then(|()| crate::link_gc::check(seed, stats));
    let _ = std::fs::remove_dir_all(&dir);
    result
}

fn check_aarch64_codegen_invariants(seed: u64, tools: &Tools, dir: &Path) -> Result<(), Violation> {
    let k1 = ((seed.wrapping_mul(0x9e37_79b9_7f4a_7c15)) & 0x7fff) as i64 + 17;
    let k2 = ((seed.wrapping_mul(0xbf58_476d_1ce4_e5b9)) & 0x7fff) as i64 + 29;
    let text = format!(
        r#"data d0 "a64_const_val" local default align 8 const bytes "0102030405060708"
func f0 "a64_pair_safe" export default c (i64, i64, i64, i64) -> (i64) {{
    ss0 = slot 32 align 8
block0(v0: i64, v1: i64, v2: i64, v3: i64):
    v4 = stack_addr ss0 + 0
    store.i64 v0, [v4 + 0] align 8
    store.i64 v2, [v4 + 16] align 8
    v5 = iconst.i64 {k1}
    v6 = iadd.i64 v1, v5
    store.i64 v6, [v4 + 8] align 8
    v7 = iconst.i64 {k2}
    v8 = bxor.i64 v3, v7
    store.i64 v8, [v4 + 24] align 8
    v9 = load.i64 [v4 + 0] align 8
    v10 = load.i64 [v4 + 8] align 8
    v11 = load.i64 [v4 + 16] align 8
    v12 = load.i64 [v4 + 24] align 8
    v13 = iadd.i64 v9, v10
    v14 = iadd.i64 v11, v12
    v15 = bxor.i64 v13, v14
    return v15
}}
func f1 "a64_pair_alias" export default c (i64, i64) -> (i64) {{
    ss0 = slot 16 align 8
block0(v0: i64, v1: i64):
    v2 = stack_addr ss0 + 0
    store.i64 v0, [v2 + 0] align 8
    v3 = load.i64 [v2 + 0] align 8
    v4 = iadd.i64 v3, v1
    store.i64 v4, [v2 + 8] align 8
    v5 = load.i64 [v2 + 8] align 8
    return v5
}}
func f2 "a64_cold_outline" export default c (i64, i64) -> (i64) {{
block0(v0: i64, v1: i64):
    v2 = iconst.i64 0
    v3 = icmp eq v0, v2
    brif v3, block1, block2
block1:
    v4 = iconst.i64 {k1}
    v5 = iadd.i64 v1, v4
    jump block3(v5)
block2:
    trap
block3(v6: i64):
    v7 = iconst.i64 {k2}
    v8 = bxor.i64 v6, v7
    return v8
}}
func f3 "a64_sym_tail" export default c (i64) -> (i64) {{
block0(v0: i64):
    v1 = data_addr d0 + 0
    v2 = load.i64 [v1 + 0] align 8
    v3 = iadd.i64 v0, v2
    v4 = call f2(v0, v3)
    return v4
}}
"#
    );
    let module =
        nanorust_ir::parse_module(&text).map_err(|error| violation(Check::Objects, "Aarch64StressParse", seed, format!("{error}")))?;
    nanorust_ir::verify_module(&module).map_err(|error| violation(Check::Objects, "Aarch64StressVerify", seed, format!("{error}")))?;
    let compiled = nanorust_backend::generate_functions_threads(&module, Target::Aarch64Linux, nanorust_backend::OptLevel::None, 1)
        .map_err(|error| violation(Check::Objects, "Aarch64Codegen", seed, format!("{error}")))?;

    let alias_code = &compiled[1]
        .as_ref()
        .ok_or_else(|| violation(Check::Objects, "Aarch64MissingAliasFn", seed, "missing a64_pair_alias".to_string()))?
        .code;
    let mut saw_load = false;
    for &chunk in alias_code.as_chunks::<4>().0 {
        let word = u32::from_le_bytes(chunk);
        let is_ldr_x_unsigned = (word & 0xffc0_0000) == 0xf940_0000;
        let is_stp_x_signed = (word & 0xffc0_0000) == 0xa900_0000;
        if is_ldr_x_unsigned {
            saw_load = true;
        }
        if is_stp_x_signed && !saw_load {
            return Err(violation(
                Check::Objects,
                "Aarch64PairWindowAlias",
                seed,
                "STP emitted before intervening dependent load on aliasing stack slot".to_string(),
            ));
        }
    }

    let cold_code = &compiled[2]
        .as_ref()
        .ok_or_else(|| violation(Check::Objects, "Aarch64MissingColdFn", seed, "missing a64_cold_outline".to_string()))?
        .code;
    let has_branch_over_cold = cold_code.as_chunks::<4>().0.iter().any(|&chunk| {
        let word = u32::from_le_bytes(chunk);
        let is_uncond_b = (word & 0xfc00_0000) == 0x1400_0000;
        let is_cbz_cbnz = (word & 0x7e00_0000) == 0x3400_0000;
        let is_bcond = (word & 0xff00_0010) == 0x5400_0000;
        is_uncond_b || is_cbz_cbnz || is_bcond
    });
    let mut uncond_b_count = 0usize;
    let mut brk_count = 0usize;
    for &chunk in cold_code.as_chunks::<4>().0 {
        let word = u32::from_le_bytes(chunk);
        if (word & 0xfc00_0000) == 0x1400_0000 {
            uncond_b_count += 1;
        }
        if (word & 0xffe0_001f) == 0xd420_0000 {
            brk_count += 1;
        }
    }
    if !has_branch_over_cold || brk_count == 0 {
        return Err(violation(
            Check::Objects,
            "Aarch64ColdBlockOutlineMissing",
            seed,
            format!("cold block check failed: branch={has_branch_over_cold} brk={brk_count}"),
        ));
    }
    let diamond_text = format!(
        r#"func f0 "a64_diamond_jump" export default c (i64, i64) -> (i64) {{
block0(v0: i64, v1: i64):
    v2 = iconst.i64 0
    v3 = icmp eq v0, v2
    brif v3, block1, block2
block1:
    v4 = iconst.i64 {k1}
    v5 = iadd.i64 v1, v4
    jump block3(v5)
block2:
    v6 = iconst.i64 {k2}
    v7 = isub.i64 v1, v6
    jump block3(v7)
block3(v8: i64):
    return v8
}}
"#
    );
    let diamond = nanorust_ir::parse_module(&diamond_text)
        .map_err(|error| violation(Check::Objects, "Aarch64DiamondParse", seed, format!("{error}")))?;
    let diamond_compiled =
        nanorust_backend::generate_functions_threads(&diamond, Target::Aarch64Linux, nanorust_backend::OptLevel::None, 1)
            .map_err(|error| violation(Check::Objects, "Aarch64DiamondCodegen", seed, format!("{error}")))?;
    let diamond_code = &diamond_compiled[0]
        .as_ref()
        .ok_or_else(|| violation(Check::Objects, "Aarch64MissingDiamondFn", seed, "missing diamond".to_string()))?
        .code;
    let diamond_b_count = diamond_code
        .as_chunks::<4>()
        .0
        .iter()
        .filter(|&&chunk| {
            let word = u32::from_le_bytes(chunk);
            (word & 0xfc00_0000) == 0x1400_0000
        })
        .count();
    if diamond_b_count == 0 && uncond_b_count == 0 {
        return Err(violation(
            Check::Objects,
            "Aarch64ColdBlockFallthrough",
            seed,
            "missing unconditional branch at non-fallthrough block end".to_string(),
        ));
    }

    check_aarch64_v128_slot_cycle(seed)?;

    let empty_text = r#"func f0 "a64_empty_main" export default c () -> () {
block0:
    return
}
"#;
    let empty_module =
        nanorust_ir::parse_module(empty_text).map_err(|error| violation(Check::Objects, "Aarch64EmptyParse", seed, format!("{error}")))?;

    for target in [Target::Aarch64Linux, Target::Aarch64Darwin] {
        for opt in [nanorust_backend::OptLevel::None, nanorust_backend::OptLevel::Speed] {
            let opt_tag = match opt {
                nanorust_backend::OptLevel::None => "o0",
                nanorust_backend::OptLevel::Template => "tmpl",
                nanorust_backend::OptLevel::Speed => "o2",
                nanorust_backend::OptLevel::Size => "os",
                nanorust_backend::OptLevel::SizeMin => "oz",
            };
            for (tag, current) in [("stress", &module), ("empty", &empty_module)] {
                let obj = nanorust_backend::compile_module(current, target, opt).map_err(|error| {
                    violation(
                        Check::Objects,
                        "Aarch64ObjectCompile",
                        seed,
                        format!("{} {opt_tag} {tag}: {error}", target.name()),
                    )
                })?;
                nanorust_object::read::read(&obj).map_err(|error| {
                    violation(
                        Check::Objects,
                        "Aarch64ObjectRead",
                        seed,
                        format!("{} {opt_tag} {tag}: {error:?}", target.name()),
                    )
                })?;
                let path = dir.join(format!("a64-{tag}-{opt_tag}-{}.o", target.name()));
                std::fs::write(&path, &obj).map_err(|error| violation(Check::Objects, "Harness", seed, format!("write: {error}")))?;
                if let Some(readelf) = &tools.readelf
                    && target == Target::Aarch64Linux
                {
                    let mut command = Command::new(readelf);
                    command.args(["-a", "-W"]).arg(&path);
                    let outcome = run_command(&mut command, Duration::from_secs(TOOL_TIMEOUT_SECONDS))
                        .map_err(|error| violation(Check::Objects, "Harness", seed, error))?;
                    if outcome.status != "exit 0" {
                        return Err(violation(
                            Check::Objects,
                            "Aarch64ReadelfRejects",
                            seed,
                            format!("{}: {}", outcome.status, outcome.stderr),
                        ));
                    }
                }
                if let Some(readobj) = &tools.llvm_readobj
                    && target == Target::Aarch64Darwin
                {
                    let mut command = Command::new(readobj);
                    command.arg("--all").arg(&path);
                    let outcome = run_command(&mut command, Duration::from_secs(TOOL_TIMEOUT_SECONDS))
                        .map_err(|error| violation(Check::Objects, "Harness", seed, error))?;
                    let complaint = outcome.stderr.lines().find(|line| {
                        let lower = line.to_ascii_lowercase();
                        lower.contains("warning") || lower.contains("error")
                    });
                    if outcome.status != "exit 0" || complaint.is_some() {
                        return Err(violation(
                            Check::Objects,
                            "Aarch64ReadobjRejects",
                            seed,
                            format!("{} {opt_tag} {tag}: {} {}", target.name(), outcome.status, complaint.unwrap_or("")),
                        ));
                    }
                }
            }
        }
    }
    check_macho_fnid_roundtrip(seed, tools, dir, &module)?;
    Ok(())
}

fn check_aarch64_v128_slot_cycle(seed: u64) -> Result<(), Violation> {
    let text = r#"func f0 "ext_clobber" import default c () -> ()
func f1 "a64_v128_slot_cycle" export default c (i64, v128, v128) -> (v128) {
block0(v0: i64, v1: v128, v2: v128):
    call f0()
    jump block1(v0, v1, v2)
block1(v3: i64, v4: v128, v5: v128):
    call f0()
    v6 = iconst.i64 0
    v7 = icmp eq v3, v6
    brif v7, block3, block2
block2:
    call f0()
    v8 = iconst.i64 1
    v9 = isub.i64 v3, v8
    jump block1(v9, v5, v4)
block3:
    return v4
}
"#;
    let module =
        nanorust_ir::parse_module(text).map_err(|error| violation(Check::Objects, "Aarch64V128CycleParse", seed, format!("{error}")))?;
    nanorust_ir::verify_module(&module).map_err(|error| violation(Check::Objects, "Aarch64V128CycleVerify", seed, format!("{error}")))?;
    for target in [Target::Aarch64Linux, Target::Aarch64Darwin] {
        for opt in [nanorust_backend::OptLevel::None, nanorust_backend::OptLevel::Speed] {
            let compiled = nanorust_backend::generate_functions_threads(&module, target, opt, 1)
                .map_err(|error| violation(Check::Objects, "Aarch64V128CycleCodegen", seed, format!("{error}")))?;
            let code = &compiled[1]
                .as_ref()
                .ok_or_else(|| {
                    violation(
                        Check::Objects,
                        "Aarch64V128CycleMissingFn",
                        seed,
                        "missing a64_v128_slot_cycle".to_string(),
                    )
                })?
                .code;
            let mut cycle_reg: Option<u32> = None;
            let mut saw_cycle_swap = false;
            let mut emit_loads = 0u32;
            let mut emit_stores = 0u32;
            for &chunk in code.as_chunks::<4>().0 {
                let word = u32::from_le_bytes(chunk);
                let is_ldr_q_sp = (word & 0xffc0_03e0) == 0x3dc0_03e0;
                let is_str_q_sp = (word & 0xffc0_03e0) == 0x3d80_03e0;
                let is_ldr_x16_sp = (word & 0xffc0_03ff) == 0xf940_03f0;
                let is_str_x16_sp = (word & 0xffc0_03ff) == 0xf900_03f0;
                let rt = word & 0x1f;
                if is_ldr_q_sp {
                    if cycle_reg == Some(rt) {
                        return Err(violation(
                            Check::Objects,
                            "Aarch64V128CycleScratchClobber",
                            seed,
                            format!("{} {opt:?}: ldr q{rt} clobbered live cycle-breaker q{rt}", target.name()),
                        ));
                    }
                    cycle_reg = Some(rt);
                    emit_loads = 0;
                    emit_stores = 0;
                } else if is_ldr_x16_sp && cycle_reg.is_some() {
                    emit_loads += 1;
                } else if is_str_x16_sp && cycle_reg.is_some() {
                    emit_stores += 1;
                } else if is_str_q_sp && cycle_reg == Some(rt) {
                    if emit_loads >= 2 && emit_stores >= 2 {
                        saw_cycle_swap = true;
                    }
                    cycle_reg = None;
                } else {
                    cycle_reg = None;
                }
            }
            if !saw_cycle_swap {
                return Err(violation(
                    Check::Objects,
                    "Aarch64V128CycleMissingSwap",
                    seed,
                    format!("{} {opt:?}: expected v128 stack-slot swap cycle using x16", target.name()),
                ));
            }
        }
    }
    Ok(())
}

fn check_macho_fnid_roundtrip(seed: u64, tools: &Tools, dir: &Path, module: &nanorust_ir::Module) -> Result<(), Violation> {
    let compiled = nanorust_backend::generate_functions_threads(module, Target::Aarch64Darwin, nanorust_backend::OptLevel::Speed, 1)
        .map_err(|error| violation(Check::Objects, "MachoFnidCodegen", seed, format!("{error}")))?;
    let mut fnids: Vec<nanorust_fncache::FnId> = Vec::new();
    for (index, function) in module.funcs.iter_enumerated() {
        if function.body.is_none() {
            continue;
        }
        let tag = seed.wrapping_add(index.index() as u64).wrapping_mul(0x9e37_79b9_7f4a_7c15);
        let code = nanorust_fncache::Key([tag, tag.rotate_left(7)]);
        let link = nanorust_fncache::Key([tag.rotate_left(13), tag.rotate_left(29)]);
        fnids.push(nanorust_fncache::FnId { func: index, code, link });
    }
    let mut fnid_bytes = Vec::new();
    nanorust_fncache::encode_fnids(module, &mut fnids, &mut fnid_bytes);
    let entries: Vec<(String, nanorust_fncache::Key, nanorust_fncache::Key)> = fnids
        .iter()
        .map(|id| (module.funcs[id.func].name.clone(), id.code, id.link))
        .collect();
    let ir_bytes = format!("nanorust-ir-seed-{seed}").into_bytes();
    let custom_bytes = format!("custom-meta-seed-{seed}").into_bytes();
    let extra = [
        (nanorust_fncache::FNID_SECTION, fnid_bytes.as_slice()),
        (".nanorust.ir", ir_bytes.as_slice()),
        (".nanorust.custom.long.metadata.section", custom_bytes.as_slice()),
    ];
    let precompiled = std::collections::BTreeMap::new();
    let obj_first =
        nanorust_backend::write_object_owned_extra(module, Target::Aarch64Darwin, compiled.clone(), &precompiled, false, &extra)
            .map_err(|error| violation(Check::Objects, "MachoFnidWrite", seed, format!("{error}")))?;
    let obj_second = nanorust_backend::write_object_owned_extra(module, Target::Aarch64Darwin, compiled, &precompiled, false, &extra)
        .map_err(|error| violation(Check::Objects, "MachoFnidWrite", seed, format!("{error}")))?;
    if obj_first != obj_second {
        return Err(violation(
            Check::Objects,
            "MachoFnidNondeterministic",
            seed,
            "two Mach-O writes with .nanorust.fnid produced different bytes".to_string(),
        ));
    }
    let summary =
        nanorust_object::read::read(&obj_first).map_err(|error| violation(Check::Objects, "MachoFnidRead", seed, format!("{error:?}")))?;
    let Some(fnid_section) = summary
        .sections
        .iter()
        .find(|section| section.name == nanorust_fncache::FNID_SECTION)
    else {
        return Err(violation(
            Check::Objects,
            "MachoFnidMissing",
            seed,
            format!("Mach-O reader did not map back {}", nanorust_fncache::FNID_SECTION),
        ));
    };
    if fnid_section.bytes != fnid_bytes {
        return Err(violation(
            Check::Objects,
            "MachoFnidBytesMismatch",
            seed,
            "Mach-O .nanorust.fnid section bytes differed after round-trip".to_string(),
        ));
    }
    let decoded = nanorust_fncache::decode_fnids(&fnid_section.bytes)
        .map_err(|error| violation(Check::Objects, "MachoFnidDecode", seed, format!("{error}")))?;
    if decoded != entries {
        return Err(violation(
            Check::Objects,
            "MachoFnidEntriesMismatch",
            seed,
            format!("decoded {} fnid entries, expected {}", decoded.len(), entries.len()),
        ));
    }
    let Some(ir_section) = summary.sections.iter().find(|section| section.name == ".nanorust.ir") else {
        return Err(violation(
            Check::Objects,
            "MachoIrMissing",
            seed,
            "Mach-O reader did not map back .nanorust.ir".to_string(),
        ));
    };
    if ir_section.bytes != ir_bytes {
        return Err(violation(
            Check::Objects,
            "MachoIrBytesMismatch",
            seed,
            "Mach-O .nanorust.ir section bytes differed after round-trip".to_string(),
        ));
    }
    if !summary.sections.iter().any(|section| section.bytes == custom_bytes) {
        return Err(violation(
            Check::Objects,
            "MachoCustomMetaMissing",
            seed,
            "Mach-O reader missed custom long unallocated metadata section".to_string(),
        ));
    }
    let path = dir.join("a64-darwin-fnid.o");
    std::fs::write(&path, &obj_first).map_err(|error| violation(Check::Objects, "Harness", seed, format!("write: {error}")))?;
    if let Some(readobj) = &tools.llvm_readobj {
        let mut command = Command::new(readobj);
        command.arg("--all").arg(&path);
        let outcome = run_command(&mut command, Duration::from_secs(TOOL_TIMEOUT_SECONDS))
            .map_err(|error| violation(Check::Objects, "Harness", seed, error))?;
        let complaint = outcome.stderr.lines().find(|line| {
            let lower = line.to_ascii_lowercase();
            lower.contains("warning") || lower.contains("error")
        });
        if outcome.status != "exit 0" || complaint.is_some() {
            return Err(violation(
                Check::Objects,
                "MachoFnidReadobjRejects",
                seed,
                format!("llvm-readobj: {} {}", outcome.status, complaint.unwrap_or("")),
            ));
        }
    }
    let mut direct = nanorust_object::Object::new(Target::Aarch64Darwin);
    let text = direct.add_section("__TEXT,__text", nanorust_object::SectionKind::Text, 4);
    let text_off = direct.append(text, &[0xc0, 0x03, 0x5f, 0xd6], 4);
    direct.add_symbol(nanorust_object::Symbol {
        name: "fnid_stub".to_string(),
        binding: nanorust_object::Binding::Global,
        visibility: nanorust_object::Visibility::Default,
        kind: nanorust_object::SymbolKind::Func,
        definition: nanorust_object::Definition::Defined {
            section: text,
            offset_bytes: text_off,
            size_bytes: 4,
        },
    });
    for (name, payload) in [
        (nanorust_fncache::FNID_SECTION, fnid_bytes.as_slice()),
        (".nanorust.ir", ir_bytes.as_slice()),
        (".comment", b"nanorust-darwin-meta".as_slice()),
        (".nanorust.custom.long.metadata.section", custom_bytes.as_slice()),
    ] {
        let sec = direct.add_section(name, nanorust_object::SectionKind::Unallocated, 1);
        direct.append(sec, payload, 1);
    }
    nanorust_object::sim::check_object(&direct)
        .map_err(|error| violation(Check::Objects, "MachoFnidDirectRoundtrip", seed, error.to_string()))?;
    Ok(())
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

pub const STENCILS_PER_SEED: u64 = 6;

fn stencil_shapes() -> Vec<nanorust_x86_64::stencil::Shape> {
    use nanorust_ir::{BinaryOp, CastOp, IntCC, Type, UnaryOp};
    use nanorust_x86_64::stencil::Shape;
    let mut shapes = Vec::new();
    let ints = [Type::I8, Type::I16, Type::I32, Type::I64, Type::Ptr];
    let binary = [
        BinaryOp::Iadd,
        BinaryOp::Isub,
        BinaryOp::Imul,
        BinaryOp::Band,
        BinaryOp::Bor,
        BinaryOp::Bxor,
        BinaryOp::Ishl,
        BinaryOp::Ushr,
        BinaryOp::Sshr,
        BinaryOp::Udiv,
        BinaryOp::Sdiv,
        BinaryOp::Urem,
        BinaryOp::Srem,
    ];
    for ty in ints {
        for op in binary {
            shapes.push(Shape::Binary { op, ty });
        }
        for cond in [IntCC::Eq, IntCC::Ne, IntCC::Slt, IntCC::Ult, IntCC::Sge, IntCC::Ugt] {
            shapes.push(Shape::Icmp { cond, ty });
        }
        shapes.push(Shape::Unary { op: UnaryOp::Ineg, ty });
        shapes.push(Shape::Unary { op: UnaryOp::Bnot, ty });
        shapes.push(Shape::Select { ty });
        shapes.push(Shape::Copy { ty });
        if matches!(ty, Type::I32 | Type::I64 | Type::Ptr) {
            shapes.push(Shape::Const { ty, wide: false });
        }
        shapes.push(Shape::Load { ty, offset: 8 });
        shapes.push(Shape::Store { ty, offset: 16 });
    }
    shapes.push(Shape::Const { ty: Type::I64, wide: true });
    for (op, from, to) in [
        (CastOp::Zext, Type::I8, Type::I64),
        (CastOp::Sext, Type::I32, Type::I64),
        (CastOp::Trunc, Type::I64, Type::I16),
        (CastOp::Zext, Type::I16, Type::I32),
    ] {
        shapes.push(Shape::Cast { op, from, to });
    }
    for op in [BinaryOp::Fadd, BinaryOp::Fsub, BinaryOp::Fmul, BinaryOp::Fdiv] {
        shapes.push(Shape::Binary { op, ty: Type::F64 });
        shapes.push(Shape::Binary { op, ty: Type::F32 });
    }
    shapes.push(Shape::Call {
        params: vec![Type::I64, Type::I32, Type::Ptr],
        ret: Some(Type::I64),
    });
    shapes.push(Shape::Call {
        params: Vec::new(),
        ret: None,
    });
    for ty in [Type::I8, Type::I32, Type::I64] {
        shapes.push(Shape::Overflow {
            op: nanorust_ir::OverflowOp::Sadd,
            ty,
        });
        shapes.push(Shape::Overflow {
            op: nanorust_ir::OverflowOp::Umul,
            ty,
        });
        shapes.push(Shape::AtomicLoad {
            ty,
            order: nanorust_ir::AtomicOrdering::Acquire,
        });
        shapes.push(Shape::AtomicStore {
            ty,
            order: nanorust_ir::AtomicOrdering::SeqCst,
        });
        shapes.push(Shape::AtomicRmw {
            ty,
            op: nanorust_ir::RmwOp::Add,
            order: nanorust_ir::AtomicOrdering::SeqCst,
        });
        shapes.push(Shape::AtomicRmw {
            ty,
            op: nanorust_ir::RmwOp::Umax,
            order: nanorust_ir::AtomicOrdering::Relaxed,
        });
        shapes.push(Shape::AtomicCas {
            ty,
            order: nanorust_ir::AtomicOrdering::SeqCst,
        });
    }
    for ty in [Type::F32, Type::F64] {
        shapes.push(Shape::Fcmp {
            cond: nanorust_ir::FloatCC::Olt,
            ty,
        });
        shapes.push(Shape::Fcmp {
            cond: nanorust_ir::FloatCC::Une,
            ty,
        });
    }
    for len in [1, 8, 16, 24, 40] {
        shapes.push(Shape::Memcpy { len });
        shapes.push(Shape::Memset { len });
    }
    shapes
}

pub fn check_stencils(seed: u64, stats: &mut Stats) -> Result<(), Violation> {
    use nanorust_x86_64::stencil::{Shape, compile, module_for, patch};
    let shapes = stencil_shapes();
    let mut state = seed.wrapping_mul(0x9E37_79B9_7F4A_7C15) | 1;
    let mut next = || {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        state
    };
    for _ in 0..STENCILS_PER_SEED {
        let shape = &shapes[(next() % shapes.len() as u64) as usize];
        let stencil =
            compile(shape).map_err(|error| violation(Check::Encodings, "StencilRejected", seed, format!("{shape:?}: {}", error.what)))?;
        let slots: Vec<u32> = (0..nanorust_x86_64::stencil::STENCIL_OPERANDS_MAX)
            .map(|_| 0x100 + 8 * (next() % 0x10_0000) as u32)
            .collect();
        let imm = match shape {
            Shape::Const { wide: true, .. } => (next() | (1 << 40)) as i64,
            _ => 0x1000_0000 + (next() % 0x1000_0000) as i64,
        };
        let module = module_for(shape, imm).map_err(|error| violation(Check::Encodings, "StencilRejected", seed, error.what))?;
        let body_slots = module
            .func(nanorust_ir::FuncId::new(0))
            .body
            .as_ref()
            .map_or(0, |body| body.slots.len());
        let reference = nanorust_x86_64::Compiler::new()
            .compile_stencil(&module, nanorust_ir::FuncId::new(0), &slots[..body_slots])
            .map_err(|error| violation(Check::Encodings, "StencilRejected", seed, error.what))?;
        let patched = patch(&stencil, &slots, imm);
        if patched != reference.code {
            return Err(violation(
                Check::Encodings,
                "StencilMismatch",
                seed,
                format!(
                    "{shape:?}: patched {patched:02x?}, compiled {:02x?}, holes {:?}",
                    reference.code, stencil.holes
                ),
            ));
        }
        stats.encoded += 1;
    }
    Ok(())
}

pub const PINNED_STENCILS_PER_SEED: u64 = 6;
pub const PINNED_SEED_STRIDE: u64 = 4;
pub const PINNED_FRAME_BYTES: i32 = 0x108;
pub const PINNED_SLOT_BASE: i32 = 0x40;
pub const PINNED_RESULT_OFFSET: i32 = 0xD0;
pub const PINNED_SENTINEL_BASE: i64 = 0x0A5A_0000;

const PINNABLE: [nanorust_x86_64::Gpr; 8] = [
    nanorust_x86_64::Gpr::Rax,
    nanorust_x86_64::Gpr::Rcx,
    nanorust_x86_64::Gpr::Rdx,
    nanorust_x86_64::Gpr::Rsi,
    nanorust_x86_64::Gpr::Rdi,
    nanorust_x86_64::Gpr::R8,
    nanorust_x86_64::Gpr::R9,
    nanorust_x86_64::Gpr::R10,
];

fn pinned_shapes() -> Vec<nanorust_x86_64::stencil::Shape> {
    use nanorust_ir::{BinaryOp, CastOp, FloatCC, IntCC, OverflowOp, Type, UnaryOp};
    use nanorust_x86_64::stencil::Shape;
    let mut shapes = Vec::new();
    for ty in [Type::I8, Type::I16, Type::I32, Type::I64] {
        for op in [
            BinaryOp::Iadd,
            BinaryOp::Isub,
            BinaryOp::Imul,
            BinaryOp::Band,
            BinaryOp::Bor,
            BinaryOp::Bxor,
            BinaryOp::Ishl,
            BinaryOp::Ushr,
            BinaryOp::Sshr,
            BinaryOp::Udiv,
            BinaryOp::Sdiv,
            BinaryOp::Urem,
            BinaryOp::Srem,
        ] {
            shapes.push(Shape::Binary { op, ty });
        }
        for cond in [IntCC::Eq, IntCC::Ne, IntCC::Slt, IntCC::Ult, IntCC::Sge, IntCC::Ugt] {
            shapes.push(Shape::Icmp { cond, ty });
        }
        shapes.push(Shape::Unary { op: UnaryOp::Ineg, ty });
        shapes.push(Shape::Unary { op: UnaryOp::Bnot, ty });
        shapes.push(Shape::Select { ty });
        shapes.push(Shape::Copy { ty });
    }
    shapes.push(Shape::Const {
        ty: Type::I64,
        wide: false,
    });
    shapes.push(Shape::Const {
        ty: Type::I32,
        wide: false,
    });
    for ty in [Type::I8, Type::I16, Type::I32, Type::I64] {
        for op in [
            OverflowOp::Uadd,
            OverflowOp::Sadd,
            OverflowOp::Usub,
            OverflowOp::Ssub,
            OverflowOp::Umul,
            OverflowOp::Smul,
        ] {
            shapes.push(Shape::Overflow { op, ty });
        }
    }
    for ty in [Type::F32, Type::F64] {
        for cond in [FloatCC::Oeq, FloatCC::Une, FloatCC::Olt, FloatCC::Uge, FloatCC::Ord, FloatCC::Uno] {
            shapes.push(Shape::Fcmp { cond, ty });
        }
    }
    for (op, from, to) in [
        (CastOp::Zext, Type::I8, Type::I64),
        (CastOp::Sext, Type::I32, Type::I64),
        (CastOp::Sext, Type::I8, Type::I32),
        (CastOp::Trunc, Type::I64, Type::I16),
    ] {
        shapes.push(Shape::Cast { op, from, to });
    }
    shapes
}

fn shape_types(shape: &nanorust_x86_64::stencil::Shape) -> (Vec<nanorust_ir::Type>, Vec<nanorust_ir::Type>) {
    use nanorust_ir::Type;
    use nanorust_x86_64::stencil::Shape;
    match shape {
        Shape::Binary { ty, .. } => (vec![*ty, *ty], vec![*ty]),
        Shape::Unary { ty, .. } | Shape::Copy { ty } => (vec![*ty], vec![*ty]),
        Shape::Icmp { ty, .. } | Shape::Fcmp { ty, .. } => (vec![*ty, *ty], vec![Type::I8]),
        Shape::Select { ty } => (vec![Type::I8, *ty, *ty], vec![*ty]),
        Shape::Const { ty, .. } => (Vec::new(), vec![*ty]),
        Shape::Cast { from, to, .. } => (vec![*from], vec![*to]),
        Shape::Overflow { ty, .. } => (vec![*ty, *ty], vec![*ty, Type::I8]),
        _ => unreachable!("only value shapes are executed"),
    }
}

fn width_mask(ty: nanorust_ir::Type) -> u64 {
    match ty.bits() {
        64 => u64::MAX,
        bits => (1u64 << bits) - 1,
    }
}

fn pinned_wrapper(
    stencil: &nanorust_x86_64::stencil::Stencil,
    places: &[nanorust_x86_64::stencil::Place],
    outputs: usize,
    imm: i64,
) -> Vec<u8> {
    use nanorust_x86_64::inst::{AluOp, Inst, Label, Mem};
    use nanorust_x86_64::stencil::Place;
    use nanorust_x86_64::{Cond, Gpr, Width};
    let gpr_of = |place: &Place| match place {
        Place::Reg(preg) => Some(Gpr::from_number(preg.hardware())),
        Place::Slot => None,
    };
    let operands = places.len() - outputs;
    let all: [Gpr; 15] = [
        Gpr::Rax,
        Gpr::Rcx,
        Gpr::Rdx,
        Gpr::Rbx,
        Gpr::Rbp,
        Gpr::Rsi,
        Gpr::Rdi,
        Gpr::R8,
        Gpr::R9,
        Gpr::R10,
        Gpr::R11,
        Gpr::R12,
        Gpr::R13,
        Gpr::R14,
        Gpr::R15,
    ];
    let saved = [Gpr::Rbx, Gpr::Rbp, Gpr::R12, Gpr::R13, Gpr::R14, Gpr::R15];
    let sentinel = |gpr: Gpr| PINNED_SENTINEL_BASE + 0x101 * i64::from(gpr.number());
    let at = |offset: i32| Mem::base(Gpr::Rsp, offset);
    let slot = |index: usize| PINNED_SLOT_BASE + 16 * index as i32;
    let mut slots: Vec<u32> = (0..places.len()).map(|index| slot(index) as u32).collect();
    slots.resize(nanorust_x86_64::stencil::STENCIL_OPERANDS_MAX, 0);
    let body = nanorust_x86_64::stencil::patch(stencil, &slots, imm);
    let mut prologue = nanorust_x86_64::Encoder::new();
    for gpr in saved {
        prologue.emit(&Inst::Push { src: gpr });
    }
    prologue.emit(&Inst::AluRI {
        op: AluOp::Sub,
        width: Width::W64,
        dst: Gpr::Rsp,
        imm: PINNED_FRAME_BYTES,
    });
    for (index, gpr) in [Gpr::Rdi, Gpr::Rsi, Gpr::Rdx, Gpr::Rcx, Gpr::R8].into_iter().enumerate() {
        prologue.emit(&Inst::Store {
            width: Width::W64,
            dst: at(8 * index as i32),
            src: gpr,
        });
    }
    for (index, place) in places[..operands].iter().enumerate() {
        if *place == Place::Slot {
            prologue.emit(&Inst::Load {
                width: Width::W64,
                dst: Gpr::Rax,
                src: at(8 * index as i32),
            });
            prologue.emit(&Inst::Store {
                width: Width::W64,
                dst: at(slot(index)),
                src: Gpr::Rax,
            });
        }
    }
    for gpr in all {
        prologue.emit(&Inst::MovRI {
            width: Width::W64,
            dst: gpr,
            imm: sentinel(gpr),
        });
    }
    for (index, place) in places[..operands].iter().enumerate() {
        if let Some(gpr) = gpr_of(place) {
            prologue.emit(&Inst::Load {
                width: Width::W64,
                dst: gpr,
                src: at(8 * index as i32),
            });
        }
    }
    assert!(prologue.finish().is_ok(), "the wrapper prologue encodes");
    let mut epilogue = nanorust_x86_64::Encoder::new();
    epilogue.labels_reserve(2);
    let fail = Label(0);
    let done = Label(1);
    for output in 0..outputs {
        let to = at(PINNED_RESULT_OFFSET + 8 * output as i32);
        match gpr_of(&places[operands + output]) {
            Some(gpr) => epilogue.emit(&Inst::Store {
                width: Width::W64,
                dst: to,
                src: gpr,
            }),
            None => {
                epilogue.emit(&Inst::PushM {
                    src: at(slot(operands + output)),
                });
                epilogue.emit(&Inst::PopM { dst: to });
            }
        }
    }
    let writes = if nanorust_sim_core::armed(nanorust_sim_core::Canary::X86StencilPinnedWrites) {
        let mut only = nanorust_x86_64::stencil::PRegSet::EMPTY;
        for place in &places[operands..] {
            if let Place::Reg(preg) = place {
                only.insert(*preg);
            }
        }
        only
    } else {
        stencil.writes
    };
    for gpr in all {
        if writes.contains(nanorust_x86_64::minst::gpr_preg(gpr)) {
            continue;
        }
        let pinned = places[..operands].iter().position(|place| gpr_of(place) == Some(gpr));
        match pinned {
            Some(index) => epilogue.emit(&Inst::AluRM {
                op: AluOp::Cmp,
                width: Width::W64,
                dst: gpr,
                src: at(8 * index as i32),
            }),
            None => epilogue.emit(&Inst::AluRI {
                op: AluOp::Cmp,
                width: Width::W64,
                dst: gpr,
                imm: sentinel(gpr) as i32,
            }),
        }
        epilogue.emit(&Inst::Jcc {
            cond: Cond::Ne,
            target: fail,
        });
    }
    epilogue.emit(&Inst::Load {
        width: Width::W64,
        dst: Gpr::R8,
        src: at(32),
    });
    for output in 0..outputs {
        epilogue.emit(&Inst::Load {
            width: Width::W64,
            dst: Gpr::Rax,
            src: at(PINNED_RESULT_OFFSET + 8 * output as i32),
        });
        epilogue.emit(&Inst::Store {
            width: Width::W64,
            dst: Mem::base(Gpr::R8, 8 + 8 * output as i32),
            src: Gpr::Rax,
        });
    }
    epilogue.emit(&Inst::StoreI {
        width: Width::W64,
        dst: Mem::base(Gpr::R8, 0),
        imm: 0,
    });
    epilogue.emit(&Inst::Jmp { target: done });
    epilogue.bind(fail);
    epilogue.emit(&Inst::Load {
        width: Width::W64,
        dst: Gpr::R8,
        src: at(32),
    });
    epilogue.emit(&Inst::StoreI {
        width: Width::W64,
        dst: Mem::base(Gpr::R8, 0),
        imm: 1,
    });
    epilogue.bind(done);
    epilogue.emit(&Inst::AluRI {
        op: AluOp::Add,
        width: Width::W64,
        dst: Gpr::Rsp,
        imm: PINNED_FRAME_BYTES,
    });
    for gpr in saved.iter().rev() {
        epilogue.emit(&Inst::Pop { dst: *gpr });
    }
    epilogue.emit(&Inst::Ret);
    assert!(epilogue.finish().is_ok(), "the wrapper epilogue encodes");
    let mut code = prologue.bytes.clone();
    code.extend_from_slice(&body);
    code.extend_from_slice(&epilogue.bytes);
    code
}

pub fn check_pinned_stencils(seed: u64, work: &Path, stats: &mut Stats) -> Result<(), Violation> {
    use nanorust_x86_64::stencil::{Pins, Place, Shape, compile_pinned, reference_module};
    if !seed.is_multiple_of(PINNED_SEED_STRIDE) {
        return Ok(());
    }
    if !pinned_stencils_available() {
        stats.skipped.insert("pinned stencils: no x86-64 execution available".to_string());
        return Ok(());
    }
    let shapes = pinned_shapes();
    let mut state = seed.wrapping_mul(0xD1B5_4A32_D192_ED03) | 1;
    let mut next = || {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        state
    };
    let mut cases: Vec<PinnedCase> = Vec::new();
    for case in 0..PINNED_STENCILS_PER_SEED {
        let shape = shapes[(next() % shapes.len() as u64) as usize].clone();
        let (inputs, results) = shape_types(&shape);
        let floats = inputs.iter().any(|ty| ty.is_float());
        let mut places: Vec<Place> = Vec::new();
        for position in 0..inputs.len() + results.len() {
            let mut place = if next() % 4 == 0 || (floats && position < inputs.len()) {
                Place::Slot
            } else {
                Place::Reg(nanorust_x86_64::minst::gpr_preg(
                    PINNABLE[(next() % PINNABLE.len() as u64) as usize],
                ))
            };
            if place != Place::Slot && places.contains(&place) {
                place = Place::Slot;
            }
            places.push(place);
        }
        let mut scratch = nanorust_x86_64::stencil::PRegSet::EMPTY;
        for gpr in PINNABLE {
            if next() % 3 == 0 {
                scratch.insert(nanorust_x86_64::minst::gpr_preg(gpr));
            }
        }
        for number in 0..4 {
            if next() % 2 == 0 {
                scratch.insert(nanorust_x86_64::minst::xmm_preg(number));
            }
        }
        let stencil = match compile_pinned(
            &shape,
            &Pins {
                places: places.clone(),
                scratch,
            },
        ) {
            Ok(stencil) => stencil,
            Err(error) => {
                stats.skipped.insert(format!("pinned stencil: {}", error.what));
                continue;
            }
        };
        let mut values: Vec<u64> = inputs.iter().map(|_| next()).collect();
        if let Shape::Binary { op, ty } = &shape {
            use nanorust_ir::BinaryOp;
            if matches!(op, BinaryOp::Udiv | BinaryOp::Sdiv | BinaryOp::Urem | BinaryOp::Srem) {
                values[0] = (values[0] & width_mask(*ty)) >> 2;
                values[1] = (values[1] % 100) + 1;
            }
        }
        if let Shape::Select { .. } = &shape {
            values[0] &= 1;
        }
        let imm = (next() % 0x7fff_0000) as i64;
        let reference = reference_module(&shape, imm).map_err(|error| violation(Check::Encodings, "PinnedReference", seed, error.what))?;
        let mut interp = nanorust_interp::Interp::new(&reference, nanorust_interp::BasicHost::default(), 1_000_000)
            .map_err(|error| violation(Check::Encodings, "PinnedReference", seed, format!("{error:?}")))?;
        let args: Vec<u128> = values
            .iter()
            .zip(&inputs)
            .map(|(value, ty)| u128::from(*value & width_mask(*ty)))
            .collect();
        let expected = interp
            .call_by_name("__stencil", &args)
            .map_err(|error| violation(Check::Encodings, "PinnedReference", seed, format!("{shape:?}: {error:?}")))?;
        let expected: Vec<u64> = expected
            .iter()
            .zip(&results)
            .map(|(value, ty)| *value as u64 & width_mask(*ty))
            .collect();
        let code = pinned_wrapper(&stencil, &places, results.len(), imm);
        cases.push((
            format!("w{case}"),
            code,
            values,
            results,
            expected,
            format!("{shape:?} {places:?} writes {:x}", stencil.writes.0),
        ));
    }
    if cases.is_empty() {
        return Ok(());
    }
    let dir = work.join(format!("pinned-{seed}"));
    std::fs::create_dir_all(&dir).map_err(|error| violation(Check::Encodings, "Harness", seed, format!("mkdir: {error}")))?;
    let mut source = String::from("#include <stdint.h>\n#include <stdio.h>\n__asm__(\".text\\n\"\n");
    let symbol_prefix = if cfg!(target_os = "macos") { "_" } else { "" };
    for (name, code, _, _, _, _) in &cases {
        let symbol = format!("{symbol_prefix}{name}");
        let bytes: Vec<String> = code.iter().map(|byte| format!("{byte}")).collect();
        source.push_str(&format!(
            "\".p2align 4\\n.globl {symbol}\\n{symbol}:\\n.byte {}\\n\"\n",
            bytes.join(",")
        ));
    }
    source.push_str(");\n");
    for (name, _, _, _, _, _) in &cases {
        source.push_str(&format!(
            "extern void {name}(uint64_t, uint64_t, uint64_t, uint64_t, uint64_t *);\n"
        ));
    }
    source.push_str("int main(void) {\n    uint64_t out[4];\n");
    for (name, _, values, _, _, _) in &cases {
        let mut args: Vec<String> = values.iter().map(|value| format!("0x{value:x}ull")).collect();
        args.resize(4, "0".to_string());
        source.push_str(&format!(
            "    out[0] = 2; out[1] = 0; out[2] = 0; {name}({}, out); printf(\"%llx %llx %llx\\n\", (unsigned long long)out[0], (unsigned long long)out[1], (unsigned long long)out[2]);\n",
            args.join(", ")
        ));
    }
    source.push_str("    return 0;\n}\n");
    let result = run_pinned(seed, &dir, &source, &cases, stats);
    let _ = std::fs::remove_dir_all(&dir);
    result
}

type PinnedCase = (String, Vec<u8>, Vec<u64>, Vec<nanorust_ir::Type>, Vec<u64>, String);

fn run_pinned(seed: u64, dir: &Path, source: &str, cases: &[PinnedCase], stats: &mut Stats) -> Result<(), Violation> {
    std::fs::write(dir.join("pinned.c"), source)
        .map_err(|error| violation(Check::Encodings, "Harness", seed, format!("write: {error}")))?;
    let mut link = Command::new("cc");
    link.current_dir(dir).args(["-O0", "-o", "pinned", "pinned.c"]);
    if cfg!(target_os = "macos") {
        link.args(["-arch", "x86_64"]);
    }
    let linked = run_command(&mut link, Duration::from_secs(TOOL_TIMEOUT_SECONDS))
        .map_err(|error| violation(Check::Encodings, "Harness", seed, error))?;
    if linked.status != "exit 0" {
        return Err(violation(
            Check::Encodings,
            "Harness",
            seed,
            format!("cc: {}", linked.stderr.lines().take(4).collect::<Vec<_>>().join(" | ")),
        ));
    }
    let mut run = Command::new(dir.join("pinned"));
    let outcome = run_command(&mut run, Duration::from_secs(TOOL_TIMEOUT_SECONDS))
        .map_err(|error| violation(Check::Encodings, "Harness", seed, error))?;
    let lines: Vec<&str> = outcome.stdout.lines().collect();
    for (index, (_, _, values, results, expected, describe)) in cases.iter().enumerate() {
        let Some(line) = lines.get(index) else {
            return Err(violation(
                Check::Encodings,
                "PinnedStencilCrash",
                seed,
                format!("{describe} {values:x?}: {}", outcome.status),
            ));
        };
        let mut fields = line.split(' ').map(|field| u64::from_str_radix(field, 16).unwrap_or(u64::MAX));
        let flag = fields.next().unwrap_or(u64::MAX);
        let got: Vec<u64> = results
            .iter()
            .map(|ty| fields.next().unwrap_or(u64::MAX) & width_mask(*ty))
            .collect();
        if flag != 0 {
            return Err(violation(
                Check::Encodings,
                "PinnedStencilClobbers",
                seed,
                format!("{describe} {values:x?}: a register outside writes changed"),
            ));
        }
        if got != *expected {
            return Err(violation(
                Check::Encodings,
                "PinnedStencilMismatch",
                seed,
                format!("{describe} {values:x?}: got {got:x?}, interpreter {expected:x?}"),
            ));
        }
        stats.encoded += 1;
    }
    Ok(())
}

fn pinned_stencils_available() -> bool {
    if cfg!(target_arch = "x86_64") {
        return true;
    }
    if !cfg!(target_os = "macos") {
        return false;
    }
    static AVAILABLE: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *AVAILABLE.get_or_init(|| {
        Command::new("/usr/bin/arch")
            .args(["-x86_64", "/usr/bin/true"])
            .stdout(Stdio::null())
            .stderr(Stdio::null())
            .status()
            .is_ok_and(|status| status.success())
    })
}
