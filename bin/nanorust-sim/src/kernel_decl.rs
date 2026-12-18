use crate::programs::Settings;
use crate::toolchain::{Backend, Build, CompileError, Split};
use crate::{Stats, Violation};
use nanorust_sim_core::{Check, Prng};
use std::time::Duration;

pub const SEED_STRIDE: u64 = 32;
pub const RUN_TIMEOUT_SECONDS: u64 = 20;
pub const FORGED_LIMB_HIGH_BIT: u64 = 1 << 63;

const LIBRARY: &str = r#"#![no_std]
#![feature(register_tool)]
#![register_tool(nanorust)]

pub mod u256 {
    #[nanorust::kernel = "u256.add"]
    #[inline(never)]
    pub fn add(_: [u64; 4], _: [u64; 4]) -> [u64; 4] {
        [DECLARED; 4]
    }

    #[inline(never)]
    pub fn sub(_: [u64; 4], _: [u64; 4]) -> [u64; 4] {
        [UNDECLARED; 4]
    }
}
"#;

const BINARY: &str = r#"use std::hint::black_box;

fn main() {
    let sum = nanorust_kernels::u256::add(black_box([1; 4]), black_box([1; 4]));
    let difference = nanorust_kernels::u256::sub(black_box([3; 4]), black_box([1; 4]));
    println!("{sum:?} {difference:?}");
}
"#;

pub fn check(seed: u64, settings: &Settings, stats: &mut Stats) -> Result<(), Violation> {
    if !seed.is_multiple_of(SEED_STRIDE) || !cfg!(target_arch = "aarch64") || settings.toolchain.nanorust.is_none() {
        return Ok(());
    }
    let mut prng = Prng::new(seed);
    let declared = prng.next_u64() | FORGED_LIMB_HIGH_BIT;
    let undeclared = prng.next_u64() | FORGED_LIMB_HIGH_BIT;
    let library = LIBRARY
        .replace("UNDECLARED", &format!("{undeclared}u64"))
        .replace("DECLARED", &format!("{declared}u64"));
    let violation = |kind: &str, detail: String| Violation {
        check: Check::Native,
        kind: kind.to_string(),
        seed,
        detail,
        reproducer: Some(format!("{library}\n// main.rs\n{BINARY}")),
    };
    let split = Split {
        library: Backend::Nanorust,
        binary: Backend::Nanorust,
        optimize: true,
    };
    let build = Build {
        overflow_checks: false,
        codegen_units: 1,
        debuginfo: 0,
    };
    let dir = settings.work.join(format!("kernel-decl-{seed}"));
    let _ = std::fs::remove_dir_all(&dir);
    let binary = match settings
        .toolchain
        .compile_split_named(split, &dir, "nanorust_kernels", &library, BINARY, &build)
    {
        Ok(binary) => binary,
        Err(CompileError::Unsupported(reason)) => {
            *stats.unsupported.entry(format!("kernel declaration: {reason}")).or_default() += 1;
            return Ok(());
        }
        Err(error) => return Err(violation("KernelDeclCompileFailed", format!("{error:?}"))),
    };
    stats.programs += 1;
    let outcome = settings
        .toolchain
        .run(&binary, Duration::from_secs(RUN_TIMEOUT_SECONDS))
        .map_err(|error| violation("KernelDeclRunFailed", error))?;
    stats.runs += 1;
    let expected = format!("[{declared}, {declared}, {declared}, {declared}] [{undeclared}, {undeclared}, {undeclared}, {undeclared}]\n");
    if outcome.stdout != expected {
        return Err(violation(
            "ForeignKernelRecognized",
            format!(
                "a crate named nanorust_kernels that is not the kernel crate had its functions replaced: expected {expected:?}, got {:?} ({})",
                outcome.stdout, outcome.status
            ),
        ));
    }
    if !settings.keep {
        let _ = std::fs::remove_dir_all(&dir);
    }
    Ok(())
}
