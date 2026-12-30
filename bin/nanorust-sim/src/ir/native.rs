use crate::toolchain::{Outcome, run_command};
use nanorust_backend::{BackendError, OptLevel, compile_module};
use nanorust_ir::{Module, Type};
use nanorust_object::Target;
use std::fmt::Write;
use std::path::Path;
use std::process::Command;
use std::time::Duration;

pub const HARNESS_TIMEOUT_SECONDS: u64 = 60;
pub const NATIVE_RUN_TIMEOUT_SECONDS: u64 = 10;
pub const NATIVE_RETRY_TIMEOUT_FACTOR: u64 = 2;

pub enum NativeError {
    Unsupported(String),
    Failed(String),
}

pub fn aarch64_available() -> bool {
    static AVAILABLE: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *AVAILABLE.get_or_init(|| {
        [crate::toolchain::AARCH64_LINKER, crate::toolchain::AARCH64_QEMU]
            .iter()
            .all(|program| {
                Command::new(program)
                    .arg("--version")
                    .output()
                    .is_ok_and(|output| output.status.success())
            })
    })
}

pub fn host() -> Target {
    if cfg!(target_os = "macos") {
        Target::Aarch64Darwin
    } else if cfg!(target_arch = "aarch64") {
        Target::Aarch64Linux
    } else {
        Target::X86_64Linux
    }
}

pub fn host_is_aarch64() -> bool {
    matches!(host(), Target::Aarch64Darwin | Target::Aarch64Linux)
}

pub fn targets() -> Vec<Target> {
    let mut targets = vec![host()];
    if host() != Target::Aarch64Linux && aarch64_available() {
        targets.push(Target::Aarch64Linux);
    }
    targets
}

pub fn compile_for(module: &Module, target: Target, opt: OptLevel) -> Result<Vec<u8>, NativeError> {
    let mut module = module.clone();
    nanorust_kernel_bodies::add_used(&mut module);
    match compile_module(&module, target, opt) {
        Ok(bytes) => Ok(bytes),
        Err(BackendError::Unsupported { what, .. }) => Err(NativeError::Unsupported(what)),
        Err(error) => Err(NativeError::Failed(error.to_string())),
    }
}

pub fn compile_merged(module: &Module, target: Target) -> Result<Vec<u8>, NativeError> {
    let fail = |error: BackendError| match error {
        BackendError::Unsupported { what, .. } => NativeError::Unsupported(what),
        error => NativeError::Failed(error.to_string()),
    };
    let mut module = module.clone();
    nanorust_kernel_bodies::add_used(&mut module);
    let compiled = nanorust_backend::generate_functions_threads(&module, target, OptLevel::None, 1).map_err(fail)?;
    nanorust_backend::write_object_sections(&module, target, &compiled, &std::collections::BTreeMap::new(), true).map_err(fail)
}

fn c_type(ty: Type) -> &'static str {
    match ty {
        Type::I8 => "uint8_t",
        Type::I16 => "uint16_t",
        Type::I32 => "uint32_t",
        Type::I64 | Type::Ptr => "uint64_t",
        Type::F32 => "float",
        Type::F64 => "double",
        Type::I128 | Type::V128 => "unsigned __int128",
    }
}

fn c_value(ty: Type, bits: u128) -> String {
    match ty {
        Type::F32 => format!("f32_of(0x{:x}u)", bits as u32),
        Type::F64 => format!("f64_of(0x{:x}ull)", bits as u64),
        _ => format!("({})0x{:x}ull", c_type(ty), bits as u64),
    }
}

pub fn harness_source(module: &Module, calls: &[(String, Vec<u128>)]) -> String {
    let mut out = String::from(
        "#include <stdint.h>\n#include <stdio.h>\n#include <string.h>\n\nint rust_eh_personality(void) { return 0; }\nstatic float f32_of(uint32_t b) { float f; memcpy(&f, &b, 4); return f; }\nstatic double f64_of(uint64_t b) { double f; memcpy(&f, &b, 8); return f; }\nstatic uint64_t bits_f32(float f) { uint32_t b; memcpy(&b, &f, 4); return b; }\nstatic uint64_t bits_f64(double f) { uint64_t b; memcpy(&b, &f, 8); return b; }\n\n",
    );
    let mut declared: Vec<String> = Vec::new();
    for (name, _) in calls {
        if declared.contains(name) {
            continue;
        }
        declared.push(name.clone());
        let function = module.func(module.func_by_name(name).expect("export"));
        let params: Vec<&str> = function.sig.param_types().into_iter().map(c_type).collect();
        let params = if params.is_empty() { "void".to_string() } else { params.join(", ") };
        let _ = writeln!(out, "extern {} {name}({params});", c_type(function.sig.return_types()[0]));
    }
    out.push_str("\nint main(void) {\n    setvbuf(stdout, NULL, _IONBF, 0);\n");
    for (name, args) in calls {
        let function = module.func(module.func_by_name(name).expect("export"));
        let params = function.sig.param_types();
        let values: Vec<String> = params.iter().zip(args).map(|(ty, bits)| c_value(*ty, *bits)).collect();
        let call = format!("{name}({})", values.join(", "));
        let printed = match function.sig.return_types()[0] {
            Type::F32 => format!("bits_f32({call})"),
            Type::F64 => format!("bits_f64({call})"),
            _ => format!("(uint64_t){call}"),
        };
        let _ = writeln!(out, "    printf(\"%llx\\n\", (unsigned long long){printed});");
    }
    out.push_str("    return 0;\n}\n");
    out
}

pub fn run_on(
    target: Target,
    dir: &Path,
    module: &Module,
    object: &[u8],
    calls: &[(String, Vec<u128>)],
) -> Result<(Outcome, Vec<u128>), NativeError> {
    let emulated = target != host();
    std::fs::create_dir_all(dir).map_err(|error| NativeError::Failed(format!("mkdir: {error}")))?;
    std::fs::write(dir.join("module.o"), object).map_err(|error| NativeError::Failed(format!("write: {error}")))?;
    std::fs::write(dir.join("harness.c"), harness_source(module, calls)).map_err(|error| NativeError::Failed(format!("write: {error}")))?;
    let mut link = Command::new(if emulated { crate::toolchain::AARCH64_LINKER } else { "cc" });
    link.current_dir(dir).args(["-O0", "-o", "harness", "harness.c", "module.o", "-lm"]);
    if emulated {
        link.arg("-static");
    }
    let linked = run_command(&mut link, Duration::from_secs(HARNESS_TIMEOUT_SECONDS)).map_err(NativeError::Failed)?;
    if linked.status != "exit 0" {
        return Err(NativeError::Failed(format!(
            "cc: {} {}",
            linked.status,
            linked.stderr.lines().take(8).collect::<Vec<_>>().join(" | ")
        )));
    }
    let mut run = if emulated {
        let mut run = Command::new(crate::toolchain::AARCH64_QEMU);
        run.arg(dir.join("harness"));
        run
    } else {
        Command::new(dir.join("harness"))
    };
    let seconds = if emulated {
        NATIVE_RUN_TIMEOUT_SECONDS * 4
    } else {
        NATIVE_RUN_TIMEOUT_SECONDS
    };
    let mut outcome = run_command(&mut run, Duration::from_secs(seconds)).map_err(NativeError::Failed)?;
    if outcome.status == "timeout" && nanorust_sim_core::armed_canary() == nanorust_sim_core::Canary::None {
        outcome = run_command(&mut run, Duration::from_secs(seconds * NATIVE_RETRY_TIMEOUT_FACTOR)).map_err(NativeError::Failed)?;
    }
    let values = outcome
        .stdout
        .lines()
        .filter_map(|line| u128::from_str_radix(line.trim(), 16).ok())
        .collect();
    Ok((outcome, values))
}
