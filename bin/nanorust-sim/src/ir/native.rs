use crate::toolchain::{Outcome, run_command};
use nanorust_backend::{CodeReloc, CompiledFunction, write_object};
use nanorust_ir::{FuncId, Linkage, Module, Signature, SymbolRef, Type, Visibility};
use nanorust_object::{RelocKind, Target};
use nanorust_x86_64::{Compiler, RelocTarget};
use std::fmt::Write;
use std::path::Path;
use std::process::Command;
use std::time::Duration;

pub const HARNESS_TIMEOUT_SECONDS: u64 = 60;
pub const NATIVE_RUN_TIMEOUT_SECONDS: u64 = 10;
pub const CODE_ALIGN_BYTES: u64 = 16;

pub enum NativeError {
    Unsupported(String),
    Failed(String),
}

fn reloc_kind(kind: nanorust_x86_64::RelocKind) -> RelocKind {
    match kind {
        nanorust_x86_64::RelocKind::Pc32 => RelocKind::Pc32,
        nanorust_x86_64::RelocKind::Plt32 => RelocKind::X86Plt32,
        nanorust_x86_64::RelocKind::GotPcRel => RelocKind::X86GotPcRel,
        nanorust_x86_64::RelocKind::GotPcRelX => RelocKind::X86GotPcRelX,
        nanorust_x86_64::RelocKind::RexGotPcRelX => RelocKind::X86RexGotPcRelX,
    }
}

pub fn compile_x86_64(module: &Module) -> Result<Vec<u8>, NativeError> {
    let mut linked = module.clone();
    let mut compiler = Compiler::new();
    let mut compiled: Vec<Option<CompiledFunction>> = Vec::with_capacity(module.funcs.len());
    for index in 0..module.funcs.len() {
        if module.funcs[index].body.is_none() {
            compiled.push(None);
            continue;
        }
        let code = compiler
            .compile_function(module, FuncId::new(index))
            .map_err(|unsupported| NativeError::Unsupported(unsupported.what))?;
        let mut relocs = Vec::with_capacity(code.relocs.len());
        for reloc in &code.relocs {
            let target = match reloc.target {
                RelocTarget::Symbol(symbol) => symbol,
                RelocTarget::Extern(name) => {
                    let func = match linked.func_by_name(name) {
                        Some(func) => func,
                        None => linked.declare_func(name, Signature::new(&[], &[]), Linkage::Import, Visibility::Default),
                    };
                    SymbolRef::Func(func)
                }
            };
            relocs.push(CodeReloc {
                offset: u64::from(reloc.offset),
                kind: reloc_kind(reloc.kind),
                target,
                addend: reloc.addend,
            });
        }
        compiled.push(Some(CompiledFunction {
            code: code.code,
            align: CODE_ALIGN_BYTES,
            relocs,
        }));
    }
    compiled.resize(linked.funcs.len(), None);
    write_object(&linked, Target::X86_64Linux, &compiled).map_err(|error| NativeError::Failed(format!("write_object: {error}")))
}

fn c_type(ty: Type) -> &'static str {
    match ty {
        Type::I8 => "uint8_t",
        Type::I16 => "uint16_t",
        Type::I32 => "uint32_t",
        Type::I64 | Type::Ptr => "uint64_t",
        Type::F32 => "float",
        Type::F64 => "double",
        Type::I128 => "unsigned __int128",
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
        "#include <stdint.h>\n#include <stdio.h>\n#include <string.h>\n\nstatic float f32_of(uint32_t b) { float f; memcpy(&f, &b, 4); return f; }\nstatic double f64_of(uint64_t b) { double f; memcpy(&f, &b, 8); return f; }\nstatic uint64_t bits_f32(float f) { uint32_t b; memcpy(&b, &f, 4); return b; }\nstatic uint64_t bits_f64(double f) { uint64_t b; memcpy(&b, &f, 8); return b; }\n\n",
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

pub fn run_x86_64(dir: &Path, module: &Module, object: &[u8], calls: &[(String, Vec<u128>)]) -> Result<(Outcome, Vec<u128>), NativeError> {
    std::fs::create_dir_all(dir).map_err(|error| NativeError::Failed(format!("mkdir: {error}")))?;
    std::fs::write(dir.join("module.o"), object).map_err(|error| NativeError::Failed(format!("write: {error}")))?;
    std::fs::write(dir.join("harness.c"), harness_source(module, calls)).map_err(|error| NativeError::Failed(format!("write: {error}")))?;
    let mut link = Command::new("cc");
    link.current_dir(dir).args(["-O0", "-o", "harness", "harness.c", "module.o", "-lm"]);
    let linked = run_command(&mut link, Duration::from_secs(HARNESS_TIMEOUT_SECONDS)).map_err(NativeError::Failed)?;
    if linked.status != "exit 0" {
        return Err(NativeError::Failed(format!(
            "cc: {} {}",
            linked.status,
            linked.stderr.lines().take(8).collect::<Vec<_>>().join(" | ")
        )));
    }
    let mut run = Command::new(dir.join("harness"));
    let outcome = run_command(&mut run, Duration::from_secs(NATIVE_RUN_TIMEOUT_SECONDS)).map_err(NativeError::Failed)?;
    let values = outcome
        .stdout
        .lines()
        .filter_map(|line| u128::from_str_radix(line.trim(), 16).ok())
        .collect();
    Ok((outcome, values))
}
