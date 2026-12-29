use nanorust_backend::{OptLevel, Target};
use nanorust_ir::{Module, parse_module, print_module, verify_module};
use nanorust_opt::{OptProfile, Pass};
use std::error::Error;
use std::fs;
use std::process::ExitCode;

const USAGE: &str =
    "usage: nanorust-ir opt [--size | --size-min | --pass PASS] INPUT.nir\n       nanorust-ir codegen [--opt] TARGET INPUT.nir OUTPUT.o";

fn main() -> ExitCode {
    let args: Vec<_> = std::env::args().skip(1).collect();
    match run(&args) {
        Ok(()) => ExitCode::SUCCESS,
        Err(error) => {
            eprintln!("nanorust-ir: {error}");
            ExitCode::FAILURE
        }
    }
}

fn run(args: &[String]) -> Result<(), Box<dyn Error>> {
    match args {
        [command, input] if command == "opt" => optimize(input, None, OptProfile::Speed),
        [command, flag, input] if command == "opt" && flag == "--size" => optimize(input, None, OptProfile::Size),
        [command, flag, input] if command == "opt" && flag == "--size-min" => optimize(input, None, OptProfile::SizeMin),
        [command, flag, pass, input] if command == "opt" && flag == "--pass" => {
            let pass = Pass::from_name(pass).ok_or_else(|| format!("unknown optimization pass: {pass}"))?;
            optimize(input, Some(pass), OptProfile::Speed)
        }
        [command, target, input, output] if command == "codegen" => codegen(target, input, output, OptLevel::None),
        [command, flag, target, input, output] if command == "codegen" && flag == "--opt" => {
            codegen(target, input, output, OptLevel::Speed)
        }
        _ => Err(USAGE.into()),
    }
}

fn read_module(input: &str) -> Result<Module, Box<dyn Error>> {
    let text = fs::read_to_string(input).map_err(|error| format!("{input}: {error}"))?;
    Ok(parse_module(&text).map_err(|error| format!("{input}: {error}"))?)
}

fn optimize(input: &str, pass: Option<Pass>, profile: OptProfile) -> Result<(), Box<dyn Error>> {
    let mut module = read_module(input)?;
    verify_module(&module).map_err(|error| format!("invalid input IR: {error}"))?;
    if let Some(pass) = pass {
        nanorust_opt::run_pass(&mut module, pass);
    } else {
        nanorust_opt::optimize_with_profile(&mut module, profile);
    }
    verify_module(&module).map_err(|error| format!("invalid optimized IR: {error}"))?;
    print!("{}", print_module(&module));
    Ok(())
}

fn codegen(target: &str, input: &str, output: &str, opt: OptLevel) -> Result<(), Box<dyn Error>> {
    let target = match target {
        "x86_64-unknown-linux-gnu" => Target::X86_64Linux,
        "aarch64-unknown-linux-gnu" => Target::Aarch64Linux,
        "aarch64-apple-darwin" => Target::Aarch64Darwin,
        _ => return Err(format!("unsupported target: {target}").into()),
    };
    let mut module = read_module(input)?;
    nanorust_kernel_bodies::add_used(&mut module);
    nanorust_backend::set_full_tier(true);
    let object = nanorust_backend::compile_module(&module, target, opt)?;
    fs::write(output, object).map_err(|error| format!("{output}: {error}"))?;
    Ok(())
}
