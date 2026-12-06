use nanorust_front::program::{build, parse_file};
use nanorust_front::{Error, collect::SourceFile};
use nanorust_interp::{BasicHost, Host, Interp, Memory, Trap};
use nanorust_syntax::{Edition, File};
use std::collections::BTreeMap;
use std::process::ExitCode;
use std::time::Instant;

fn loader(base: String) -> impl FnMut(&str, &str) -> Option<SourceFile> {
    move |parent: &str, name: &str| {
        let parent_path = std::path::Path::new(parent);
        let dir = parent_path.parent()?;
        let stem = parent_path.file_stem()?.to_str()?;
        let mut candidates = Vec::new();
        if matches!(stem, "lib" | "main" | "mod") {
            candidates.push(dir.join(format!("{name}.rs")));
            candidates.push(dir.join(name).join("mod.rs"));
        } else {
            candidates.push(dir.join(stem).join(format!("{name}.rs")));
            candidates.push(dir.join(stem).join(name).join("mod.rs"));
        }
        let _ = &base;
        for candidate in candidates {
            if let Ok(source) = std::fs::read_to_string(&candidate) {
                return parse_file(candidate.to_str()?, source).ok();
            }
        }
        None
    }
}

struct TestHost {
    out: Vec<u8>,
}

impl Host for TestHost {
    fn call(&mut self, memory: &mut Memory, name: &str, args: &[u128]) -> Result<Vec<u128>, Trap> {
        if name.starts_with("panic") {
            let location = *args.last().unwrap_or(&0) as u64;
            let ptr = memory.read_uint(location, 8)? as u64;
            let len = memory.read_uint(location + 8, 8)? as u64;
            let line = memory.read_uint(location + 16, 4)?;
            let col = memory.read_uint(location + 20, 4)?;
            let file = String::from_utf8_lossy(memory.read(ptr, len)?).to_string();
            self.out
                .extend_from_slice(format!("panic {name} at {file}:{line}:{col}\n").as_bytes());
            return Err(Trap::Exit { code: 101 });
        }
        if name.ends_with("::out") {
            self.out.extend_from_slice(format!("{}\n", args[0] as u64).as_bytes());
            return Ok(vec![]);
        }
        let mut basic = BasicHost::default();
        basic.call(memory, name, args)
    }
}

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().collect();
    let Some(command) = args.get(1) else {
        eprintln!("usage: nanorust-front dump FILE | check FILE [-v] | run FILE ENTRY | ir FILE");
        return ExitCode::from(2);
    };
    match command.as_str() {
        "dump" => {
            let source = std::fs::read_to_string(&args[2]).expect("read");
            let mut file = File::default();
            if let Some(error) = file.parse(&source, Edition::E2024) {
                eprintln!("parse error {error:?}");
                return ExitCode::from(1);
            }
            let mut out = String::new();
            nanorust_front::dump::tree(&source, &file.tokens, &file.ast, &mut out);
            print!("{out}");
            ExitCode::SUCCESS
        }
        "check" | "run" | "ir" => {
            let path = args[2].clone();
            let source = std::fs::read_to_string(&path).expect("read");
            let root = match parse_file(&path, source) {
                Ok(root) => root,
                Err(error) => {
                    eprintln!("{error}");
                    return ExitCode::from(1);
                }
            };
            let started = Instant::now();
            let mut clock = || started.elapsed().as_nanos() as u64;
            let mut load = loader(path.clone());
            let program = match build(root, &mut load, &mut clock) {
                Ok(program) => program,
                Err(error) => {
                    eprintln!("refused: {error:?}");
                    return ExitCode::from(1);
                }
            };
            let total = started.elapsed();
            if command == "ir" {
                print!("{}", nanorust_ir::print_module(&program.module));
                return ExitCode::SUCCESS;
            }
            if command == "check" {
                let verbose = args.iter().any(|arg| arg == "-v");
                let mut reasons: BTreeMap<String, usize> = BTreeMap::new();
                let mut accepted = 0;
                for outcome in &program.outcomes {
                    match &outcome.result {
                        Ok(()) => accepted += 1,
                        Err(error) => {
                            let key = match error {
                                Error::Unsupported(what, _) => format!("unsupported: {what}"),
                                Error::Type(_, _) => "type error".to_string(),
                            };
                            *reasons.entry(key).or_default() += 1;
                            if verbose {
                                let file = program.items.def_file[&outcome.def];
                                let src = program.items.files[file as usize].src();
                                let node = error.node();
                                let place = if node != u32::MAX && (node as usize) < src.ast.kind.len() {
                                    let (line, col) = src.line_col(src.lo(node));
                                    format!("{}:{line}:{col}", program.items.files[file as usize].path)
                                } else {
                                    String::new()
                                };
                                println!("  {} {place}: {}", program.world.path(outcome.def), error.what());
                            }
                        }
                    }
                }
                println!(
                    "bodies {} accepted {} check {:.2} ms lower {:.2} ms total {:.2} ms",
                    program.outcomes.len(),
                    accepted,
                    program.check_ns as f64 / 1e6,
                    program.lower_ns as f64 / 1e6,
                    total.as_secs_f64() * 1e3
                );
                let mut sorted: Vec<(String, usize)> = reasons.into_iter().collect();
                sorted.sort_by_key(|entry| std::cmp::Reverse(entry.1));
                for (reason, count) in sorted.iter().take(40) {
                    println!("  {count:6} {reason}");
                }
                return ExitCode::SUCCESS;
            }
            if let Err(error) = nanorust_ir::verify_module(&program.module) {
                eprintln!("verify: {error:?}");
                return ExitCode::from(3);
            }
            let entry = format!("crate::{}", args[3]);
            let host = TestHost { out: Vec::new() };
            let mut interp = match Interp::new(&program.module, host, 1 << 32) {
                Ok(interp) => interp,
                Err(trap) => {
                    eprintln!("interp: {trap:?}");
                    return ExitCode::from(3);
                }
            };
            let result = interp.call_by_name(&entry, &[]);
            let out = std::mem::take(&mut interp_host(&mut interp).out);
            print!("{}", String::from_utf8_lossy(&out));
            match result {
                Ok(_) => ExitCode::SUCCESS,
                Err(Trap::Exit { code }) => ExitCode::from(code as u8),
                Err(trap) => {
                    println!("trap {trap:?}");
                    ExitCode::from(4)
                }
            }
        }
        _ => ExitCode::from(2),
    }
}

fn interp_host<'a, 'm>(interp: &'a mut Interp<'m, TestHost>) -> &'a mut TestHost {
    &mut interp.host
}
