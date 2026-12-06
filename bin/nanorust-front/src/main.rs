mod patch;

use nanorust_front::program::{build, parse_file};
use nanorust_front::{Error, collect::SourceFile};
use nanorust_interp::{BasicHost, Host, Interp, Memory, Trap};
use nanorust_syntax::{Edition, File};
use std::collections::BTreeMap;
use std::process::ExitCode;
use std::time::Instant;

fn loader(base: String) -> impl FnMut(&str, &str, &str) -> Option<SourceFile> {
    move |parent: &str, name: &str, _: &str| {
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
        "patch" => {
            if args.len() < 8 {
                eprintln!("usage: nanorust-front patch ROOT.rs SESSION_DIR EXPORTS_DIR CHANGED_CSV OVERFLOW(0|1) BINARY");
                return ExitCode::from(2);
            }
            let total = Instant::now();
            let root_path = &args[2];
            let session_dir = std::path::Path::new(&args[3]);
            let exports_dir = std::path::Path::new(&args[4]);
            let changed_csv = &args[5];
            let overflow_checks = args[6] == "1" || args[6] == "true";
            let binary_path = std::path::Path::new(&args[7]);
            let record_path = session_dir.join("nanorust-export.bin");
            let record_bytes = match std::fs::read(&record_path) {
                Ok(b) => b,
                Err(e) => {
                    eprintln!("nanorust-front patch: {}: {e}", record_path.display());
                    return ExitCode::from(1);
                }
            };
            let record: &'static [u8] = Box::leak(record_bytes.into_boxed_slice());
            let local_id = match nanorust_export::Record::parse(record) {
                Ok(rec) => rec.stable_crate_id(),
                Err(e) => {
                    eprintln!("nanorust-front patch: bad session record: {e:?}");
                    return ExitCode::from(1);
                }
            };
            let mut dep_paths: Vec<std::path::PathBuf> = match std::fs::read_dir(exports_dir) {
                Ok(rd) => rd
                    .filter_map(Result::ok)
                    .map(|e| e.path())
                    .filter(|p| p.extension().is_some_and(|ext| ext == "nrx"))
                    .collect(),
                Err(e) => {
                    eprintln!("nanorust-front patch: {}: {e}", exports_dir.display());
                    return ExitCode::from(1);
                }
            };
            dep_paths.sort();
            let mut deps: Vec<&'static [u8]> = Vec::with_capacity(dep_paths.len());
            if let Ok(rd) = std::fs::read_dir(session_dir) {
                let mut shards: Vec<std::path::PathBuf> = rd
                    .filter_map(Result::ok)
                    .map(|e| e.path())
                    .filter(|p| p.extension().is_some_and(|ext| ext == "nrm"))
                    .collect();
                shards.sort();
                for sp in shards {
                    if let Ok(b) = std::fs::read(&sp) {
                        deps.push(Box::leak(b.into_boxed_slice()));
                    }
                }
            }
            for dp in dep_paths {
                if let Ok(b) = std::fs::read(&dp) {
                    let leaked: &'static [u8] = Box::leak(b.into_boxed_slice());
                    if nanorust_export::Record::parse(leaked).is_ok_and(|r| r.stable_crate_id() != local_id) {
                        deps.push(leaked);
                    }
                }
            }
            let panics_path = session_dir.join("nanorust-panics.txt");
            let mut panic_symbols = std::collections::HashMap::new();
            if let Ok(text) = std::fs::read_to_string(&panics_path) {
                for line in text.lines() {
                    let mut parts = line.splitn(3, '\t');
                    if let (Some(n), Some(sym), Some(sig_s)) = (parts.next(), parts.next(), parts.next())
                        && let Some(sig) = nanorust_front::import::parse_sig(sig_s)
                    {
                        panic_symbols.insert(n.to_string(), (sym.to_string(), sig));
                    }
                }
            }
            let table = match nanorust_syntax::crate_table::build(root_path, Edition::E2024, "", &mut nanorust_front::splice::DiskSources) {
                Ok(t) => t,
                Err(e) => {
                    eprintln!("nanorust-front patch: crate table: {e:?}");
                    return ExitCode::from(1);
                }
            };
            let wanted: Vec<&str> = changed_csv.split(',').filter(|s| !s.is_empty()).collect();
            let mut only = std::collections::HashSet::new();
            for entry in &table.entries {
                let tail = entry.key.rsplit("::").next().unwrap_or(&entry.key);
                let fn_name = tail.strip_prefix("fn ").unwrap_or(tail);
                if wanted.iter().any(|&w| w == entry.key || w == fn_name) {
                    only.insert(entry.key.clone());
                }
            }
            if only.is_empty() {
                eprintln!("nanorust-front patch: no matching changed entries for {changed_csv}");
                return ExitCode::from(1);
            }
            let mut cfg: Vec<(String, Option<String>)> = ["unix"].iter().map(|name| (name.to_string(), None)).collect();
            if overflow_checks {
                cfg.push(("debug_assertions".to_string(), None));
                cfg.push(("overflow_checks".to_string(), None));
            }
            for (name, value) in [
                ("target_os", std::env::consts::OS),
                ("target_family", std::env::consts::FAMILY),
                ("target_arch", std::env::consts::ARCH),
                ("target_env", "gnu"),
                ("target_endian", "little"),
                ("target_pointer_width", "64"),
            ] {
                cfg.push((name.to_string(), Some(value.to_string())));
            }
            let target = nanorust_front::splice::Target {
                record,
                deps,
                panic_symbols,
                overflow_checks,
                cfg: Some(cfg),
            };
            let t_front = Instant::now();
            let splice = match nanorust_front::splice::compile_bodies(&table, &mut nanorust_front::splice::DiskSources, target, Some(&only))
            {
                Ok(s) => s,
                Err(e) => {
                    eprintln!("nanorust-front patch: front refused: {}", e.what());
                    return ExitCode::from(1);
                }
            };
            let front_ms = t_front.elapsed().as_secs_f64() * 1e3;
            if !splice.refused.is_empty() || splice.bodies.is_empty() {
                for (path, err) in &splice.refused {
                    eprintln!("nanorust-front patch: refused {path}: {}", err.what());
                }
                return ExitCode::from(1);
            }
            let t_cg = Instant::now();
            let obj = match nanorust_backend::compile_module(
                &splice.module,
                if cfg!(target_arch = "aarch64") {
                    nanorust_backend::Target::Aarch64Linux
                } else {
                    nanorust_backend::Target::X86_64Linux
                },
                nanorust_backend::OptLevel::None,
            ) {
                Ok(o) => o,
                Err(e) => {
                    eprintln!("nanorust-front patch: codegen error: {e:?}");
                    return ExitCode::from(1);
                }
            };
            let cg_ms = t_cg.elapsed().as_secs_f64() * 1e3;
            let t_link = Instant::now();
            let report = match patch::patch_binary(&obj, binary_path) {
                Ok(r) => r,
                Err(e) => {
                    eprintln!("nanorust-front patch: link patch failed: {e}");
                    return ExitCode::from(1);
                }
            };
            let link_ms = t_link.elapsed().as_secs_f64() * 1e3;
            println!(
                "patched {} symbols ({} bytes) in {:.2} ms (front {:.2} ms, codegen {:.2} ms, link {:.2} ms) -> {}",
                report.patched_symbols,
                report.bytes_written,
                total.elapsed().as_secs_f64() * 1e3,
                front_ms,
                cg_ms,
                link_ms,
                report.image_path,
            );
            ExitCode::SUCCESS
        }
        "splice" => {
            let path = args[2].clone();
            let dir = std::path::Path::new(&args[3]);
            let krate = match args.get(4) {
                Some(name) => name.clone(),
                None => std::path::Path::new(&path)
                    .file_stem()
                    .and_then(|stem| stem.to_str())
                    .unwrap_or("")
                    .to_string(),
            };
            let mut local: Option<&'static [u8]> = None;
            let mut deps: Vec<&'static [u8]> = Vec::new();
            let mut names: Vec<_> = std::fs::read_dir(dir)
                .expect("record dir")
                .filter_map(|entry| entry.ok())
                .map(|entry| entry.path())
                .collect();
            names.sort();
            for file in names {
                let bytes: &'static [u8] = Box::leak(std::fs::read(&file).expect("record").into_boxed_slice());
                let stem = file.file_name().and_then(|name| name.to_str()).unwrap_or("").to_string();
                if stem.starts_with(&format!("{krate}-")) {
                    local = Some(bytes);
                } else {
                    deps.push(bytes);
                }
            }
            if std::env::var_os("NANORUST_FRONT_PROBE").is_some() {
                let mut world = nanorust_front::world::World::new();
                let started = Instant::now();
                nanorust_front::import::load(&mut world, local.expect("local"), deps.clone()).expect("load");
                println!("load {:.2} ms", started.elapsed().as_secs_f64() * 1e3);
                println!("recs {} monos {}", world.ext.recs.len(), world.ext.monos_by_def.len());
                let started = Instant::now();
                println!(
                    "BTreeSet {:?} in {:.3} ms",
                    world.path_def("std::collections::BTreeSet"),
                    started.elapsed().as_secs_f64() * 1e3
                );
                println!("prelude {:?}", world.prelude_def("Option", true));
                if let Some(local_rec) = world.ext.local_rec {
                    let rec = world.ext.recs[local_rec as usize];
                    for row in 0..rec.rows(nanorust_export::S::LayTy) {
                        let ty_id = rec.u32(nanorust_export::S::LayTy, row);
                        if ty_id == u32::MAX {
                            continue;
                        }
                        let name = match world.rec_ty(local_rec, ty_id) {
                            Some(ty) => world.ty_name(ty),
                            None => "?".to_string(),
                        };
                        println!("layout {row} {name}");
                    }
                }
            }
            let started = Instant::now();
            let table = nanorust_syntax::crate_table::build(&path, Edition::E2024, "", &mut nanorust_front::splice::DiskSources)
                .expect("crate table");
            let only: Option<std::collections::HashSet<String>> = std::env::var("NANORUST_FRONT_ONLY")
                .ok()
                .map(|keys| keys.split(',').map(str::to_string).collect());
            let mut cfg: Vec<(String, Option<String>)> = ["unix", "debug_assertions", "overflow_checks"]
                .iter()
                .map(|name| (name.to_string(), None))
                .collect();
            for (name, value) in [
                ("target_os", std::env::consts::OS),
                ("target_family", std::env::consts::FAMILY),
                ("target_arch", std::env::consts::ARCH),
                ("target_pointer_width", "64"),
                ("target_endian", "little"),
                ("panic", "unwind"),
            ] {
                cfg.push((name.to_string(), Some(value.to_string())));
            }
            let target = nanorust_front::splice::Target {
                record: local.expect("local record"),
                deps,
                panic_symbols: Default::default(),
                overflow_checks: true,
                cfg: Some(cfg),
            };
            let result = nanorust_front::splice::compile_bodies(&table, &mut nanorust_front::splice::DiskSources, target, only.as_ref());
            let elapsed = started.elapsed();
            match result {
                Ok(splice) => {
                    println!(
                        "{} bodies ours, {} refused, {:?}, {:.2} ms",
                        splice.bodies.len(),
                        splice.refused.len(),
                        splice.stats,
                        elapsed.as_secs_f64() * 1e3
                    );
                    let phases: Vec<String> = splice
                        .phases
                        .iter()
                        .skip(1)
                        .map(|(name, _, ms)| format!("{name} {ms:.1}"))
                        .collect();
                    println!("phases ms: {}", phases.join(", "));
                    let mut keys: Vec<(&String, &String)> = splice.keys.iter().map(|(symbol, key)| (key, symbol)).collect();
                    keys.sort();
                    for (key, symbol) in keys {
                        let known = table.entries.iter().any(|entry| entry.key == *key);
                        println!("key {key} {symbol}{}", if known { "" } else { " (not in the crate table)" });
                    }
                    let source = std::fs::read_to_string(&args[2]).expect("read");
                    let mut file = File::default();
                    file.parse(&source, Edition::E2024);
                    for (path, error) in &splice.refused {
                        let node = error.node();
                        let text = if (node as usize) < file.ast.kind.len() {
                            let lo = file.ast.lo[node as usize] as usize;
                            let hi = file.ast.hi[node as usize] as usize;
                            if lo < hi {
                                source[file.tokens.start[lo] as usize..file.tokens.end[hi - 1] as usize]
                                    .chars()
                                    .take(60)
                                    .collect::<String>()
                            } else {
                                String::new()
                            }
                        } else {
                            String::new()
                        };
                        println!("  refused {path}: {} [{text}]", error.what());
                    }
                }
                Err(error) => println!("refused the crate: {error:?}"),
            }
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
                                Error::Missing(_) => "missing from the export".to_string(),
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
